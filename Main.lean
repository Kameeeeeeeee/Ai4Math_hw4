import Mathlib

theorem vandermonde (m n r : ℕ) :
    ∑ i ∈ Finset.range (r + 1), m.choose i * n.choose (r - i) = (m + n).choose r := by
  rw [Nat.add_choose_eq]
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => m.choose i * n.choose j) r).symm

theorem squares (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i) ^ 2 = (2 * n).choose n := by
  rw [two_mul, ← vandermonde]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [Nat.choose_symm h, pow_two]

theorem symmetric_moment (n : ℕ) (w : ℕ → ℕ)
    (hs : ∀ i ≤ n, w (n - i) = w i) :
    2 * (∑ i ∈ Finset.range (n + 1), i * w i) = n * ∑ i ∈ Finset.range (n + 1), w i := by
  have reflected :
      (∑ i ∈ Finset.range (n + 1), (n - i) * w (n - i)) =
      ∑ i ∈ Finset.range (n + 1), i * w i := by
    simpa only [Nat.add_sub_cancel] using
      Finset.sum_range_reflect (fun j => j * w j) (n + 1)
  rw [two_mul]
  conv_lhs => rhs; rw [← reflected]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [hs i h, ← add_mul, Nat.add_sub_of_le h]

theorem weighted_twice (n : ℕ) :
    2 * (∑ i ∈ Finset.range (n + 1), i * (n.choose i) ^ 2) = n * (2 * n).choose n := by
  rw [← squares]
  exact symmetric_moment n (fun i => (n.choose i) ^ 2)
    (fun _ hi => congrArg (fun x : ℕ => x ^ 2) (Nat.choose_symm hi))

theorem weighted (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), i * (n.choose i) ^ 2 = n * (2 * n).choose n / 2 := by
  rw [← weighted_twice, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem early_division_fails :
    (∑ i ∈ Finset.range (1 + 1), i * (Nat.choose 1 i) ^ 2) ≠ 1 / 2 * Nat.choose 2 1 := by
  rw [weighted 1]
  decide

#print axioms vandermonde
#print axioms squares
#print axioms symmetric_moment
#print axioms weighted_twice
#print axioms weighted
#print axioms early_division_fails
