/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Binomial
public import TauCeti.InformationTheory.Hamming
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Krawtchouk values on Hamming space

The integer `krawtchouk q n w j` is the q-ary Krawtchouk value `K_w(j)` for
words of length `n`. For `j ≤ n`, its generating function is
`(1 + (q - 1) Z)^(n-j) (1 - Z)^j`.

`TauCeti.krawtchouk_hammingDist_eq_sum` expresses `krawtchouk q n k (hammingDist x y)` as a
sum over `k`-subsets of coordinates. Each product has a factor `q - 1` for each agreement
and `-1` for each disagreement in the subset. `Coding/Krawtchouk/Kernel.lean` uses this
expansion to prove that the Krawtchouk kernel is positive semidefinite. On words over
`q ≥ 2` letters and for `k ≤ n`, this is the entry formula for the degree-`k` Hamming
scheme idempotent scaled by `q ^ n`; see C. Godsil, *Generalized Hamming Schemes*
(arXiv:1011.1044), §4, equation (4.2), for the projection decomposition.

## References

F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*,
North-Holland (1977), Chapter 5, §2; W. C. Huffman and V. Pless,
*Fundamentals of Error-Correcting Codes*, Cambridge University Press (2003), §7.2.
-/

public section

namespace TauCeti

open Finset Polynomial

/-- The q-ary Krawtchouk value `K_w(j)` for length `n`, as an integer binomial sum.
The coding-theoretic range is `2 ≤ q` and `j ≤ n`; the sum is defined for all indices. -/
def krawtchouk (q n w j : ℕ) : ℤ :=
  ∑ a ∈ range (w + 1),
    (-1 : ℤ) ^ a * (q - 1 : ℤ) ^ (w - a) * (j.choose a : ℤ) *
      ((n - j).choose (w - a) : ℤ)

theorem krawtchouk_def (q n w j : ℕ) :
    krawtchouk q n w j = ∑ a ∈ range (w + 1),
      (-1 : ℤ) ^ a * (q - 1 : ℤ) ^ (w - a) * (j.choose a : ℤ) *
        ((n - j).choose (w - a) : ℤ) := (rfl)

/-- The degree-zero Krawtchouk value is one. -/
@[simp]
theorem krawtchouk_zero (q n j : ℕ) : krawtchouk q n 0 j = 1 := by
  simp [krawtchouk_def]

/-- The Krawtchouk value at the zero word: `K_w(0) = (q - 1)ʷ C(n, w)`, the number of words of
weight `w`. -/
@[simp]
theorem krawtchouk_zero_right (q n w : ℕ) :
    krawtchouk q n w 0 = (q - 1 : ℤ) ^ w * n.choose w := by
  simp [krawtchouk_def, sum_range_succ']

/-- The generating-function characterization of the Krawtchouk values. -/
@[simp]
theorem coeff_krawtchouk_generating (q n w j : ℕ) :
    (((1 + (q - 1 : Polynomial ℤ) * X) ^ (n - j) * (1 - X) ^ j : Polynomial ℤ).coeff w) =
      krawtchouk q n w j := by
  rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    krawtchouk_def]
  refine sum_congr rfl fun a _ ↦ ?_
  have hneg : (1 - X : Polynomial ℤ) = C 1 + C (-1) * X := by simp [sub_eq_add_neg]
  rw [hneg, coeff_C_add_C_mul_X_pow]
  have hpos : (1 + (q - 1 : Polynomial ℤ) * X) = C 1 + C (q - 1 : ℤ) * X := by
    simp
  rw [hpos, coeff_C_add_C_mul_X_pow]
  simp only [one_pow, mul_one]
  ring

/-- Krawtchouk values above the length vanish on the range of word weights. -/
@[simp]
theorem krawtchouk_eq_zero_of_lt (q n w j : ℕ) (hj : j ≤ n) (hw : n < w) :
    krawtchouk q n w j = 0 := by
  rw [krawtchouk_def]
  apply sum_eq_zero
  intro a _
  by_cases hja : j < a
  · simp [Nat.choose_eq_zero_of_lt hja]
  · have hnj : n - j < w - a := by omega
    simp [Nat.choose_eq_zero_of_lt hnj]

/-- The Krawtchouk value at the distance of two words is a sum over `k`-subsets of
coordinates. Each agreement in the subset contributes a factor `q - 1`, each disagreement
a factor `-1`. This gives the coordinate decomposition of the kernel in Delsarte's bound. -/
theorem krawtchouk_hammingDist_eq_sum {ι : Type*} {β : ι → Type*} [Fintype ι]
    [∀ i, DecidableEq (β i)] (x y : ∀ i, β i) (q k : ℕ) :
    krawtchouk q (Fintype.card ι) k (hammingDist x y) =
      ∑ s ∈ (univ : Finset ι).powersetCard k, ∏ i ∈ s, if x i = y i then (q : ℤ) - 1 else -1 := by
  let a : ι → ℤ := fun i ↦ if x i = y i then (q : ℤ) - 1 else -1
  calc
    _ = (∏ i, (1 + C (a i) * X)).coeff k := by
      rw [← coeff_krawtchouk_generating]
      simp only [a, apply_ite C, ite_mul, add_ite, prod_ite_eq_pow_mul_pow_hammingDist]
      simp [sub_eq_add_neg]
    _ = (univ.val.map a).esymm k := by
      -- Read the elementary symmetric coefficient in the same product as a power series.
      rw [← coeff_coe, ← coeToPowerSeries.ringHom_apply, map_prod]
      simp only [map_add, map_one, map_mul, coeToPowerSeries.ringHom_apply, coe_C, coe_X]
      rw [← mk_multiset_esymm_eq_prod_one_add_X a, PowerSeries.coeff_mk]
    _ = _ := esymm_map_val a univ k

end TauCeti
