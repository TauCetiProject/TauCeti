/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Lame.Polynomial
import Mathlib.Data.Set.Card.Arithmetic

/-!
# The eigenvalues of the Lamé polynomials

For `k ≠ 0` and `k² < 1`, `TauCeti.ncard_setOf_exists_isLamePolynomial` counts the `2n + 1`
distinct eigenvalues of order `n`. We sum the counts from `TauCeti.ncard_setOf_isLamePolynomial`
over the eight types, using `TauCeti.disjoint_setOf_isLamePolynomial` for disjointness.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., §§23.2, 23.21–23.24,
  23.41 and 23.47.
* G. Dassios, *Ellipsoidal Harmonics*, Cambridge University Press, 2012, §3.5, Lemmas 3.1–3.4 and
  Table 3.1, pp. 60–63.
* NIST *Digital Library of Mathematical Functions*, §29.12(i), <https://dlmf.nist.gov/29.12>.
-/

public section

noncomputable section

open Polynomial Set

namespace TauCeti

/-- The eigenvalues of order `n` are the union over the eight types of the eigenvalues of that
type. -/
private theorem setOf_exists_isLamePolynomial_eq_iUnion (n : ℕ) (k : ℝ) :
    {h : ℝ | ∃ (s c d : Bool) (P : ℝ[X]), IsLamePolynomial n k h s c d P} =
      ⋃ τ : Bool × Bool × Bool, {h : ℝ | ∃ P, IsLamePolynomial n k h τ.1 τ.2.1 τ.2.2 P} := by
  ext h
  simp only [mem_ofPred_eq, mem_iUnion, Prod.exists]

/-- **The `2n + 1` eigenvalues of the Lamé polynomials.** For `k ≠ 0` with `k² < 1`, exactly
`2n + 1` real numbers are eigenvalues of Lamé polynomials of order `n`, of any of the eight types
(Whittaker–Watson §§23.41, 23.47; Dassios, §3.5). At `k = 0` there are fewer: for `n = 1` the
eigenvalues of `cn = cos` and `sn = sin` coincide. -/
theorem ncard_setOf_exists_isLamePolynomial {k : ℝ} (hk₀ : k ≠ 0) (hk : k ^ 2 < 1) (n : ℕ) :
    {h : ℝ | ∃ (s c d : Bool) (P : ℝ[X]), IsLamePolynomial n k h s c d P}.ncard = 2 * n + 1 := by
  have hcount (s c d : Bool) : {h : ℝ | ∃ P, IsLamePolynomial n k h s c d P}.ncard =
      if lameTypeDegree s c d ≤ n ∧ Even (n - lameTypeDegree s c d) then
        (n - lameTypeDegree s c d) / 2 + 1 else 0 := by
    split_ifs with h
    · obtain ⟨hle, m, hm⟩ := h
      rw [ncard_setOf_isLamePolynomial hk₀ hk (m := m) (by omega)]
      omega
    · rw [ncard_eq_zero (finite_setOf_isLamePolynomial hk n s c d), eq_empty_iff_forall_notMem]
      rintro _ ⟨P, hP⟩
      exact h hP.lameTypeDegree_le_and_even
  rw [setOf_exists_isLamePolynomial_eq_iUnion,
    ncard_iUnion_of_finite (s := fun τ : Bool × Bool × Bool ↦
      {h : ℝ | ∃ P, IsLamePolynomial n k h τ.1 τ.2.1 τ.2.2 P})
    (fun τ ↦ finite_setOf_isLamePolynomial hk n τ.1 τ.2.1 τ.2.2)
    fun _ _ hne ↦ disjoint_setOf_isLamePolynomial hk₀ hk n hne, finsum_eq_sum_of_fintype]
  simp only [hcount, Fintype.sum_prod_type, Fintype.sum_bool, lameTypeDegree_def, Bool.toNat_true,
    Bool.toNat_false, Nat.even_iff]
  split_ifs <;> omega

end TauCeti
