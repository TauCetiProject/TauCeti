/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.Algebra.Hom.Rat
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Quadratic bounds from bilinear matrix tests

A bound on all bilinear tests of a rectangular matrix image gives a bound on the pulled-back
quadratic form. No invertibility or definiteness is needed: if the quadratic value is positive,
testing against the conjugate of the image bounds that value; otherwise the upper bound is
automatic. For rational pairing matrices the tests can also be transported by any complex field
automorphism.

This generalizes [`New.Data.weylNormSq_le_of_dualPairing`][dual-pairing] from grh-lean's
`New/Determinant/AuxiliaryForms/SpanningForms.lean`.

[dual-pairing]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/SpanningForms.lean#L482
-/

public section

namespace Matrix

/-- If all bilinear tests of `(H * A) *ᵥ x` are bounded by `K` times the square root
of the test quadratic form, the pulled-back quadratic form evaluated at `x` is at most `K²`. -/
theorem re_dotProduct_conjTranspose_mul_mul_mulVec_le_of_forall_norm_dotProduct_le
    {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜] (H : Matrix m m 𝕜)
    (A : Matrix m n 𝕜) (x : n → 𝕜) {K : ℝ}
    (htest : ∀ v : m → 𝕜, ‖v ⬝ᵥ ((H * A) *ᵥ x)‖ ≤
      K * Real.sqrt (RCLike.re (v ⬝ᵥ (H *ᵥ star v)))) :
    RCLike.re (star x ⬝ᵥ ((Aᴴ * H * A) *ᵥ x)) ≤ K ^ 2 := by
  rw [star_dotProduct_conjTranspose_mul_mul_mulVec]
  set s := star (A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ x))
  by_cases hs : 0 < RCLike.re s
  · have ht := htest (star (A *ᵥ x))
    rw [star_star, ← mulVec_mulVec] at ht
    have hle : RCLike.re s ≤ K * Real.sqrt (RCLike.re s) := (RCLike.re_le_norm s).trans ht
    have hsq := Real.sq_sqrt hs.le
    have hroot : Real.sqrt (RCLike.re s) ≤ K := by
      apply le_of_mul_le_mul_right _ (Real.sqrt_pos.2 hs)
      simpa only [← pow_two, hsq] using hle
    exact (Real.sqrt_le_iff.mp hroot).2
  · exact (le_of_not_gt hs).trans (sq_nonneg _)

/-- Test a conjugated quadratic form using conjugates of the original bilinear pairings.
The rational matrix `P` of the pairing is fixed by `σ`, so the test vector `v` at `σ z`
is reached by testing `z` against `σ⁻¹ ∘ v`. The factorization `P = H * A` represents the
pairing in the test metric and `G = Aᴴ * H * A` is the induced metric on the values. -/
theorem re_dotProduct_comp_le_of_forall_norm_map_dotProduct_le {m n : Type*}
    [Fintype m] [Fintype n] (P : Matrix m n ℚ) {G : Matrix n n ℂ} {H : Matrix m m ℂ}
    {A : Matrix m n ℂ}
    (hP : P.map (algebraMap ℚ ℂ) = H * A) (hG : G = Aᴴ * H * A)
    (σ : ℂ ≃+* ℂ) (z : n → ℂ) {K : ℝ}
    (htest : ∀ v : m → ℂ, ‖σ (v ⬝ᵥ (P.map (algebraMap ℚ ℂ) *ᵥ z))‖ ≤
      K * Real.sqrt (((σ ∘ v) ⬝ᵥ (H *ᵥ star (σ ∘ v))).re)) :
    (star (σ ∘ z) ⬝ᵥ (G *ᵥ (σ ∘ z))).re ≤ K ^ 2 := by
  rw [hG]
  refine H.re_dotProduct_conjTranspose_mul_mul_mulVec_le_of_forall_norm_dotProduct_le
    A (σ ∘ z) fun v ↦ ?_
  have hmap : (P.map (algebraMap ℚ ℂ)).map σ = P.map (algebraMap ℚ ℂ) :=
    Matrix.ext fun i j ↦ σ.toRatAlgEquiv.commutes (P i j)
  have hσv : σ ∘ (σ.symm ∘ v) = v := funext fun i ↦ σ.apply_symm_apply (v i)
  have heq := (σ : ℂ →+* ℂ).map_dotProduct_mulVec (P.map (algebraMap ℚ ℂ)) (σ.symm ∘ v) z
  rw [RingEquiv.coe_toRingHom, hmap] at heq
  have ht := htest (σ.symm ∘ v)
  rw [heq, hσv, hP] at ht
  exact ht

end Matrix
