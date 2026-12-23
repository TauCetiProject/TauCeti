/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Harnack.Matrix.Positivity
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Normalized Hamilton test directions

For curvature and Harnack tensors with the symmetries stated below, the unit sphere of skew
and vector coefficients suffices to test positivity of the full Hamilton block.

## References

* B. Chow et al., *The Ricci Flow: Techniques and Applications, Part II*, §15.4.5.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Matrix

namespace TauCeti.RicciFlow.Harnack

variable {I : Type*} [Fintype I]

/-- If `R` has pair symmetry and first-pair skew symmetry, `P` is skew in its first two slots,
and `M` is symmetric, nonnegativity on unit skew directions implies positive semidefiniteness
of the full Hamilton block. -/
theorem hamiltonBlock_posSemidef_of_unit_skew_quadratic_nonneg
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ) (M : I → I → ℝ)
    (hR : ∀ a b c d, R a b c d = R c d a b)
    (hfirst : ∀ a b c d, R a b c d = -R b a c d)
    (hP : ∀ a b c, P a b c = -P b a c) (hM : ∀ a b, M a b = M b a)
    (hQ : ∀ z : EuclideanSpace ℝ ((I × I) ⊕ I), ‖z‖ = 1 →
      (∀ a b, z (.inl (a, b)) = -z (.inl (b, a))) →
      0 ≤ hamiltonBlockQuadratic R P M (fun a b ↦ z (.inl (a, b))) (fun a ↦ z (.inr a))) :
    (hamiltonBlock R P M).PosSemidef := by
  apply hamiltonBlock_posSemidef_of_skew_quadratic_nonneg R P M hR hfirst hP hM
  intro U W hU
  let z : EuclideanSpace ℝ ((I × I) ⊕ I) := WithLp.toLp 2 (Sum.elim (fun ab ↦ U ab.1 ab.2) W)
  rw [← hamiltonBlock_quadratic_eq]
  have hzcoord : z.ofLp = Sum.elim (fun ab ↦ U ab.1 ab.2) W := WithLp.ofLp_toLp _ _
  rw [← hzcoord]
  by_cases hz : z = 0
  · rw [hz]
    simp
  · have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    let v : EuclideanSpace ℝ ((I × I) ⊕ I) := ‖z‖⁻¹ • z
    have hv : ‖v‖ = 1 := by
      simp only [v, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    have hzapply (i : (I × I) ⊕ I) : z i = Sum.elim (fun ab ↦ U ab.1 ab.2) W i :=
      congrFun hzcoord i
    have hskew (a b : I) : v (.inl (a, b)) = -v (.inl (b, a)) := by
      simp only [v, PiLp.smul_apply, smul_eq_mul, hzapply, Sum.elim_inl]
      rw [hU a b, mul_neg]
    have h := hQ v hv hskew
    rw [← hamiltonBlock_quadratic_eq] at h
    have heq : (Sum.elim (fun ab : I × I ↦ v (.inl (ab.1, ab.2))) (fun a ↦ v (.inr a))) =
        ‖z‖⁻¹ • z.ofLp := by
      funext i
      cases i <;> simp [v, z]
    have hscale : 0 < ‖z‖⁻¹ * ‖z‖⁻¹ := by positivity
    simp only [heq, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc] at h
    exact nonneg_of_mul_nonneg_right h hscale

end TauCeti.RicciFlow.Harnack
