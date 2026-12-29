/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Smoothness
public import TauCeti.NumberTheory.ModularForms.UnitarySlash

/-!
# Regularity of the unitary slash on the upper half-plane

For `g ∈ GL₂(ℝ)` of positive determinant, the unitary slash `f |ᵤ g`, read through `ofComplex`, is
near each point of `ℍ` the product of the holomorphic factor `(det g)^{k/2} j(g, w)^{-k}` and of
`f ∘ ofComplex` composed with the Möbius transformation of `g`. So it is as regular at `z` as `f` is
at `g • z`.

## Main results

* `TauCeti.unitarySlash_comp_ofComplex_eventuallyEq`: the formula above.
* `TauCeti.hasDerivAt_det_rpow_mul_denom_zpow`: the derivative of the holomorphic factor.
* `TauCeti.UpperHalfPlane.IsSmoothOnUpperHalfPlane.unitarySlash`: the unitary slash preserves
  smoothness.
* `TauCeti.differentiableAt_unitarySlash_comp_ofComplex_iff`: `f |ᵤ g` is real-differentiable at
  `z` exactly when `f` is real-differentiable at `g • z`.
-/

public section

open Complex Matrix Topology
open UpperHalfPlane hiding I
open scoped ContDiff MatrixGroups

namespace TauCeti

open TauCeti.UpperHalfPlane

variable {g : GL (Fin 2) ℝ} {f : ℍ → ℂ} {z : ℍ}

/-- **The unitary slash read through `ofComplex`**: near each point of `ℍ` it is the product of the
holomorphic factor `(det g)^{k/2} j(g, w)^{-k}` and `f ∘ ofComplex` composed with the Möbius
transformation `w ↦ g • ofComplex w`, for `g` of positive determinant. -/
theorem unitarySlash_comp_ofComplex_eventuallyEq (k : ℤ) (hg : 0 < g.det.val) (f : ℍ → ℂ)
    (z : ℍ) :
    unitarySlash k g f ∘ ofComplex =ᶠ[𝓝 (z : ℂ)] fun w ↦
      ((g.det.val ^ ((k : ℝ) / 2) : ℝ) : ℂ) * denom g w ^ (-k) *
        ((f ∘ ofComplex) ∘ fun w ↦ ((g • ofComplex w : ℍ) : ℂ)) w := by
  rw [← isOpenEmbedding_coe.map_nhds_eq, Filter.eventuallyEq_map]
  filter_upwards with τ
  simp only [Function.comp_apply, ofComplex_apply, unitarySlash_apply_of_det_pos k hg]

/-- The derivative of the holomorphic factor `(det g)^{k/2} j(g, w)^{-k}` of the unitary slash. -/
theorem hasDerivAt_det_rpow_mul_denom_zpow (k : ℤ) (g : GL (Fin 2) ℝ) (z : ℍ) :
    HasDerivAt (fun w : ℂ ↦ ((g.det.val ^ ((k : ℝ) / 2) : ℝ) : ℂ) * denom g w ^ (-k))
      (((g.det.val ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
        ((-k : ℤ) * (g 1 0 : ℂ) * denom g z ^ (-k - 1))) z :=
  (hasDerivAt_denom_zpow g (-k) z).const_mul _

/-- If `f` is real-differentiable at `g • z`, then its composition with the Möbius transformation of
`g`, for `g` of positive determinant, is real-differentiable at `z`. -/
theorem differentiableAt_comp_ofComplex_comp_coe_smul (hg : 0 < g.det.val)
    (hf : DifferentiableAt ℝ (f ∘ ofComplex) ((g • z : ℍ) : ℂ)) :
    DifferentiableAt ℝ ((f ∘ ofComplex) ∘ fun w : ℂ ↦ ((g • ofComplex w : ℍ) : ℂ)) (z : ℂ) := by
  refine DifferentiableAt.comp (z : ℂ) ?_
    ((hasStrictDerivAt_smul hg z).hasDerivAt.differentiableAt.restrictScalars ℝ)
  rwa [ofComplex_apply]

/-- The unitary slash by a matrix of positive determinant preserves smoothness. -/
theorem UpperHalfPlane.IsSmoothOnUpperHalfPlane.unitarySlash (hf : IsSmoothOnUpperHalfPlane f)
    (k : ℤ) (hg : 0 < g.det.val) : IsSmoothOnUpperHalfPlane (unitarySlash k g f) := by
  refine isSmoothOnUpperHalfPlane_of_contDiffAt fun z ↦ ?_
  have hg' : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rwa [← GeneralLinearGroup.val_det_apply]
  refine ContDiffAt.congr_of_eventuallyEq ?_
    (unitarySlash_comp_ofComplex_eventuallyEq k hg f z)
  have hJ : ContDiffAt ℂ ∞
      (fun w : ℂ ↦ ((g.det.val ^ ((k : ℝ) / 2) : ℝ) : ℂ) * denom g w ^ (-k)) z := by
    refine (analyticAt_const.mul (AnalyticAt.zpow ?_ (denom_ne_zero g z))).contDiffAt
    unfold denom
    fun_prop
  refine (hJ.restrict_scalars ℝ).mul (ContDiffAt.comp (z : ℂ) ?_
    ((analyticAt_smul hg' z).contDiffAt.restrict_scalars ℝ))
  rw [ofComplex_apply]
  exact hf.contDiffAt ⊤ (g • z)

/-- For `g` of positive determinant, `f |ᵤ g` is real-differentiable at `z` exactly when `f` is
real-differentiable at `g • z`. -/
theorem differentiableAt_unitarySlash_comp_ofComplex_iff (k : ℤ) (hg : 0 < g.det.val) :
    DifferentiableAt ℝ (unitarySlash k g f ∘ ofComplex) (z : ℂ) ↔
      DifferentiableAt ℝ (f ∘ ofComplex) ((g • z : ℍ) : ℂ) := by
  have key {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) {f : ℍ → ℂ} {z : ℍ}
      (hf : DifferentiableAt ℝ (f ∘ ofComplex) ((g • z : ℍ) : ℂ)) :
      DifferentiableAt ℝ (unitarySlash k g f ∘ ofComplex) (z : ℂ) :=
    (((hasDerivAt_det_rpow_mul_denom_zpow k g z).differentiableAt.restrictScalars ℝ).mul
      (differentiableAt_comp_ofComplex_comp_coe_smul hg hf)).congr_of_eventuallyEq
        (unitarySlash_comp_ofComplex_eventuallyEq k hg f z)
  refine ⟨fun h ↦ ?_, key hg⟩
  have hg' : 0 < (g⁻¹).det.val := by
    rw [map_inv, Units.val_inv_eq_inv_val]
    exact inv_pos.mpr hg
  have h' := key hg' (f := unitarySlash k g f) (z := g • z) (by rwa [inv_smul_smul])
  rwa [← unitarySlash_mul, mul_inv_cancel, unitarySlash_one] at h'

end TauCeti
