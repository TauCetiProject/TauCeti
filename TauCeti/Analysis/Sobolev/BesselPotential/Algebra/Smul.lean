/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.Algebra
public import TauCeti.Analysis.Sobolev.BesselPotential.Postcomp

/-!
# Multiplication of `Hˢ` fields by `Hˢ` functions

Let `s > d / 2`, where `d` is the dimension of `E`, and let `H` be a finite-dimensional complex
inner product space. The product `f • w` of a function `f ∈ Hˢ(E)` and a field `w ∈ Hˢ(E; H)` lies
in `Hˢ(E; H)`, and `(f, w) ↦ f • w` is a continuous bilinear map
(`BesselPotentialSpace.smulCLM`). It is computed in an orthonormal basis `(e_j)` of `H` from the
scalar products `f ⟪e_j, w⟫ ∈ Hˢ(E)` of the algebra `Hˢ(E)` (`BesselPotentialSpace.mulCLM`), and its
`L²` function is the pointwise product (`BesselPotentialSpace.coeFn_inclusionLp_smulCLM`).

## Main declarations

* `BesselPotentialSpace.smulCLM H hs : Hˢ(E) →L[ℂ] Hˢ(E; H) →L[ℂ] Hˢ(E; H)`.
* `BesselPotentialSpace.coeFn_inclusionLp_smulCLM`: the `L²` function of `f • w` is
  `x ↦ f x • w x`.
-/

public section

noncomputable section

open MeasureTheory Module
open scoped BesselPotentialSpace InnerProductSpace

namespace BesselPotentialSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] {s : ℝ}

/-- The component of the product along one vector `e` of the values. -/
private def smulCoordCLM (hs : finrank ℝ E < 2 * s) (e : H) :
    H^{s}(E) →L[ℂ] H^{s}(E, H) →L[ℂ] H^{s}(E, H) :=
  ContinuousLinearMap.compL ℂ H^{s}(E, H) H^{s}(E) H^{s}(E, H)
      (postcomp E s 2 (ContinuousLinearMap.toSpanSingleton ℂ e)) ∘L
    (mulCLM hs).bilinearComp (ContinuousLinearMap.id ℂ H^{s}(E)) (postcomp E s 2 (innerSL ℂ e))

variable (H) in
/-- **Multiplication of `Hˢ` fields by `Hˢ` functions**, `s > d / 2`: the continuous bilinear map
`(f, w) ↦ f • w`, computed in the orthonormal basis `stdOrthonormalBasis ℂ H` of the values. Its
`L²` function is the pointwise product (`BesselPotentialSpace.coeFn_inclusionLp_smulCLM`). -/
def smulCLM (hs : finrank ℝ E < 2 * s) : H^{s}(E) →L[ℂ] H^{s}(E, H) →L[ℂ] H^{s}(E, H) :=
  ∑ j, smulCoordCLM hs (stdOrthonormalBasis ℂ H j)

theorem smulCLM_apply (hs : finrank ℝ E < 2 * s) (f : H^{s}(E)) (w : H^{s}(E, H)) :
    smulCLM H hs f w = ∑ j, postcomp E s 2
      (ContinuousLinearMap.toSpanSingleton ℂ (stdOrthonormalBasis ℂ H j))
        (mulCLM hs f (postcomp E s 2 (innerSL ℂ (stdOrthonormalBasis ℂ H j)) w)) := by
  simp [smulCLM, smulCoordCLM]

/-- The `L²` function of the product `f • w` is the pointwise product of those of `f` and `w`. -/
theorem coeFn_inclusionLp_smulCLM (hs : finrank ℝ E < 2 * s) (h : 0 ≤ s) (f : H^{s}(E))
    (w : H^{s}(E, H)) :
    ⇑(inclusionLp h (smulCLM H hs f w)) =ᵐ[volume]
      fun x ↦ inclusionLp h f x • inclusionLp h w x := by
  set b := stdOrthonormalBasis ℂ H
  have hj (j) : ⇑(inclusionLp h (postcomp E s 2 (ContinuousLinearMap.toSpanSingleton ℂ (b j))
      (mulCLM hs f (postcomp E s 2 (innerSL ℂ (b j)) w)))) =ᵐ[volume]
        fun x ↦ (inclusionLp h f x * ⟪b j, inclusionLp h w x⟫_ℂ) • b j := by
    rw [inclusionLp_postcomp]
    filter_upwards [ContinuousLinearMap.coeFn_compLp (ContinuousLinearMap.toSpanSingleton ℂ (b j))
        (inclusionLp h (mulCLM hs f (postcomp E s 2 (innerSL ℂ (b j)) w))),
      coeFn_inclusionLp_mulCLM hs h f (postcomp E s 2 (innerSL ℂ (b j)) w),
      (innerSL ℂ (b j)).coeFn_compLp (inclusionLp h w)] with x h₁ h₂ h₃
    rw [h₁, ContinuousLinearMap.toSpanSingleton_apply, h₂, inclusionLp_postcomp, h₃,
      innerSL_apply_apply]
  rw [smulCLM_apply]
  filter_upwards [coeFn_inclusionLp_sum_ae_eq h Finset.univ fun j _ ↦ hj j] with x hx
  rw [hx]
  simp_rw [mul_smul, ← Finset.smul_sum, b.sum_repr']

/-- The product `f • w` is bounded: `‖f • w‖ ≤ ‖smulCLM‖ ‖f‖ ‖w‖`. -/
theorem norm_smulCLM_apply_le (hs : finrank ℝ E < 2 * s) (f : H^{s}(E)) (w : H^{s}(E, H)) :
    ‖smulCLM H hs f w‖ ≤ ‖smulCLM H hs‖ * ‖f‖ * ‖w‖ :=
  (smulCLM H hs).le_opNorm₂ f w

end BesselPotentialSpace
