/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ConstantSpeed
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Inverse
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.MetricVariation
import TauCeti.Order.Monotone.InvFunOn
import TauCeti.Topology.MetricSpace.Arclength.Basic
import TauCeti.Topology.Order.IntermediateValue

/-!
# The arclength parametrization on a `C¹` piece

Let `γ` be of locally bounded variation on a set `s ⊆ ℝ`, with values in a real normed space, and
`C¹` on a piece `[c, d] ⊆ s` inside which its derivative vanishes nowhere. Write
`θ = variationOnFromTo γ s a` for its cumulative variation from a basepoint `a ∈ s` and
`Γ = naturalParameterization γ s a` for its arclength parametrization.

## Main results

* `LocallyBoundedVariationOn.hasDerivAt_naturalParameterization`: at `θ t`, for `t` inside the
  piece, `Γ` has the unit tangent `‖γ' t‖⁻¹ • γ' t` as derivative.
* `LocallyBoundedVariationOn.contDiffOn_naturalParameterization`: if the unit tangent has
  one-sided limits at the ends of the piece, then `Γ` is `C¹` with speed one on `[θ c, θ d]`.

On the piece `θ` is continuous and strictly increasing
(`LocallyBoundedVariationOn.strictMonoOn_variationOnFromTo_of_deriv_ne_zero`), with a continuous
inverse `ψ` (`StrictMonoOn.continuousOn_invFunOn_Icc`), and `Γ = γ ∘ ψ` on `[θ c, θ d]`. The
derivative of `Γ` there is the unit tangent read through `ψ`, extended to the ends by its limits
(`ContDiffOn.continuousOn_extendIoo_unitTangent`).
-/

public section

open Set Filter Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : ℝ → E} {s : Set ℝ}
  {a c d : ℝ}

/-- On a `C¹` piece `[c, d] ⊆ s`, `c < d`, the cumulative variation from `a ∈ s` is continuous,
being its value at `c` plus the integral of the speed. -/
private theorem continuousOn_variationOnFromTo_of_contDiffOn (hγ : LocallyBoundedVariationOn γ s)
    (ha : a ∈ s) (hcd : Icc c d ⊆ s) (hC : ContDiffOn ℝ 1 γ (Icc c d)) (hlt : c < d) :
    ContinuousOn (variationOnFromTo γ s a) (Icc c d) := by
  have hint : MeasureTheory.IntegrableOn (fun r ↦ ‖derivWithin γ (Icc c d) r‖) (uIcc c d) := by
    rw [uIcc_of_le hlt.le]
    exact (hC.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl).norm.integrableOn_Icc
  have h := intervalIntegral.continuousOn_primitive_interval hint
  rw [uIcc_of_le hlt.le] at h
  exact (continuousOn_const.add h).congr fun x hx ↦
    hγ.variationOnFromTo_eq_add_integral ha hcd hC hx

omit [NormedSpace ℝ E] in
/-- Where the cumulative variation `θ` from `a ∈ s` maps `t ⊆ s` onto `T`, the arclength
parametrization is `γ` composed with the inverse of `θ` on `t`, on `T`. -/
private theorem eqOn_naturalParameterization_comp_invFunOn (hγ : LocallyBoundedVariationOn γ s)
    (ha : a ∈ s) {t T : Set ℝ} (hts : t ⊆ s) (hsurj : SurjOn (variationOnFromTo γ s a) t T) :
    EqOn (naturalParameterization γ s a) (γ ∘ Function.invFunOn (variationOnFromTo γ s a) t) T :=
  fun σ hσ ↦ by
    conv_lhs => rw [← hsurj.rightInvOn_invFunOn hσ]
    exact hγ.naturalParameterization_variationOnFromTo ha (hts (hsurj.mapsTo_invFunOn hσ))

/-- Inside `[σ₀, σ₁]`, where the arclength parametrization is `γ ∘ ψ` for a right inverse `ψ` of
the cumulative variation, at a point `σ` where `ψ` is continuous and lands inside a `C¹` piece with
derivative vanishing nowhere inside, the arclength parametrization has as derivative the unit
tangent at `ψ σ`. -/
private theorem hasDerivAt_naturalParameterization_of_eqOn (hγ : LocallyBoundedVariationOn γ s)
    (ha : a ∈ s) (hcd : Icc c d ⊆ s) (hC : ContDiffOn ℝ 1 γ (Icc c d))
    (hne : ∀ t ∈ Ioo c d, deriv γ t ≠ 0) {ψ : ℝ → ℝ} {σ₀ σ₁ σ : ℝ}
    (hΓψ : EqOn (naturalParameterization γ s a) (γ ∘ ψ) (Icc σ₀ σ₁))
    (hθψ : ∀ r ∈ Icc σ₀ σ₁, variationOnFromTo γ s a (ψ r) = r) (hσ : σ ∈ Ioo σ₀ σ₁)
    (hψσ : ψ σ ∈ Ioo c d) (hψc : ContinuousAt ψ σ) :
    HasDerivAt (naturalParameterization γ s a) (‖deriv γ (ψ σ)‖⁻¹ • deriv γ (ψ σ)) σ := by
  have hmem : Icc σ₀ σ₁ ∈ 𝓝 σ := Icc_mem_nhds hσ.1 hσ.2
  have hψ' := (hγ.hasDerivAt_variationOnFromTo ha hcd hC hψσ).of_local_left_inverse hψc
    (norm_ne_zero_iff.2 (hne _ hψσ)) (eventually_of_mem hmem hθψ)
  have hγ' : HasDerivAt γ (deriv γ (ψ σ)) (ψ σ) :=
    ((hC.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hψσ.1 hψσ.2)).hasDerivAt
  exact (hγ'.scomp σ hψ').congr_of_eventuallyEq (eventually_of_mem hmem hΓψ)

/-- **The derivative of the arclength parametrization inside a `C¹` piece.** Let `γ` be of locally
bounded variation on `s` and `C¹` on a piece `[c, d] ⊆ s` inside which its derivative vanishes
nowhere. Then at the cumulative variation `θ t` from a basepoint `a ∈ s` of a point `t` inside the
piece, the arclength parametrization of `γ` has the unit tangent `‖γ' t‖⁻¹ • γ' t` as
derivative. -/
theorem _root_.LocallyBoundedVariationOn.hasDerivAt_naturalParameterization
    (hγ : LocallyBoundedVariationOn γ s) (ha : a ∈ s) (hcd : Icc c d ⊆ s)
    (hC : ContDiffOn ℝ 1 γ (Icc c d)) (hne : ∀ t ∈ Ioo c d, deriv γ t ≠ 0) {t : ℝ}
    (ht : t ∈ Ioo c d) :
    HasDerivAt (naturalParameterization γ s a) (‖deriv γ t‖⁻¹ • deriv γ t)
      (variationOnFromTo γ s a t) := by
  set θ := variationOnFromTo γ s a
  have hlt : c < d := ht.1.trans ht.2
  have hθcont := continuousOn_variationOnFromTo_of_contDiffOn hγ ha hcd hC hlt
  have hθmono := hγ.strictMonoOn_variationOnFromTo_of_deriv_ne_zero ha hcd hne
  have hsurj : SurjOn θ (Icc c d) (Icc (θ c) (θ d)) := intermediate_value_Icc hlt.le hθcont
  have htI := Ioo_subset_Icc_self ht
  have hψθ := hθmono.injOn.leftInvOn_invFunOn htI
  have hσ : θ t ∈ Ioo (θ c) (θ d) :=
    ⟨hθmono (left_mem_Icc.2 hlt.le) htI ht.1, hθmono htI (right_mem_Icc.2 hlt.le) ht.2⟩
  have h := hasDerivAt_naturalParameterization_of_eqOn hγ ha hcd hC hne
    (eqOn_naturalParameterization_comp_invFunOn hγ ha hcd hsurj)
    (fun r hr ↦ hsurj.rightInvOn_invFunOn hr) hσ (by rwa [hψθ])
    ((hθmono.continuousOn_invFunOn_Icc hθcont).continuousAt (Icc_mem_nhds hσ.1 hσ.2))
  rwa [hψθ] at h

/-- **The arclength parametrization on a `C¹` piece.** Let `γ` be of locally bounded variation on
`s` and `C¹` on a piece `[c, d] ⊆ s`, `c < d`, inside which its derivative vanishes nowhere, and let
its unit tangent `‖γ'‖⁻¹ • γ'` tend to `v` at `c` from the right and to `w` at `d` from the left.
Then the arclength parametrization of `γ` is `C¹` with speed one on `[θ c, θ d]`, `θ` being the
cumulative variation from a basepoint `a ∈ s`. -/
theorem _root_.LocallyBoundedVariationOn.contDiffOn_naturalParameterization
    (hγ : LocallyBoundedVariationOn γ s) (ha : a ∈ s) (hcd : Icc c d ⊆ s)
    (hC : ContDiffOn ℝ 1 γ (Icc c d)) (hne : ∀ t ∈ Ioo c d, deriv γ t ≠ 0) (hlt : c < d)
    {v w : E} (hv : Tendsto (fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t) (𝓝[>] c) (𝓝 v))
    (hw : Tendsto (fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t) (𝓝[<] d) (𝓝 w)) :
    ContDiffOn ℝ 1 (naturalParameterization γ s a)
        (Icc (variationOnFromTo γ s a c) (variationOnFromTo γ s a d)) ∧
      ∀ σ ∈ Icc (variationOnFromTo γ s a c) (variationOnFromTo γ s a d),
        ‖derivWithin (naturalParameterization γ s a)
          (Icc (variationOnFromTo γ s a c) (variationOnFromTo γ s a d)) σ‖ = 1 := by
  set θ := variationOnFromTo γ s a
  set Γ := naturalParameterization γ s a
  have hθcont := continuousOn_variationOnFromTo_of_contDiffOn hγ ha hcd hC hlt
  have hθmono := hγ.strictMonoOn_variationOnFromTo_of_deriv_ne_zero ha hcd hne
  have hsurj : SurjOn θ (Icc c d) (Icc (θ c) (θ d)) := intermediate_value_Icc hlt.le hθcont
  have hΓψ := eqOn_naturalParameterization_comp_invFunOn hγ ha hcd hsurj
  set ψ := Function.invFunOn θ (Icc c d)
  have hψmem := hsurj.mapsTo_invFunOn
  have hψIoo := hsurj.mapsTo_invFunOn_Ioo
  have hψcont := hθmono.continuousOn_invFunOn_Icc hθcont
  -- The derivative of `Γ`: the unit tangent read through `ψ`, extended to the ends by `v` and `w`.
  set U := extendIoo c d v w fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t with hU
  have hΓcont : ContinuousOn Γ (Icc (θ c) (θ d)) :=
    (hC.continuousOn.comp hψcont hψmem).congr hΓψ
  have hDcont : ContinuousOn (U ∘ ψ) (Icc (θ c) (θ d)) :=
    (hC.continuousOn_extendIoo_unitTangent le_rfl hne hv hw).comp hψcont hψmem
  have hderiv (σ : ℝ) (hσ : σ ∈ Ioo (θ c) (θ d)) : HasDerivAt Γ ((U ∘ ψ) σ) σ := by
    rw [Function.comp_apply, hU, extendIoo_apply_of_mem_Ioo (hψIoo hσ)]
    exact hasDerivAt_naturalParameterization_of_eqOn hγ ha hcd hC hne hΓψ
      (fun r hr ↦ hsurj.rightInvOn_invFunOn hr) hσ (hψIoo hσ)
      ((hψcont σ (Ioo_subset_Icc_self hσ)).continuousAt (Icc_mem_nhds hσ.1 hσ.2))
  have hθlt : θ c < θ d := hθmono (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt
  refine ⟨contDiffOn_Icc_of_continuous_jet (J := fun j ↦ if j = 0 then Γ else U ∘ ψ)
    (fun _ _ ↦ by simp) (fun j hj ↦ ?_) (fun j hj x hx ↦ ?_), fun σ hσ ↦ ?_⟩
  · interval_cases j
    · simpa using hΓcont
    · simpa using hDcont
  · interval_cases j
    simpa using hderiv x hx
  rw [(hasDerivWithinAt_Icc_of_continuousOn hΓcont hDcont hderiv hσ).derivWithin
    (uniqueDiffOn_Icc hθlt σ hσ)]
  exact norm_extendIoo_unitTangent hlt hne hv hw _

end TauCeti
