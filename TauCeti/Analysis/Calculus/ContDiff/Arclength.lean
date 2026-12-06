/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ConstantSpeed
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Topology.Order.ExtendIoo
import Mathlib.Analysis.Calculus.Deriv.Inverse
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.MetricVariation
import TauCeti.Order.Monotone.InvFunOn
import TauCeti.Topology.MetricSpace.Arclength.Basic
import TauCeti.Topology.Order.IntermediateValue

/-!
# The arclength parametrization on a `C¹` piece

Let `γ` be of locally bounded variation on a set `s ⊆ ℝ`, with values in a real normed space, and
`C¹` on a piece `[c, d] ⊆ s`, `c < d`, inside which its derivative vanishes nowhere. Write
`θ = variationOnFromTo γ s a` for its cumulative variation from a basepoint `a ∈ s` and
`Γ = naturalParameterization γ s a` for its arclength parametrization.

## Main results

* `LocallyBoundedVariationOn.hasDerivAt_naturalParameterization`: at `θ t`, for `t` inside the
  piece, `Γ` has the unit tangent `‖γ' t‖⁻¹ • γ' t` as derivative.
* `LocallyBoundedVariationOn.hasDerivWithinAt_naturalParameterization`: if the unit tangent has
  limits `v` at `c` from the right and `w` at `d` from the left, then at `θ t`, for `t ∈ [c, d]`,
  `Γ` has as derivative within `[θ c, θ d]` the unit tangent at `t` extended to the ends by `v` and
  `w` (`TauCeti.extendIoo`): `v` at `θ c` and `w` at `θ d`. This holds for `c = d` too, the
  interval `[θ c, θ d]` being then a point.
* `LocallyBoundedVariationOn.contDiffOn_naturalParameterization`: under the same limits, `Γ` is
  `C¹` on `[θ c, θ d]`, and its derivative within `[θ c, θ d]` has norm one.

On the piece `θ` is continuous (`LocallyBoundedVariationOn.continuousOn_variationOnFromTo_Icc`) and
strictly increasing (`LocallyBoundedVariationOn.strictMonoOn_variationOnFromTo_of_deriv_ne_zero`),
with a continuous inverse `ψ` (`StrictMonoOn.continuousOn_invFunOn_Icc`), and `Γ = γ ∘ ψ` on
`[θ c, θ d]` (`LocallyBoundedVariationOn.eqOn_naturalParameterization_comp_invFunOn`). The
derivative of `Γ` there is the unit tangent read through `ψ`, extended to the ends by its limits
(`ContDiffOn.continuousOn_extendIoo_unitTangent`).
-/

public section

open Set Filter Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : ℝ → E} {s : Set ℝ}
  {a c d : ℝ}

/-- On a `C¹` piece `[c, d] ⊆ s`, `c < d`, inside which the derivative vanishes nowhere, the
cumulative variation `θ` from `a ∈ s` is strictly increasing on `[c, d]`, every point of
`[θ c, θ d]` is its value at a point of `[c, d]`, and its inverse on `[c, d]` is continuous on
`[θ c, θ d]`. -/
private theorem strictMonoOn_surjOn_continuousOn_invFunOn (hγ : LocallyBoundedVariationOn γ s)
    (ha : a ∈ s) (hcd : Icc c d ⊆ s) (hC : ContDiffOn ℝ 1 γ (Icc c d))
    (hne : ∀ t ∈ Ioo c d, deriv γ t ≠ 0) (hlt : c < d) :
    StrictMonoOn (variationOnFromTo γ s a) (Icc c d) ∧
      SurjOn (variationOnFromTo γ s a) (Icc c d)
        (Icc (variationOnFromTo γ s a c) (variationOnFromTo γ s a d)) ∧
      ContinuousOn (Function.invFunOn (variationOnFromTo γ s a) (Icc c d))
        (Icc (variationOnFromTo γ s a c) (variationOnFromTo γ s a d)) := by
  have hθcont := hγ.continuousOn_variationOnFromTo_Icc ha hcd hC.continuousOn
  have hθmono := hγ.strictMonoOn_variationOnFromTo_of_deriv_ne_zero ha hcd hne
  exact ⟨hθmono, intermediate_value_Icc hlt.le hθcont, hθmono.continuousOn_invFunOn_Icc hθcont⟩

/-- Inside `[σ₀, σ₁]`, where the arclength parametrization is `γ ∘ ψ` for a right inverse `ψ` of
the cumulative variation, at a point `σ` where `ψ` is continuous and lands inside a `C¹` piece at a
point where the derivative of `γ` is non-zero, the arclength parametrization has as derivative the
unit tangent at `ψ σ`. -/
private theorem hasDerivAt_naturalParameterization_of_eqOn (hγ : LocallyBoundedVariationOn γ s)
    (ha : a ∈ s) (hcd : Icc c d ⊆ s) (hC : ContDiffOn ℝ 1 γ (Icc c d)) {ψ : ℝ → ℝ}
    {σ₀ σ₁ σ : ℝ} (hΓψ : EqOn (naturalParameterization γ s a) (γ ∘ ψ) (Icc σ₀ σ₁))
    (hθψ : ∀ r ∈ Icc σ₀ σ₁, variationOnFromTo γ s a (ψ r) = r) (hσ : σ ∈ Ioo σ₀ σ₁)
    (hψσ : ψ σ ∈ Ioo c d) (hψc : ContinuousAt ψ σ) (hne : deriv γ (ψ σ) ≠ 0) :
    HasDerivAt (naturalParameterization γ s a) (‖deriv γ (ψ σ)‖⁻¹ • deriv γ (ψ σ)) σ := by
  have hmem : Icc σ₀ σ₁ ∈ 𝓝 σ := Icc_mem_nhds hσ.1 hσ.2
  have hψ' := (hγ.hasDerivAt_variationOnFromTo ha hcd hC hψσ).of_local_left_inverse hψc
    (norm_ne_zero_iff.2 hne) (eventually_of_mem hmem hθψ)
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
  obtain ⟨hθmono, hsurj, hψcont⟩ :=
    strictMonoOn_surjOn_continuousOn_invFunOn hγ ha hcd hC hne hlt
  have htI := Ioo_subset_Icc_self ht
  have hψθ := hθmono.injOn.leftInvOn_invFunOn htI
  have hσ : θ t ∈ Ioo (θ c) (θ d) :=
    ⟨hθmono (left_mem_Icc.2 hlt.le) htI ht.1, hθmono htI (right_mem_Icc.2 hlt.le) ht.2⟩
  have h := hasDerivAt_naturalParameterization_of_eqOn hγ ha hcd hC
    (hγ.eqOn_naturalParameterization_comp_invFunOn ha hcd hsurj)
    (fun r hr ↦ hsurj.rightInvOn_invFunOn hr) hσ (by rwa [hψθ])
    (hψcont.continuousAt (Icc_mem_nhds hσ.1 hσ.2)) (by rw [hψθ]; exact hne t ht)
  rwa [hψθ] at h

/-- **The derivative of the arclength parametrization on a closed `C¹` piece.** Let `γ` be of
locally bounded variation on `s` and `C¹` on a piece `[c, d] ⊆ s` inside which its derivative
vanishes nowhere, and let its unit tangent `‖γ'‖⁻¹ • γ'` tend to `v` at `c` from the right and to
`w` at `d` from the left. Then at the cumulative variation `θ t` from a basepoint `a ∈ s` of a point
`t ∈ [c, d]`, the arclength parametrization of `γ` has as derivative within `[θ c, θ d]` the unit
tangent at `t` extended to the ends by `v` and `w` (`TauCeti.extendIoo`): `v` at `θ c` and `w` at
`θ d`. For `c = d` the interval `[θ c, θ d]` is a point, within which every derivative holds. -/
theorem _root_.LocallyBoundedVariationOn.hasDerivWithinAt_naturalParameterization
    (hγ : LocallyBoundedVariationOn γ s) (ha : a ∈ s) (hcd : Icc c d ⊆ s)
    (hC : ContDiffOn ℝ 1 γ (Icc c d)) (hne : ∀ t ∈ Ioo c d, deriv γ t ≠ 0)
    {v w : E} (hv : Tendsto (fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t) (𝓝[>] c) (𝓝 v))
    (hw : Tendsto (fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t) (𝓝[<] d) (𝓝 w)) {t : ℝ}
    (ht : t ∈ Icc c d) :
    HasDerivWithinAt (naturalParameterization γ s a)
      (extendIoo c d v w (fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t) t)
      (Icc (variationOnFromTo γ s a c) (variationOnFromTo γ s a d))
      (variationOnFromTo γ s a t) := by
  rcases (ht.1.trans ht.2).eq_or_lt with rfl | hlt
  · -- `[θ c, θ c]` is a point, so its point is not an accumulation point.
    obtain rfl : t = c := le_antisymm ht.2 ht.1
    refine HasFDerivWithinAt.of_not_accPt fun h ↦ ?_
    obtain ⟨y, hy, hy'⟩ := (accPt_iff_frequently.1 h).exists
    exact hy (le_antisymm hy'.2 hy'.1)
  set θ := variationOnFromTo γ s a
  set U := extendIoo c d v w fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t with hU
  obtain ⟨hθmono, hsurj, hψcont⟩ :=
    strictMonoOn_surjOn_continuousOn_invFunOn hγ ha hcd hC hne hlt
  set ψ := Function.invFunOn θ (Icc c d)
  have hΓψ := hγ.eqOn_naturalParameterization_comp_invFunOn ha hcd hsurj
  have hψmem := hsurj.mapsTo_invFunOn
  have hψIoo := hsurj.mapsTo_invFunOn_Ioo
  have hderiv (σ : ℝ) (hσ : σ ∈ Ioo (θ c) (θ d)) :
      HasDerivAt (naturalParameterization γ s a) ((U ∘ ψ) σ) σ := by
    rw [Function.comp_apply, hU, extendIoo_apply_of_mem_Ioo (hψIoo hσ)]
    exact hasDerivAt_naturalParameterization_of_eqOn hγ ha hcd hC hΓψ
      (fun r hr ↦ hsurj.rightInvOn_invFunOn hr) hσ (hψIoo hσ)
      (hψcont.continuousAt (Icc_mem_nhds hσ.1 hσ.2)) (hne _ (hψIoo hσ))
  have h := hasDerivWithinAt_Icc_of_continuousOn ((hC.continuousOn.comp hψcont hψmem).congr hΓψ)
    ((hC.continuousOn_extendIoo_unitTangent le_rfl hne hv hw).comp hψcont hψmem) hderiv
    (x := θ t) ⟨hθmono.monotoneOn (left_mem_Icc.2 hlt.le) ht ht.1,
      hθmono.monotoneOn ht (right_mem_Icc.2 hlt.le) ht.2⟩
  have hψθ : ψ (θ t) = t := hθmono.injOn.leftInvOn_invFunOn ht
  rwa [Function.comp_apply, hψθ] at h

/-- **The arclength parametrization on a `C¹` piece.** Let `γ` be of locally bounded variation on
`s` and `C¹` on a piece `[c, d] ⊆ s`, `c < d`, inside which its derivative vanishes nowhere, and let
its unit tangent `‖γ'‖⁻¹ • γ'` tend to `v` at `c` from the right and to `w` at `d` from the left.
Then the arclength parametrization of `γ` is `C¹` on `[θ c, θ d]`, `θ` being the cumulative
variation from a basepoint `a ∈ s`, and its derivative within `[θ c, θ d]` has norm one. -/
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
  set U := extendIoo c d v w fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t
  obtain ⟨hθmono, hsurj, hψcont⟩ :=
    strictMonoOn_surjOn_continuousOn_invFunOn hγ ha hcd hC hne hlt
  set ψ := Function.invFunOn θ (Icc c d)
  -- The derivative of `Γ` within `[θ c, θ d]` at `σ` is the extended unit tangent at `ψ σ`.
  have hD (σ : ℝ) (hσ : σ ∈ Icc (θ c) (θ d)) :
      HasDerivWithinAt Γ ((U ∘ ψ) σ) (Icc (θ c) (θ d)) σ := by
    have h := hγ.hasDerivWithinAt_naturalParameterization ha hcd hC hne hv hw
      (hsurj.mapsTo_invFunOn hσ)
    rwa [hsurj.rightInvOn_invFunOn hσ] at h
  have hΓcont : ContinuousOn Γ (Icc (θ c) (θ d)) := fun σ hσ ↦ (hD σ hσ).continuousWithinAt
  have hθlt : θ c < θ d := hθmono (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt
  refine ⟨contDiffOn_Icc_of_continuous_jet (J := fun j ↦ if j = 0 then Γ else U ∘ ψ)
    (fun _ _ ↦ by simp) (fun j hj ↦ ?_) (fun j hj x hx ↦ ?_), fun σ hσ ↦ ?_⟩
  · interval_cases j
    · simpa using hΓcont
    · simpa using (hC.continuousOn_extendIoo_unitTangent le_rfl hne hv hw).comp hψcont
        hsurj.mapsTo_invFunOn
  · interval_cases j
    simpa using (hD x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  rw [(hD σ hσ).derivWithin (uniqueDiffOn_Icc hθlt σ hσ)]
  exact norm_extendIoo_unitTangent hlt hne hv hw _

end TauCeti
