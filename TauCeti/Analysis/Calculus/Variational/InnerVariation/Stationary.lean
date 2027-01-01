/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Variational.InnerVariation.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Calculus.FDeriv.Lipschitz.Compact
import TauCeti.Topology.Algebra.Module.Trace

/-!
# First inner variations and stationary points of an energy

An *energy* assigns to a map `u : E → Y` on a real normed space `E` and a set `D ⊆ E` a value
`𝓔 u D ∈ [0, ∞]`, for instance `∫_D F(Du)` or the Alt–Caffarelli energy
`∫_D (|∇u|² + Q² 1_{u > 0})`. For a vector field `ξ` on `E` put `Ψ_t x = x + t ξ(x)`. The *first
inner variation* of `𝓔` at `u` along `ξ` is the derivative at `t = 0` of `t ↦ 𝓔(u ∘ Ψ_t; D)`
(`TauCeti.HasFirstInnerVariation`), and `u` is *stationary* on an open set `Ω` if its first inner
variation along every smooth field with compact support in `Ω` exists and vanishes
(`TauCeti.IsInnerVariationStationaryOn`). Inner variations only rearrange the values of `u`, so they
preserve every pointwise constraint on them, such as `u ≥ 0`.

The energy is a value in `[0, ∞]`, so the first inner variation asks that it be finite for all
small `t` and differentiates its real value. As the zero field is allowed, a stationary point has
finite energy on every open set with compact closure in `Ω`
(`TauCeti.IsInnerVariationStationaryOn.ne_top`).

## Main results

* `TauCeti.HasFirstInnerVariation.of_integral`: the first inner variation of an energy given by
  a nonnegative integrable density.
* `TauCeti.hasFirstInnerVariation_lintegral_fderiv_add`: the first inner variation of
  `∫ (F(Du) + W(u))` for a `C¹` function `F`, an arbitrary function `W`, and a locally Lipschitz map
  `u` for which both terms are integrable; `TauCeti.hasFirstInnerVariation_lintegral_fderiv` is the
  case `W = 0`.
* `TauCeti.IsInnerVariationStationaryOn.mono`: stationarity passes to smaller domains.

## References

* H. Chan, X. Fernández-Real, A. Figalli, J. Serra, *Global stable solutions to the free boundary
  Allen–Cahn and Bernoulli problems in 3D are one-dimensional*, J. Amer. Math. Soc. 39 (2026),
  arXiv:2503.21245, Section 3.1.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace TauCeti

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {𝓔 : (E → Y) → Set E → ℝ≥0∞} {u : E → Y} {ξ : E → E} {D Ω : Set E} {δ δ' : ℝ}

/-! ### The first inner variation -/

/-- The energy `𝓔` has first inner variation `δ` at `u` along the vector field `ξ`, on the set `D`:
for `Ψ_t x = x + t • ξ x` the energy `𝓔 (u ∘ Ψ_t) D` is finite for all small `t`, and its
derivative at `t = 0` is `δ`. The variation is taken along `u ∘ Ψ_t`, not along `u ∘ Ψ_t⁻¹`. -/
def HasFirstInnerVariation (𝓔 : (E → Y) → Set E → ℝ≥0∞) (u : E → Y) (ξ : E → E) (D : Set E)
    (δ : ℝ) : Prop :=
  (∀ᶠ t : ℝ in 𝓝 0, 𝓔 (u ∘ fun x ↦ x + t • ξ x) D ≠ ⊤) ∧
    HasDerivAt (fun t : ℝ ↦ (𝓔 (u ∘ fun x ↦ x + t • ξ x) D).toReal) δ 0

/-- The defining formula of `TauCeti.HasFirstInnerVariation`. -/
theorem hasFirstInnerVariation_iff :
    HasFirstInnerVariation 𝓔 u ξ D δ ↔
      (∀ᶠ t : ℝ in 𝓝 0, 𝓔 (u ∘ fun x ↦ x + t • ξ x) D ≠ ⊤) ∧
        HasDerivAt (fun t : ℝ ↦ (𝓔 (u ∘ fun x ↦ x + t • ξ x) D).toReal) δ 0 :=
  Iff.rfl

namespace HasFirstInnerVariation

/-- The energies of the varied maps are finite for all small `t`. -/
theorem eventually_ne_top (h : HasFirstInnerVariation 𝓔 u ξ D δ) :
    ∀ᶠ t : ℝ in 𝓝 0, 𝓔 (u ∘ fun x ↦ x + t • ξ x) D ≠ ⊤ :=
  h.1

/-- The first inner variation is the derivative of the real value of the energy. -/
theorem hasDerivAt (h : HasFirstInnerVariation 𝓔 u ξ D δ) :
    HasDerivAt (fun t : ℝ ↦ (𝓔 (u ∘ fun x ↦ x + t • ξ x) D).toReal) δ 0 :=
  h.2

/-- A map with a first inner variation on `D` has finite energy on `D`. -/
theorem ne_top (h : HasFirstInnerVariation 𝓔 u ξ D δ) : 𝓔 u D ≠ ⊤ := by
  simpa [comp_def] using h.eventually_ne_top.self_of_nhds

/-- The first inner variation is unique. -/
theorem unique (h : HasFirstInnerVariation 𝓔 u ξ D δ) (h' : HasFirstInnerVariation 𝓔 u ξ D δ') :
    δ = δ' :=
  h.hasDerivAt.unique h'.hasDerivAt

/-- **First inner variations of integral energies.** If for small `t` the energy of `u ∘ Ψ_t`,
where `Ψ_t x = x + t • ξ x`, is the integral over `D` of a nonnegative integrable density `f t`,
then the first inner variation is the derivative at `t = 0` of the real integral of `f t`. -/
theorem of_integral [MeasurableSpace E] {μ : Measure E} {f : ℝ → E → ℝ}
    (h𝓔 : ∀ᶠ t : ℝ in 𝓝 0,
      𝓔 (u ∘ fun x ↦ x + t • ξ x) D = ∫⁻ x in D, ENNReal.ofReal (f t x) ∂μ)
    (hf : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ᵐ[μ.restrict D] f t) (hint : ∀ᶠ t : ℝ in 𝓝 0, IntegrableOn (f t) D μ)
    (hderiv : HasDerivAt (fun t ↦ ∫ x in D, f t x ∂μ) δ 0) : HasFirstInnerVariation 𝓔 u ξ D δ := by
  have h : ∀ᶠ t : ℝ in 𝓝 0,
      𝓔 (u ∘ fun x ↦ x + t • ξ x) D = ENNReal.ofReal (∫ x in D, f t x ∂μ) := by
    filter_upwards [h𝓔, hf, hint] with t h₁ h₀ h₂
    rw [h₁, ofReal_integral_eq_lintegral_ofReal h₂ h₀]
  refine ⟨h.mono fun t ht ↦ ht ▸ ENNReal.ofReal_ne_top, hderiv.congr_of_eventuallyEq ?_⟩
  filter_upwards [h, hf] with t ht h₀
  rw [ht, ENNReal.toReal_ofReal (integral_nonneg_of_ae h₀)]

end HasFirstInnerVariation

/-- If small inner variations along `ξ` do not move `u`, as for a constant map or for `ξ = 0`, then
the first inner variation is `0` as soon as the energy of `u` is finite. -/
theorem hasFirstInnerVariation_zero_of_comp_eq
    (hu : ∀ᶠ t : ℝ in 𝓝 0, (u ∘ fun x ↦ x + t • ξ x) = u) (hfin : 𝓔 u D ≠ ⊤) :
    HasFirstInnerVariation 𝓔 u ξ D 0 :=
  ⟨hu.mono fun t ht ↦ by rwa [ht], (hasDerivAt_const 0 (𝓔 u D).toReal).congr_of_eventuallyEq
    (hu.mono fun t ht ↦ by simp only [ht])⟩

section Gradient

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ G] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : (E →L[ℝ] G) → ℝ} {W : G → ℝ} {u : E → G}

private theorem integrable_fderiv_apply_comp (hD : IsOpen D) (hF : ContDiff ℝ 1 F)
    (hu : LocallyLipschitzOn D u) (hξ : ContDiff ℝ 1 ξ) (hξc : HasCompactSupport ξ)
    (hξD : tsupport ξ ⊆ D) :
    Integrable (fun x ↦ fderiv ℝ F (fderiv ℝ u x) ((fderiv ℝ u x).comp (fderiv ℝ ξ x))) μ := by
  have hDξ : Continuous (fderiv ℝ ξ) := hξ.continuous_fderiv one_ne_zero
  obtain ⟨K, hK⟩ := hu.exists_forall_norm_fderiv_le_of_isCompact (𝕜 := ℝ) hD hξc.isCompact hξD
  obtain ⟨S, hS⟩ := (hξc.fderiv ℝ).exists_bound_of_continuous hDξ
  have h : Continuous fun p : (E →L[ℝ] G) × (E →L[ℝ] E) ↦ fderiv ℝ F p.1 (p.1.comp p.2) := by
    have := hF.continuous_fderiv one_ne_zero
    fun_prop
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : E →L[ℝ] G) K).prod
    (isCompact_closedBall (0 : E →L[ℝ] E) S)).exists_bound_of_continuousOn h.continuousOn
  rw [← integrableOn_iff_integrable_of_support_subset (s := tsupport ξ) fun x hx ↦ by
    by_contra hxξ
    exact hx (by simp [fderiv_of_notMem_tsupport ℝ hxξ])]
  refine Measure.integrableOn_of_bounded (M := C) hξc.measure_lt_top.ne
    (h.comp_aestronglyMeasurable
      ((measurable_fderiv ℝ u).aestronglyMeasurable.prodMk hDξ.aestronglyMeasurable))
    (ae_restrict_of_forall_mem (isClosed_tsupport ξ).measurableSet fun x hx ↦ ?_)
  exact hC (_, _) ⟨mem_closedBall_zero_iff.2 (hK x hx), mem_closedBall_zero_iff.2 (hS x)⟩

/-- **The first inner variation of `∫ (F(Du) + W(u))`.** Let `F` be a `C¹` function on the linear
maps `E → G` and `W` any real function on `G`, with `F(M) + W(y) ≥ 0` for all `M` and `y`. For a
locally Lipschitz map `u` on an open set `D` with `F(Du)` and `W(u)` integrable on `D`, and a `C¹`
vector field `ξ` with compact support in `D`, the energy `∫_D (F(Du) + W(u))` has first inner
variation `∫_D (∂F(Du)[Du ∘ Dξ] - (F(Du) + W(u)) div ξ)` along `ξ`. No regularity of `W` is
assumed: inner variations transport `W(u)`, and the derivative falls on the change of variables. -/
theorem hasFirstInnerVariation_lintegral_fderiv_add (hD : IsOpen D) (hF : ContDiff ℝ 1 F)
    (h₀ : ∀ M y, 0 ≤ F M + W y) (hu : LocallyLipschitzOn D u)
    (hFu : IntegrableOn (fun x ↦ F (fderiv ℝ u x)) D μ) (hWu : IntegrableOn (fun x ↦ W (u x)) D μ)
    (hξ : ContDiff ℝ 1 ξ) (hξc : HasCompactSupport ξ) (hξD : tsupport ξ ⊆ D) :
    HasFirstInnerVariation
      (fun v A ↦ ∫⁻ x in A, ENNReal.ofReal (F (fderiv ℝ v x) + W (v x)) ∂μ) u ξ D
      (∫ x in D, (fderiv ℝ F (fderiv ℝ u x) ((fderiv ℝ u x).comp (fderiv ℝ ξ x)) -
        (F (fderiv ℝ u x) + W (u x)) * LinearMap.trace ℝ E (fderiv ℝ ξ x).toLinearMap) ∂μ) := by
  have hξD' : support ξ ⊆ D := (subset_tsupport ξ).trans hξD
  have e₁ := eventually_integrableOn_comp_innerVariation hD hF hu hFu hξ hξc hξD
  have e₂ := hWu.eventually_comp_add_smul hξ hξc hξD'
  have d₁ := hasDerivAt_integral_comp_innerVariation_of_integrableOn hD hF hu hFu hξ hξc hξD
  have d₂ := hWu.hasDerivAt_setIntegral_comp_add_smul hξ hξc hξD'
  have hdiv : Continuous fun x ↦ LinearMap.trace ℝ E (fderiv ℝ ξ x).toLinearMap :=
    continuous_trace.comp (hξ.continuous_fderiv one_ne_zero)
  obtain ⟨S, hS⟩ := ((hξc.fderiv ℝ).comp_left (g := fun A : E →L[ℝ] E ↦
    LinearMap.trace ℝ E A.toLinearMap) (by simp)).exists_bound_of_continuous hdiv
  have hbdd {f : E → ℝ} (hf : IntegrableOn f D μ) :
      IntegrableOn (fun x ↦ f x * LinearMap.trace ℝ E (fderiv ℝ ξ x).toLinearMap) D μ :=
    hf.mul_bdd (c := S) hdiv.aestronglyMeasurable (Eventually.of_forall hS)
  refine .of_integral (Eventually.of_forall fun _ ↦ rfl)
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ h₀ _ _)
    (by filter_upwards [e₁, e₂] with t h₁ h₂ using h₁.add h₂)
    (((d₁.add d₂).congr_deriv ?_).congr_of_eventuallyEq
      (by filter_upwards [e₁, e₂] with t h₁ h₂ using integral_add h₁ h₂))
  rw [← integral_neg, ← integral_add]
  · exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  · exact (integrable_fderiv_apply_comp hD hF hu hξ hξc hξD).integrableOn.sub (hbdd hFu)
  · exact (hbdd hWu).neg

/-- **The first inner variation of `∫ F(Du)`.** For a nonnegative `C¹` integrand `F`, a locally
Lipschitz map `u` on an open set `D` with `F(Du)` integrable on `D`, and a `C¹` vector field `ξ`
with compact support in `D`, the energy `∫_D F(Du)` has first inner variation
`∫_D (∂F(Du)[Du ∘ Dξ] - F(Du) div ξ)` along `ξ`. -/
theorem hasFirstInnerVariation_lintegral_fderiv (hD : IsOpen D) (hF : ContDiff ℝ 1 F)
    (hF₀ : ∀ M, 0 ≤ F M) (hu : LocallyLipschitzOn D u)
    (hint : IntegrableOn (fun x ↦ F (fderiv ℝ u x)) D μ) (hξ : ContDiff ℝ 1 ξ)
    (hξc : HasCompactSupport ξ) (hξD : tsupport ξ ⊆ D) :
    HasFirstInnerVariation (fun v A ↦ ∫⁻ x in A, ENNReal.ofReal (F (fderiv ℝ v x)) ∂μ) u ξ D
      (∫ x in D, (fderiv ℝ F (fderiv ℝ u x) ((fderiv ℝ u x).comp (fderiv ℝ ξ x)) -
        F (fderiv ℝ u x) * LinearMap.trace ℝ E (fderiv ℝ ξ x).toLinearMap) ∂μ) := by
  simpa only [add_zero] using hasFirstInnerVariation_lintegral_fderiv_add (W := fun _ ↦ 0) hD hF
    (fun M _ ↦ by simpa only [add_zero] using hF₀ M) hu hint integrableOn_zero hξ hξc hξD

end Gradient

/-! ### Stationary points -/

/-- The map `u` is stationary for the energy `𝓔` on the open set `Ω` under inner variations: for
every smooth vector field `ξ` with compact support and every open set `D`, containing the support
of `ξ` and with compact closure in `Ω`, the first inner variation of `𝓔` at `u` along `ξ` on `D`
exists and vanishes. -/
def IsInnerVariationStationaryOn (𝓔 : (E → Y) → Set E → ℝ≥0∞) (u : E → Y) (Ω : Set E) : Prop :=
  ∀ ξ : E → E, ContDiff ℝ ∞ ξ → HasCompactSupport ξ → ∀ D : Set E, IsOpen D →
    IsCompact (closure D) → closure D ⊆ Ω → tsupport ξ ⊆ D → HasFirstInnerVariation 𝓔 u ξ D 0

/-- The defining formula of `TauCeti.IsInnerVariationStationaryOn`. -/
theorem isInnerVariationStationaryOn_iff :
    IsInnerVariationStationaryOn 𝓔 u Ω ↔
      ∀ ξ : E → E, ContDiff ℝ ∞ ξ → HasCompactSupport ξ → ∀ D : Set E, IsOpen D →
        IsCompact (closure D) → closure D ⊆ Ω → tsupport ξ ⊆ D →
          HasFirstInnerVariation 𝓔 u ξ D 0 :=
  Iff.rfl

/-- The first inner variations of a stationary point vanish. -/
theorem IsInnerVariationStationaryOn.hasFirstInnerVariation (h : IsInnerVariationStationaryOn 𝓔 u Ω)
    (hξ : ContDiff ℝ ∞ ξ) (hξc : HasCompactSupport ξ) (hD : IsOpen D)
    (hDc : IsCompact (closure D)) (hDΩ : closure D ⊆ Ω) (hξD : tsupport ξ ⊆ D) :
    HasFirstInnerVariation 𝓔 u ξ D 0 :=
  h ξ hξ hξc D hD hDc hDΩ hξD

/-- A stationary point has finite energy on every open set with compact closure in the domain. -/
theorem IsInnerVariationStationaryOn.ne_top (h : IsInnerVariationStationaryOn 𝓔 u Ω) (hD : IsOpen D)
    (hDc : IsCompact (closure D)) (hDΩ : closure D ⊆ Ω) : 𝓔 u D ≠ ⊤ :=
  (h.hasFirstInnerVariation (ξ := 0) contDiff_const .zero hD hDc hDΩ (by simp)).ne_top

/-- Stationarity passes to smaller domains. -/
theorem IsInnerVariationStationaryOn.mono {Ω' : Set E}
    (h : IsInnerVariationStationaryOn 𝓔 u Ω) (hΩ : Ω' ⊆ Ω) :
    IsInnerVariationStationaryOn 𝓔 u Ω' :=
  fun ξ hξ hξc D hD hDc hDΩ hξD ↦ h ξ hξ hξc D hD hDc (hDΩ.trans hΩ) hξD

/-- A constant map is stationary exactly when it has finite energy on every open set with compact
closure in the domain. -/
theorem isInnerVariationStationaryOn_const_iff {y : Y} :
    IsInnerVariationStationaryOn 𝓔 (fun _ : E ↦ y) Ω ↔
      ∀ D : Set E, IsOpen D → IsCompact (closure D) → closure D ⊆ Ω → 𝓔 (fun _ ↦ y) D ≠ ⊤ :=
  ⟨fun h _ hD hDc hDΩ ↦ h.ne_top hD hDc hDΩ, fun h _ _ _ D hD hDc hDΩ _ ↦
    hasFirstInnerVariation_zero_of_comp_eq (.of_forall fun _ ↦ rfl) (h D hD hDc hDΩ)⟩

end TauCeti
