/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.Calculus.Variational.InnerVariation.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Dual.InnerProduct

/-!
# First inner variations and stationary points of an energy

An *energy* assigns to a map `u : E → Y` on a real normed space `E` and a set `D ⊆ E` a value
`𝓔 u D ∈ [0, ∞]`, for instance `∫_D F(Du)` or the Alt–Caffarelli energy
`∫_D (|∇u|² + Q² 1_{u > 0})`. For a vector field `ξ` on `E` put `Ψ_t x = x + t ξ(x)`. The *first
inner variation* of `𝓔` at `u` along `ξ` is the derivative at `t = 0` of `t ↦ 𝓔(u ∘ Ψ_t; D)`
(`TauCeti.HasFirstInnerVariation`), and `u` is *stationary* on an open set `Ω` if its first inner
variation along every smooth field `ξ` with compact support exists and vanishes on every open set
`D` which contains the support of `ξ` and has compact closure in `Ω`
(`TauCeti.IsInnerVariationStationaryOn`). Inner variations only rearrange the values of `u`, so they
preserve every pointwise constraint on them, such as `u ≥ 0`.

The energy is a value in `[0, ∞]`, so the first inner variation asks that it be finite for all
small `t` and differentiates its real value. As the zero field is allowed, a stationary point has
finite energy on every open set with compact closure in `Ω`
(`TauCeti.IsInnerVariationStationaryOn.ne_top`).

## Main results

* `TauCeti.HasFirstInnerVariation.of_integral`: the first inner variation of an energy given by
  a nonnegative integrable density.
* `TauCeti.HasFirstInnerVariation.add`: first inner variations add up when energies do.
* `TauCeti.hasFirstInnerVariation_lintegral_comp`: the first inner variation of `∫ W(u)` for an
  arbitrary nonnegative function `W`.
* `TauCeti.hasFirstInnerVariation_lintegral_fderiv`: the first inner variation of `∫ F(Du)` for a
  nonnegative `C¹` integrand and a locally Lipschitz map of finite energy.
* `TauCeti.hasFirstInnerVariation_lintegral_norm_fderiv_sq`: the first inner variation of the
  Dirichlet energy `∫ |∇u|²` for every real function of finite energy.
* `TauCeti.IsInnerVariationStationaryOn.mono`: stationarity passes to smaller domains.

## References

* H. Chan, X. Fernández-Real, A. Figalli, J. Serra, *Global stable solutions to the free boundary
  Allen–Cahn and Bernoulli problems in 3D are one-dimensional*, J. Amer. Math. Soc. 39 (2026),
  arXiv:2503.21245, Section 3.1.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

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

/-- The first inner variation of a sum of two energies is the sum of their first inner
variations. -/
theorem add {𝓔' : (E → Y) → Set E → ℝ≥0∞} (h : HasFirstInnerVariation 𝓔 u ξ D δ)
    (h' : HasFirstInnerVariation 𝓔' u ξ D δ') :
    HasFirstInnerVariation (fun v A ↦ 𝓔 v A + 𝓔' v A) u ξ D (δ + δ') := by
  have hfin := h.eventually_ne_top.and h'.eventually_ne_top
  exact ⟨hfin.mono fun t ht ↦ ENNReal.add_ne_top.2 ht,
    (h.hasDerivAt.add h'.hasDerivAt).congr_of_eventuallyEq
      (hfin.mono fun t ht ↦ ENNReal.toReal_add ht.1 ht.2)⟩

end HasFirstInnerVariation

/-- If small inner variations along `ξ` do not move `u`, as for a constant map or for `ξ = 0`, then
the first inner variation is `0` as soon as the energy of `u` is finite. -/
theorem hasFirstInnerVariation_zero_of_comp_eq
    (hu : ∀ᶠ t : ℝ in 𝓝 0, (u ∘ fun x ↦ x + t • ξ x) = u) (hfin : 𝓔 u D ≠ ⊤) :
    HasFirstInnerVariation 𝓔 u ξ D 0 :=
  ⟨hu.mono fun t ht ↦ by rwa [ht], (hasDerivAt_const 0 (𝓔 u D).toReal).congr_of_eventuallyEq
    (hu.mono fun t ht ↦ by simp only [ht])⟩

/-! ### Integral energies -/

section Integral

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- **The first inner variation of `∫ W(u)`.** For a nonnegative function `W` and a map `u` with
`W(u)` integrable on a set `D`, the energy `∫_D W(u)` has first inner variation `-∫_D W(u) div ξ`
along every compactly supported `C¹` vector field `ξ` with support in `D`. No regularity of `W` or
`u` is assumed: `W` may be the indicator function of a set. -/
theorem hasFirstInnerVariation_lintegral_comp {W : Y → ℝ} (hW : ∀ y, 0 ≤ W y)
    (hint : IntegrableOn (fun x ↦ W (u x)) D μ) (hξ : ContDiff ℝ 1 ξ) (hξc : HasCompactSupport ξ)
    (hξD : support ξ ⊆ D) :
    HasFirstInnerVariation (fun v A ↦ ∫⁻ x in A, ENNReal.ofReal (W (v x)) ∂μ) u ξ D
      (-∫ x in D, W (u x) * LinearMap.trace ℝ E (fderiv ℝ ξ x).toLinearMap ∂μ) :=
  .of_integral (Eventually.of_forall fun _ ↦ rfl)
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ hW _)
    (hint.eventually_comp_add_smul hξ hξc hξD)
    (hint.hasDerivAt_setIntegral_comp_add_smul hξ hξc hξD)

/-- **The first inner variation of `∫ F(Du)`.** For a nonnegative `C¹` integrand `F`, a locally
Lipschitz map `u` on an open set `D` with `F(Du)` integrable on `D`, and a `C¹` vector field `ξ`
with compact support in `D`, the energy `∫_D F(Du)` has first inner variation
`∫_D (∂F(Du)[Du ∘ Dξ] - F(Du) div ξ)` along `ξ`. -/
theorem hasFirstInnerVariation_lintegral_fderiv {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [FiniteDimensional ℝ G] {F : (E →L[ℝ] G) → ℝ} {u : E → G}
    (hD : IsOpen D) (hF : ContDiff ℝ 1 F) (hF₀ : ∀ M, 0 ≤ F M) (hu : LocallyLipschitzOn D u)
    (hint : IntegrableOn (fun x ↦ F (fderiv ℝ u x)) D μ) (hξ : ContDiff ℝ 1 ξ)
    (hξc : HasCompactSupport ξ) (hξD : tsupport ξ ⊆ D) :
    HasFirstInnerVariation (fun v A ↦ ∫⁻ x in A, ENNReal.ofReal (F (fderiv ℝ v x)) ∂μ) u ξ D
      (∫ x in D, (fderiv ℝ F (fderiv ℝ u x) ((fderiv ℝ u x).comp (fderiv ℝ ξ x)) -
        F (fderiv ℝ u x) * LinearMap.trace ℝ E (fderiv ℝ ξ x).toLinearMap) ∂μ) :=
  .of_integral (Eventually.of_forall fun _ ↦ rfl)
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ hF₀ _)
    (eventually_integrableOn_comp_innerVariation hD hF hu hint hξ hξc hξD)
    (hasDerivAt_integral_comp_innerVariation_of_integrableOn hD hF hu hint hξ hξc hξD)

end Integral

/-- **The first inner variation of the Dirichlet energy.** For a real function `u` with `|∇u|²`
integrable on a set `D` and a compactly supported `C¹` vector field `ξ` with support in `D`, the
energy `∫_D |∇v|²` has at `u` first inner variation `∫_D (2 ⟪∇u, Dξ ∇u⟫ - |∇u|² div ξ)` along `ξ`.
As the integrand is quadratic in `∇u`, no bound on `∇u` is needed. -/
theorem hasFirstInnerVariation_lintegral_norm_fderiv_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {μ : Measure H} [μ.IsAddHaarMeasure] {u : H → ℝ} {ξ : H → H} {D : Set H}
    (hint : IntegrableOn (fun x ↦ ‖fderiv ℝ u x‖ ^ 2) D μ) (hξ : ContDiff ℝ 1 ξ)
    (hξc : HasCompactSupport ξ) (hξD : support ξ ⊆ D) :
    HasFirstInnerVariation (fun v A ↦ ∫⁻ x in A, ENNReal.ofReal (‖fderiv ℝ v x‖ ^ 2) ∂μ) u ξ D
      (∫ x in D, (2 * ⟪∇ u x, fderiv ℝ ξ x (∇ u x)⟫ -
        ‖∇ u x‖ ^ 2 * LinearMap.trace ℝ H (fderiv ℝ ξ x).toLinearMap) ∂μ) := by
  -- Write `Du = ‖Du‖ • M` with `‖M‖ ≤ 1`, and move the factor `‖Du‖ ^ 2` into the weight.
  let M (x : H) : StrongDual ℝ H := ‖fderiv ℝ u x‖⁻¹ • fderiv ℝ u x
  have hM (x : H) : ‖fderiv ℝ u x‖ • M x = fderiv ℝ u x := by
    rcases eq_or_ne (fderiv ℝ u x) 0 with h | h
    · simp [h]
    · exact smul_inv_smul₀ (norm_ne_zero_iff.2 h) _
  have hMA (x : H) (A : H →L[ℝ] H) :
      ‖fderiv ℝ u x‖ ^ 2 * ‖(M x).comp A‖ ^ 2 = ‖(fderiv ℝ u x).comp A‖ ^ 2 := by
    conv_rhs => rw [← hM x, ContinuousLinearMap.smul_comp, norm_smul, norm_norm, mul_pow]
  have hM₁ (x : H) : ‖fderiv ℝ u x‖ ^ 2 * ‖M x‖ ^ 2 = ‖fderiv ℝ u x‖ ^ 2 := by
    conv_rhs => rw [← hM x, norm_smul, norm_norm, mul_pow]
  have hMm : AEStronglyMeasurable M (μ.restrict D) :=
    ((measurable_fderiv ℝ u).norm.inv.smul (measurable_fderiv ℝ u)).aestronglyMeasurable
  have hMK : ∀ᵐ y ∂μ.restrict D, y ∈ tsupport ξ → ‖M y‖ ≤ 1 :=
    Eventually.of_forall fun y _ ↦ by
      rw [norm_smul, norm_inv, norm_norm]
      exact inv_mul_le_one
  have hint' : IntegrableOn (fun x ↦ ‖fderiv ℝ u x‖ ^ 2 * ‖M x‖ ^ 2) D μ := by
    simpa only [hM₁] using hint
  have hF : ContDiff ℝ 1 fun l : StrongDual ℝ H ↦ ‖l‖ ^ 2 := contDiff_norm_sq ℝ
  have hw := hint.mono_set (inter_subset_left (t := tsupport ξ))
  have hderiv (x : H) (A : H →L[ℝ] H) :
      ‖fderiv ℝ u x‖ ^ 2 * fderiv ℝ (fun l : StrongDual ℝ H ↦ ‖l‖ ^ 2) (M x) ((M x).comp A) =
        2 * ⟪∇ u x, A (∇ u x)⟫ := by
    have hu : fderiv ℝ u x = innerSL ℝ (∇ u x) := by
      ext y
      rw [innerSL_apply_apply, inner_gradient_left]
    have h : 2 * ⟪∇ u x, A (∇ u x)⟫ = fderiv ℝ (fun l : StrongDual ℝ H ↦ ‖l‖ ^ 2)
        (fderiv ℝ u x) ((fderiv ℝ u x).comp A) := by
      simp [hu, fderiv_norm_sq_apply, -inner_gradient_left]
    rw [h]
    conv_rhs => rw [← hM x]
    simp only [fderiv_norm_sq_apply, ContinuousLinearMap.smul_comp, map_smul, smul_apply,
      smul_eq_mul]
    ring
  obtain ⟨L, hL⟩ := hξ.lipschitzWith_of_hasCompactSupport hξc one_ne_zero
  have hchain := eventually_forall_fderiv_comp_innerVariation (G := ℝ) hξ hL
  refine .of_integral (Eventually.of_forall fun _ ↦ rfl)
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
    (((hasDerivAt_integral_pullback_innerVariation hF hMm hw hξ hξc hξD hMK hint').congr_deriv
      ?_).congr_of_eventuallyEq ?_)
  · filter_upwards [hchain,
      eventually_integrableOn_pullback_innerVariation hF hMm hw hξ hξc hξD hMK hint'] with t ht h
    simpa only [ht u, hMA] using h
  · simp only [mul_sub, hderiv, ← mul_assoc, hM₁, norm_gradient_eq_norm_fderiv]
  · filter_upwards [hchain] with t ht
    simp only [ht u, hMA]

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
