/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.ReifenbergSpreading
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.Regularity.HarmonicReplacement
import TauCeti.MeasureTheory.Covering.LevelSetDecay
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.Lebesgue.Indicator

/-!
# The global `W^{1,p}` estimate on Reifenberg-flat domains

Let `Ω ⊆ ℝ^{n+1}` be open, of finite measure and `(δ, R₀)`-Reifenberg flat
(`Set.IsReifenbergFlat`), let `a` be measurable and uniformly elliptic on `Ω` with constants
`0 < λ ≤ Λ`, not necessarily symmetric, with mean oscillation at most `δ λ` relative to `Ω` on every
ball of radius at most `R₀`, and let `u ∈ H¹₀(Ω)` be a weak solution of the Dirichlet problem

`-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` in `Ω`, `u = 0` on `∂Ω`.

This file proves the theorem of Byun and Wang
(`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_isReifenbergFlat`): for `2 < p < ∞` there is
`δ > 0`, depending only on `n`, `p`, `λ` and `Λ`, such that for every such `Ω`, `a` and `G ∈ Lᵖ(Ω)`
the gradient `∇u` lies in `Lᵖ(Ω)` and

`‖∇u‖_{Lᵖ(Ω)} ≤ C ‖G‖_{Lᵖ(Ω)}`,

with `C` depending only on `n`, `p`, `λ`, `Λ`, `R₀` and an upper bound for the measure of `Ω`.
Nothing is assumed about the integrability of `∇u` beyond `L²`. Reifenberg-flat domains include
`C¹` domains (`Set.HasC1GraphBoundary.exists_isReifenbergFlat`) and domains with fractal boundaries,
and the coefficients may be discontinuous: small mean oscillation is all that is used.

## The argument

Write `f = M(‖1_Ω ∇u‖²)` and `g = M(‖1_Ω G‖²)` for the centred maximal functions
(`TauCeti.maximalFunction`). At every ball centred in `Ω` of radius at most `R₀ / 80`, the level
sets of `f` spread
(`TauCeti.PDE.exists_volume_lt_maximalFunction_inter_ball_lt_of_isReifenbergFlat`): if some point
of `B(x, r)` has `f ≤ t` and `g ≤ δ λ² t`, then `{f > N t}` fills less than a fraction `ε` of
`B(x, r)`. The domain has density at least `8^{-(n+1)}` at its points
(`Set.IsReifenbergFlat.ofReal_mul_measure_ball_le_measure_ball_inter_of_mem`). With `ε` so small
that `θ = 4^{n+1} ε 8^{n+1} N^{p/2} < 1`, the covering lemma of Byun and Wang, in the form
`TauCeti.setLIntegral_rpow_le_rpow_mul_add_of_forall_ball`, gives at every finite height `t₀ > 0`

`∫_Ω f^{p/2} ≤ C (t₀^{p/2} |Ω| + ∫_Ω (g / (δ λ²))^{p/2})`,

provided that `|{f > N t₀}|` is below `ε |B(0, R₀ / 80)|`. By the weak type `(1, 1)` maximal
inequality and the energy estimate `‖∇u‖_{L²(Ω)} ≤ |Ω|^{1/2 - 1/p} λ⁻¹ ‖G‖_{Lᵖ(Ω)}`, this holds
for `t₀` a fixed multiple of `‖G‖²_{Lᵖ(Ω)}`. Finally `‖∇u‖² ≤ f` almost everywhere, by Lebesgue's
differentiation theorem, and `∫ g^{p/2} ≤ C ‖G‖ᵖ_{Lᵖ(Ω)}`, by the strong type `(p/2, p/2)` maximal
inequality, since `p / 2 > 1`.

## References

* S.-S. Byun, L. Wang, *Elliptic equations with BMO coefficients in Reifenberg domains*, Comm. Pure
  Appl. Math. **57** (2004), 1283–1310, Theorem 1.5 and its proof in Section 4.
* L. A. Caffarelli, I. Peral, *On W^{1,p} estimates for elliptic equations in divergence form*,
  Comm. Pure Appl. Math. **51** (1998), 1–21.
-/

public section

open InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- **The energy estimate with an `Lᵖ` datum, in integral form.** On `Ω` of finite measure, for
`2 ≤ p < ∞`, the weak solution `u ∈ H¹₀(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` has
`∫ ‖1_Ω ∇u‖² ≤ (|Ω|^{1/2 - 1/p} λ⁻¹ ‖G‖_{Lᵖ(Ω)})²`. -/
private theorem lintegral_enorm_indicator_gradient_sq_le {p : ℝ≥0∞} (hp : 2 ≤ p)
    {Omega : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn (Omega : Set E) a lam Lam)
    (ham : AEStronglyMeasurable a (volume.restrict Omega)) (hfin : volume (Omega : Set E) ≠ ⊤)
    {u : W1p0 volume Omega 2} {G : E → E}
    (hu : ∀ v : W1p0 volume Omega 2, energyFormH1 a 0 0 (u : W1p volume Omega 2)
      (v : W1p volume Omega 2) = ∫ x in Omega, ⟪G x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ)
    (hG : MemLp G p (volume.restrict Omega)) :
    ∫⁻ x, ‖(Omega : Set E).indicator (W1p.gradient (u : W1p volume Omega 2)) x‖ₑ ^ (2 : ℝ) ≤
      (volume (Omega : Set E) ^ (2⁻¹ - p.toReal⁻¹) * (ENNReal.ofReal lam)⁻¹ *
        eLpNorm G p (volume.restrict Omega)) ^ (2 : ℝ) := by
  have hest := ha.eLpNorm_gradient_two_le_mul_eLpNorm_of_mem_w1p0Submodule ham hfin u.property
    (energyFormH1_ofTestFunctionₗ_eq_setIntegral_inner_of_forall_w1p0 hu) hp hG
  rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable _),
    ENNReal.toReal_ofNat] at hest
  simp_rw [eNorm_indicator_rpow _ _ two_pos]
  rw [lintegral_indicator Omega.isOpen.measurableSet, lintegral_rpow_eNorm_eq_rpow_eLpNorm' two_pos]
  gcongr

/-- `‖h‖ₑ ^ P ≤ M(‖1_S h‖ₑ²) ^ (P / 2)` almost everywhere on `S`, by Lebesgue's differentiation
theorem, so `∫_S ‖h‖ₑ ^ P ≤ ∫_S M(‖1_S h‖ₑ²) ^ (P / 2)`. -/
private theorem setLIntegral_enorm_rpow_le_setLIntegral_maximalFunction_rpow {S : Set E}
    (hS : MeasurableSet S) {h : E → E} (hh : AEStronglyMeasurable h (volume.restrict S)) {P : ℝ}
    (hP : 0 < P) :
    ∫⁻ x in S, ‖h x‖ₑ ^ P ≤
      ∫⁻ x in S, maximalFunction volume (fun z => ‖S.indicator h z‖ₑ ^ (2 : ℝ)) x ^ (P / 2) := by
  have hm : AEMeasurable (fun z => ‖‖S.indicator h z‖ₑ ^ (2 : ℝ)‖ₑ) volume := by
    simpa only [eNorm_eq_self] using
      ((aestronglyMeasurable_indicator_iff hS).2 hh).eNorm.pow_const (2 : ℝ)
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae (ae_enorm_le_maximalFunction hm), ae_restrict_mem hS]
    with x hx hxS
  rw [eNorm_eq_self, indicator_of_mem hxS] at hx
  calc ‖h x‖ₑ ^ P = (‖h x‖ₑ ^ (2 : ℝ)) ^ (P / 2) := by
        rw [← ENNReal.rpow_mul, mul_div_cancel₀ P two_ne_zero]
    _ ≤ _ := ENNReal.rpow_le_rpow hx (by positivity)

/-- The strong type `(P/2, P/2)` maximal inequality for the square of a function on `S`: for
`P > 2`, `∫_S (M(‖1_S h‖ₑ²) / κ) ^ (P / 2) ≤ κ^{-P/2} C ∫_S ‖h‖ₑ ^ P`. -/
private theorem setLIntegral_maximalFunction_div_rpow_le {S : Set E} (hS : MeasurableSet S)
    {h : E → E} (hh : AEStronglyMeasurable h (volume.restrict S)) {P : ℝ} (hP : 2 < P)
    (κ : ℝ≥0∞) (hκ : κ ≠ 0) :
    ∫⁻ x in S, (maximalFunction volume (fun z => ‖S.indicator h z‖ₑ ^ (2 : ℝ)) x / κ) ^ (P / 2) ≤
      (κ ^ (P / 2))⁻¹ * maximalFunctionConst (finrank ℝ E) (P / 2) * ∫⁻ x in S, ‖h x‖ₑ ^ P := by
  have hm : AEMeasurable (fun z => ‖‖S.indicator h z‖ₑ ^ (2 : ℝ)‖ₑ) volume := by
    simpa only [eNorm_eq_self] using
      ((aestronglyMeasurable_indicator_iff hS).2 hh).eNorm.pow_const (2 : ℝ)
  have hP0 : 0 < P := two_pos.trans hP
  simp_rw [div_eq_mul_inv _ κ, ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ P / 2),
    ENNReal.inv_rpow]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (by positivity)), mul_comm, mul_assoc]
  gcongr
  calc _ ≤ ∫⁻ x, maximalFunction volume (fun z => ‖S.indicator h z‖ₑ ^ (2 : ℝ)) x ^ (P / 2) :=
        setLIntegral_le_lintegral _ _
    _ ≤ maximalFunctionConst (finrank ℝ E) (P / 2) *
          ∫⁻ x, ‖‖S.indicator h x‖ₑ ^ (2 : ℝ)‖ₑ ^ (P / 2) :=
        lintegral_rpow_maximalFunction_le volume hm (by linarith)
    _ = _ := by
        simp_rw [eNorm_eq_self, ← ENNReal.rpow_mul, mul_div_cancel₀ P two_ne_zero]
        simp_rw [eNorm_indicator_rpow _ _ hP0]
        rw [lintegral_indicator hS]

/-- If `1_S h` vanishes in `L²`, then `∫_S ‖h‖ₑ ^ P = 0` for every `P > 0`. -/
private theorem setLIntegral_enorm_rpow_eq_zero {S : Set E} (hS : MeasurableSet S) {h : E → E}
    (hh : AEStronglyMeasurable h (volume.restrict S)) {P : ℝ} (hP : 0 < P)
    (h0 : ∫⁻ x, ‖S.indicator h x‖ₑ ^ (2 : ℝ) = 0) : ∫⁻ x in S, ‖h x‖ₑ ^ P = 0 := by
  rw [← lintegral_indicator hS]
  simp_rw [← eNorm_indicator_rpow _ _ hP]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [(lintegral_eq_zero_iff'
    (((aestronglyMeasurable_indicator_iff hS).2 hh).eNorm.pow_const (2 : ℝ))).1 h0] with x hx
  simp_all

/-- **The weak type `(1, 1)` maximal inequality at the normalizing height.** If
`∫ ‖1_S h‖² ≤ L e²` with `0 < e < ∞` and `η 4ⁿ L < T`, then the set where `M(‖1_S h‖²)` exceeds
`e² / η` has measure less than `T`. -/
private theorem volume_setOf_div_lt_maximalFunction_lt {S : Set E} {h : E → E} {e η L T : ℝ≥0∞}
    (he : e ≠ 0) (he_top : e ≠ ⊤) (hη : η ≠ 0) (hη_top : η ≠ ⊤)
    (hL : ∫⁻ x, ‖S.indicator h x‖ₑ ^ (2 : ℝ) ≤ L * e ^ (2 : ℝ))
    (hηL : η * (4 ^ finrank ℝ E * L) < T) :
    volume {x | e ^ (2 : ℝ) / η <
      maximalFunction volume (fun z => ‖S.indicator h z‖ₑ ^ (2 : ℝ)) x} < T := by
  have hw := mul_measure_lt_maximalFunction_le volume
    (fun z => ‖S.indicator h z‖ₑ ^ (2 : ℝ)) (e ^ (2 : ℝ) / η)
  simp only [eNorm_eq_self] at hw
  have hne : e ^ (2 : ℝ) / η ≠ 0 := (ENNReal.div_pos (by positivity) hη_top).ne'
  refine lt_of_le_of_lt ((ENNReal.mul_le_mul_iff_right hne
    (ENNReal.div_ne_top (by finiteness) hη)).1 ?_) hηL
  calc e ^ (2 : ℝ) / η * volume {x | e ^ (2 : ℝ) / η <
        maximalFunction volume (fun z => ‖S.indicator h z‖ₑ ^ (2 : ℝ)) x}
      ≤ 4 ^ finrank ℝ E * (L * e ^ (2 : ℝ)) := hw.trans (by gcongr)
    _ = e ^ (2 : ℝ) / η * (η * (4 ^ finrank ℝ E * L)) := by
        rw [mul_comm (e ^ (2 : ℝ) / η), mul_comm η, mul_assoc, ENNReal.mul_div_cancel hη hη_top,
          mul_assoc]

/-- **The assembly of Byun and Wang.** Let `h, G` be functions on a measurable set `S`, with
`G ∈ Lᵖ(S)`, `2 < p < ∞`, and write `f = M(‖1_S h‖²)`, `g = M(‖1_S G‖²)`. Suppose that `S` has
density at least `c` at its points below the scale `R`, that the level sets of `f` spread at every
ball centred in `S` of radius at most `R` (a ball containing a point with `f ≤ t` and `g ≤ κ t` is
filled by `{f > N t}` to a fraction less than `ε`), with `θ = 4ⁿ ε c⁻¹ N^{p/2} < 1`, and that
`∫ ‖1_S h‖² ≤ L ‖G‖²_{Lᵖ(S)}` with `η 4ⁿ L < ε |B(0, R)|`. Then `∫_S ‖h‖ᵖ ≤ D ‖G‖ᵖ_{Lᵖ(S)}`, with
`D` depending only on `|S|`, `p`, `N`, `θ`, `κ`, `η` and the dimension. -/
private theorem setLIntegral_enorm_rpow_le_mul_eLpNorm_rpow_of_forall_ball {S : Set E}
    (hS : MeasurableSet S) {h G : E → E} (hh : AEStronglyMeasurable h (volume.restrict S))
    {p : ℝ≥0∞} (hp : 2 < p) (hp_top : p ≠ ⊤) (hG : MemLp G p (volume.restrict S)) {R : ℝ}
    {N c ε κ η L : ℝ≥0∞} (hN : 1 < N) (hθ : 4 ^ finrank ℝ E * ε / c * N ^ (p.toReal / 2) < 1)
    (hc : ∀ x ∈ S, ∀ r ∈ Ioc 0 R, c * volume (ball x r) ≤ volume (ball x r ∩ S))
    (hκ : κ ≠ 0) (hκ_top : κ ≠ ⊤) (hη : η ≠ 0) (hη_top : η ≠ ⊤) (hN_top : N ≠ ⊤)
    (hL : ∫⁻ x, ‖S.indicator h x‖ₑ ^ (2 : ℝ) ≤ L * eLpNorm G p (volume.restrict S) ^ (2 : ℝ))
    (hηL : η * (4 ^ finrank ℝ E * L) < ε * volume (ball (0 : E) R))
    (hspread : ∀ x ∈ S, ∀ r ∈ Ioc 0 R, ∀ y ∈ ball x r, ∀ t,
      maximalFunction volume (fun z => ‖S.indicator h z‖ₑ ^ (2 : ℝ)) y ≤ t →
      maximalFunction volume (fun z => ‖S.indicator G z‖ₑ ^ (2 : ℝ)) y ≤ κ * t →
      volume ({z | N * t < maximalFunction volume (fun z => ‖S.indicator h z‖ₑ ^ (2 : ℝ)) z} ∩
        ball x r) < ε * volume (ball x r)) :
    ∫⁻ x in S, ‖h x‖ₑ ^ p.toReal ≤
      (((N * η) ^ (p.toReal / 2))⁻¹ * (volume S + N ^ (p.toReal / 2) *
          (1 - 4 ^ finrank ℝ E * ε / c * N ^ (p.toReal / 2))⁻¹ * volume S) +
        N ^ (p.toReal / 2) * (1 - 4 ^ finrank ℝ E * ε / c * N ^ (p.toReal / 2))⁻¹ *
          (4 ^ finrank ℝ E * ε / c * N ^ (p.toReal / 2)) * (1 - (N ^ (p.toReal / 2))⁻¹)⁻¹ *
            ((κ ^ (p.toReal / 2))⁻¹ * maximalFunctionConst (finrank ℝ E) (p.toReal / 2))) *
        eLpNorm G p (volume.restrict S) ^ p.toReal := by
  have h2P : 2 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  set P := p.toReal
  have hP0 : 0 < P := two_pos.trans h2P
  set θ := 4 ^ finrank ℝ E * ε / c * N ^ (P / 2)
  set e := eLpNorm G p (volume.restrict S)
  rcases eq_or_ne e 0 with he | he
  · -- If `G = 0`, then `h = 0` almost everywhere on `S`.
    rw [he, ENNReal.zero_rpow_of_pos hP0, mul_zero, nonpos_iff_eq_zero]
    exact setLIntegral_enorm_rpow_eq_zero hS hh hP0
      (le_antisymm (hL.trans_eq (by simp [he])) bot_le)
  -- Otherwise apply the covering lemma at the height `t₀ = ‖G‖²_{Lᵖ} / (N η)`, at which the
  -- superlevel set `{f > N t₀}` is small by the weak type `(1, 1)` maximal inequality.
  set t₀ := e ^ (2 : ℝ) / (N * η)
  have hNt₀ : N * t₀ = e ^ (2 : ℝ) / η := by
    rw [← mul_div_assoc, ENNReal.mul_div_mul_left _ _ (zero_lt_one.trans hN).ne' hN_top]
  have hcov := setLIntegral_rpow_le_rpow_mul_add_of_forall_ball (μ := volume) (t₀ := t₀)
    (g := fun x => maximalFunction volume (fun z => ‖S.indicator G z‖ₑ ^ (2 : ℝ)) x / κ)
    (measurable_maximalFunction _ _).aemeasurable
    ((measurable_maximalFunction _ _).div_const κ).aemeasurable (by positivity) hN hθ hc
    (ENNReal.div_pos (by positivity) (by finiteness)).ne'
    (ENNReal.div_ne_top (by finiteness) (mul_ne_zero (zero_lt_one.trans hN).ne' hη))
    ((measure_mono inter_subset_right).trans_lt (hNt₀ ▸ volume_setOf_div_lt_maximalFunction_lt he
      hG.eLpNorm_ne_top hη hη_top hL hηL))
    fun x hx r hr y hy t hft hgt => (measure_mono (inter_subset_inter_left _
      inter_subset_right)).trans_lt (hspread x hx r hr y hy.1 t hft
        (by rwa [ENNReal.div_le_iff hκ hκ_top, mul_comm] at hgt))
  -- Combine with Lebesgue's differentiation theorem and the strong type maximal inequality.
  have ht₀P : t₀ ^ (P / 2) = e ^ P * ((N * η) ^ (P / 2))⁻¹ := by
    rw [ENNReal.div_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_div_cancel₀ P two_ne_zero, div_eq_mul_inv]
  calc ∫⁻ x in S, ‖h x‖ₑ ^ P
      ≤ ∫⁻ x in S, maximalFunction volume (fun z => ‖S.indicator h z‖ₑ ^ (2 : ℝ)) x ^ (P / 2) :=
        setLIntegral_enorm_rpow_le_setLIntegral_maximalFunction_rpow hS hh hP0
    _ ≤ t₀ ^ (P / 2) * (volume S + N ^ (P / 2) * (1 - θ)⁻¹ * volume S) +
          N ^ (P / 2) * (1 - θ)⁻¹ * θ * (1 - (N ^ (P / 2))⁻¹)⁻¹ * ((κ ^ (P / 2))⁻¹ *
            maximalFunctionConst (finrank ℝ E) (P / 2) * ∫⁻ x in S, ‖G x‖ₑ ^ P) :=
        hcov.trans (by
          gcongr
          exact setLIntegral_maximalFunction_div_rpow_le hS hG.aestronglyMeasurable h2P κ hκ)
    _ = _ := by
        rw [lintegral_rpow_enorm_eq_eLpNorm_rpow (by positivity) hp_top hG.aestronglyMeasurable,
          ht₀P]
        ring

/-- **The global estimate for given constants.** On a `(δ, R₀)`-Reifenberg-flat `Ω` with
`0 < δ ≤ 1/2` and `|Ω| ≤ V < ∞`, if the level sets of `M(‖1_Ω ∇u‖²)` spread at every ball centred
in `Ω` of radius at most `R₀ / 80`, with constants `N`, `ε` and `κ = δ λ²` such that
`θ = 4ⁿ ε 8ⁿ N^{p/2} < 1`, and `η > 0` normalizes the energy estimate against `ε |B(0, R₀ / 80)|`,
then `‖∇u‖_{Lᵖ(Ω)} ≤ C ‖G‖_{Lᵖ(Ω)}` with `C` depending only on these constants, `p`, `λ` and
`V`. -/
private theorem memLp_gradient_and_eLpNorm_le_of_forall_ball {p : ℝ≥0∞} (hp : 2 < p)
    (hp_top : p ≠ ⊤) {lam Lam δ R₀ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) (hδ₁ : δ ≤ 1 / 2)
    {N ε η V : ℝ≥0∞} (hN : 1 < N) (hN_top : N ≠ ⊤) (hη : η ≠ 0) (hη_top : η ≠ ⊤) (hV : V ≠ ⊤)
    (hθ : 4 ^ finrank ℝ E * ε / ENNReal.ofReal ((1 / 8) ^ finrank ℝ E) * N ^ (p.toReal / 2) < 1)
    (hηL : η * (4 ^ finrank ℝ E * (V ^ (2⁻¹ - p.toReal⁻¹) * (ENNReal.ofReal lam)⁻¹) ^ (2 : ℝ)) <
      ε * volume (ball (0 : E) (R₀ / 80)))
    {Omega : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {u : W1p0 volume Omega 2}
    {G : E → E} (hflat : (Omega : Set E).IsReifenbergFlat δ R₀)
    (hV' : volume (Omega : Set E) ≤ V) (ha : UniformlyEllipticOn (Omega : Set E) a lam Lam)
    (ham : AEStronglyMeasurable a (volume.restrict Omega))
    (hu : ∀ v : W1p0 volume Omega 2, energyFormH1 a 0 0 (u : W1p volume Omega 2)
      (v : W1p volume Omega 2) = ∫ x in Omega, ⟪G x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ)
    (hG : MemLp G p (volume.restrict Omega))
    (hspread : ∀ x ∈ (Omega : Set E), ∀ r ∈ Ioc 0 (R₀ / 80), ∀ y ∈ ball x r, ∀ t,
      maximalFunction volume (fun z => ‖(Omega : Set E).indicator
        (W1p.gradient (u : W1p volume Omega 2)) z‖ₑ ^ (2 : ℝ)) y ≤ t →
      maximalFunction volume (fun z => ‖(Omega : Set E).indicator G z‖ₑ ^ (2 : ℝ)) y ≤
        ENNReal.ofReal (δ * lam ^ 2) * t →
      volume ({z | N * t < maximalFunction volume (fun z => ‖(Omega : Set E).indicator
        (W1p.gradient (u : W1p volume Omega 2)) z‖ₑ ^ (2 : ℝ)) z} ∩ ball x r) <
          ε * volume (ball x r)) :
    MemLp (W1p.gradient (u : W1p volume Omega 2)) p (volume.restrict Omega) ∧
      eLpNorm (W1p.gradient (u : W1p volume Omega 2)) p (volume.restrict Omega) ≤
        (((((N * η) ^ (p.toReal / 2))⁻¹ * (V + N ^ (p.toReal / 2) * (1 - 4 ^ finrank ℝ E * ε /
          ENNReal.ofReal ((1 / 8) ^ finrank ℝ E) * N ^ (p.toReal / 2))⁻¹ * V) +
        N ^ (p.toReal / 2) * (1 - 4 ^ finrank ℝ E * ε / ENNReal.ofReal ((1 / 8) ^ finrank ℝ E) *
          N ^ (p.toReal / 2))⁻¹ * (4 ^ finrank ℝ E * ε / ENNReal.ofReal ((1 / 8) ^ finrank ℝ E) *
            N ^ (p.toReal / 2)) * (1 - (N ^ (p.toReal / 2))⁻¹)⁻¹ *
          ((ENNReal.ofReal (δ * lam ^ 2) ^ (p.toReal / 2))⁻¹ *
            maximalFunctionConst (finrank ℝ E) (p.toReal / 2))) ^ p.toReal⁻¹).toNNReal : ℝ≥0∞) *
          eLpNorm G p (volume.restrict Omega) := by
  have h2P : 2 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  have hfin : volume (Omega : Set E) ≠ ⊤ := ne_top_of_le_ne_top hV hV'
  have : IsFiniteMeasure (volume.restrict (Omega : Set E)) := isFiniteMeasure_restrict.2 hfin
  have hκ : ENNReal.ofReal (δ * lam ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hL2 := lintegral_enorm_indicator_gradient_sq_le hp.le ha ham hfin hu hG
  rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two] at hL2
  have hbound := setLIntegral_enorm_rpow_le_mul_eLpNorm_rpow_of_forall_ball
    Omega.isOpen.measurableSet (Lp.aestronglyMeasurable _) hp hp_top hG hN hθ
    (fun x hx r hr => le_trans (by
        gcongr ?_ * _
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by norm_num) (by linarith) _))
      (hflat.ofReal_mul_measure_ball_le_measure_ball_inter_of_mem volume hδ.le (by linarith) hx
        hr.1 (by linarith [hr.1, hr.2])))
    hκ ENNReal.ofReal_ne_top hη hη_top hN_top
    (hL2.trans (by gcongr; exact sub_nonneg.2 (inv_anti₀ two_pos h2P.le))) hηL hspread
  -- Take `p`-th roots, for a finite constant.
  have key (D : ℝ≥0∞) (hD : D ≠ ⊤)
      (hle : ∫⁻ x in Omega, ‖W1p.gradient (u : W1p volume Omega 2) x‖ₑ ^ p.toReal ≤
        D * eLpNorm G p (volume.restrict Omega) ^ p.toReal) :
      MemLp (W1p.gradient (u : W1p volume Omega 2)) p (volume.restrict Omega) ∧
        eLpNorm (W1p.gradient (u : W1p volume Omega 2)) p (volume.restrict Omega) ≤
          ((D ^ p.toReal⁻¹).toNNReal : ℝ≥0∞) * eLpNorm G p (volume.restrict Omega) := by
    have hD' : D ^ p.toReal⁻¹ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hD
    rw [ENNReal.coe_toNNReal hD']
    have h := eLpNorm_le_of_lintegral_rpow_le (t := D ^ p.toReal⁻¹ * eLpNorm G p
      (volume.restrict Omega)) (by positivity) hp_top (Lp.aestronglyMeasurable _)
      (hle.trans_eq (by rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.rpow_inv_rpow (by positivity)]))
    exact ⟨h.trans_lt (ENNReal.mul_lt_top hD'.lt_top hG.eLpNorm_lt_top), h⟩
  refine key _ ?_ (hbound.trans (by gcongr))
  set θ := 4 ^ finrank ℝ E * ε / ENNReal.ofReal ((1 / 8) ^ finrank ℝ E) * N ^ (p.toReal / 2)
  set κ := ENNReal.ofReal (δ * lam ^ 2)
  have hN1 : (N ^ (p.toReal / 2))⁻¹ < 1 :=
    ENNReal.inv_lt_one.2 (ENNReal.one_lt_rpow hN (by positivity))
  have hNη : (N * η) ^ (p.toReal / 2) ≠ 0 := (ENNReal.rpow_pos (by positivity) (by finiteness)).ne'
  have hNq : N ^ (p.toReal / 2) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hN_top
  have hκq : κ ^ (p.toReal / 2) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hκ) (by finiteness)).ne'
  simp [ENNReal.mul_eq_top, tsub_eq_zero_iff_le, not_le.2 hθ, not_le.2 hN1, hNη, hV, hNq, hκq,
    ne_top_of_lt hθ]

/-- **The global `W^{1,p}` estimate on Reifenberg-flat domains** (Byun and Wang). Let `2 < p < ∞`
and `0 < λ`. There is `δ > 0`, depending only on `n`, `p`, `λ` and `Λ`, with the following
property. For every scale `R₀ > 0` and every bound `V < ∞` there is a constant `C` such that, for
every open `Ω ⊆ ℝ^{n+1}` that is `(δ, R₀)`-Reifenberg flat with `|Ω| ≤ V`, every coefficient matrix
`a`, measurable and uniformly elliptic on `Ω` with constants `λ, Λ`, not necessarily symmetric,
whose mean oscillation relative to `Ω` on every ball of radius at most `R₀` is at most `δ λ` (some
constant matrix `A_B`, uniformly elliptic with the same constants, has
`⨍_B 1_Ω ‖a - A_B‖ ≤ δ λ`), every `G ∈ Lᵖ(Ω)` and every `u ∈ H¹₀(Ω)` solving
`-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`, the gradient `∇u` lies in `Lᵖ(Ω)` and

`‖∇u‖_{Lᵖ(Ω)} ≤ C ‖G‖_{Lᵖ(Ω)}`.

The constant `C` depends only on `n`, `p`, `λ`, `Λ`, `R₀` and `V`, not on `Ω`, `a`, `u` or `G`
otherwise. Nothing is assumed about the integrability of `∇u` beyond `L²`. -/
theorem exists_memLp_gradient_and_eLpNorm_le_of_isReifenbergFlat {p : ℝ≥0∞} (hp : 2 < p)
    (hp_top : p ≠ ⊤) {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ R₀ : ℝ, 0 < R₀ → ∀ V : ℝ≥0∞, V ≠ ⊤ → ∃ C : ℝ≥0,
      ∀ {Omega : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        (u : W1p0 volume Omega 2) (G : E → E),
      (Omega : Set E).IsReifenbergFlat δ R₀ → volume (Omega : Set E) ≤ V →
      UniformlyEllipticOn (Omega : Set E) a lam Lam →
      AEStronglyMeasurable a (volume.restrict Omega) →
      (∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (Omega : Set E) (fun _ => A) lam Lam ∧
          ⨍ w in ball z ρ, (Omega : Set E).indicator
            (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ * lam) →
      (∀ v : W1p0 volume Omega 2, energyFormH1 a 0 0 (u : W1p volume Omega 2)
        (v : W1p volume Omega 2) =
          ∫ x in Omega, ⟪G x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ) →
      MemLp G p (volume.restrict Omega) →
      MemLp (W1p.gradient (u : W1p volume Omega 2)) p (volume.restrict Omega) ∧
        eLpNorm (W1p.gradient (u : W1p volume Omega 2)) p (volume.restrict Omega) ≤
          C * eLpNorm G p (volume.restrict Omega) := by
  have h2P : 2 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  obtain ⟨N, hN, hN_top, hspr⟩ :=
    exists_volume_lt_maximalFunction_inter_ball_lt_of_isReifenbergFlat (n := n) (Lam := Lam) hlam
  -- `c = 8^{-(n+1)}` is the density of a Reifenberg-flat domain with `δ ≤ 1/2` at its points;
  -- choose `ε` with `θ = 4^{n+1} ε c⁻¹ N^{p/2} < 1`.
  set c : ℝ≥0∞ := ENNReal.ofReal ((1 / 8) ^ finrank ℝ E)
  obtain ⟨ε, hε, hεθ⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (a := 4 ^ finrank ℝ E / c * N ^ (p.toReal / 2)) (b := 1) (ENNReal.mul_ne_top
      (ENNReal.div_ne_top (by finiteness) (ENNReal.ofReal_pos.2 (by positivity)).ne')
      (by finiteness)) one_ne_zero
  have hθ : 4 ^ finrank ℝ E * (ε : ℝ≥0∞) / c * N ^ (p.toReal / 2) < 1 := by
    refine lt_of_eq_of_lt ?_ hεθ
    simp only [div_eq_mul_inv]
    ring
  obtain ⟨δ₀, hδ₀, hδspr⟩ := hspr ε (by exact_mod_cast hε)
  have hδ : 0 < min δ₀ (1 / 2) := lt_min hδ₀ (by norm_num)
  refine ⟨min δ₀ (1 / 2), hδ, fun R₀ hR₀ V hV => ?_⟩
  -- Choose `η` with `η 4^{n+1} L < ε |B(0, R₀ / 80)|`, for `L` the square of the constant
  -- `V^{1/2 - 1/p} λ⁻¹` of the energy estimate.
  have hL : (V ^ (2⁻¹ - p.toReal⁻¹) * (ENNReal.ofReal lam)⁻¹) ^ (2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg zero_le_two (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
      (sub_nonneg.2 (inv_anti₀ two_pos h2P.le)) hV)
        (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hlam).ne'))
  obtain ⟨η, hη, hηL⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (a := 4 ^ finrank ℝ E * (V ^ (2⁻¹ - p.toReal⁻¹) * (ENNReal.ofReal lam)⁻¹) ^ (2 : ℝ))
    (b := ε * volume (ball (0 : E) (R₀ / 80))) (ENNReal.mul_ne_top (by finiteness) hL)
    (mul_ne_zero (by exact_mod_cast hε.ne') (measure_ball_pos _ _ (by positivity)).ne')
  -- The spreading of the level sets at the balls centred in `Ω` of radius at most `R₀ / 80`.
  refine ⟨_, fun {Omega a} u G hflat hV' ha ham hosc hu hG =>
    memLp_gradient_and_eLpNorm_le_of_forall_ball hp hp_top hlam hδ (min_le_right _ _) hN hN_top
      (by exact_mod_cast hη.ne') ENNReal.coe_ne_top hV hθ hηL hflat hV' ha ham hu hG
      fun x hx r hr y hy t hft hgt => ?_⟩
  have : IsFiniteMeasure (volume.restrict (Omega : Set E)) :=
    isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top hV hV')
  simpa only [ENNReal.ofReal_coe_nnreal] using hδspr ha ham (ne_top_of_le_ne_top hV hV')
    (hG.mono_exponent hp.le) hu (hflat.mono (min_le_left _ _) le_rfl)
    (fun z ρ hρ hρR => (hosc z ρ hρ hρR).imp fun A hA =>
      ⟨hA.1, hA.2.trans (by gcongr; exact min_le_left _ _)⟩)
    hx (by linarith [hr.2]) hy hft (hgt.trans (by gcongr; exact min_le_left _ _))

end PDE

end TauCeti
