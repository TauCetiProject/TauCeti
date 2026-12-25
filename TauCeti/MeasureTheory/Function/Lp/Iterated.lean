/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import TauCeti.MeasureTheory.Function.Lp.TendstoExponentTop
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.SquaredNorm
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Iterated `Lᵖ` seminorms on a product measure

For a function `f` on `α × β` and an exponent `p : ℝ≥0∞`, taking the `Lᵖ(ν)` seminorm of each
section `y ↦ f (x, y)` gives a function of `x`. This file shows that this function is
almost-everywhere strongly measurable as soon as `f` is, and that its `Lᵖ(μ)` seminorm is the
`Lᵖ(μ ⊗ ν)` seminorm of `f`. For `0 < p < ∞` this is Tonelli's theorem applied to `‖f‖ₑ ^ p`; at
`p = ∞` it says that the essential supremum over the product is the iterated essential supremum.
Only the second measure needs to be s-finite.

## Main statements

* `Measurable.eLpNorm_prod_right` and `MeasureTheory.AEStronglyMeasurable.eLpNorm_prod_right` —
  the section seminorms `x ↦ ‖f (x, ·)‖_{Lᵖ(ν)}` form a measurable, respectively
  almost-everywhere strongly measurable, function;
* `TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm` — the `Lᵖ(μ ⊗ ν)` seminorm of `f` is the `Lᵖ(μ)`
  seminorm of its section seminorms.
* `MeasureTheory.AEStronglyMeasurable.eLpNorm_prod_left` and
  `TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm_left` — the same with the roles of the factors
  exchanged, for s-finite `μ` and `ν`.
* `TauCeti.lintegral_lintegral_enorm_sq_eq_eLpNorm_prod_sq` — the squared `L²(μ ⊗ ν)` seminorm
  is the iterated integral of the squared extended norm, integrating over `μ` first.
* `TauCeti.tendsto_measure_le_lintegral_enorm_sq_of_tendsto_eLpNorm` — convergence to zero in
  `L²(μ ⊗ ν)` makes the section square energies over `μ` converge to zero in `ν`-measure.
* `TauCeti.eLpNorm_integral_sub_integral_le_eLpNorm_prod` — Fubini `L¹` bound comparing
  a difference of pathwise integrals with the `L¹(μ ⊗ ν)` seminorm.
* `TauCeti.tendsto_eLpNorm_integral_norm_sq_sub` — `L²(μ ⊗ ν)` convergence implies `L¹(ν)`
  convergence of section square integrals.
* `TauCeti.eLpNorm_prod_smul` — the `Lᵖ(μ ⊗ ν)` seminorm of `(x, y) ↦ f x • g y` is the product
  of the `Lᵖ(μ)` seminorm of `f` and the `Lᵖ(ν)` seminorm of `g`.
* `TauCeti.eLpNorm_eLpNorm_sum_smul_le` — a scalar matrix between finite `Lᵖ` spaces keeps its
  bound on the mixed seminorms `Lᵖ(Lᵖ(μ))` of the weighted norms `t ↦ w t ‖v i t‖`.
* `MeasureTheory.MemLp.ae_memLp_prod_right` — for `f ∈ Lᵖ(μ ⊗ ν)`, almost every section is in
  `Lᵖ(ν)`.
* `MeasureTheory.AEStronglyMeasurable.ae_memLp_top_of_ae_bound` — sections of an a.e. strongly
  measurable function on `μ ⊗ ν` that are bounded `ν`-almost everywhere lie in `L∞(ν)`.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

variable {α β ε : Type*} [MeasurableSpace α] [MeasurableSpace β] [TopologicalSpace ε]
  {μ : Measure α} {ν : Measure β} {p : ℝ≥0∞}

namespace TauCeti

/-- A one-term randomized sum with coefficient one on a one-point probability space has
the same seminorm as the original function, at every exponent. -/
theorem eLpNorm_sum_unit_dirac {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : α → F} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun z : α × Unit ↦ ∑ _i : Unit, (1 : ℂ) • f z.1) p
      (μ.prod (Measure.dirac ())) = eLpNorm f p μ := by
  simpa only [Fintype.sum_unique, one_smul, Function.comp_def] using
    eLpNorm_comp_measurePreserving hf (measurePreserving_fst (ν := Measure.dirac ()))

/-
The unconditional formulation below is adapted from Harald Husum and Claude Opus 5.5's
generalization audit, commit f0e7fac60832894e7feb09497ff5c956dcc7f7f4.
-/

/-- The `L^∞` seminorm only sees the null sets of the measure, so it does not change when an
s-finite measure is replaced by the equivalent finite measure `Measure.toFinite`. -/
@[simp]
theorem eLpNorm_exponent_top_toFinite [ENorm ε] [SFinite ν] (g : β → ε) :
    eLpNorm g ∞ ν.toFinite = eLpNorm g ∞ ν := by
  by_cases hg : AEStronglyMeasurable g ν
  · rw [eLpNorm_exponent_top hg, eLpNorm_exponent_top
      (hg.mono_ac (toFinite_absolutelyContinuous ν))]
    simp only [eLpNormEssSup, essSup, ae_toFinite]
  · rw [eLpNorm_of_not_aestronglyMeasurable hg, eLpNorm_of_not_aestronglyMeasurable
      fun h ↦ hg (h.mono_ac (absolutelyContinuous_toFinite ν))]

end TauCeti

variable [ContinuousENorm ε]

/-- For a measurable `g : α × β → ℝ≥0∞` and an s-finite `ν`, the section seminorms
`x ↦ ‖g (x, ·)‖_{Lᵖ(ν)}` form a measurable function, for every exponent including `p = ∞`. -/
theorem Measurable.eLpNorm_prod_right [SFinite ν] {g : α × β → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun x ↦ eLpNorm (fun y ↦ g (x, y)) p ν := by
  have hsec (x : α) : Measurable fun y ↦ g (x, y) := hg.comp measurable_prodMk_left
  -- The finite-exponent case, for an arbitrary s-finite measure.
  have hfin (q : ℝ≥0∞) (ρ : Measure β) [SFinite ρ] (hq0 : q ≠ 0) (hq : q ≠ ∞) :
      Measurable fun x ↦ eLpNorm (fun y ↦ g (x, y)) q ρ := by
    simp only [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq (hsec _).aestronglyMeasurable,
      eNorm_eq_self]
    exact ((hg.pow_const _).lintegral_prod_right').pow_const _
  rcases eq_or_ne p 0 with rfl | hp0
  · simp only [eLpNorm_exponent_zero (hsec _).aestronglyMeasurable]
    exact measurable_const
  rcases ne_or_eq p ∞ with hp | rfl
  · exact hfin p ν hp0 hp
  -- At `p = ∞`, pass to the equivalent finite measure and take the limit of the finite exponents.
  have heq : (fun x ↦ eLpNorm (fun y ↦ g (x, y)) ∞ ν) =
      fun x ↦ eLpNorm (fun y ↦ g (x, y)) ∞ ν.toFinite :=
    funext fun x ↦ (TauCeti.eLpNorm_exponent_top_toFinite _).symm
  rw [heq]
  have hseq : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ≥0)) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ le_self_add) tendsto_natCast_atTop_atTop
  have htend (x : α) : Tendsto (fun n : ℕ ↦ eLpNorm (fun y ↦ g (x, y)) ((n + 1 : ℝ≥0) : ℝ≥0∞)
      ν.toFinite) atTop (𝓝 (eLpNorm (fun y ↦ g (x, y)) ∞ ν.toFinite)) :=
    TauCeti.tendsto_eLpNorm_atTop.comp hseq
  have hm (n : ℕ) : Measurable fun x ↦
      eLpNorm (fun y ↦ g (x, y)) ((n + 1 : ℝ≥0) : ℝ≥0∞) ν.toFinite :=
    hfin _ _ (ENNReal.coe_ne_zero.2 n.cast_add_one_ne_zero) ENNReal.coe_ne_top
  exact measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.2 htend)

namespace MeasureTheory

/-- For an almost-everywhere strongly measurable `f` on `μ ⊗ ν`, the section seminorms
`x ↦ ‖f (x, ·)‖_{Lᵖ(ν)}` form an almost-everywhere strongly measurable function, for every
exponent including `p = ∞`. -/
theorem AEStronglyMeasurable.eLpNorm_prod_right [SFinite ν] {f : α × β → ε}
    (hf : AEStronglyMeasurable f (μ.prod ν)) :
    AEStronglyMeasurable (fun x ↦ eLpNorm (fun y ↦ f (x, y)) p ν) μ := by
  have hg := hf.eNorm
  refine (hg.measurable_mk.eLpNorm_prod_right (p := p) (ν := ν)).aestronglyMeasurable.congr ?_
  filter_upwards [hf.prodMk_left, Measure.ae_ae_of_ae_prod hg.ae_eq_mk] with x hx hxg
  rw [← eLpNorm_eNorm _ hx]
  exact (eLpNorm_congr_ae hxg).symm

/-- For an almost-everywhere strongly measurable `f` on `μ ⊗ ν`, the section seminorms
`y ↦ ‖f (·, y)‖_{Lᵖ(μ)}` form an almost-everywhere strongly measurable function, for every
exponent including `p = ∞`. -/
theorem AEStronglyMeasurable.eLpNorm_prod_left [SFinite μ] [SFinite ν] {f : α × β → ε}
    (hf : AEStronglyMeasurable f (μ.prod ν)) :
    AEStronglyMeasurable (fun y ↦ eLpNorm (fun x ↦ f (x, y)) p μ) ν :=
  hf.prod_swap.eLpNorm_prod_right

end MeasureTheory

namespace TauCeti

/-- The `L^∞` case of `TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm`, for a measurable
`ℝ≥0∞`-valued function: the essential supremum over the product is the iterated essential
supremum. -/
private theorem eLpNorm_top_prod_eq_of_measurable [SFinite ν] {g : α × β → ℝ≥0∞}
    (hg : Measurable g) :
    eLpNorm g ∞ (μ.prod ν) = eLpNorm (fun x ↦ eLpNorm (fun y ↦ g (x, y)) ∞ ν) ∞ μ := by
  have hsec (x : α) : AEStronglyMeasurable (fun y ↦ g (x, y)) ν :=
    (hg.comp measurable_prodMk_left).aestronglyMeasurable
  rw [eLpNorm_exponent_top hg.aestronglyMeasurable,
    eLpNorm_exponent_top (hg.eLpNorm_prod_right (p := ∞) (ν := ν)).aestronglyMeasurable]
  refine le_antisymm (eLpNormEssSup_le_of_ae_eNorm_bound ?_)
    (eLpNormEssSup_le_of_ae_eNorm_bound ?_)
  · -- A bound valid for almost every section is valid almost everywhere on the product.
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_le hg.eNorm measurable_const)).2 ?_
    filter_upwards [ae_le_eLpNormEssSup (f := fun x ↦ eLpNorm (fun y ↦ g (x, y)) ∞ ν) (μ := μ)]
      with x hx
    filter_upwards [ae_le_eLpNormEssSup (f := fun y ↦ g (x, y)) (μ := ν)] with y hy
    rw [eNorm_eq_self, eLpNorm_exponent_top (hsec x)] at hx
    exact hy.trans hx
  · -- Conversely, a bound valid almost everywhere bounds almost every section seminorm.
    filter_upwards [Measure.ae_ae_of_ae_prod (ae_le_eLpNormEssSup (f := g) (μ := μ.prod ν))]
      with x hx
    rw [eNorm_eq_self, eLpNorm_exponent_top (hsec x)]
    exact eLpNormEssSup_le_of_ae_eNorm_bound hx

/-- **Iterated `Lᵖ` seminorms.** The `Lᵖ(μ ⊗ ν)` seminorm of an almost-everywhere strongly
measurable function is the `Lᵖ(μ)` seminorm of its section seminorms `x ↦ ‖f (x, ·)‖_{Lᵖ(ν)}`.
This holds for every exponent, including `p = ∞`, where it identifies the essential supremum
over the product with the iterated essential supremum. -/
theorem eLpNorm_prod_eq_eLpNorm_eLpNorm [SFinite ν] {f : α × β → ε}
    (hf : AEStronglyMeasurable f (μ.prod ν)) :
    eLpNorm f p (μ.prod ν) = eLpNorm (fun x ↦ eLpNorm (fun y ↦ f (x, y)) p ν) p μ := by
  -- Reduce to a measurable representative `g` of `‖f‖ₑ`.
  set g := hf.eNorm.mk
  have hg : Measurable g := hf.eNorm.measurable_mk
  have hfg : (fun z ↦ ‖f z‖ₑ) =ᵐ[μ.prod ν] g := hf.eNorm.ae_eq_mk
  have hsec (x : α) : AEStronglyMeasurable (fun y ↦ g (x, y)) ν :=
    (hg.comp measurable_prodMk_left).aestronglyMeasurable
  have hout : AEStronglyMeasurable (fun x ↦ eLpNorm (fun y ↦ g (x, y)) p ν) μ :=
    hg.eLpNorm_prod_right.aestronglyMeasurable
  rw [← eLpNorm_eNorm f hf, eLpNorm_congr_ae hfg]
  rw [eLpNorm_congr_ae (g := fun x ↦ eLpNorm (fun y ↦ g (x, y)) p ν) ?_]
  swap
  · filter_upwards [hf.prodMk_left, Measure.ae_ae_of_ae_prod hfg] with x hx hxg
    rw [← eLpNorm_eNorm _ hx]
    exact eLpNorm_congr_ae hxg
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [eLpNorm_exponent_zero hg.aestronglyMeasurable, eLpNorm_exponent_zero hout]
  rcases ne_or_eq p ∞ with hp | rfl
  swap
  · exact eLpNorm_top_prod_eq_of_measurable hg
  -- For `0 < p < ∞` this is Tonelli's theorem for `g ^ p`.
  have hr : p.toReal ≠ 0 := (ENNReal.toReal_pos hp0 hp).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hg.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hout]
  simp only [eNorm_eq_self]
  rw [lintegral_prod _ (hg.pow_const _).aemeasurable]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (hsec x)]
  simp only [eNorm_eq_self, one_div, ENNReal.rpow_inv_rpow hr]

/-- **Iterated `Lᵖ` seminorms, integrating over the first factor first.** The `Lᵖ(μ ⊗ ν)`
seminorm of an almost-everywhere strongly measurable function is the `Lᵖ(ν)` seminorm of its
section seminorms `y ↦ ‖f (·, y)‖_{Lᵖ(μ)}`. -/
theorem eLpNorm_prod_eq_eLpNorm_eLpNorm_left [SFinite μ] [SFinite ν] {f : α × β → ε}
    (hf : AEStronglyMeasurable f (μ.prod ν)) :
    eLpNorm f p (μ.prod ν) = eLpNorm (fun y ↦ eLpNorm (fun x ↦ f (x, y)) p μ) p ν :=
  (eLpNorm_comp_measurePreserving hf Measure.measurePreserving_swap).symm.trans
    (eLpNorm_prod_eq_eLpNorm_eLpNorm hf.prod_swap)

/-- For `p ≤ q`, the product `Lᵖ` seminorm is bounded by the mixed `Lᵠ(μ; Lᵖ(ν))` seminorm
of any family representing the sections, times the cost of lowering the outer exponent. -/
theorem eLpNorm_prod_le_of_ae_eq [SFinite ν] {q : ℝ≥0∞} (hpq : p ≤ q)
    {f : α × β → ε} {u : α → β → ε} (hf : AEStronglyMeasurable f (μ.prod ν))
    (hfu : ∀ᵐ x ∂μ, (fun y ↦ f (x, y)) =ᵐ[ν] u x) :
    eLpNorm f p (μ.prod ν) ≤ eLpNorm (fun x ↦ eLpNorm (u x) p ν) q μ *
      μ Set.univ ^ (1 / p.toReal - 1 / q.toReal) := by
  rw [eLpNorm_prod_eq_eLpNorm_eLpNorm hf,
    ← eLpNorm_congr_ae (hfu.mono fun _ h ↦ eLpNorm_congr_ae h)]
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq hf.eLpNorm_prod_right

/-- For `p ≤ q`, the mixed `Lᵖ(μ; Lᵠ(ν))` norm is bounded by the product `Lᵠ` seminorm of
a joint representative times the cost of lowering the outer exponent. -/
theorem eNorm_le_of_ae_eq_prod [SFinite ν] {E : Type*} [NormedAddCommGroup E]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hpq : p ≤ q) {Φ : Lp (Lp E q ν) p μ}
    {f : α × β → E} (hf : AEStronglyMeasurable f (μ.prod ν))
    (hΦ : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, Φ x y = f (x, y)) :
    ‖Φ‖ₑ ≤ eLpNorm f q (μ.prod ν) * μ Set.univ ^ (1 / p.toReal - 1 / q.toReal) := by
  rw [Lp.eNorm_def, eLpNorm_prod_eq_eLpNorm_eLpNorm hf]
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq (Lp.aestronglyMeasurable Φ)).trans_eq ?_
  congr 1
  rw [← eLpNorm_eNorm _ (Lp.aestronglyMeasurable Φ)]
  exact eLpNorm_congr_ae (hΦ.mono fun x hx ↦ (Lp.eNorm_def _).trans (eLpNorm_congr_ae hx))

/-- The squared `L²(μ ⊗ ν)` seminorm of an a.e. strongly measurable function is its iterated
square energy, integrating over the first factor `μ` first. -/
theorem lintegral_lintegral_enorm_sq_eq_eLpNorm_prod_sq [SFinite μ] [SFinite ν]
    {f : α × β → ε} (hf : AEStronglyMeasurable f (μ.prod ν)) :
    ∫⁻ y, ∫⁻ x, ‖f (x, y)‖ₑ ^ 2 ∂μ ∂ν = eLpNorm f 2 (μ.prod ν) ^ 2 := by
  rw [eLpNorm_two_sq_eq_lintegral hf, lintegral_prod_symm _ (hf.eNorm.pow_const 2)]

/-- **Markov's inequality for section energies.** If `f k → 0` in `L²(μ ⊗ ν)`, then the section
square energies `y ↦ ∫⁻ x, ‖f k (x, y)‖ₑ ^ 2 ∂μ` converge to zero in `ν`-measure: for each
`δ > 0`, the `ν`-measure of the set where the energy is at least `δ` tends to zero. -/
theorem tendsto_measure_le_lintegral_enorm_sq_of_tendsto_eLpNorm [SFinite μ] [SFinite ν]
    {ι : Type*} {l : Filter ι} {f : ι → α × β → ε}
    (hf : ∀ k, AEStronglyMeasurable (f k) (μ.prod ν))
    (h : Tendsto (fun k ↦ eLpNorm (f k) 2 (μ.prod ν)) l (𝓝 0)) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    Tendsto (fun k ↦ ν {y | δ ≤ ∫⁻ x, ‖f k (x, y)‖ₑ ^ 2 ∂μ}) l (𝓝 0) := by
  -- Markov's inequality at the finite level `min δ 1`.
  set c := min δ 1
  have hc : c ≠ 0 := (lt_min hδ one_pos).ne'
  have hc' : c ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hbound (k : ι) : ν {y | δ ≤ ∫⁻ x, ‖f k (x, y)‖ₑ ^ 2 ∂μ} ≤
      eLpNorm (f k) 2 (μ.prod ν) ^ 2 / c := by
    rw [← lintegral_lintegral_enorm_sq_eq_eLpNorm_prod_sq (hf k)]
    exact (measure_mono fun y hy ↦ (min_le_left δ 1).trans hy).trans
      (meas_ge_le_lintegral_div ((hf k).eNorm.pow_const 2).lintegral_prod_left' hc hc')
  have hlim : Tendsto (fun k ↦ eLpNorm (f k) 2 (μ.prod ν) ^ 2 / c) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.div_const (((ENNReal.continuous_pow 2).tendsto 0).comp h)
      (Or.inr hc)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le)
    hbound

/-- **Fubini's `L¹` estimate for a difference of section integrals.** When almost every
`μ`-section of `f` and `g` is integrable, the `L¹(ν)` seminorm of
`y ↦ (∫ x, f x y ∂μ) - ∫ x, g x y ∂μ` is at most the `L¹(μ ⊗ ν)` seminorm of
`(x, y) ↦ f x y - g x y`. -/
theorem eLpNorm_integral_sub_integral_le_eLpNorm_prod [SFinite μ] [SFinite ν] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : α → β → E}
    (hf : ∀ᵐ y ∂ν, Integrable (fun x ↦ f x y) μ)
    (hg : ∀ᵐ y ∂ν, Integrable (fun x ↦ g x y) μ)
    (hprod : AEStronglyMeasurable (fun p : α × β ↦ f p.1 p.2 - g p.1 p.2) (μ.prod ν)) :
    eLpNorm (fun y ↦ (∫ x, f x y ∂μ) - ∫ x, g x y ∂μ) 1 ν ≤
      eLpNorm (fun p : α × β ↦ f p.1 p.2 - g p.1 p.2) 1 (μ.prod ν) := by
  have hae : (fun y ↦ (∫ x, f x y ∂μ) - ∫ x, g x y ∂μ) =ᵐ[ν]
      fun y ↦ ∫ x, (f x y - g x y) ∂μ :=
    hf.mp (hg.mono fun y hgy hfy ↦ (integral_sub hfy hgy).symm)
  rw [eLpNorm_congr_ae hae]
  refine (TauCeti.eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top (F := fun y x ↦ f x y - g x y)
    hprod.prod_swap le_rfl ENNReal.one_ne_top).trans_eq ?_
  rw [eLpNorm_one_eq_lintegral_eNorm hprod, lintegral_prod _ hprod.eNorm]
  refine lintegral_congr_ae (hprod.prodMk_left.mono fun x hx ↦ ?_)
  exact eLpNorm_one_eq_lintegral_eNorm hx

/-- If `K k → f` in `L²(μ ⊗ ν)` over s-finite measures `μ` and `ν`, then the section square
integrals `y ↦ ∫ x, ‖K k x y‖ ^ 2 ∂μ` converge to `y ↦ ∫ x, ‖f x y‖ ^ 2 ∂μ` in `L¹(ν)`. -/
theorem tendsto_eLpNorm_integral_norm_sq_sub [SFinite μ] [SFinite ν] {E ι : Type*}
    [NormedAddCommGroup E] {l : Filter ι} {K : ι → α → β → E} {f : α → β → E}
    (hf : MemLp (Function.uncurry f) 2 (μ.prod ν))
    (hK_lim : Tendsto (fun k ↦ eLpNorm (Function.uncurry (K k) - Function.uncurry f) 2
      (μ.prod ν)) l (𝓝 0)) :
    Tendsto (fun k ↦ eLpNorm
      (fun y ↦ (∫ x, ‖K k x y‖ ^ 2 ∂μ) - ∫ x, ‖f x y‖ ^ 2 ∂μ) 1 ν) l (𝓝 0) := by
  have hf_sq : Integrable (fun p : α × β ↦ ‖f p.1 p.2‖ ^ 2) (μ.prod ν) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hK_sq : ∀ᶠ k in l, Integrable (fun p : α × β ↦ ‖K k p.1 p.2‖ ^ 2) (μ.prod ν) := by
    filter_upwards [hK_lim.eventually (eventually_lt_nhds ENNReal.zero_lt_top)] with k hk
    have hk_mem : MemLp (Function.uncurry (K k)) 2 (μ.prod ν) := by
      simpa only [sub_add_cancel] using
        MemLp.add ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 hk) hf
    exact (memLp_two_iff_integrable_sq_norm hk_mem.aestronglyMeasurable).mp hk_mem
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_eLpNorm_norm_sq_sub hf hK_lim) (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hK_sq] with k hk
  exact eLpNorm_integral_sub_integral_le_eLpNorm_prod
    hk.prod_left_ae hf_sq.prod_left_ae
    (hk.aestronglyMeasurable.sub hf_sq.aestronglyMeasurable)

/-- **The `Lᵖ` seminorm of a tensor product.** The `Lᵖ(μ ⊗ ν)` seminorm of `(x, y) ↦ f x • g y`
is the product of the `Lᵖ(μ)` seminorm of `f` and the `Lᵖ(ν)` seminorm of `g`, for every
exponent, including `p = ∞`. The scalar action need only be continuous and satisfy
`‖c • v‖ₑ = ‖c‖ₑ * ‖v‖ₑ`. -/
theorem eLpNorm_prod_smul [SFinite ν] {𝕜 : Type*} [TopologicalSpace 𝕜] [ContinuousENorm 𝕜]
    [SMul 𝕜 ε] [ContinuousSMul 𝕜 ε] [ENormSMulClass 𝕜 ε]
    {f : α → 𝕜} {g : β → ε} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g ν) :
    eLpNorm (fun z : α × β ↦ f z.1 • g z.2) p (μ.prod ν) = eLpNorm f p μ * eLpNorm g p ν := by
  rw [eLpNorm_prod_eq_eLpNorm_eLpNorm (f := fun z : α × β ↦ f z.1 • g z.2)
    (hf.comp_fst.smul hg.comp_snd)]
  -- Each section is a constant multiple of `g`.
  have hsec (x : α) : eLpNorm (fun y ↦ f x • g y) p ν = ‖f x‖ₑ * eLpNorm g p ν := by
    rw [← eLpNorm_eNorm _ (hg.fun_const_smul (f x))]
    simp_rw [eNorm_smul]
    rw [eLpNorm_const_mul_ennreal hg.eNorm.aestronglyMeasurable, eLpNorm_eNorm _ hg]
  simp_rw [hsec, mul_comm _ (eLpNorm g p ν)]
  rw [eLpNorm_const_mul_ennreal hf.eNorm.aestronglyMeasurable, eLpNorm_eNorm _ hf, mul_comm]

/-- **Scalar matrices on mixed `Lᵖ` norms.** Let `k : κ → ι → 𝕜` be a matrix on finite discrete
spaces that maps `Lᵖ(ρ; X)` to `Lᵖ(σ; X)` with constant `C`, acting by `x ↦ (∑ i, k j i • x i)ⱼ`.
Then it maps functions `v i` of a further variable `t` with the same constant for the mixed
seminorms that take the `Lᵖ(μ)` seminorm in `t` of the weighted norms `w t ‖·‖` and then the
`Lᵖ(σ)`, respectively `Lᵖ(ρ)`, seminorm: the `Lᵖ(σ; Lᵖ(μ))` seminorm of
`(j, t) ↦ w t ‖∑ i, k j i • v i t‖` is at most `C` times the `Lᵖ(ρ; Lᵖ(μ))` seminorm of
`(i, t) ↦ w t ‖v i t‖`, for every a.e.-measurable weight `w`. Both mixed seminorms are `Lᵖ`
seminorms on a product, in which the order of integration can be exchanged. -/
theorem eLpNorm_eLpNorm_sum_smul_le [SFinite μ] {ι κ 𝕜 X : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Finite κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {ρ : Measure ι} {σ : Measure κ} [SFinite ρ] [SFinite σ] [NormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (k : κ → ι → 𝕜) {C : ℝ≥0∞}
    (h : ∀ x : ι → X, eLpNorm (fun j ↦ ∑ i, k j i • x i) p σ ≤ C * eLpNorm x p ρ)
    {w : α → ℝ≥0∞} (hw : AEMeasurable w μ) {v : ι → α → X}
    (hv : ∀ i, AEStronglyMeasurable (v i) μ) :
    eLpNorm (fun j ↦ eLpNorm (fun t ↦ w t * ‖∑ i, k j i • v i t‖ₑ) p μ) p σ ≤
      C * eLpNorm (fun i ↦ eLpNorm (fun t ↦ w t * ‖v i t‖ₑ) p μ) p ρ := by
  have hF : AEStronglyMeasurable (fun z : κ × α ↦ w z.2 * ‖∑ i, k z.1 i • v i z.2‖ₑ)
      (σ.prod μ) := by
    refine (hw.comp_snd.mul (AEStronglyMeasurable.eNorm ?_)).aestronglyMeasurable
    exact aestronglyMeasurable_sum_smul_prod (fun i j ↦ k j i) v (fun _ ↦ .of_discrete) hv
  have hG : AEStronglyMeasurable (fun z : ι × α ↦ w z.2 * ‖v z.1 z.2‖ₑ) (ρ.prod μ) := by
    classical
    refine (hw.comp_snd.mul (AEStronglyMeasurable.eNorm ?_)).aestronglyMeasurable
    have hsum : (fun z : ι × α ↦ v z.1 z.2) =
        fun z ↦ ∑ i, (if z.1 = i then (1 : 𝕜) else 0) • v i z.2 := by
      funext z
      simp only [ite_smul, one_smul, zero_smul]
      exact (Fintype.sum_ite_eq z.1 fun i ↦ v i z.2).symm
    rw [hsum]
    exact aestronglyMeasurable_sum_smul_prod (fun i j ↦ if j = i then (1 : 𝕜) else 0) v
      (fun _ ↦ .of_discrete) hv
  -- In each `t`, the matrix bound applies to the values `v i t`.
  have hpt (t : α) : eLpNorm (fun j ↦ w t * ‖∑ i, k j i • v i t‖ₑ) p σ ≤
      C * eLpNorm (fun i ↦ w t * ‖v i t‖ₑ) p ρ := by
    rw [eLpNorm_const_mul_ennreal .of_discrete, eLpNorm_const_mul_ennreal .of_discrete,
      eLpNorm_eNorm _ .of_discrete, eLpNorm_eNorm _ .of_discrete, mul_left_comm]
    gcongr
    exact h fun i ↦ v i t
  calc _ = eLpNorm (fun t ↦ eLpNorm (fun j ↦ w t * ‖∑ i, k j i • v i t‖ₑ) p σ) p μ := by
        rw [← eLpNorm_prod_eq_eLpNorm_eLpNorm hF, eLpNorm_prod_eq_eLpNorm_eLpNorm_left hF]
    _ ≤ eLpNorm (fun t ↦ C * eLpNorm (fun i ↦ w t * ‖v i t‖ₑ) p ρ) p μ :=
        eLpNorm_mono_eNorm hF.eLpNorm_prod_left fun t ↦ by simpa using hpt t
    _ = _ := by
        rw [eLpNorm_const_mul_ennreal hG.eLpNorm_prod_left,
          ← eLpNorm_prod_eq_eLpNorm_eLpNorm_left hG, eLpNorm_prod_eq_eLpNorm_eLpNorm hG]

end TauCeti

/-- If `f ∈ Lᵖ(μ ⊗ ν)` then almost every section `y ↦ f (x, y)` is in `Lᵖ(ν)`. -/
theorem MeasureTheory.MemLp.ae_memLp_prod_right [SFinite ν] {f : α × β → ε}
    (hf : MemLp f p (μ.prod ν)) : ∀ᵐ x ∂μ, MemLp (fun y ↦ f (x, y)) p ν := by
  rcases eq_or_ne p 0 with rfl | hp0
  · -- For `p = 0`, the support of a strongly measurable version of `f` has finite measure, so
    -- almost every section of it has finite measure.
    obtain ⟨hm, hfin⟩ := memLp_zero_iff.1 hf
    have hae := hm.ae_eq_mk
    have hS : MeasurableSet (Function.support fun z ↦ ‖hm.mk f z‖ₑ) :=
      hm.stronglyMeasurable_mk.eNorm (measurableSet_singleton 0).compl
    have hSf : (Function.support fun z ↦ ‖f z‖ₑ) =ᵐ[μ.prod ν]
        Function.support fun z ↦ ‖hm.mk f z‖ₑ :=
      hae.mono fun z hz ↦ by simp [Function.mem_support, hz]
    rw [measure_congr hSf, Measure.prod_apply hS] at hfin
    filter_upwards [ae_lt_top' (measurable_measure_prodMk_left hS).aemeasurable hfin.ne,
      Measure.ae_ae_of_ae_prod hae, hm.prodMk_left] with x hx hxe hxm
    refine memLp_zero_iff.2 ⟨hxm, (measure_congr ?_).trans_lt hx⟩
    exact hxe.mono fun y hy ↦ by simp [Function.mem_support, hy]
  have h : eLpNorm (fun x ↦ eLpNorm (fun y ↦ f (x, y)) p ν) p μ < ∞ := by
    rw [← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hf.aestronglyMeasurable]
    exact (memLp_iff_eLpNorm_of_ne_zero hp0).1 hf
  filter_upwards [TauCeti.ae_lt_top_of_eLpNorm_ne_top hp0 h.ne] with x hx
  exact (memLp_iff_eLpNorm_of_ne_zero hp0).2 hx

/-- If `f` is a.e. strongly measurable on `μ ⊗ ν` and, for `μ`-almost every `x`, the section
`f x` is bounded by `B` `ν`-almost everywhere, then almost every section lies in `L∞(ν)`. -/
theorem MeasureTheory.AEStronglyMeasurable.ae_memLp_top_of_ae_bound [SFinite ν] {E : Type*}
    [NormedAddCommGroup E] {f : α → β → E} {B : ℝ}
    (hf : AEStronglyMeasurable (Function.uncurry f) (μ.prod ν))
    (hf_bound : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, ‖f x y‖ ≤ B) : ∀ᵐ x ∂μ, MemLp (f x) ∞ ν := by
  filter_upwards [hf.prodMk_left, hf_bound] with x hfx hbx
  exact memLp_top_of_bound hfx B hbx
