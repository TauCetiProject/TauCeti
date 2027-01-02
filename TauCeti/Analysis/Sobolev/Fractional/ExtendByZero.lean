/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Analysis.Sobolev.Fractional.Domain
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Extension by zero of fractional Sobolev functions supported away from the boundary

For `s > 0` and finite `p`, a function of `W^{s,p}(Ω)` on an open set `Ω` that vanishes outside
a compact set `K ⊆ Ω` extends by zero to a function of `W^{s,p}(U)` for every open `U ⊇ Ω`, in
particular of `W^{s,p}(ℝᵈ)`. Unlike extension by zero in general, which can create a jump
across `∂Ω` (the indicator of an interval has finite energy only for `s p < 1`), this costs only
a multiple of the `Lᵖ` norm: if the closed `δ`-thickening of `K` lies in `Ω`, then

`[Ω.indicator u]ᵖ_{s,p,ℝᵈ} ≤ [u]ᵖ_{s,p,Ω} + 2 C_δ ∫_Ω |u|ᵖ`, where
`C_δ = ∫_{‖h‖ ≥ δ} ‖h‖ ^ -(d + s p) dh`.

Indeed, the pairs `(x, y)` outside `Ω × Ω` at which `u x - u y ≠ 0` have one point in `K` and
the other outside `Ω`, hence at distance at least `δ`. The constant `C_δ` is finite when
`s > 0`, `δ > 0` and the measure is an additive Haar measure on a space of dimension `d`
(`TauCeti.setLIntegral_compl_ball_inv_enorm_rpow_lt_top`); it depends only on the measure, `s`,
`p` and `δ`. A compact `K ⊆ Ω` in an open `Ω` has a closed thickening inside `Ω` with `δ > 0`.

This is the localisation step for interior pieces in the construction of extension operators for
`W^{s,p}(Ω)` on Lipschitz domains: after a partition of unity, the pieces supported inside `Ω`
are extended by zero, and only the pieces meeting `∂Ω` need reflection.

## Main statements

* `TauCeti.slobodeckijEnergy_le_restrict_add_of_forall_lintegral_le`: the energy bound for any
  measure `ν` with uniformly bounded kernel tails, `∫_{‖y - x‖ ≥ δ} ‖y - x‖ ^ -(d + s p) dν(y) ≤ C`
  for every `x`, with the constant `2 C`.
* `TauCeti.slobodeckijEnergy_le_restrict_add_of_cthickening_subset`: the energy bound above, for
  functions on a normed space with a translation-invariant measure `μ`, and more generally for
  the energy for any measure `ν ≤ μ`, such as `μ` restricted to an open set.
* `TauCeti.slobodeckijEnergy_le_restrict_add_measure_univ`: the same bound for the energy for
  any measure `ν`, with the constant `2 δ ^ -(d + s p) ν(E)`.
* `TauCeti.slobodeckijEnergy_extendByZeroLpₗᵢ_le`: the same bound for the extension by zero
  `TauCeti.extendByZeroLpₗᵢ` of an `Lᵖ(Ω)` class to a larger set.
* `TauCeti.extendByZeroLpₗᵢ_mem_fractionalSobolevSet`: for `s > 0`, an element of `W^{s,p}(Ω)`
  vanishing outside a compact subset of `Ω` extends by zero to an element of `W^{s,p}(U)` for
  every open `U ⊇ Ω`.

## References

* E. Di Nezza, G. Palatucci and E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev
  spaces*, Bull. Sci. Math. **136** (2012), 521–573, Lemma 5.1.
-/

public section

noncomputable section

open MeasureTheory Metric Module TopologicalSpace
open scoped ENNReal

namespace TauCeti

section Pointwise

variable {E X : Type*} [SeminormedAddCommGroup E] [NormedAddCommGroup X]

/-- Pointwise domination behind
`TauCeti.slobodeckijEnergy_le_restrict_add_of_cthickening_subset`: if `f` vanishes at those of
`x`, `y` that lie outside `K`, and the closed `δ`-thickening of `K` lies in `Ω`, then the energy
integrand at `(x, y)` is at most its restriction to `Ω × Ω` plus the far-field kernel
`1_{‖h‖ ≥ δ} ‖h‖ ^ -r` at `y - x` and at `x - y`, times `‖f‖ᵖ` at `x` and at `y`. -/
private theorem enorm_sub_rpow_div_le_indicator_add {q r δ : ℝ} (hq : 0 < q) {Ω K : Set E}
    (hKΩ : cthickening δ K ⊆ Ω) {f : E → X} {x y : E} (hx : x ∉ K → f x = 0)
    (hy : y ∉ K → f y = 0) :
    ‖f x - f y‖ₑ ^ q / ‖x - y‖ₑ ^ r ≤
      (Ω ×ˢ Ω).indicator (fun z ↦ ‖f z.1 - f z.2‖ₑ ^ q / ‖z.1 - z.2‖ₑ ^ r) (x, y) +
        (ball 0 δ)ᶜ.indicator (fun h ↦ (‖h‖ₑ ^ r)⁻¹) (y - x) * ‖f x‖ₑ ^ q +
        (ball 0 δ)ᶜ.indicator (fun h ↦ (‖h‖ₑ ^ r)⁻¹) (x - y) * ‖f y‖ₑ ^ q := by
  have hKsub : K ⊆ Ω := (self_subset_cthickening K).trans hKΩ
  -- If `b ∉ Ω`, then `f b = 0`, and `f a ≠ 0` forces `a ∈ K`, so `‖b - a‖ ≥ δ`.
  have hcross {a b : E} (ha : a ∉ K → f a = 0) (hb : b ∉ K → f b = 0) (hbΩ : b ∉ Ω) :
      ‖f a - f b‖ₑ ^ q / ‖a - b‖ₑ ^ r ≤
        (ball 0 δ)ᶜ.indicator (fun h ↦ (‖h‖ₑ ^ r)⁻¹) (b - a) * ‖f a‖ₑ ^ q := by
    have hfb : f b = 0 := hb fun h ↦ hbΩ (hKsub h)
    by_cases haK : a ∈ K
    · have hab : b - a ∈ (ball (0 : E) δ)ᶜ := fun h ↦ hbΩ <| hKΩ <|
        mem_cthickening_of_dist_le b a δ K haK (by
          simpa [dist_eq_norm] using (mem_ball_zero_iff.1 h).le)
      rw [Set.indicator_of_mem hab, hfb, sub_zero, div_eq_mul_inv, mul_comm, eNorm_sub_rev]
    · simp [ha haK, hfb, ENNReal.zero_rpow_of_pos hq]
  by_cases hxΩ : x ∈ Ω <;> by_cases hyΩ : y ∈ Ω
  · rw [Set.indicator_of_mem (Set.mk_mem_prod hxΩ hyΩ)]
    exact le_self_add.trans le_self_add
  · exact (hcross hx hy hyΩ).trans (le_add_self.trans le_self_add)
  · rw [eNorm_sub_rev (f x), eNorm_sub_rev x]
    exact (hcross hy hx hxΩ).trans le_add_self
  · simp [hx fun h ↦ hxΩ (hKsub h), hy fun h ↦ hyΩ (hKsub h), ENNReal.zero_rpow_of_pos hq]

end Pointwise

section Energy

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [MeasurableSub₂ E] [NormedAddCommGroup X] {s : ℝ} {p : ℝ≥0∞}

/-- **The energy of a function vanishing near the complement of `Ω`, for a measure with uniformly
bounded kernel tails.** Let `f` vanish almost everywhere outside a set `K` whose closed
`δ`-thickening lies in a set `Ω`, and let `C` bound the integrals
`∫_{‖y - x‖ ≥ δ} ‖y - x‖ ^ -(d + s p) dν(y)` of the far-field kernel for every centre `x`. Then the
energy of `f` for `ν` exceeds its energy for `ν` restricted to `Ω` by at most `2 C ∫ ‖f‖ᵖ dν`.
`TauCeti.slobodeckijEnergy_le_restrict_add_of_cthickening_subset` and
`TauCeti.slobodeckijEnergy_le_restrict_add_measure_univ` give such a `C` for measures below a
translation-invariant one and for finite measures. Only the norm of `f` has to be measurable. -/
theorem slobodeckijEnergy_le_restrict_add_of_forall_lintegral_le (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {ν : Measure E} {Ω K : Set E} {δ : ℝ} (hKΩ : cthickening δ K ⊆ Ω)
    {f : E → X} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) ν) (hfK : ∀ᵐ x ∂ν, x ∉ K → f x = 0) {C : ℝ≥0∞}
    (hC : ∀ x, ∫⁻ y, (ball (0 : E) δ)ᶜ.indicator
      (fun h ↦ (‖h‖ₑ ^ ((finrank ℝ E : ℝ) + s * p.toReal))⁻¹) (y - x) ∂ν ≤ C) :
    slobodeckijEnergy ν s p f ≤ slobodeckijEnergy (ν.restrict Ω) s p f +
      2 * C * ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂ν := by
  by_cases hν : SFinite ν
  swap
  · simp [slobodeckijEnergy_def, Measure.prod_eq_zero_of_not_sfinite hν]
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  set q := p.toReal
  set r := (finrank ℝ E : ℝ) + s * q
  set k : E → ℝ≥0∞ := (ball 0 δ)ᶜ.indicator fun h ↦ (‖h‖ₑ ^ r)⁻¹
  set G : E × E → ℝ≥0∞ := fun z ↦ ‖f z.1 - f z.2‖ₑ ^ q / ‖z.1 - z.2‖ₑ ^ r
  set A : E × E → ℝ≥0∞ := fun z ↦ k (z.2 - z.1) * ‖f z.1‖ₑ ^ q
  have hkm : Measurable k := (by fun_prop : Measurable fun h : E ↦ (‖h‖ₑ ^ r)⁻¹).indicator
    measurableSet_ball.compl
  have hbound : ∀ᵐ z ∂ν.prod ν, G z ≤ (Ω ×ˢ Ω).indicator G z + A z + A z.swap := by
    filter_upwards [Measure.ae_prod_fst_and_snd hfK hfK] with z ⟨h1, h2⟩
    exact enorm_sub_rpow_div_le_indicator_add hq hKΩ h1 h2
  have hAint : ∫⁻ z, A z ∂ν.prod ν ≤ C * ∫⁻ x, ‖f x‖ₑ ^ q ∂ν :=
    calc ∫⁻ z, A z ∂ν.prod ν ≤ ∫⁻ x, ∫⁻ y, k (y - x) * ‖f x‖ₑ ^ q ∂ν ∂ν := lintegral_prod_le _
      _ ≤ ∫⁻ x, C * ‖f x‖ₑ ^ q ∂ν := lintegral_mono fun x ↦ by
          have hkx : Measurable fun y ↦ k (y - x) := hkm.comp (measurable_sub_const x)
          rw [lintegral_mul_const _ hkx]
          gcongr
          exact hC x
      _ = C * ∫⁻ x, ‖f x‖ₑ ^ q ∂ν := lintegral_const_mul'' _ (hf.pow_const q)
  calc slobodeckijEnergy ν s p f = ∫⁻ z, G z ∂ν.prod ν := slobodeckijEnergy_def _ _ _ _
    _ ≤ ∫⁻ z, (Ω ×ˢ Ω).indicator G z + A z + A z.swap ∂ν.prod ν := lintegral_mono_ae hbound
    _ = ∫⁻ z, (Ω ×ˢ Ω).indicator G z ∂ν.prod ν + ∫⁻ z, A z ∂ν.prod ν +
          ∫⁻ z, A z.swap ∂ν.prod ν := by
        have hAm : AEMeasurable A (ν.prod ν) :=
          (hkm.comp (measurable_snd.sub measurable_fst)).aemeasurable.mul
            (hf.comp_fst.pow_const q)
        have hAm' : AEMeasurable (fun z ↦ A z.swap) (ν.prod ν) :=
          (hkm.comp (measurable_fst.sub measurable_snd)).aemeasurable.mul
            (hf.comp_snd.pow_const q)
        rw [lintegral_add_right' _ hAm', lintegral_add_right' _ hAm]
    _ ≤ slobodeckijEnergy (ν.restrict Ω) s p f + ∫⁻ z, A z ∂ν.prod ν + ∫⁻ z, A z ∂ν.prod ν := by
        rw [lintegral_prod_swap A, slobodeckijEnergy_def, Measure.prod_restrict]
        gcongr ?_ + _ + _
        exact lintegral_indicator_le _ _
    _ ≤ slobodeckijEnergy (ν.restrict Ω) s p f + C * ∫⁻ x, ‖f x‖ₑ ^ q ∂ν +
          C * ∫⁻ x, ‖f x‖ₑ ^ q ∂ν := by gcongr
    _ = _ := by ring

/-- **The energy of a function vanishing near the complement of `Ω`.** Let `f` vanish almost
everywhere outside a set `K` whose closed `δ`-thickening lies in a set `Ω`. Then for every
measure `ν ≤ μ`, the energy of `f` for `ν` exceeds its energy for `ν` restricted to `Ω` by at most
`2 C_δ ∫ ‖f‖ᵖ dν`, where `C_δ = ∫_{‖h‖ ≥ δ} ‖h‖ ^ -(d + s p) dμ(h)`; this constant is finite when
`s > 0`, `δ > 0` and `μ` is an additive Haar measure
(`TauCeti.setLIntegral_compl_ball_inv_enorm_rpow_lt_top`). Taking `ν = μ` compares the energy on
the whole space with the energy on `Ω`; taking `ν` the restriction of `μ` to a set `G` compares
the energies on `G` and on `G ∩ Ω`. Only the norm of `f` has to be measurable. -/
theorem slobodeckijEnergy_le_restrict_add_of_cthickening_subset [MeasurableAdd E] {μ : Measure E}
    [μ.IsAddRightInvariant] (hp0 : p ≠ 0) (hp : p ≠ ∞) {ν : Measure E} (hνμ : ν ≤ μ)
    {Ω K : Set E} {δ : ℝ} (hKΩ : cthickening δ K ⊆ Ω)
    {f : E → X} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) ν) (hfK : ∀ᵐ x ∂ν, x ∉ K → f x = 0) :
    slobodeckijEnergy ν s p f ≤ slobodeckijEnergy (ν.restrict Ω) s p f +
      2 * (∫⁻ h in (ball 0 δ)ᶜ, (‖h‖ₑ ^ ((finrank ℝ E : ℝ) + s * p.toReal))⁻¹ ∂μ) *
        ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂ν := by
  refine slobodeckijEnergy_le_restrict_add_of_forall_lintegral_le hp0 hp hKΩ hf hfK fun x ↦ ?_
  -- The far-field kernel integrates to at most the constant for `ν ≤ μ`.
  refine (lintegral_mono' hνμ le_rfl).trans_eq ?_
  rw [lintegral_sub_right_eq_self (fun y ↦ (ball (0 : E) δ)ᶜ.indicator
    (fun h ↦ (‖h‖ₑ ^ ((finrank ℝ E : ℝ) + s * p.toReal))⁻¹) y) x,
    lintegral_indicator measurableSet_ball.compl]

/-- **The energy of a function vanishing near the complement of `Ω`, by total mass.** Let `f`
vanish almost everywhere outside a set `K` whose closed `δ`-thickening lies in a set `Ω`. If the
kernel exponent `d + s p` is nonnegative, the energy of `f` for a measure `ν` exceeds its energy for
`ν` restricted to `Ω` by at most `2 δ ^ -(d + s p) ν(E) ∫ ‖f‖ᵖ dν`; the constant is finite when
`δ > 0` and `ν` is finite. Unlike
`TauCeti.slobodeckijEnergy_le_restrict_add_of_cthickening_subset` this needs no
translation-invariant measure above `ν`, so it applies to surface measures. Only the norm of `f`
has to be measurable. -/
theorem slobodeckijEnergy_le_restrict_add_measure_univ (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {ν : Measure E} {Ω K : Set E} {δ : ℝ}
    (hr : 0 ≤ (finrank ℝ E : ℝ) + s * p.toReal) (hKΩ : cthickening δ K ⊆ Ω)
    {f : E → X} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) ν) (hfK : ∀ᵐ x ∂ν, x ∉ K → f x = 0) :
    slobodeckijEnergy ν s p f ≤ slobodeckijEnergy (ν.restrict Ω) s p f +
      2 * ((ENNReal.ofReal δ ^ ((finrank ℝ E : ℝ) + s * p.toReal))⁻¹ * ν Set.univ) *
        ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂ν := by
  refine slobodeckijEnergy_le_restrict_add_of_forall_lintegral_le hp0 hp hKΩ hf hfK fun x ↦ ?_
  rw [← lintegral_const]
  refine lintegral_mono fun y ↦ ?_
  by_cases hy : y - x ∈ (ball (0 : E) δ)ᶜ
  · -- Outside the ball of radius `δ` the kernel is at most `δ ^ -(d + s p)`.
    rw [Set.indicator_of_mem hy]
    rw [Set.mem_compl_iff, mem_ball_zero_iff, not_lt] at hy
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hy
  · rw [Set.indicator_of_notMem hy]
    exact zero_le

end Energy

section Lp

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [NormedAddCommGroup X] (𝕜 : Type*) [NormedRing 𝕜]
  [Module 𝕜 X] [IsBoundedSMul 𝕜 X] {μ : Measure E} [SFinite μ] [μ.IsAddRightInvariant]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Extension by zero of a class vanishing near the complement of `Ω`.** If `u ∈ Lᵖ(Ω)`
vanishes almost everywhere outside a set `K` whose closed `δ`-thickening lies in `Ω`, then its
extension
by zero to any `U ⊇ Ω` satisfies
`[ū]ᵖ_{s,p,U} ≤ [u]ᵖ_{s,p,Ω} + 2 C_δ ∫_Ω ‖u‖ᵖ`, `C_δ = ∫_{‖h‖ ≥ δ} ‖h‖ ^ -(d + s p) dμ(h)`. -/
theorem slobodeckijEnergy_extendByZeroLpₗᵢ_le (hp : p ≠ ∞) {Ω U K : Set E}
    (hΩ : NullMeasurableSet Ω μ) (hΩU : Ω ⊆ U) {δ : ℝ} (hKΩ : cthickening δ K ⊆ Ω)
    (s : ℝ) {u : Lp X p (μ.restrict Ω)} (huK : ∀ᵐ x ∂μ.restrict Ω, x ∉ K → u x = 0) :
    slobodeckijEnergy (μ.restrict U) s p (extendByZeroLpₗᵢ 𝕜 μ hΩ hΩU u) ≤
      slobodeckijEnergy (μ.restrict Ω) s p u +
        2 * (∫⁻ h in (ball 0 δ)ᶜ, (‖h‖ₑ ^ ((finrank ℝ E : ℝ) + s * p.toReal))⁻¹ ∂μ) *
          ∫⁻ x in Ω, ‖u x‖ₑ ^ p.toReal ∂μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hfK : ∀ᵐ x ∂μ, x ∉ K → Ω.indicator u x = 0 := by
    filter_upwards [(ae_restrict_iff'₀ hΩ).1 huK] with x hx hxK
    by_cases hxΩ : x ∈ Ω
    · rw [Set.indicator_of_mem hxΩ, hx hxΩ hxK]
    · exact Set.indicator_of_notMem hxΩ _
  have hnorm : ∫⁻ x, ‖Ω.indicator u x‖ₑ ^ p.toReal ∂μ = ∫⁻ x in Ω, ‖u x‖ₑ ^ p.toReal ∂μ := by
    rw [← lintegral_indicator₀ hΩ]
    refine lintegral_congr fun x ↦ ?_
    by_cases hxΩ : x ∈ Ω <;> simp [hxΩ, ENNReal.zero_rpow_of_pos hq]
  calc _ = slobodeckijEnergy (μ.restrict U) s p (Ω.indicator u) :=
        slobodeckijEnergy_congr_ae (coeFn_extendByZeroLpₗᵢ 𝕜 hΩ hΩU u)
    _ ≤ slobodeckijEnergy μ s p (Ω.indicator u) :=
        slobodeckijEnergy_mono_measure Measure.restrict_le_self _ _ _
    _ ≤ _ := slobodeckijEnergy_le_restrict_add_of_cthickening_subset hp0 hp le_rfl hKΩ
        ((aestronglyMeasurable_indicator_iff₀ hΩ).2 (Lp.aestronglyMeasurable u)).eNorm hfK
    _ = _ := by rw [slobodeckijEnergy_congr_ae (indicator_ae_eq_restrict hΩ), hnorm]

end Lp

section Domain

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Extension by zero of `W^{s,p}(Ω)` functions with compact support in `Ω`.** For `s > 0`, an
element of `W^{s,p}(Ω)` vanishing outside a compact subset of `Ω` extends by zero to an element
of `W^{s,p}(U)` for every open `U ⊇ Ω`; for `U = ⊤` this is `W^{s,p}(ℝᵈ)`. Its energy is bounded
by `TauCeti.slobodeckijEnergy_extendByZeroLpₗᵢ_le`. -/
theorem extendByZeroLpₗᵢ_mem_fractionalSobolevSet (hp : p ≠ ∞) {s : ℝ} (hs : 0 < s)
    {Ω U : Opens F} (hΩU : Ω ≤ U) {K : Set F} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {u : Lp ℝ p (volume.restrict (Ω : Set F))} (hu : u ∈ fractionalSobolevSet Ω s p)
    (huK : ∀ᵐ x ∂volume.restrict (Ω : Set F), x ∉ K → u x = 0) :
    extendByZeroLpₗᵢ ℝ volume Ω.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.2 hΩU) u ∈ fractionalSobolevSet U s p := by
  obtain ⟨δ, hδ, hKδ⟩ := hK.exists_cthickening_subset_open Ω.isOpen hKΩ
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [mem_fractionalSobolevSet_iff] at hu ⊢
  refine ne_top_of_le_ne_top ?_
    (slobodeckijEnergy_extendByZeroLpₗᵢ_le ℝ hp Ω.isOpen.measurableSet.nullMeasurableSet _ hKδ s
      huK)
  refine ENNReal.add_ne_top.2 ⟨hu, ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (setLIntegral_compl_ball_inv_enorm_rpow_lt_top ?_ hδ).ne)
    (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp (Lp.eLpNorm_lt_top u)).ne⟩
  linarith [mul_pos hs hq]

end Domain

end TauCeti
