/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.PointProcess.Poisson.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.ENNReal.ExpNegBounds
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.PointProcess.Poisson.Intensity
import TauCeti.Probability.PointProcess.Poisson.Laplace

/-!
# Integrability against a Poisson random measure

Let `N` be a Poisson random measure with intensity `Λ` on a measurable space `X`. For a function
`f` on `X`, the truncated integral `∫ min (‖f‖, 1) dΛ` decides the integrability of `f` against
the realizations of `N`: if it is finite, then `f` is almost surely integrable against `N`, and
if it is infinite, then almost surely `f` is not integrable against `N`. No σ-finiteness of `Λ`
is assumed, and `f` needs only to be almost everywhere strongly measurable for `Λ`.

Both parts come from the Laplace functional of `N` at the tests `u ‖f‖` for `u > 0`. As `u`
decreases to `0`, dominated convergence identifies the probability that `∫ ‖f‖ dN` is finite.

## Main statements

* `TauCeti.Probability.IsPoissonRandomMeasure.ae_lintegral_lt_top`: for an almost everywhere
  measurable `g : X → ℝ≥0` with `∫ min (g, 1) dΛ < ∞`, almost surely `∫ g dN < ∞`.
* `TauCeti.Probability.IsPoissonRandomMeasure.ae_lintegral_eq_top`: for any
  `g : X → ℝ≥0∞` with `∫ min (g, 1) dΛ = ∞`, almost surely `∫ g dN = ∞`.
* `TauCeti.Probability.IsPoissonRandomMeasure.integrable_dichotomy`: the integrability
  dichotomy for an almost everywhere strongly measurable `f`.
* `TauCeti.Probability.IsPoissonRandomMeasure.ae_integrableOn`: for a fixed measurable set `S`
  with `Λ S < ∞` and a function `f` almost everywhere strongly measurable on `S`, almost surely
  `f` is integrable on `S` against the Poisson random measure.
* `TauCeti.Probability.IsPoissonRandomMeasure.ae_forall_integrableOn_Ioc_prod_of_lintegral_lt_top`:
  for a Poisson random measure of intensity `ds ⊗ ν` on `ℝ≥0 × M`, a function `f` of the marks with
  `∫_B min (‖f‖, 1) dν < ∞` is almost surely integrable on every bounded time window `(0, t] × B`.
  `TauCeti.Probability.IsPoissonRandomMeasure.ae_forall_integrableOn_Ioc_prod` is the case
  `ν B < ∞`.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS Textbooks, Cambridge University
  Press, 2017; authors' version of 21 August 2017 (open PDF on the authors' pages).
  Proposition 12.1 (p. 111), stated there for an s-finite intensity.
-/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}

/-- The Laplace functional of a Poisson random measure at the scaled test `u * g`. -/
private theorem IsPoissonRandomMeasure.lintegral_expNeg_mul_lintegral
    (h : IsPoissonRandomMeasure P N Λ) {g : X → ℝ≥0∞} (hg : Measurable g) (u : ℝ≥0∞) :
    ∫⁻ ω, (ENNReal.expNeg (u * ∫⁻ x, g x ∂N ω) : ℝ≥0∞) ∂P =
      ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (u * g x) : ℝ≥0∞) ∂Λ) := by
  have hlap := h.laplaceFunctional_eq_expNeg (hg.const_mul u)
  rw [Measure.laplaceFunctional_def] at hlap
  simpa only [lintegral_const_mul u hg] using hlap

/-- The finite case of `IsPoissonRandomMeasure.ae_lintegral_lt_top` for a measurable test. -/
private theorem IsPoissonRandomMeasure.ae_lintegral_lt_top_of_measurable
    (h : IsPoissonRandomMeasure P N Λ) {g : X → ℝ≥0} (hg : Measurable g)
    (hfin : ∫⁻ x, min (g x : ℝ≥0∞) 1 ∂Λ < ∞) :
    ∀ᵐ ω ∂P, ∫⁻ x, g x ∂N ω < ∞ := by
  have := h.isProbabilityMeasure
  have hg' : Measurable fun x => (g x : ℝ≥0∞) := hg.coe_nnreal_ennreal
  set F : Ω → ℝ≥0∞ := fun ω => ∫⁻ x, g x ∂N ω
  have hF : Measurable F := (Measure.measurable_lintegral hg').comp h.measurable
  let u : ℕ → ℝ≥0∞ := fun n => ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
  have hu : Tendsto u atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hu0 (n : ℕ) : u n ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hu1 (n : ℕ) : u n ≤ 1 := ENNReal.inv_le_one.mpr (Nat.one_le_cast.mpr (Nat.succ_pos n))
  have hφ : Continuous fun y : ℝ≥0∞ => (ENNReal.expNeg y : ℝ≥0∞) :=
    ENNReal.continuous_coe.comp ENNReal.continuous_expNeg
  -- the exponent on the intensity side tends to zero
  have hR : Tendsto (fun n => ∫⁻ x, 1 - (ENNReal.expNeg (u n * g x) : ℝ≥0∞) ∂Λ) atTop (𝓝 0) := by
    have hlim := tendsto_lintegral_of_dominated_convergence (fun x => min (g x : ℝ≥0∞) 1)
      (F := fun n x => 1 - (ENNReal.expNeg (u n * g x) : ℝ≥0∞)) (f := fun _ => 0)
      (fun n => by fun_prop)
      (fun n => ae_of_all _ fun x => (ENNReal.one_sub_expNeg_le_min _).trans
        (min_le_min_right 1 (mul_le_of_le_one_left zero_le (hu1 n))))
      hfin.ne (ae_of_all _ fun x => ?_)
    · simpa using hlim
    have hx : Tendsto (fun n => u n * g x) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const hu (Or.inr ENNReal.coe_ne_top)
    simpa [Function.comp_def] using
      ((ENNReal.continuous_sub_left ENNReal.one_ne_top).comp hφ).tendsto 0 |>.comp hx
  -- the sample side tends to the probability that `F` is finite
  have hL : Tendsto (fun n => ∫⁻ ω, (ENNReal.expNeg (u n * F ω) : ℝ≥0∞) ∂P) atTop
      (𝓝 (∫⁻ ω, {ω | F ω < ∞}.indicator 1 ω ∂P)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => 1) (fun n => by fun_prop)
      (fun n => ae_of_all _ fun ω => ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))
      (by simp) (ae_of_all _ fun ω => ?_)
    by_cases hω : F ω < ∞
    · have hx : Tendsto (fun n => u n * F ω) atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.mul_const hu (Or.inr hω.ne)
      simpa [hω, Function.comp_def] using (hφ.tendsto 0).comp hx
    · rw [not_lt_top_iff] at hω
      simp [hω, ENNReal.mul_top, hu0]
  have hlap (n : ℕ) := h.lintegral_expNeg_mul_lintegral hg' (u n)
  have hone : ∫⁻ ω, {ω | F ω < ∞}.indicator 1 ω ∂P = 1 :=
    tendsto_nhds_unique (hL.congr hlap) (by simpa [Function.comp_def] using (hφ.tendsto 0).comp hR)
  have hm : MeasurableSet {ω | F ω < ∞} := measurableSet_lt hF measurable_const
  rw [lintegral_indicator_one hm, ← prob_compl_eq_zero_iff hm, Set.compl_ofPred] at hone
  exact ae_iff.mpr hone

/-- If the truncated intensity integral `∫ min (g, 1) dΛ` of an almost everywhere measurable
`g : X → ℝ≥0` is finite, then `∫ g dN` is almost surely finite. -/
theorem IsPoissonRandomMeasure.ae_lintegral_lt_top (h : IsPoissonRandomMeasure P N Λ)
    {g : X → ℝ≥0} (hg : AEMeasurable g Λ) (hfin : ∫⁻ x, min (g x : ℝ≥0∞) 1 ∂Λ < ∞) :
    ∀ᵐ ω ∂P, ∫⁻ x, g x ∂N ω < ∞ := by
  obtain ⟨g', hg', hgg'⟩ := hg
  have hΛ : ∫⁻ x, min (g x : ℝ≥0∞) 1 ∂Λ = ∫⁻ x, min (g' x : ℝ≥0∞) 1 ∂Λ :=
    lintegral_congr_ae (hgg'.mono fun x hx => by simp only [hx])
  filter_upwards [h.ae_ae_of_ae hgg',
    h.ae_lintegral_lt_top_of_measurable hg' (hΛ.symm.trans_lt hfin)] with ω hω hlt
  have hN : ∫⁻ x, g x ∂N ω = ∫⁻ x, g' x ∂N ω :=
    lintegral_congr_ae (hω.mono fun x hx => by simp only [hx])
  rwa [hN]

/-- The infinite case of `IsPoissonRandomMeasure.ae_lintegral_eq_top` for a measurable test. -/
private theorem IsPoissonRandomMeasure.ae_lintegral_eq_top_of_measurable
    (h : IsPoissonRandomMeasure P N Λ) {g : X → ℝ≥0∞} (hg : Measurable g)
    (hinf : ∫⁻ x, min (g x) 1 ∂Λ = ∞) :
    ∀ᵐ ω ∂P, ∫⁻ x, g x ∂N ω = ∞ := by
  have hexp : ∫⁻ x, 1 - (ENNReal.expNeg (g x) : ℝ≥0∞) ∂Λ = ∞ := by
    have hle : ∫⁻ x, min (g x) 1 ∂Λ ≤ 2 * ∫⁻ x, 1 - (ENNReal.expNeg (g x) : ℝ≥0∞) ∂Λ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
      exact lintegral_mono fun x => ENNReal.min_le_two_mul_one_sub_expNeg _
    rw [hinf, top_le_iff, ENNReal.mul_eq_top] at hle
    simpa using hle
  have hzero := h.laplaceFunctional_eq_expNeg hg
  rw [Measure.laplaceFunctional_def, hexp, ENNReal.expNeg_top, ENNReal.coe_zero,
    lintegral_eq_zero_iff (Measure.measurable_expNeg_lintegral h.measurable hg)] at hzero
  filter_upwards [hzero] with ω hω
  simpa using hω

/-- If the truncated intensity integral `∫ min (g, 1) dΛ` of a function `g : X → ℝ≥0∞` is
infinite, then `∫ g dN` is almost surely infinite. No measurability of `g` is needed, as both
integrals are lower Lebesgue integrals. -/
theorem IsPoissonRandomMeasure.ae_lintegral_eq_top (h : IsPoissonRandomMeasure P N Λ)
    {g : X → ℝ≥0∞} (hinf : ∫⁻ x, min (g x) 1 ∂Λ = ∞) :
    ∀ᵐ ω ∂P, ∫⁻ x, g x ∂N ω = ∞ := by
  obtain ⟨g', hg', hle, heq⟩ := exists_measurable_le_lintegral_eq Λ fun x => min (g x) 1
  have hmin : (fun x => min (g' x) 1) = g' :=
    funext fun x => min_eq_left ((hle x).trans (min_le_right _ _))
  have hinf' : ∫⁻ x, min (g' x) 1 ∂Λ = ∞ := by rw [hmin, ← heq, hinf]
  filter_upwards [h.ae_lintegral_eq_top_of_measurable hg' hinf'] with ω hω
  rw [← top_le_iff, ← hω]
  exact lintegral_mono fun x => (hle x).trans (min_le_left _ _)

variable {E : Type*} [SeminormedAddGroup E]

/-- **Integrability dichotomy.** For a Poisson random measure `N` with intensity `Λ` and an
almost everywhere strongly measurable `f`, if `∫ min (‖f‖, 1) dΛ < ∞`, then `f` is almost surely
integrable against `N`, and if `∫ min (‖f‖, 1) dΛ = ∞`, then almost surely it is not. -/
theorem IsPoissonRandomMeasure.integrable_dichotomy (h : IsPoissonRandomMeasure P N Λ)
    {f : X → E} (hf : AEStronglyMeasurable f Λ) :
    (∫⁻ x, min ‖f x‖ₑ 1 ∂Λ < ∞ → ∀ᵐ ω ∂P, Integrable f (N ω)) ∧
      (∫⁻ x, min ‖f x‖ₑ 1 ∂Λ = ∞ → ∀ᵐ ω ∂P, ¬ Integrable f (N ω)) := by
  -- `f` is almost everywhere strongly measurable for `N ω`, almost surely
  have hf' : AEStronglyMeasurable f (P.bind N) := by
    rwa [← Measure.intensity_def, h.intensity_eq]
  have hint : ∀ᵐ ω ∂P, Integrable f (N ω) ↔ ∫⁻ x, ‖f x‖ₑ ∂N ω < ∞ := by
    filter_upwards [Measure.ae_aestronglyMeasurable_bind h.measurable.aemeasurable hf'] with ω hω
    rw [Integrable, and_iff_right hω, hasFiniteIntegral_iff_eNorm]
  refine ⟨fun hfin => ?_, fun hinf => ?_⟩
  · have hm : AEMeasurable (fun x => ‖f x‖₊) Λ := by
      simpa only [toNNReal_eNorm] using hf.eNorm.ennreal_toNNReal
    simp only [eNorm_eq_nnNorm] at hfin hint
    filter_upwards [hint, h.ae_lintegral_lt_top hm hfin] with ω hω hlt
    exact hω.mpr hlt
  · filter_upwards [hint, h.ae_lintegral_eq_top hinf] with ω hω htop
    rw [hω, htop]
    exact lt_irrefl _

/-- For a fixed measurable set `S` of finite intensity and a function `f` that is almost
everywhere strongly measurable on `S`, almost surely `f` is integrable on `S` against the Poisson
random measure. The null set depends on `S`. -/
theorem IsPoissonRandomMeasure.ae_integrableOn (h : IsPoissonRandomMeasure P N Λ) {f : X → E}
    {S : Set X} (hf : AEStronglyMeasurable f (Λ.restrict S)) (hS : MeasurableSet S)
    (hΛ : Λ S < ∞) :
    ∀ᵐ ω ∂P, IntegrableOn f S (N ω) := by
  -- The truncated integrand `min (‖f‖ 1_S, 1)` is at most `1_S`.
  have hfin : ∫⁻ x, min ‖S.indicator f x‖ₑ 1 ∂Λ < ∞ :=
    calc _ ≤ ∫⁻ x, S.indicator 1 x ∂Λ :=
          lintegral_mono fun x ↦ by by_cases hx : x ∈ S <;> simp [hx]
      _ = Λ S := lintegral_indicator_one hS
      _ < ∞ := hΛ
  filter_upwards [(h.integrable_dichotomy
    ((aestronglyMeasurable_indicator_iff hS).2 hf)).1 hfin] with ω hω
  exact (integrable_indicator_iff hS).1 hω

/-- For a Poisson random measure of intensity `ds ⊗ ν` on `ℝ≥0 × M` and a function `f` of the marks
with `∫_B min (‖f‖, 1) dν < ∞`, almost surely `f` is integrable on every window `(0, t] × B`. -/
theorem IsPoissonRandomMeasure.ae_forall_integrableOn_Ioc_prod_of_lintegral_lt_top {M : Type*}
    [MeasurableSpace M] {N : Ω → Measure (ℝ≥0 × M)} {ν : Measure M} [SFinite ν]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν)) {B : Set M} (hB : MeasurableSet B)
    {f : M → E} (hf : AEStronglyMeasurable f (ν.restrict B))
    (hν : ∫⁻ z in B, min ‖f z‖ₑ 1 ∂ν < ∞) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntegrableOn (fun p : ℝ≥0 × M ↦ f p.2) (Set.Ioc 0 t ×ˢ B) (N ω) := by
  have hT (T : ℕ) : ∀ᵐ ω ∂P,
      IntegrableOn (fun p : ℝ≥0 × M ↦ f p.2) (Set.Ioc 0 (T : ℝ≥0) ×ˢ B) (N ω) := by
    have hNT := hN.restrict (measurableSet_Ioc.prod hB : MeasurableSet (Set.Ioc 0 (T : ℝ≥0) ×ˢ B))
    rw [← Measure.prod_restrict] at hNT
    refine (hNT.integrable_dichotomy hf.comp_snd).1 ?_
    rw [lintegral_prod _ (hf.comp_snd.eNorm.min aemeasurable_const)]
    simp only [lintegral_const, Measure.restrict_apply_univ, nnvolume_Ioc]
    exact ENNReal.mul_lt_top hν ENNReal.coe_lt_top
  filter_upwards [ae_all_iff.2 hT] with ω hω t
  obtain ⟨T, hT⟩ := exists_nat_ge t
  exact (hω T).mono_set (Set.prod_mono (Set.Ioc_subset_Ioc_right hT) subset_rfl)

/-- For a Poisson random measure of intensity `ds ⊗ ν` on `ℝ≥0 × M` and a measurable set `B` of
marks with `ν B < ∞`, almost surely a function `f` of the marks is integrable on every window
`(0, t] × B`. -/
theorem IsPoissonRandomMeasure.ae_forall_integrableOn_Ioc_prod {M : Type*} [MeasurableSpace M]
    {N : Ω → Measure (ℝ≥0 × M)} {ν : Measure M} [SFinite ν]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν)) {B : Set M} {f : M → E}
    (hf : AEStronglyMeasurable f (ν.restrict B)) (hB : MeasurableSet B) (hν : ν B < ∞) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntegrableOn (fun p : ℝ≥0 × M ↦ f p.2) (Set.Ioc 0 t ×ˢ B) (N ω) :=
  hN.ae_forall_integrableOn_Ioc_prod_of_lintegral_lt_top hB hf
    ((setLIntegral_mono' hB fun _ _ ↦ min_le_right _ _).trans_lt (by simpa using hν))

end TauCeti.Probability
