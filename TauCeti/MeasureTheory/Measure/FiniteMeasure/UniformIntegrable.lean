/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.Lebesgue.Truncation

/-!
# Integrals of unbounded functions along weakly convergent finite measures

Weak convergence `μᵢ ⇀ μ` of finite measures is defined by convergence of the integrals of
bounded continuous functions. For an *unbounded* continuous function `g : Ω → ℝ≥0` the integrals
`∫⁻ g ∂μᵢ` need not converge to `∫⁻ g ∂μ`: mass escaping to the region where `g` is large can
carry a non-vanishing share of the integral. This file proves that this is the only obstruction.
The integrals converge exactly when the tails of `g` are *uniformly integrable along the family*:
for every `ε > 0` there is a level `R` such that eventually `∫⁻ x in {x | R ≤ g x}, g x ∂μᵢ ≤ ε`.

This is the measure-theoretic core of the characterization of convergence in the `p`-Wasserstein
distance by weak convergence together with convergence of `p`-moments, where `g` is the `p`-th
power of the distance to a basepoint. Everything is stated for finite measures; probability
measures are the special case reached through `MeasureTheory.ProbabilityMeasure.toFiniteMeasure`.

Both directions compare `g` with its truncations `min g R`, which are bounded continuous and hence
have converging integrals, and use that `g - R` and the tail `g` on `{x | 2 R ≤ g x}` control
each other. No metric structure on `Ω` and no finiteness of `∫⁻ g ∂μ` is needed for the
sufficiency of the tail condition; the necessity needs `∫⁻ g ∂μ ≠ ∞`.

## Main statements

* `TauCeti.tendsto_lintegral_of_forall_exists_setLIntegral_le` — uniformly integrable tails along a
  weakly convergent family give convergence of the integrals;
* `TauCeti.tendsto_lintegral_of_rpow_bound` — an eventual uniform bound on `∫⁻ g ^ p` for some
  `p > 1`, such as a second-moment bound, gives convergence of the integrals;
* `TauCeti.tendsto_eLpNorm_of_bound` — an eventual uniform bound on a moment of order `q > p`
  of a continuous function gives convergence of its `Lᵖ` seminorms;
  `MeasureTheory.TendstoInDistribution.tendsto_eLpNorm_comp_of_bound` is the same
  statement for a continuous function of random variables converging in distribution;
* `TauCeti.tendsto_lintegral_ofReal_exp_mul_of_bound` — on `ℝ`, an eventual uniform bound on the
  exponential moments `∫⁻ e^{2 t x}` gives convergence of the exponential moments `∫⁻ e^{t x}`;
* `TauCeti.tendsto_integral_of_rpow_bound` — the same for the integrals of a continuous real
  function `f` under an eventual uniform bound on `∫⁻ ‖f‖ₑ ^ p`;
* `TauCeti.exists_setLIntegral_le_of_tendsto_lintegral` — conversely, convergence of the
  integrals to a finite limit gives uniformly integrable tails;
* `TauCeti.tendsto_lintegral_iff_forall_exists_setLIntegral_le` — the resulting equivalence.

## References

* P. Billingsley, *Convergence of Probability Measures*, 2nd edition, Wiley 1999, Theorems 3.5
  and 3.6, stated there for real random variables converging in distribution.
* C. Villani, *Optimal Transport: Old and New*, Grundlehren 338, Springer 2009, Definition 6.8,
  where this tail condition defines weak convergence in `P_p`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
  {g : Ω → ℝ≥0} {γ : Type*} {L : Filter γ} {μs : γ → FiniteMeasure Ω} {μ : FiniteMeasure Ω}

/-- The truncations `min g R` of a continuous function are bounded continuous, so their integrals
converge along a weakly convergent family. -/
private theorem tendsto_lintegral_min (hg : Continuous g) (h : Tendsto μs L (𝓝 μ)) (R : ℝ≥0) :
    Tendsto (fun i ↦ ∫⁻ x, min (g x : ℝ≥0∞) R ∂(μs i : Measure Ω)) L
      (𝓝 (∫⁻ x, min (g x : ℝ≥0∞) R ∂(μ : Measure Ω))) := by
  let f : BoundedContinuousFunction Ω ℝ≥0 := BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ min (g x) R, hg.min continuous_const⟩ R fun x y ↦ by
      rw [NNReal.dist_eq]
      exact abs_sub_le_of_nonneg_of_le (by positivity) (by exact_mod_cast min_le_right _ _)
        (by positivity) (by exact_mod_cast min_le_right _ _)
  simpa [f, ENNReal.coe_min] using FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.1 h f

/-- The lower half of the convergence holds with no tail condition: along a weakly convergent
family the integral of a continuous function can only drop in the limit. -/
private theorem eventually_lt_lintegral (hg : Continuous g) (h : Tendsto μs L (𝓝 μ))
    {a : ℝ≥0∞} (ha : a < ∫⁻ x, g x ∂(μ : Measure Ω)) :
    ∀ᶠ i in L, a < ∫⁻ x, g x ∂(μs i : Measure Ω) := by
  obtain ⟨R, hR⟩ := (tendsto_lintegral_min_atTop.eventually (lt_mem_nhds ha)).exists
  filter_upwards [(tendsto_lintegral_min hg h R).eventually (lt_mem_nhds hR)] with i hi
  exact hi.trans_le (lintegral_mono fun x ↦ min_le_left _ _)

/-- **Uniformly integrable tails give convergence of integrals.** Along a weakly convergent family
of finite measures, the integrals of a continuous function `g : Ω → ℝ≥0` converge as soon as
its tails are uniformly small: for every `ε > 0` there is a level `R` beyond which eventually the
integral of `g` is at most `ε`. -/
theorem tendsto_lintegral_of_forall_exists_setLIntegral_le (hg : Continuous g)
    (h : Tendsto μs L (𝓝 μ))
    (htail : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0,
      ∀ᶠ i in L, ∫⁻ x in {x | R ≤ g x}, g x ∂(μs i : Measure Ω) ≤ ε) :
    Tendsto (fun i ↦ ∫⁻ x, g x ∂(μs i : Measure Ω)) L (𝓝 (∫⁻ x, g x ∂(μ : Measure Ω))) := by
  refine tendsto_order.2 ⟨fun a ha ↦ eventually_lt_lintegral hg h ha, fun a ha ↦ ?_⟩
  obtain ⟨b, hb, hba⟩ := exists_between ha
  obtain ⟨r, hr, hbr⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 hba
  obtain ⟨R, hR⟩ := htail r (by exact_mod_cast hr)
  have hmin : ∫⁻ x, min (g x : ℝ≥0∞) R ∂(μ : Measure Ω) < b :=
    (lintegral_mono fun x ↦ min_le_left _ _).trans_lt hb
  filter_upwards [(tendsto_lintegral_min hg h R).eventually (gt_mem_nhds hmin), hR] with i hi hRi
  calc ∫⁻ x, g x ∂(μs i : Measure Ω)
      ≤ ∫⁻ x, min (g x : ℝ≥0∞) R + {x | R ≤ g x}.indicator (fun x ↦ (g x : ℝ≥0∞)) x
          ∂(μs i : Measure Ω) := by
        refine lintegral_mono fun x ↦ ?_
        by_cases hx : R ≤ g x
        · simp [hx]
        · simp [hx, ENNReal.coe_le_coe.2 (le_of_not_ge hx)]
    _ = ∫⁻ x, min (g x : ℝ≥0∞) R ∂(μs i : Measure Ω) +
          ∫⁻ x in {x | R ≤ g x}, g x ∂(μs i : Measure Ω) := by
        rw [lintegral_add_left (hg.measurable.coe_nnreal_ennreal.min measurable_const),
          lintegral_indicator (measurableSet_le measurable_const hg.measurable)]
    _ < b + r :=
        ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.coe_ne_top hRi) hi hRi
    _ < a := hbr

/-- **Convergence of integrals gives uniformly integrable tails.** If a continuous function
`g : Ω → ℝ≥0` has finite integral against the limit of a weakly convergent family of finite
measures, and its integrals converge along the family, then its tails are uniformly small: for
every `ε > 0` there is a level `R` beyond which eventually the integral of `g` is at most `ε`. -/
theorem exists_setLIntegral_le_of_tendsto_lintegral (hg : Continuous g) (h : Tendsto μs L (𝓝 μ))
    (hμ : ∫⁻ x, g x ∂(μ : Measure Ω) ≠ ∞)
    (hlim : Tendsto (fun i ↦ ∫⁻ x, g x ∂(μs i : Measure Ω)) L (𝓝 (∫⁻ x, g x ∂(μ : Measure Ω))))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ R : ℝ≥0, ∀ᶠ i in L, ∫⁻ x in {x | R ≤ g x}, g x ∂(μs i : Measure Ω) ≤ ε := by
  -- Against the limit, the excess integral vanishes as the level grows. Along the family, it is
  -- the difference of the integral of `g` and of its truncation, so it converges.
  obtain ⟨R, hR⟩ := ((tendsto_lintegral_tsub_atTop hμ).eventually
    (gt_mem_nhds (ENNReal.half_pos hε.ne'))).exists
  have hsub (ν : FiniteMeasure Ω) (R : ℝ≥0) :
      ∫⁻ x, g x ∂(ν : Measure Ω) - ∫⁻ x, min (g x : ℝ≥0∞) R ∂(ν : Measure Ω) =
        ∫⁻ x, (g x : ℝ≥0∞) - R ∂(ν : Measure Ω) := by
    rw [← lintegral_sub (hg.measurable.coe_nnreal_ennreal.min measurable_const)
      (ne_top_of_le_ne_top (lintegral_const_lt_top ENNReal.coe_ne_top).ne
        (lintegral_mono fun x ↦ min_le_right _ _)) (.of_forall fun x ↦ min_le_left _ _)]
    simp_rw [tsub_min]
  have hexc_i : Tendsto (fun i ↦ ∫⁻ x, (g x : ℝ≥0∞) - R ∂(μs i : Measure Ω)) L
      (𝓝 (∫⁻ x, (g x : ℝ≥0∞) - R ∂(μ : Measure Ω))) := by
    simpa only [hsub] using ENNReal.Tendsto.sub hlim (tendsto_lintegral_min hg h R) (Or.inl hμ)
  refine ⟨2 * R, ?_⟩
  filter_upwards [hexc_i.eventually (gt_mem_nhds hR)] with i hi
  -- Beyond the level `2 R`, the function is at most twice its excess over `R`.
  calc ∫⁻ x in {x | 2 * R ≤ g x}, g x ∂(μs i : Measure Ω)
      = ∫⁻ x, {x | 2 * R ≤ g x}.indicator (fun x ↦ (g x : ℝ≥0∞)) x ∂(μs i : Measure Ω) :=
        (lintegral_indicator (measurableSet_le measurable_const hg.measurable) _).symm
    _ ≤ ∫⁻ x, 2 * ((g x : ℝ≥0∞) - R) ∂(μs i : Measure Ω) := by
        refine lintegral_mono fun x ↦ ?_
        by_cases hx : 2 * R ≤ g x
        · simp only [mem_ofPred_eq, hx, indicator_of_mem]
          rw [ENNReal.mul_sub fun _ _ ↦ ENNReal.ofNat_ne_top, two_mul (g x : ℝ≥0∞)]
          refine ENNReal.le_sub_of_add_le_left (by finiteness) ?_
          gcongr
          simpa using ENNReal.coe_le_coe.2 hx
        · simp [hx]
    _ = 2 * ∫⁻ x, (g x : ℝ≥0∞) - R ∂(μs i : Measure Ω) :=
        lintegral_const_mul _ (hg.measurable.coe_nnreal_ennreal.sub measurable_const)
    _ ≤ 2 * (ε / 2) := by gcongr
    _ = ε := ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- **Convergence of integrals of an unbounded function along weak convergence.** Along a weakly
convergent family of finite measures, the integrals of a continuous function `g : Ω → ℝ≥0`
with finite integral against the limit converge to that integral exactly when the tails of `g` are
uniformly small along the family. -/
theorem tendsto_lintegral_iff_forall_exists_setLIntegral_le (hg : Continuous g)
    (h : Tendsto μs L (𝓝 μ)) (hμ : ∫⁻ x, g x ∂(μ : Measure Ω) ≠ ∞) :
    Tendsto (fun i ↦ ∫⁻ x, g x ∂(μs i : Measure Ω)) L (𝓝 (∫⁻ x, g x ∂(μ : Measure Ω))) ↔
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0,
        ∀ᶠ i in L, ∫⁻ x in {x | R ≤ g x}, g x ∂(μs i : Measure Ω) ≤ ε :=
  ⟨fun hlim _ hε ↦ exists_setLIntegral_le_of_tendsto_lintegral hg h hμ hlim hε,
    tendsto_lintegral_of_forall_exists_setLIntegral_le hg h⟩

/-- A uniform bound on `∫⁻ g ^ p` for some `p > 1`, such as a second-moment bound, gives
convergence of the integrals of a continuous nonnegative function `g` along weakly convergent
finite measures: on `{x | R ≤ g x}` the integrand `g` is at most `g ^ p / R ^ (p - 1)`. -/
theorem tendsto_lintegral_of_rpow_bound (hg : Continuous g)
    (h : Tendsto μs L (𝓝 μ)) {p : ℝ} (hp : 1 < p) {C : ℝ≥0}
    (hC : ∀ᶠ i in L, ∫⁻ x, (g x : ℝ≥0∞) ^ p ∂(μs i : Measure Ω) ≤ C) :
    Tendsto (fun i ↦ ∫⁻ x, g x ∂(μs i : Measure Ω)) L
      (𝓝 (∫⁻ x, g x ∂(μ : Measure Ω))) := by
  apply tendsto_lintegral_of_forall_exists_setLIntegral_le hg h
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  have hp₁ : 0 < p - 1 := sub_pos.2 hp
  let R : ℝ≥0 := max ((C / δ) ^ (p - 1)⁻¹) 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hCR : (R ^ (p - 1))⁻¹ * C ≤ δ := by
    rw [inv_mul_eq_div, div_le_iff₀ (NNReal.rpow_pos hR)]
    calc C ≤ C / δ * δ := (div_mul_cancel₀ C (by exact_mod_cast hδ.ne')).ge
         _ = ((C / δ) ^ (p - 1)⁻¹) ^ (p - 1) * δ := by rw [NNReal.rpow_inv_rpow hp₁.ne']
         _ ≤ δ * R ^ (p - 1) := by rw [mul_comm δ]; gcongr; exact le_max_left _ _
  refine ⟨R, ?_⟩
  filter_upwards [hC] with i hi
  calc
    ∫⁻ x in {x | R ≤ g x}, g x ∂(μs i : Measure Ω)
        ≤ ∫⁻ x in {x | R ≤ g x}, ((R ^ (p - 1))⁻¹ : ℝ≥0) * (g x : ℝ≥0∞) ^ p
            ∂(μs i : Measure Ω) := by
      apply setLIntegral_mono' (measurableSet_le measurable_const hg.measurable)
      intro x hx
      have hx' : g x ≤ (R ^ (p - 1))⁻¹ * g x ^ p := by
        rw [inv_mul_eq_div, le_div_iff₀ (NNReal.rpow_pos hR)]
        calc g x * R ^ (p - 1) ≤ g x * g x ^ (p - 1) :=
              mul_le_mul_right (NNReal.rpow_le_rpow hx hp₁.le) _
          _ = g x ^ p := by
              rw [← NNReal.rpow_one_add' (by linarith : (0 : ℝ) < 1 + (p - 1)).ne',
                add_sub_cancel]
      simpa only [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (zero_le_one.trans hp.le)] using
        (ENNReal.coe_le_coe.mpr hx')
    _ = ((R ^ (p - 1))⁻¹ : ℝ≥0) * ∫⁻ x in {x | R ≤ g x}, (g x : ℝ≥0∞) ^ p
        ∂(μs i : Measure Ω) := by
      rw [lintegral_const_mul _ (hg.measurable.coe_nnreal_ennreal.pow_const p)]
    _ ≤ ((R ^ (p - 1))⁻¹ : ℝ≥0) * C := by
      gcongr
      exact (setLIntegral_le_lintegral _ _).trans hi
    _ ≤ (δ : ℝ≥0∞) := by
      simpa only [ENNReal.coe_mul] using (ENNReal.coe_le_coe.mpr hCR)
    _ ≤ ε := hδε.le

/-- Along weakly convergent finite measures, an eventual uniform bound on a moment of order `q > p`
of a continuous function gives convergence of its `Lᵖ` seminorms, for `0 < p`. -/
theorem tendsto_eLpNorm_of_bound {E : Type*} [SeminormedAddCommGroup E]
    [SecondCountableTopologyEither Ω E] {G : Ω → E}
    (hG : Continuous G) (h : Tendsto μs L (𝓝 μ)) {p q : ℝ} (hp : 0 < p) (hpq : p < q) {M : ℝ≥0}
    (hM : ∀ᶠ i in L, eLpNorm G (.ofReal q) (μs i : Measure Ω) ≤ M) :
    Tendsto (fun i ↦ eLpNorm G (.ofReal p) (μs i : Measure Ω)) L
      (𝓝 (eLpNorm G (.ofReal p) (μ : Measure Ω))) := by
  let g : Ω → ℝ≥0 := fun v ↦ ‖G v‖₊ ^ p
  have hg : Continuous g := (NNReal.continuous_rpow_const hp.le).comp hG.nnNorm
  have hgp (v : Ω) : (g v : ℝ≥0∞) = ‖G v‖ₑ ^ p := by
    rw [ENNReal.coe_rpow_of_nonneg _ hp.le, ← eNorm_eq_nnNorm]
  have hlint (ν : Measure Ω) {q : ℝ} (hq : 0 < q) :
      ∫⁻ v, ‖G v‖ₑ ^ q ∂ν = eLpNorm G (.ofReal q) ν ^ q := by
    simpa only [ENNReal.toReal_ofReal hq.le] using lintegral_rpow_enorm_eq_eLpNorm_rpow
      (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top hG.aestronglyMeasurable (μ := ν)
  have key := tendsto_lintegral_of_rpow_bound hg h ((lt_div_iff₀ hp).2 (by simpa using hpq))
    (C := M ^ q)
    (hM.mono fun i hi ↦ by
      simp_rw [hgp, ← ENNReal.rpow_mul, mul_div_cancel₀ _ hp.ne']
      rw [hlint _ (hp.trans hpq), ENNReal.coe_rpow_of_nonneg _ (hp.trans hpq).le]
      exact ENNReal.rpow_le_rpow hi (hp.trans hpq).le)
  have hconv : Tendsto (fun i ↦ eLpNorm G (.ofReal p) (μs i : Measure Ω) ^ p) L
      (𝓝 (∫⁻ v, ‖G v‖ₑ ^ p ∂(μ : Measure Ω))) := by
    simpa only [hgp, hlint _ hp] using key
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp).ne'
    ENNReal.ofReal_ne_top hG.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le, one_div]
  refine ((ENNReal.continuous_rpow_const (y := p⁻¹)).tendsto _ |>.comp hconv).congr fun i ↦ ?_
  exact ENNReal.rpow_rpow_inv hp.ne' _

/-- Along random variables `X i` converging in distribution to `Z`, an eventual uniform bound on
a moment of order `q > p` of `G ∘ X i`, for a continuous `G`, gives convergence of the `Lᵖ`
seminorms of `G ∘ X i` to that of `G ∘ Z`, for `0 < p`. -/
theorem _root_.MeasureTheory.TendstoInDistribution.tendsto_eLpNorm_comp_of_bound
    {ι Ω' E : Type*} {S : ι → Type*} {mS : ∀ i, MeasurableSpace (S i)} {P : ∀ i, Measure (S i)}
    [∀ i, IsProbabilityMeasure (P i)] {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {l : Filter ι} {X : ∀ i, S i → Ω} {Z : Ω' → Ω}
    (h : TendstoInDistribution X l Z P P') [SeminormedAddCommGroup E]
    [SecondCountableTopologyEither Ω E] {G : Ω → E} (hG : Continuous G)
    {p q : ℝ} (hp : 0 < p) (hpq : p < q) {M : ℝ≥0}
    (hM : ∀ᶠ i in l, eLpNorm (G ∘ X i) (.ofReal q) (P i) ≤ M) :
    Tendsto (fun i ↦ eLpNorm (G ∘ X i) (.ofReal p) (P i)) l
      (𝓝 (eLpNorm (G ∘ Z) (.ofReal p) P')) := by
  have hlim := tendsto_eLpNorm_of_bound hG
    ((ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds _).1 h.tendsto)
    hp hpq (M := M)
    (hM.mono fun i hi ↦ by
      rwa [Function.comp_apply, ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
        Measure.coe_toProbabilityMeasure,
        eLpNorm_map_measure hG.aestronglyMeasurable (h.forall_aemeasurable i)])
  simpa only [Function.comp_apply, ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    Measure.coe_toProbabilityMeasure, eLpNorm_map_measure hG.aestronglyMeasurable
      (h.forall_aemeasurable _), eLpNorm_map_measure hG.aestronglyMeasurable h.aemeasurable_limit]
    using hlim

/-- **Convergence of exponential moments.** Along weakly convergent finite measures on `ℝ`, an
eventual uniform bound on the exponential moments `∫⁻ e^{2 t x} dμᵢ` gives convergence of the
exponential moments `∫⁻ e^{t x} dμᵢ → ∫⁻ e^{t x} dμ`. This is
`TauCeti.tendsto_lintegral_of_rpow_bound` with exponent `2`. -/
theorem tendsto_lintegral_ofReal_exp_mul_of_bound {ρs : γ → FiniteMeasure ℝ}
    {ρ : FiniteMeasure ℝ} (h : Tendsto ρs L (𝓝 ρ)) {t : ℝ} {C : ℝ≥0}
    (hC : ∀ᶠ i in L, ∫⁻ x, ENNReal.ofReal (Real.exp (2 * t * x)) ∂(ρs i : Measure ℝ) ≤ C) :
    Tendsto (fun i ↦ ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(ρs i : Measure ℝ)) L
      (𝓝 (∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(ρ : Measure ℝ))) := by
  have hsq (x : ℝ) : ((Real.exp (t * x)).toNNReal : ℝ≥0∞) ^ (2 : ℝ) =
      ENNReal.ofReal (Real.exp (2 * t * x)) := by
    rw [ENNReal.coe_nnreal_eq, Real.coe_toNNReal _ (Real.exp_pos _).le, ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul]
    congr 2
    push_cast
    ring
  exact tendsto_lintegral_of_rpow_bound (g := fun x ↦ (Real.exp (t * x)).toNNReal) (by fun_prop) h
    one_lt_two (by simpa only [hsq] using hC)

/-- **Integrals of a real function under a uniform moment bound.** If a continuous
`f : Ω → ℝ` satisfies an eventual uniform bound `∫⁻ ‖f‖ₑ ^ p ∂μᵢ ≤ C` for some `p > 1`, then
its integrals converge along weakly convergent finite measures: `∫ f ∂μᵢ → ∫ f ∂μ`. This is
`TauCeti.tendsto_lintegral_of_rpow_bound` applied to the positive and negative parts of `f`. -/
theorem tendsto_integral_of_rpow_bound {f : Ω → ℝ} (hf : Continuous f) (h : Tendsto μs L (𝓝 μ))
    {p : ℝ} (hp : 1 < p) {C : ℝ≥0}
    (hC : ∀ᶠ i in L, ∫⁻ x, ‖f x‖ₑ ^ p ∂(μs i : Measure Ω) ≤ C) :
    Tendsto (fun i ↦ ∫ x, f x ∂(μs i : Measure Ω)) L (𝓝 (∫ x, f x ∂(μ : Measure Ω))) := by
  rcases L.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hp₀ : 0 ≤ p := zero_le_one.trans hp.le
  -- A finite `p`-th moment makes `f` integrable against a finite measure.
  have hint {ρ : Measure Ω} [IsFiniteMeasure ρ] (hρ : ∫⁻ x, ‖f x‖ₑ ^ p ∂ρ ≤ C) :
      Integrable f ρ := by
    refine MemLp.integrable (q := ENNReal.ofReal p) (by simpa using hp.le) ?_
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top
      (by simpa using zero_lt_one.trans hp) ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp₀]
    exact hρ.trans_lt ENNReal.coe_lt_top
  -- The limit inherits the bound: the integrals of `‖f‖ₑ ^ p` can only drop in the limit.
  have hcoe (x : Ω) : ((‖f x‖₊ ^ p : ℝ≥0) : ℝ≥0∞) = ‖f x‖ₑ ^ p := by
    rw [ENNReal.coe_rpow_of_nonneg _ hp₀, eNorm_eq_nnNorm]
  have hμ : ∫⁻ x, ‖f x‖ₑ ^ p ∂(μ : Measure Ω) ≤ C := by
    by_contra! hlt
    obtain ⟨i, hi, hiC⟩ := ((eventually_lt_lintegral (g := fun x ↦ ‖f x‖₊ ^ p)
      ((NNReal.continuous_rpow_const hp₀).comp hf.nnNorm) h
      (by simpa only [hcoe] using hlt)).and hC).exists
    simp only [hcoe] at hi
    exact (hi.trans_le hiC).false
  -- The positive and negative parts are dominated by `|f|`, so their integrals converge.
  have hpart {g : Ω → ℝ} (hg : Continuous g) (hgf : ∀ x, g x ≤ |f x|) :
      Tendsto (fun i ↦ ∫⁻ x, ENNReal.ofReal (g x) ∂(μs i : Measure Ω)) L
        (𝓝 (∫⁻ x, ENNReal.ofReal (g x) ∂(μ : Measure Ω))) := by
    refine tendsto_lintegral_of_rpow_bound (g := fun x ↦ (g x).toNNReal)
      (continuous_real_toNNReal.comp hg) h hp
      (hC.mono fun i hi ↦ (lintegral_mono fun x ↦ ?_).trans hi)
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hgf x)) hp₀
  have hμi := hint hμ
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hμi]
  refine (((ENNReal.tendsto_toReal hμi.lintegral_lt_top.ne).comp
    (hpart hf fun x ↦ le_abs_self _)).sub ((ENNReal.tendsto_toReal hμi.neg.lintegral_lt_top.ne).comp
    (hpart hf.neg fun x ↦ neg_le_abs _))).congr' ?_
  filter_upwards [hC] with i hi
  exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hint hi)).symm

end TauCeti
