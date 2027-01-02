/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.Lebesgue.Truncation
import TauCeti.MeasureTheory.Integral.TruncatedMoment
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral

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
* `TauCeti.tendsto_lintegral_ofReal_exp_mul_of_bound` — on `ℝ`, an eventual uniform bound on the
  exponential moments `∫⁻ e^{2 t x}` gives convergence of the exponential moments `∫⁻ e^{t x}`;
* `TauCeti.tendsto_integral_of_forall_exists_lintegral_max_abs_sub_le` — convergence for continuous
  real functions `f` when the integrals of `(|f| - R)⁺` are eventually arbitrarily small for a
  suitable threshold `R`.
* `TauCeti.tendsto_integral_of_rpow_bound` — the same for the integrals of a continuous real
  function `f` under an eventual uniform bound on `∫⁻ ‖f‖ₑ ^ p`;
* `Continuous.memLp_of_tendsto_of_rpow_bound` — an eventual uniform bound on `∫⁻ ‖f‖ₑ ^ p` for a
  continuous `f` passes to the weak limit along a nontrivial filter: `f` belongs to `Lᵖ` of the
  limit;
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

/-- **Weak limits inherit bounded moments.** If finite measures `μᵢ → μ` weakly along a nontrivial
filter and `∫⁻ ‖f‖ₑ ^ p ∂μᵢ` is eventually at most `C` for a continuous function `f` with values in
a seminormed group, then `f` belongs to `Lᵖ(μ)`. The content is in the case `p > 0`: the exponent
`ENNReal.ofReal p` is `0` for `p ≤ 0`, and every continuous function belongs to `L⁰(μ)` as `μ` is
finite. -/
theorem _root_.Continuous.memLp_of_tendsto_of_rpow_bound [L.NeBot] {E : Type*}
    [SeminormedAddCommGroup E] [SecondCountableTopologyEither Ω E] {f : Ω → E} (hf : Continuous f)
    (h : Tendsto μs L (𝓝 μ)) {p : ℝ} {C : ℝ≥0}
    (hC : ∀ᶠ i in L, ∫⁻ x, ‖f x‖ₑ ^ p ∂(μs i : Measure Ω) ≤ C) :
    MemLp f (.ofReal p) (μ : Measure Ω) := by
  rcases le_or_gt p 0 with hp | hp
  · rw [ENNReal.ofReal_of_nonpos hp, memLp_zero_iff]
    exact ⟨hf.aestronglyMeasurable, measure_lt_top _ _⟩
  -- The bound passes to the limit on `ℝ≥0`, for the images of the measures under `x ↦ ‖f x‖₊`.
  have hφ : Continuous fun t : ℝ≥0 ↦ (t : ℝ≥0∞) ^ p :=
    ENNReal.continuous_rpow_const.comp ENNReal.continuous_coe
  have hmap (ρ : FiniteMeasure Ω) : ∫⁻ t : ℝ≥0, (t : ℝ≥0∞) ^ p ∂(ρ.map (‖f ·‖₊) : Measure ℝ≥0) =
      ∫⁻ x, ‖f x‖ₑ ^ p ∂(ρ : Measure Ω) := by
    simp only [FiniteMeasure.toMeasure_map, lintegral_map hφ.measurable hf.nnNorm.measurable,
      eNorm_eq_nnNorm]
  have hμ := lintegral_le_of_tendsto_finiteMeasure hφ.lowerSemicontinuous
    (FiniteMeasure.tendsto_map_of_tendsto_of_continuous μs μ h hf.nnNorm)
    (hC.mono fun i hi ↦ (hmap (μs i)).trans_le hi)
  exact hf.aestronglyMeasurable.memLp_ofReal_of_lintegral_rpow_eNorm_lt_top hp.le
    ((hmap μ).symm.trans_le hμ |>.trans_lt ENNReal.coe_lt_top)

omit [OpensMeasurableSpace Ω] in
private theorem tendsto_integral_of_tendsto_parts {f : Ω → ℝ} (hf : Continuous f)
    (hμi : Integrable f (μ : Measure Ω)) (hint : ∀ᶠ i in L, Integrable f (μs i : Measure Ω))
    (hpart : ∀ {g : Ω → ℝ}, Continuous g → (∀ x, g x ≤ |f x|) →
      Tendsto (fun i ↦ ∫⁻ x, ENNReal.ofReal (g x) ∂(μs i : Measure Ω)) L
        (𝓝 (∫⁻ x, ENNReal.ofReal (g x) ∂(μ : Measure Ω)))) :
    Tendsto (fun i ↦ ∫ x, f x ∂(μs i : Measure Ω)) L (𝓝 (∫ x, f x ∂(μ : Measure Ω))) := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hμi]
  refine (((ENNReal.tendsto_toReal hμi.lintegral_lt_top.ne).comp
    (hpart hf fun x ↦ le_abs_self _)).sub ((ENNReal.tendsto_toReal hμi.neg.lintegral_lt_top.ne).comp
    (hpart hf.neg fun x ↦ neg_le_abs _))).congr' ?_
  filter_upwards [hint] with i hi
  exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi).symm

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
  have hp' : 1 ≤ ENNReal.ofReal p := by simpa using hp.le
  have hint {ρ : Measure Ω} [IsFiniteMeasure ρ] (hρ : ∫⁻ x, ‖f x‖ₑ ^ p ∂ρ ≤ C) :
      Integrable f ρ :=
    (hf.aestronglyMeasurable.memLp_ofReal_of_lintegral_rpow_eNorm_lt_top hp₀
      (hρ.trans_lt ENNReal.coe_lt_top)).integrable hp'
  -- The positive and negative parts are dominated by `|f|`, so their integrals converge.
  have hpart {g : Ω → ℝ} (hg : Continuous g) (hgf : ∀ x, g x ≤ |f x|) :
      Tendsto (fun i ↦ ∫⁻ x, ENNReal.ofReal (g x) ∂(μs i : Measure Ω)) L
        (𝓝 (∫⁻ x, ENNReal.ofReal (g x) ∂(μ : Measure Ω))) := by
    refine tendsto_lintegral_of_rpow_bound (g := fun x ↦ (g x).toNNReal)
      (continuous_real_toNNReal.comp hg) h hp
      (hC.mono fun i hi ↦ (lintegral_mono fun x ↦ ?_).trans hi)
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hgf x)) hp₀
  have hμi : Integrable f (μ : Measure Ω) :=
    (hf.memLp_of_tendsto_of_rpow_bound h hC).integrable hp'
  exact tendsto_integral_of_tendsto_parts hf hμi (hC.mono fun _ hi ↦ hint hi) @hpart

/-- For weakly convergent finite measures, the integrals of a continuous real function converge
if the integrals of the excess of its absolute value above a suitable threshold are eventually
arbitrarily small. -/
theorem tendsto_integral_of_forall_exists_lintegral_max_abs_sub_le {f : Ω → ℝ}
    (hf : Continuous f) (h : Tendsto μs L (𝓝 μ))
    (htail : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ,
      ∀ᶠ i in L, ∫⁻ x, ENNReal.ofReal (max (|f x| - R) 0) ∂(μs i : Measure Ω) ≤ ε) :
    Tendsto (fun i ↦ ∫ x, f x ∂(μs i : Measure Ω)) L (𝓝 (∫ x, f x ∂(μ : Measure Ω))) := by
  rcases L.eq_or_neBot with rfl | _
  · exact tendsto_bot
  obtain ⟨R, hR⟩ := htail 1 one_pos
  have hint {ρ : Measure Ω} [IsFiniteMeasure ρ]
      (hρ : ∫⁻ x, ENNReal.ofReal (max (|f x| - R) 0) ∂ρ ≤ 1) : Integrable f ρ := by
    have hi : Integrable (fun x ↦ max (|f x| - R) 0) ρ :=
      (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
        (.of_forall fun _ ↦ le_max_right _ _)).1 (ne_top_of_le_ne_top ENNReal.one_ne_top hρ)
    refine (hi.add (integrable_const R)).mono' hf.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    exact (sub_le_iff_le_add.mp (le_max_left (|f x| - R) 0))
  have hμi : Integrable f (μ : Measure Ω) := by
    apply hint
    by_contra! hlt
    obtain ⟨i, hi, hi'⟩ := (hR.and (eventually_lt_lintegral
      (g := fun x ↦ (max (|f x| - R) 0).toNNReal) (by fun_prop) h hlt)).exists
    exact hi.not_gt hi'
  have hpart {g : Ω → ℝ} (hg : Continuous g) (hgf : ∀ x, g x ≤ |f x|) :
      Tendsto (fun i ↦ ∫⁻ x, ENNReal.ofReal (g x) ∂(μs i : Measure Ω)) L
        (𝓝 (∫⁻ x, ENNReal.ofReal (g x) ∂(μ : Measure Ω))) := by
    refine tendsto_lintegral_of_forall_exists_setLIntegral_le (g := fun x ↦ (g x).toNNReal)
      (continuous_real_toNNReal.comp hg) h fun ε hε ↦ ?_
    obtain ⟨K, hK⟩ := htail (ε / 2) (ENNReal.half_pos hε.ne')
    refine ⟨(2 * K).toNNReal, ?_⟩
    filter_upwards [hK] with i hi
    calc
      _ ≤ ∫⁻ x, 2 * ENNReal.ofReal (max (|f x| - K) 0) ∂(μs i : Measure Ω) := by
        refine le_trans (setLIntegral_mono (by fun_prop) ?_) (setLIntegral_le_lintegral _ _)
        intro x hx
        have hx' := Real.toNNReal_le_toNNReal_iff' |>.mp hx
        rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        rcases hx' with h | h <;> linarith [hgf x, abs_nonneg (f x), le_max_left (|f x| - K) 0]
      _ ≤ ε := by
        rw [lintegral_const_mul _ (by fun_prop)]
        exact (mul_le_mul_right hi 2).trans_eq
          (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top)
  exact tendsto_integral_of_tendsto_parts hf hμi (hR.mono fun _ hi ↦ hint hi) @hpart

open scoped BoundedContinuousFunction in
/-- **Weak convergence of couplings with uniformly small tails.** Let `πᵢ → π` weakly, and let the
integrals of `(|z.1| - K)⁺` and `(|z.2| - K)⁺` under every `πᵢ` be at most the one of `(|y| - K)⁺`
under a measure `ν` with finite first moment. Then `∫ (y - x) g(x) dπᵢ → ∫ (y - x) g(x) dπ`. -/
theorem tendsto_integral_mul_sub_of_lintegral_max_abs_sub_le {ι : Type*} {l : Filter ι}
    {ν : Measure ℝ} (hν : Integrable id ν)
    {πs : ι → ProbabilityMeasure (ℝ × ℝ)} {π : ProbabilityMeasure (ℝ × ℝ)}
    (hlim : Tendsto πs l (𝓝 π))
    (h₁ : ∀ i, ∀ K, 0 ≤ K → ∫⁻ z, ENNReal.ofReal (max (|z.1| - K) 0) ∂(πs i).toMeasure ≤
      ∫⁻ y, ENNReal.ofReal (max (|y| - K) 0) ∂ν)
    (h₂ : ∀ i, ∀ K, 0 ≤ K → ∫⁻ z, ENNReal.ofReal (max (|z.2| - K) 0) ∂(πs i).toMeasure ≤
      ∫⁻ y, ENNReal.ofReal (max (|y| - K) 0) ∂ν) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun i ↦ ∫ z, g z.1 * (z.2 - z.1) ∂(πs i).toMeasure) l
      (𝓝 (∫ z, g z.1 * (z.2 - z.1) ∂π.toMeasure)) := by
  refine tendsto_integral_of_forall_exists_lintegral_max_abs_sub_le
    (f := fun z : ℝ × ℝ ↦ g z.1 * (z.2 - z.1)) (by fun_prop)
    ((ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds l).1 hlim) fun ε hε ↦ ?_
  have h0 := (Integrable.tendsto_integral_max_abs_sub (g := fun x ↦ x) hν).const_mul (2 * ‖g‖)
  rw [mul_zero] at h0
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
  rw [ENNReal.ofReal_zero] at ht
  obtain ⟨K, hKε, hK⟩ := ((ht.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop 0)).exists
  refine ⟨‖g‖ * (K + K), .of_forall fun i ↦ ?_⟩
  let F (x : ℝ) := max (|x| - K) 0
  have hF (x : ℝ) : 0 ≤ F x := le_max_right _ _
  have hm : Measurable F := by unfold F; fun_prop
  have hle (z : ℝ × ℝ) : max (|g z.1 * (z.2 - z.1)| - ‖g‖ * (K + K)) 0 ≤
      ‖g‖ * (F z.1 + F z.2) := by
    refine max_le (sub_le_iff_le_add.2 ?_) (mul_nonneg (norm_nonneg _) (add_nonneg (hF _) (hF _)))
    rw [abs_mul, ← mul_add]
    refine mul_le_mul (g.norm_coe_le_norm _) ((abs_sub _ _).trans ?_) (abs_nonneg _) (norm_nonneg _)
    unfold F
    linarith [le_max_left (|z.1| - K) 0, le_max_left (|z.2| - K) 0]
  have hi := Integrable.max_abs_sub (g := fun x ↦ x) hν hK
  refine (lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hle z)).trans (le_trans ?_ hKε.le)
  simp only [Function.comp_apply, ENNReal.ofReal_mul (norm_nonneg g),
    ENNReal.ofReal_add (hF _) (hF _)]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop)]
  calc
    _ ≤ ENNReal.ofReal ‖g‖ * ((∫⁻ y, ENNReal.ofReal (F y) ∂ν) +
        ∫⁻ y, ENNReal.ofReal (F y) ∂ν) :=
      mul_le_mul_right (add_le_add (h₁ i K hK) (h₂ i K hK)) _
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * ‖g‖), ENNReal.ofReal_mul zero_le_two,
        ENNReal.ofReal_ofNat, ofReal_integral_eq_lintegral_ofReal hi (.of_forall hF)]
      unfold F
      ring

end TauCeti
