/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Isometry
public import TauCeti.Probability.Process.Filtration.Natural
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.BrownianMotion.Integral.Exponential
import TauCeti.Probability.BrownianMotion.Integral.Isonormal
import TauCeti.Probability.BrownianMotion.Integral.Ito.Exponential
import TauCeti.Probability.BrownianMotion.Integral.Ito.Substitution
import TauCeti.Probability.BrownianMotion.Integral.Process
import TauCeti.Probability.BrownianMotion.Predictable
import TauCeti.Probability.BrownianMotion.RightContinuity
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# The Brownian martingale representation theorem

Let `W` be a real Brownian motion with its natural filtration. Every square integrable random
variable `η` known at time `T` is a constant plus a stochastic integral,

`η = E[η] + ∫₀ᵀ H dW` almost surely,

for a predictable square integrable integrand `H`, and `H` is unique up to null sets of
`dt ⊗ P` on `(0, T] × Ω`.

## Main results

* `ProbabilityTheory.IsPreBrownianReal.mem_range_l2Integral_iff`: the stochastic integrals up to
  time `T` are exactly the classes in `L²(P)` with mean zero that are measurable at time `T` up to
  null sets.
* `ProbabilityTheory.IsPreBrownianReal.existsUnique_ae_eq_integral_add_l2Integral`: the
  representation theorem for the terminal `L²` integral, with uniqueness of the integrand.
* `ProbabilityTheory.IsPreBrownianReal.exists_isItoIntegral_ae_eq_integral_add`: the representation
  by an Itô integral of a predictable process that vanishes after `T`.
* `ProbabilityTheory.IsPreBrownianReal.exists_isItoIntegral_ae_eq_of_martingale`: a martingale for
  the natural filtration of `W` which is square integrable at time `T` is on `[0, T]` a constant
  plus an Itô integral.
* `ProbabilityTheory.IsPreBrownianReal.existsUnique_ae_eq_integral_add_l2Integral_of_rightCont`: the
  same representation, with an integrand predictable for the natural filtration itself, when `η` is
  only measurable for the usual augmentation of that filtration at time `T`.

## Implementation notes

The stochastic integrals form a closed subspace of `L²(P)` because the integral is an isometry. Let
`η` be known at time `T`, with mean zero and orthogonal to this subspace, and let
`Z_t = exp (θ W_t - θ² t / 2)`. Since `dZ = θ Z dW`, the variable `1_A (Z_t - Z_s)` is a stochastic
integral for every event `A` known at time `s`, so `E[η M Z_t] = E[η M Z_s]` for every `M` known at
time `s` for which both products are integrable. Applied successively at the times
`t_n > ⋯ > t_1`, this shows
`E[η exp (c_1 W_{t_1} + ⋯ + c_n W_{t_n})] = 0` for all real `c_i`. These exponentials are total
(`ProbabilityTheory.IsPreBrownianReal.ae_eq_zero_of_forall_integral_mul_exp_sum_eq_zero`), so
`η = 0`.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition, Springer,
  1991, §3.4.D.
* D. Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Springer, 2006, §1.1.3.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal InnerProductSpace Topology

namespace TauCeti.Probability.IsFilteredPreBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {η : Ω → ℝ} {T : ℝ≥0}

/-- Let `W` be predictable with almost surely continuous paths, and `Z = exp (θ W - θ² t / 2)`. If a
square integrable `η` is orthogonal to all stochastic integrals up to time `T`, then `η Z_t` and
`η Z_s` have the same conditional expectation given `ℱ s` for `s ≤ t ≤ T`. -/
private theorem condExp_mul_exponentialMartingale (hW : IsFilteredPreBrownianReal ℱ W P)
    (hpred : IsStronglyPredictable ℱ W) (hc : ∀ᵐ ω ∂P, Continuous (W · ω))
    (hη : MemLp η 2 P) (horth : ∀ f, ∫ ω, η ω * hW.l2Integral T f ω ∂P = 0)
    (θ : ℝ) {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) :
    P[η * exponentialMartingale θ W t | ℱ s] =ᵐ[P]
      P[η * exponentialMartingale θ W s | ℱ s] := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hint (u : ℝ≥0) : Integrable (η * exponentialMartingale θ W u) P :=
    hη.integrable_mul (hW.memLp_exponentialMartingale θ u (by simp : (2 : ℝ≥0∞) ≠ ∞))
  have hI := hW.isItoIntegral_exponentialMartingale_sub_one hpred hc θ
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hint s)
    (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun A hA _ ↦ ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable
  rw [setIntegral_condExp (ℱ.le s) (hint t) hA, ← sub_eq_zero,
    ← integral_sub (hint t).integrableOn (hint s).integrableOn,
    ← integral_indicator (ℱ.le s _ hA)]
  -- On `A` the increment of the exponential is an integral over `(s, t]`.
  have hξ : StronglyMeasurable[ℱ s] (A.indicator (1 : Ω → ℝ)) :=
    stronglyMeasurable_one.indicator hA
  have hJ := hI.mul_sub_min hW hst hξ
  have hbd : BrownianIntegrable ℱ P
      (fun u ω ↦ (Ioc s t).indicator (fun _ ↦ A.indicator (1 : Ω → ℝ) ω) u *
        (θ * exponentialMartingale θ W u ω)) := by
    -- The integrand is `θ Z` cut off to the predictable set `(s, t] × A`.
    convert ((hW.toIsPreBrownianReal.brownianIntegrable_exponentialMartingale hpred θ).const_mul
      θ).indicator (measurableSet_predictable_Ioc_prod s t hA) using 3 with u ω
    by_cases hu : u ∈ Ioc s t <;> by_cases hω : ω ∈ A <;> simp [hu, hω]
  rw [← horth ((hbd.memLp_predictableMeasure T).toLp _)]
  refine integral_congr_ae ?_
  filter_upwards [hJ.ae_eq_l2Integral hW hbd T] with ω hω
  rw [← hω, min_eq_left ht, min_eq_left (hst.trans ht)]
  by_cases h : ω ∈ A <;> simp [h, mul_sub]

/-- Let `W` be predictable with almost surely continuous paths, and `Z = exp (θ W - θ² t / 2)`. If a
square integrable `η` is orthogonal to all stochastic integrals up to time `T` and `M` is known at
time `s`, then `E[η M Z_t] = E[η M Z_s]` for `s ≤ t ≤ T`, provided that both products `M Z_t` and
`M Z_s` are square integrable. -/
private theorem integral_mul_mul_exponentialMartingale (hW : IsFilteredPreBrownianReal ℱ W P)
    (hpred : IsStronglyPredictable ℱ W) (hc : ∀ᵐ ω ∂P, Continuous (W · ω))
    (hη : MemLp η 2 P) (horth : ∀ f, ∫ ω, η ω * hW.l2Integral T f ω ∂P = 0)
    (θ : ℝ) {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) {M : Ω → ℝ} (hM : StronglyMeasurable[ℱ s] M)
    (hMt : MemLp (M * exponentialMartingale θ W t) 2 P)
    (hMs : MemLp (M * exponentialMartingale θ W s) 2 P) :
    ∫ ω, η ω * (M ω * exponentialMartingale θ W t ω) ∂P =
      ∫ ω, η ω * (M ω * exponentialMartingale θ W s ω) ∂P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have key (u : ℝ≥0) (hu : MemLp (M * exponentialMartingale θ W u) 2 P) :
      ∫ ω, η ω * (M ω * exponentialMartingale θ W u ω) ∂P =
        ∫ ω, M ω * P[η * exponentialMartingale θ W u | ℱ s] ω ∂P := by
    simpa [mul_left_comm] using (TauCeti.MeasureTheory.integral_bilin_condExp
      (ContinuousLinearMap.mul ℝ ℝ) (ℱ.le s) hM.aestronglyMeasurable
      ((hη.integrable_mul hu).congr (.of_forall fun ω ↦ by simp [mul_left_comm]))
      (hη.integrable_mul (hW.memLp_exponentialMartingale θ u (by simp : (2 : ℝ≥0∞) ≠ ∞)))).symm
  rw [key t hMt, key s hMs]
  refine integral_congr_ae ?_
  filter_upwards [hW.condExp_mul_exponentialMartingale hpred hc hη horth θ hst ht] with ω hω
  rw [hω]

/-- Let `W` be predictable with almost surely continuous paths. If a square integrable `η` has mean
zero and is orthogonal to all stochastic integrals up to time `T`, then `η` is orthogonal to the
exponential of every finite linear combination of values of `W` at times up to `T`. -/
private theorem integral_mul_exp_sum_eq_zero (hW : IsFilteredPreBrownianReal ℱ W P)
    (hpred : IsStronglyPredictable ℱ W) (hc : ∀ᵐ ω ∂P, Continuous (W · ω))
    (hη : MemLp η 2 P) (hη₀ : ∫ ω, η ω ∂P = 0)
    (horth : ∀ f, ∫ ω, η ω * hW.l2Integral T f ω ∂P = 0)
    (I : Finset (Iic T)) (c : Iic T → ℝ) :
    ∫ ω, η ω * exp (∑ i ∈ I, c i * W i ω) ∂P = 0 := by
  have hexp (x θ : ℝ) (u : ℝ≥0) (ω : Ω) :
      exp (x + θ * W u ω) = exp (θ ^ 2 * u / 2) * (exp x * exponentialMartingale θ W u ω) := by
    rw [exponentialMartingale_def, ← exp_add, ← exp_add]
    ring_nf
  -- One more factor, at a time `s` after all times of `I`, is allowed for the induction.
  suffices h : ∀ (c : Iic T → ℝ) (θ : ℝ) (s : Iic T), (∀ i ∈ I, i ≤ s) →
      ∫ ω, η ω * exp (∑ i ∈ I, c i * W i ω + θ * W s ω) ∂P = 0 by
    simpa using h c 0 (I.sup id) fun i hi ↦ Finset.le_sup (f := id) hi
  induction I using Finset.induction_on_max with
  | empty =>
    intro c θ s _
    have h := hW.integral_mul_mul_exponentialMartingale hpred hc hη horth θ zero_le
      s.property (M := 1) stronglyMeasurable_one
      (by simpa using hW.memLp_exponentialMartingale θ _ (by simp : (2 : ℝ≥0∞) ≠ ∞))
      (by simpa using hW.memLp_exponentialMartingale θ _ (by simp : (2 : ℝ≥0∞) ≠ ∞))
    have h₀ : ∫ ω, η ω * ((1 : Ω → ℝ) ω * exponentialMartingale θ W 0 ω) ∂P = ∫ ω, η ω ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
      simp [exponentialMartingale_def, hω]
    rw [h₀, hη₀] at h
    simp_rw [hexp, mul_left_comm (η _), integral_const_mul]
    simpa using h
  | insert a I ha ih =>
    intro c θ s hs
    have hM : StronglyMeasurable[ℱ a] fun ω ↦ exp (∑ i ∈ insert a I, c i * W i ω) := by
      refine (Finset.measurable_sum _ fun i hi ↦ ?_).exp.stronglyMeasurable
      have hia : i ≤ a := (Finset.mem_insert.1 hi).elim le_of_eq fun h ↦ (ha i h).le
      exact ((hW.adapted _).mono (ℱ.mono hia) le_rfl).const_mul _
    have hZ (u : ℝ≥0) : MemLp ((fun ω ↦ exp (∑ i ∈ insert a I, c i * W i ω)) *
        exponentialMartingale θ W u) 2 P :=
      (memLp_exp_sum_mul_gaussianReal (insert a I) (by simp) (fun i _ ↦ hW.hasLaw_eval i) c
        (by simp : (4 : ℝ≥0∞) ≠ ∞)).mul
        (hW.memLp_exponentialMartingale θ u (by simp : (4 : ℝ≥0∞) ≠ ∞))
    have h := hW.integral_mul_mul_exponentialMartingale hpred hc hη horth θ
      (hs a (Finset.mem_insert_self a I)) s.property hM (hZ _) (hZ _)
    -- At time `a` the two last factors merge.
    have ha' := ih c (c a + θ) a fun i hi ↦ (ha i hi).le
    have hmerge (ω : Ω) : ∑ i ∈ I, c i * W i ω + (c a + θ) * W a ω =
        ∑ i ∈ insert a I, c i * W i ω + θ * W a ω := by
      rw [Finset.sum_insert fun h ↦ (ha a h).false]
      ring
    simp_rw [hmerge, hexp, mul_left_comm (η _), integral_const_mul] at ha'
    simp_rw [hexp, mul_left_comm (η _), integral_const_mul]
    simp only [mul_left_comm] at h ha' ⊢
    rw [h, (mul_eq_zero.1 ha').resolve_left (exp_pos _).ne', mul_zero]

end TauCeti.Probability.IsFilteredPreBrownianReal

namespace ProbabilityTheory

open TauCeti TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {η : Ω → ℝ}
  {T : ℝ≥0}

namespace IsPreBrownianReal

/-- **Stochastic integrals are total among centred functionals.** For a pre-Brownian motion `W` with
its natural filtration, a square integrable random variable that is, up to null sets, measurable at
time `T`, has mean zero and is orthogonal to every stochastic integral `∫₀ᵀ H dW` vanishes almost
surely. -/
private theorem ae_eq_zero_of_forall_integral_mul_l2Integral (hW : IsPreBrownianReal W P)
    (hmeas : ∀ t, StronglyMeasurable (W t))
    (hηm : AEStronglyMeasurable[Filtration.natural W hmeas T] η P) (hη : MemLp η 2 P)
    (hη₀ : ∫ ω, η ω ∂P = 0)
    (horth : ∀ f, ∫ ω, η ω *
      (hW.isFilteredPreBrownianReal_natural hmeas).l2Integral T f ω ∂P = 0) :
    η =ᵐ[P] 0 := by
  have hF := hW.isFilteredPreBrownianReal_natural hmeas
  -- Pass to a predictable version of `W`, which has the same stochastic integrals.
  obtain ⟨V, hVp, hVB, hV, hVW⟩ := hF.exists_isStronglyPredictable_isBrownianReal_ae_eq
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine hW.ae_eq_zero_of_forall_integral_mul_exp_sum_eq_zero hmeas hηm (fun I c ↦
    hη.integrable_mul (memLp_exp_sum_mul_gaussianReal I (fun _ ↦ inferInstance)
      (fun i _ ↦ hW.hasLaw_eval i) c (by simp : (2 : ℝ≥0∞) ≠ ∞))) fun I c ↦ ?_
  rw [← hV.integral_mul_exp_sum_eq_zero hVp hVB.cont hη hη₀
    (by rwa [hV.l2Integral_congr hF fun t _ ↦ hVW t]) I c]
  refine integral_congr_ae ?_
  filter_upwards [(Finset.eventually_all I).2 fun i _ ↦ hVW i] with ω hω
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [← hω i hi]]

/-- **The range of the stochastic integral.** For a pre-Brownian motion `W` with its natural
filtration, a class in `L²(P)` is a stochastic integral `∫₀ᵀ H dW` of a predictable square
integrable `H` if and only if it has mean zero and is, up to null sets, measurable at time `T`. -/
theorem mem_range_l2Integral_iff (hW : IsPreBrownianReal W P)
    (hmeas : ∀ t, StronglyMeasurable (W t)) {F : Lp ℝ 2 P} :
    F ∈ LinearMap.range
        ((hW.isFilteredPreBrownianReal_natural hmeas).l2Integral T).toLinearMap ↔
      AEStronglyMeasurable[Filtration.natural W hmeas T] F P ∧ ∫ ω, F ω ∂P = 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hF := hW.isFilteredPreBrownianReal_natural hmeas
  refine ⟨?_, fun ⟨hm, h₀⟩ ↦ ?_⟩
  · rintro ⟨f, rfl⟩
    simp only [LinearIsometry.coe_toLinearMap]
    exact ⟨hF.aestronglyMeasurable_l2Integral T f, hF.integral_l2Integral T f⟩
  -- Subtract from `F` its projection to the closed space of stochastic integrals.
  set K := LinearMap.range (hF.l2Integral T).toLinearMap
  have : CompleteSpace K :=
    (hF.l2Integral T).isometry.isClosedEmbedding.isClosed_range.completeSpace_coe
  obtain ⟨f, hf⟩ : K.starProjection F ∈ K := K.starProjection_apply_mem F
  have hf' : hF.l2Integral T f = K.starProjection F := by
    simpa only [LinearIsometry.coe_toLinearMap] using hf
  set G := F - hF.l2Integral T f
  have hGF : G =ᵐ[P] fun ω ↦ F ω - hF.l2Integral T f ω := Lp.coeFn_sub _ _
  suffices h : G =ᵐ[P] 0 from ⟨f, (sub_eq_zero.1 ((Lp.eq_zero_iff_ae_eq_zero).2 h)).symm⟩
  have hGm : AEStronglyMeasurable[Filtration.natural W hmeas T] G P :=
    (hm.sub (hF.aestronglyMeasurable_l2Integral T f)).congr hGF.symm
  have hG₀ : ∫ ω, G ω ∂P = 0 := by
    rw [integral_congr_ae hGF, integral_sub ((Lp.memLp F).integrable one_le_two)
      ((Lp.memLp _).integrable one_le_two), h₀, hF.integral_l2Integral, sub_zero]
  refine hW.ae_eq_zero_of_forall_integral_mul_l2Integral hmeas hGm (Lp.memLp G) hG₀ fun g ↦ ?_
  have hin := K.sub_starProjection_mem_orthogonal F
  rw [← hf'] at hin
  have hg : ⟪hF.l2Integral T g, G⟫_ℝ = 0 := hin _ ⟨g, rfl⟩
  simpa [L2.inner_def] using hg

/-- **Brownian martingale representation**, terminal `L²` form. For a pre-Brownian motion `W` with
its natural filtration, every square integrable random variable `η` that is, up to null sets,
measurable at time `T` is almost surely `E[η] + ∫₀ᵀ H dW` for exactly one predictable square
integrable `H`, as a class for the measure `dt ⊗ P` on `(0, T] × Ω`. The paths of `W` need not be
continuous. -/
theorem existsUnique_ae_eq_integral_add_l2Integral (hW : IsPreBrownianReal W P)
    (hmeas : ∀ t, StronglyMeasurable (W t))
    (hηm : AEStronglyMeasurable[Filtration.natural W hmeas T] η P) (hη : MemLp η 2 P) :
    ∃! f, η =ᵐ[P] fun ω ↦
      P[η] + (hW.isFilteredPreBrownianReal_natural hmeas).l2Integral T f ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hF := hW.isFilteredPreBrownianReal_natural hmeas
  have hc : MemLp (fun ω ↦ η ω - P[η]) 2 P := hη.sub (memLp_const _)
  obtain ⟨f, hf⟩ : hc.toLp ∈ LinearMap.range (hF.l2Integral T).toLinearMap := by
    refine (hW.mem_range_l2Integral_iff hmeas).2
      ⟨(hηm.sub aestronglyMeasurable_const).congr hc.coeFn_toLp.symm, ?_⟩
    simpa [integral_congr_ae hc.coeFn_toLp, average_eq_integral] using integral_sub_average P η
  have hf' : hF.l2Integral T f = hc.toLp := by
    simpa only [LinearIsometry.coe_toLinearMap] using hf
  refine ⟨f, ?_, fun g hg ↦ (hF.l2Integral T).injective (Lp.ext ?_)⟩
  · filter_upwards [hc.coeFn_toLp] with ω hω
    rw [hf', hω]
    ring
  · filter_upwards [hc.coeFn_toLp, hg] with ω hω hgω
    rw [hf', hω, hgω]
    ring

/-- **Brownian martingale representation**, Itô integral form. For a pre-Brownian motion `W` with
its natural filtration, every square integrable random variable `η` that is, up to null sets,
measurable at time `T` is almost surely `E[η] + ∫₀ᵀ H dW`, where `H` is a predictable process with
finite expected square energy which vanishes after time `T`, and the integral is the value at `T` of
an Itô integral of `H` against `W`. The paths of `W` need not be continuous. -/
theorem exists_isItoIntegral_ae_eq_integral_add (hW : IsPreBrownianReal W P)
    (hmeas : ∀ t, StronglyMeasurable (W t))
    (hηm : AEStronglyMeasurable[Filtration.natural W hmeas T] η P) (hη : MemLp η 2 P) :
    ∃ H I : ℝ≥0 → Ω → ℝ, BrownianIntegrable (Filtration.natural W hmeas) P H ∧
      (∀ t, T < t → H t = 0) ∧ IsItoIntegral (Filtration.natural W hmeas) P W H I ∧
      η =ᵐ[P] fun ω ↦ P[η] + I T ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  set ℱ := Filtration.natural W hmeas
  have hF : IsFilteredPreBrownianReal ℱ W P :=
    hW.isFilteredPreBrownianReal_natural hmeas
  obtain ⟨f, hf, -⟩ := hW.existsUnique_ae_eq_integral_add_l2Integral hmeas hηm hη
  -- Cut off a predictable representative of the integrand at time `T`.
  have hS : MeasurableSet[ℱ.predictable] (Ioc 0 T ×ˢ (univ : Set Ω)) :=
    measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ
  let H : ℝ≥0 → Ω → ℝ := fun t ω ↦ (Ioc 0 T ×ˢ univ).indicator f (t, ω)
  have hH : BrownianIntegrable ℱ P H := by
    refine brownianIntegrable_iff_memLp_predictableMeasure.2
      ⟨(Lp.stronglyMeasurable f).indicator hS, fun S ↦ ?_⟩
    refine (memLp_indicator_iff_restrict hS.nullMeasurableSet).2 ?_
    rw [ℱ.predictableMeasure_restrict]
    exact (Lp.memLp f).mono_measure (ℱ.predictableMeasure_mono P (min_le_left T S))
  -- Integrate against a version of `W` with continuous paths.
  obtain ⟨V, -, hVB, hV, hVW⟩ := hF.exists_isStronglyPredictable_isBrownianReal_ae_eq
  obtain ⟨I, hIV, -⟩ := hH.exists_isItoIntegral hV hVB.cont
  have hI := hIV.congr_integrator hVW
  refine ⟨H, I, hH, fun t ht ↦ ?_, hI, ?_⟩
  · ext ω
    simp [H, ht.not_ge]
  · have hHf : (hH.memLp_predictableMeasure T).toLp (Function.uncurry H) = f := by
      refine Lp.ext ((hH.memLp_predictableMeasure T).coeFn_toLp.trans ?_)
      filter_upwards [ℱ.ae_mem_Ioc_prod_predictableMeasure P T] with x hx
      exact indicator_of_mem hx f
    filter_upwards [hf, hI.ae_eq_l2Integral hF hH T] with ω h₁ h₂
    rw [h₁, h₂, hHf]

/-- **Square integrable martingales of the Brownian filtration are constants plus Itô integrals.**
Let `M` be a martingale for the natural filtration of a pre-Brownian motion `W`, with `M_T` square
integrable. Then there are a predictable process `H` with finite expected square energy, vanishing
after time `T`, and an Itô integral `I` of `H` against `W` such that `M_t = E[M_0] + I_t` almost
surely for every `t ≤ T`. No regularity of the paths of `M` or `W` is assumed; the paths of `I` are
almost surely continuous, so `M` has a modification on `[0, T]` with almost surely continuous
paths. -/
theorem exists_isItoIntegral_ae_eq_of_martingale (hW : IsPreBrownianReal W P)
    (hmeas : ∀ t, StronglyMeasurable (W t)) {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M (Filtration.natural W hmeas) P) (hMT : MemLp (M T) 2 P) :
    ∃ H I : ℝ≥0 → Ω → ℝ, BrownianIntegrable (Filtration.natural W hmeas) P H ∧
      (∀ t, T < t → H t = 0) ∧ IsItoIntegral (Filtration.natural W hmeas) P W H I ∧
      ∀ t ≤ T, M t =ᵐ[P] fun ω ↦ P[M 0] + I t ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hF := hW.isFilteredPreBrownianReal_natural hmeas
  obtain ⟨H, I, hH, hH₀, hI, hMI⟩ := hW.exists_isItoIntegral_ae_eq_integral_add hmeas
    (hM.stronglyMeasurable T).aestronglyMeasurable hMT
  refine ⟨H, I, hH, hH₀, hI, fun t ht ↦ ?_⟩
  have h₀ : P[M T] = P[M 0] := by
    simpa using (hM.setIntegral_eq (zero_le (a := T)) MeasurableSet.univ).symm
  -- Condition the representation of `M_T` on time `t`.
  have hadd := condExp_add (μ := P) (integrable_const (P[M T]))
    ((hI.memLp hF hH T).integrable one_le_two) (Filtration.natural W hmeas t)
  rw [condExp_const ((Filtration.natural W hmeas).le t)] at hadd
  filter_upwards [hM.condExp_ae_eq ht, condExp_congr_ae (m := Filtration.natural W hmeas t) hMI,
    hadd, hI.condExp_ae_eq hF hH ht] with ω h₁ h₂ h₃ h₄
  rw [← h₁, h₂, ← h₀, ← h₄]
  exact h₃

/-- **Brownian martingale representation for the usual filtration.** For a pre-Brownian motion `W`,
let `η` be a square integrable random variable that is, up to null sets, measurable at time `T` for
the usual augmentation of the natural filtration of `W`. Then `η` is almost surely
`E[η] + ∫₀ᵀ H dW` for exactly one square integrable `H`, as a class for `dt ⊗ P` on `(0, T] × Ω`,
and `H` is predictable for the natural filtration itself. The paths of `W` need not be
continuous. -/
theorem existsUnique_ae_eq_integral_add_l2Integral_of_rightCont (hW : IsPreBrownianReal W P)
    (hmeas : ∀ t, StronglyMeasurable (W t))
    (hηm : AEStronglyMeasurable[((Filtration.natural W hmeas).nullAugment P).rightCont T] η P)
    (hη : MemLp η 2 P) :
    ∃! f, η =ᵐ[P] fun ω ↦
      P[η] + (hW.isFilteredPreBrownianReal_natural hmeas).l2Integral T f ω := by
  refine hW.existsUnique_ae_eq_integral_add_l2Integral hmeas ?_ hη
  have h : hη.toLp ∈ lpMeas ℝ ℝ (((Filtration.natural W hmeas).nullAugment P).rightCont T) 2 P :=
    mem_lpMeas_iff_aestronglyMeasurable.2 (hηm.congr hη.coeFn_toLp.symm)
  rw [hW.lpMeas_rightCont_nullAugment_natural_eq_lpMeas_natural hmeas] at h
  exact (mem_lpMeas_iff_aestronglyMeasurable.1 h).congr hη.coeFn_toLp

end IsPreBrownianReal

end ProbabilityTheory
