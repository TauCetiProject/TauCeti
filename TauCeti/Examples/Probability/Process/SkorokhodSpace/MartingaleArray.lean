/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.BrownianMotion.Basic
public import TauCeti.Probability.Martingale.Difference.Array
public import TauCeti.Probability.Process.SkorokhodSpace.Continuous
public import TauCeti.Probability.Process.SkorokhodSpace.SequenceStepPath
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.CentralLimitTheorem
import TauCeti.Analysis.SpecificLimits.Cesaro.Basic
import TauCeti.Probability.CentralLimitTheorem.McLeish
import TauCeti.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Process.SkorokhodSpace.FiniteDimensional
import TauCeti.Probability.Process.SkorokhodSpace.MartingaleArray
import TauCeti.Probability.StrongLaw

/-!
# Checks: step paths of martingale difference arrays

The first example states the functional martingale central limit theorem
(`TauCeti.Cadlag.tendstoInDistribution_stepPath_of_sum_sq`) at the speeds `c n = n`, for the
coordinate process of a law on `C(ℝ≥0, ℝ)` under which it is a Brownian motion.

The other examples check the hypotheses of
`TauCeti.Probability.Process.SkorokhodSpace.MartingaleArray` on arrays built from a sequence
`ξ 0, ξ 1, …` of independent real random variables, with the filtration `σ(ξ 0, …, ξ j)` and the
speeds `c n = n`.

* **Independent identically distributed entries.** If the `ξ j` are identically distributed,
  centred and of finite variance `σ²`, the array `n^{-1/2} ξ (j + 1)` satisfies all hypotheses, the
  convergence of the sums of squares being the strong law of large numbers for the `(ξ j) ^ 2`. So
  the finite-dimensional laws of the normalized random walk converge to those of `σ B`, and its
  paths have uniformly small modulus. The convergence in law of the paths is Donsker's theorem,
  `ProbabilityTheory.iIndepFun.tendstoInDistribution_stepPath_brownian`, whose proof applies the
  functional martingale central limit theorem to the array `n^{-1/2} ξ j`.
* **The limit of the sums of squares must be deterministic.** Suppose instead that `ξ 0` takes both
  values `1` and `2` with positive probability, and that the other `ξ j` are identically
  distributed centred signs. The array `ξ 0 * (n^{-1/2} ξ (j + 1))` is a martingale difference array
  with row maxima bounded in `L²`, and its sums of squares up to `⌊n t⌋` converge to `(ξ 0) ^ 2 t`,
  which is not constant. The values at time `1` of its step paths do not converge in law to any
  centred Gaussian law, so neither the finite-dimensional laws nor the paths converge in law to
  those of `σ B`, for any `σ`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open TauCeti.MeasureTheory (IsMartingaleDiffArray
  isMartingaleDiffArray_const_mul_succ_of_iIndepFun lintegral_sq_sup_nnnorm_inv_sqrt_mul_le)
open scoped ENNReal NNReal

namespace TauCeti.Examples.SkorokhodMartingaleArray

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ξ : ℕ → Ω → ℝ}

/-! ### Convergence to a Brownian motion with continuous paths -/

/-- The functional martingale central limit theorem at the speeds `c n = n`, for an array whose
entries `X n j` are martingale differences for all `j`. The limit is `σ ω`, for a path
`ω ∈ C(ℝ≥0, ℝ)` which is Brownian under `W`. -/
example [IsProbabilityMeasure μ] {ℱ : ℕ → Filtration ℕ m₀} {X : ℕ → ℕ → Ω → ℝ}
    (hX : ∀ K : ℕ, IsMartingaleDiffArray μ ℱ (fun _ ↦ K) X)
    (hmax : ∀ T : ℝ≥0, ∃ C : ℝ≥0, ∀ n : ℕ,
      ∫⁻ ω, (((range ⌊(n : ℝ≥0) * T⌋₊).sup fun j ↦ ‖X n j ω‖₊ : ℝ≥0) : ℝ≥0∞) ^ 2 ∂μ ≤ C)
    (σ2 : ℝ≥0)
    (hsq : ∀ t : ℝ≥0, TendstoInMeasure μ
      (fun (n : ℕ) ω ↦ ∑ j ∈ range ⌊(n : ℝ≥0) * t⌋₊, X n j ω ^ 2) atTop fun _ ↦ (σ2 : ℝ) * t)
    {W : Measure C(ℝ≥0, ℝ)} [IsProbabilityMeasure W]
    (hW : IsBrownianReal (fun t (ω : C(ℝ≥0, ℝ)) ↦ ω t) W) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ Cadlag.stepPath n fun i ↦ ∑ j ∈ range i, X n j ω) atTop
      (fun ω : C(ℝ≥0, ℝ) ↦ Cadlag.ofContinuous (√σ2 • ω)) (fun _ ↦ μ) W :=
  Cadlag.tendstoInDistribution_stepPath_of_sum_sq (c := fun n ↦ n)
    (fun _ ↦ .of_forall_const hX _) hmax σ2 hsq hW.toIsPreBrownianReal
    fun _ ↦ .of_forall fun _ ↦ by simp

/-! ### Independent identically distributed entries -/

section IdentDistrib

variable (hid : ∀ j, IdentDistrib (ξ j) (ξ 0) μ μ) (hL2 : MemLp (ξ 0) 2 μ) {σ2 : ℝ≥0}
  (hvar : ∫ ω, ξ 0 ω ^ 2 ∂μ = σ2)
include hid hL2 hvar

/-- The row maxima of the array `n^{-1/2} ξ (j + 1)`, for identically distributed square integrable
`ξ j`, are bounded in `L²`. -/
theorem exists_lintegral_sq_sup_le_of_identDistrib (T : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ n : ℕ, ∫⁻ ω, (((range ⌊(n : ℝ≥0) * T⌋₊).sup fun j ↦
      ‖(√n)⁻¹ * ξ (j + 1) ω‖₊ : ℝ≥0) : ℝ≥0∞) ^ 2 ∂μ ≤ C :=
  ⟨T * σ2, fun _ ↦ lintegral_sq_sup_nnnorm_inv_sqrt_mul_le
    (fun j _ ↦ (hid (j + 1)).symm.memLp_snd hL2)
    (fun j _ ↦ (((hid (j + 1)).comp (measurable_id.pow_const 2)).integral_eq.trans hvar).le)
    (Nat.floor_le zero_le)⟩

/-- For independent identically distributed square integrable `ξ j`, the sums of squares up to
`⌊n t⌋` of the array `n^{-1/2} ξ (j + 1)` converge in probability to `σ² t`, by the strong law of
large numbers. -/
theorem tendstoInMeasure_sum_sq_of_identDistrib (hind : iIndepFun ξ μ) (t : ℝ≥0) :
    TendstoInMeasure μ
      (fun (n : ℕ) ω ↦ ∑ j ∈ range ⌊(n : ℝ≥0) * t⌋₊, ((√n)⁻¹ * ξ (j + 1) ω) ^ 2) atTop
      fun _ ↦ (σ2 : ℝ) * t := by
  have hint : ∫ ω, ξ (0 + 1) ω ^ 2 ∂μ = σ2 :=
    ((hid (0 + 1)).comp (measurable_id.pow_const 2)).integral_eq.trans hvar
  simpa only [hint] using ((hid (0 + 1)).symm.memLp_snd
    hL2).tendstoInMeasure_sum_range_floor_inv_sqrt_mul_sq (X := fun j ↦ ξ (j + 1))
    (fun i j hij ↦ hind.indepFun (by simpa using hij))
    (fun j ↦ (hid (j + 1)).trans (hid (0 + 1)).symm) t

variable (hm : ∀ j, StronglyMeasurable (ξ j)) (hind : iIndepFun ξ μ)
  (hmean : ∫ ω, ξ 0 ω ∂μ = 0)
include hm hind hmean

omit hvar in
/-- For independent identically distributed centred square integrable `ξ j`, the array
`n^{-1/2} ξ (j + 1)` is a martingale difference array. -/
theorem isMartingaleDiffArray_of_identDistrib (k : ℕ → ℕ) :
    IsMartingaleDiffArray μ (fun _ ↦ Filtration.natural ξ hm) k
      fun n j ω ↦ (√n)⁻¹ * ξ (j + 1) ω := by
  have := hind.isProbabilityMeasure
  exact isMartingaleDiffArray_const_mul_succ_of_iIndepFun hm hind
    (fun j ↦ ((hid (j + 1)).symm.memLp_snd hL2).integrable one_le_two)
    (fun j ↦ (hid (j + 1)).integral_eq.trans hmean) k _

/-- The finite-dimensional laws of the normalized random walk converge to those of `σ B`. -/
example {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] {B : ℝ≥0 → Ω' → ℝ} (hB : IsPreBrownianReal B μ') (J : Finset ℝ≥0) :
    TendstoInDistribution (fun (n : ℕ) ω (t : J) ↦
        Cadlag.stepPath n (fun i ↦ ∑ j ∈ range i, (√n)⁻¹ * ξ (j + 1) ω) t) atTop
      (fun ω (t : J) ↦ √σ2 * B t ω) (fun _ ↦ μ) μ' :=
  Cadlag.tendstoInDistribution_stepPath_eval_of_sum_sq
    (fun _ ↦ isMartingaleDiffArray_of_identDistrib hid hL2 hm hind hmean _)
    (exists_lintegral_sq_sup_le_of_identDistrib hid hL2 hvar) σ2
    (tendstoInMeasure_sum_sq_of_identDistrib hid hL2 hvar hind) hB J

/-- The paths of the normalized random walk have uniformly small modulus. -/
example {T : ℝ≥0} (hT : 0 < T) {ε η : ℝ≥0∞} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ n : ℕ,
      μ.map (fun ω ↦ Cadlag.stepPath n fun i ↦ ∑ j ∈ range i, (√n)⁻¹ * ξ (j + 1) ω)
        {x | ε ≤ cadlagModulus x δ T} ≤ η :=
  have := hind.isProbabilityMeasure
  Cadlag.exists_forall_map_stepPath_le_cadlagModulus_le_of_sum_sq
    (fun _ ↦ isMartingaleDiffArray_of_identDistrib hid hL2 hm hind hmean _)
    (exists_lintegral_sq_sup_le_of_identDistrib hid hL2 hvar) (by fun_prop)
    (tendstoInMeasure_sum_sq_of_identDistrib hid hL2 hvar hind) hT hε hη

end IdentDistrib

/-! ### Sums of squares with a random limit -/

section Mixture

variable (hm : ∀ j, StronglyMeasurable (ξ j)) (hind : iIndepFun ξ μ)
  (h0 : ∀ ω, ξ 0 ω = 1 ∨ ξ 0 ω = 2) (hsign : ∀ j ω, |ξ (j + 1) ω| = 1)
  (hid : ∀ j, IdentDistrib (ξ (j + 1)) (ξ 1) μ μ) (hmean : ∫ ω, ξ 1 ω ∂μ = 0)

include hm h0 in
/-- The characteristic function of `ξ 0 * W`, for `ξ 0` with values in `{1, 2}` and `W` independent
of it. -/
theorem charFun_map_mul_of_eq_one_or_eq_two [IsProbabilityMeasure μ] {W : Ω → ℝ}
    (hW : AEMeasurable W μ) (h : IndepFun (ξ 0) W μ) (t : ℝ) :
    charFun (μ.map fun ω ↦ ξ 0 ω * W ω) t =
      μ.real {ω | ξ 0 ω = 1} * charFun (μ.map W) t +
        (1 - μ.real {ω | ξ 0 ω = 1}) * charFun (μ.map W) (t * 2) := by
  have hA : MeasurableSet {ω | ξ 0 ω = 1} := (hm 0).measurable (measurableSet_singleton 1)
  have hint : Integrable (fun ω ↦ charFun (μ.map W) (t * ξ 0 ω)) μ :=
    .of_bound (measurable_charFun.comp ((hm 0).measurable.const_mul t)).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ norm_charFun_le_one _)
  have h₁ : ∫ ω in {ω | ξ 0 ω = 1}, charFun (μ.map W) (t * ξ 0 ω) ∂μ =
      μ.real {ω | ξ 0 ω = 1} * charFun (μ.map W) t := by
    rw [setIntegral_congr_fun hA (g := fun _ ↦ charFun (μ.map W) t) fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω
      simp [hω]]
    simp
  have h₂ : ∫ ω in {ω | ξ 0 ω = 1}ᶜ, charFun (μ.map W) (t * ξ 0 ω) ∂μ =
      (1 - μ.real {ω | ξ 0 ω = 1}) * charFun (μ.map W) (t * 2) := by
    rw [setIntegral_congr_fun hA.compl (g := fun _ ↦ charFun (μ.map W) (t * 2)) fun ω hω ↦ by
      simp [(h0 ω).resolve_left hω]]
    simp [probReal_compl_eq_one_sub hA]
  rw [h.charFun_map_fun_mul_eq_integral (hm 0).aemeasurable hW,
    ← integral_add_compl hA hint, h₁, h₂]

include hm hind h0 hsign hid hmean in
/-- The sums `ξ 0 * (n^{-1/2} ∑_{j < n} ξ (j + 1))` do not converge in law to a centred Gaussian
law, of any variance `σ²`, when `ξ 0` takes both values `1` and `2` with positive probability. -/
theorem not_tendstoInDistribution_mul_inv_sqrt_mul_sum [IsProbabilityMeasure μ]
    (h1 : μ {ω | ξ 0 ω = 1} ≠ 0) (h2 : μ {ω | ξ 0 ω = 2} ≠ 0) (σ2 : ℝ≥0) :
    ¬ TendstoInDistribution (fun (n : ℕ) ω ↦ ξ 0 ω * ((√n)⁻¹ * ∑ j ∈ range n, ξ (j + 1) ω)) atTop
      id (fun _ ↦ μ) (gaussianReal 0 σ2) := by
  intro h
  have hsq : μ[ξ 1 ^ 2] = 1 := by
    have hone (ω : Ω) : (ξ 1 ^ 2) ω = 1 := by rw [Pi.pow_apply, ← sq_abs, hsign 0, one_pow]
    simp [hone]
  have hclt := ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum
    (X := fun j ↦ ξ (j + 1)) (HasLaw.id (μ := gaussianReal 0 1)) hmean hsq
    (hind.precomp Nat.succ_injective) hid
  have hmeas (j : ℕ) := (hm j).measurable
  have hindW (n : ℕ) : IndepFun (ξ 0) (fun ω ↦ (√n)⁻¹ * ∑ j ∈ range n, ξ (j + 1) ω) μ := by
    have h := (hind.indepFun_finsetSum_of_notMem hmeas
      (s := (range n).map ⟨Nat.succ, Nat.succ_injective⟩) (i := 0) (by simp)).symm
    refine (h.comp measurable_id (measurable_const_mul (√n)⁻¹)).congr .rfl (ae_of_all _ fun ω ↦ ?_)
    simp
  set p := μ.real {ω | ξ 0 ω = 1}
  -- The laws converge to the mixture of `N(0, 1)` and `N(0, 4)` with weights `p` and `1 - p`. Its
  -- characteristic function would be that of `N(0, σ²)`.
  have hlim (t : ℝ) : p * Real.exp (-t ^ 2 / 2) + (1 - p) * Real.exp (-(t * 2) ^ 2 / 2) =
      Real.exp (-(σ2 * t ^ 2 / 2)) := by
    have hmix := ((hclt.tendsto_charFun t).const_mul (p : ℂ)).add
      ((hclt.tendsto_charFun (t * 2)).const_mul (1 - p : ℂ))
    simp only [p, ← charFun_map_mul_of_eq_one_or_eq_two hm h0 (by fun_prop) (hindW _)] at hmix
    have heq := tendsto_nhds_unique hmix (h.tendsto_charFun t)
    simp only [Measure.map_id, charFun_gaussianReal] at heq
    apply Complex.ofReal_injective
    push_cast
    convert heq using 3 <;> simp <;> ring_nf
  -- The left side at `t = √2` would be the square of the left side at `t = 1`, against the strict
  -- convexity of the square.
  have hs : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt zero_le_two
  have h₁ : p * Real.exp (-(1 / 2)) + (1 - p) * Real.exp (-2) = Real.exp (-(σ2 / 2)) := by
    convert hlim 1 using 4 <;> norm_num
  have h₂ : p * Real.exp (-(1 / 2)) ^ 2 + (1 - p) * Real.exp (-2) ^ 2 =
      Real.exp (-(σ2 / 2)) ^ 2 := by
    simp only [← Real.exp_natCast_mul]
    convert hlim √2 using 4 <;> simp only [mul_pow, hs] <;> push_cast <;> ring
  have hp : 0 < p := ENNReal.toReal_pos h1 (measure_ne_top _ _)
  have hp1 : 0 < 1 - p := by
    have hA : MeasurableSet {ω | ξ 0 ω = 1} := hmeas 0 (measurableSet_singleton 1)
    rw [← probReal_compl_eq_one_sub hA]
    refine (ENNReal.toReal_pos h2 (measure_ne_top _ _)).trans_le (measureReal_mono fun ω hω ↦ ?_)
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff] at hω ⊢
    norm_num [hω]
  have hne : Real.exp (-(1 / 2)) ≠ Real.exp (-2) := by norm_num
  have hconv := (even_two.strictConvexOn_pow two_ne_zero).2 (Set.mem_univ _) (Set.mem_univ _) hne
    hp hp1 (by ring)
  simp only [smul_eq_mul] at hconv
  rw [h₁, h₂] at hconv
  exact lt_irrefl _ hconv

include hm hind h0 hsign hid hmean in
/-- The array `ξ 0 * (n^{-1/2} ξ (j + 1))` satisfies the hypotheses of the functional martingale
central limit theorem except that its sums of squares up to `⌊n t⌋` have the random limit
`(ξ 0) ^ 2 t`, and the values at time `1` of its step paths do not converge in law to `σ B 1`, for
any `σ`. -/
example [IsProbabilityMeasure μ] (h1 : μ {ω | ξ 0 ω = 1} ≠ 0) (h2 : μ {ω | ξ 0 ω = 2} ≠ 0) :
    (∀ T : ℝ≥0, IsMartingaleDiffArray μ (fun _ ↦ Filtration.natural ξ hm)
      (fun n ↦ ⌊(n : ℝ≥0) * T⌋₊) fun n j ω ↦ ξ 0 ω * ((√n)⁻¹ * ξ (j + 1) ω)) ∧
    (∀ T : ℝ≥0, ∃ C : ℝ≥0, ∀ n : ℕ, ∫⁻ ω, (((range ⌊(n : ℝ≥0) * T⌋₊).sup fun j ↦
      ‖ξ 0 ω * ((√n)⁻¹ * ξ (j + 1) ω)‖₊ : ℝ≥0) : ℝ≥0∞) ^ 2 ∂μ ≤ C) ∧
    (∀ t : ℝ≥0, TendstoInMeasure μ (fun (n : ℕ) ω ↦ ∑ j ∈ range ⌊(n : ℝ≥0) * t⌋₊,
      (ξ 0 ω * ((√n)⁻¹ * ξ (j + 1) ω)) ^ 2) atTop fun ω ↦ ξ 0 ω ^ 2 * t) ∧
    ∀ σ2 : ℝ≥0, ¬ TendstoInDistribution (fun (n : ℕ) ω ↦ Cadlag.stepPath n
      (fun i ↦ ∑ j ∈ range i, ξ 0 ω * ((√n)⁻¹ * ξ (j + 1) ω)) 1) atTop id (fun _ ↦ μ)
      (gaussianReal 0 σ2) := by
  have hmeas (j : ℕ) := (hm j).measurable
  have hb0 (ω : Ω) : |ξ 0 ω| ≤ 2 := by rcases h0 ω with h | h <;> norm_num [h]
  have hb (j : ℕ) (ω : Ω) : |ξ 0 ω * ξ (j + 1) ω| ≤ 2 := by
    simpa [abs_mul, hsign] using hb0 ω
  have hint (j : ℕ) : Integrable (ξ (j + 1)) μ :=
    .of_bound (hmeas _).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ (hsign j ω).le)
  refine ⟨fun T ↦ ?_, fun T ↦ ?_, fun t ↦ ?_, fun σ2 h ↦ ?_⟩
  · have hX := isMartingaleDiffArray_const_mul_succ_of_iIndepFun hm hind hint
      (fun j ↦ (hid j).integral_eq.trans hmean)
      (fun n ↦ ⌊(n : ℝ≥0) * T⌋₊) fun n ↦ (√n)⁻¹
    refine hX.mul_left (H := fun _ _ ↦ ξ 0) (fun n j _ ↦
      (Filtration.stronglyAdapted_natural hm 0).mono ((Filtration.natural ξ hm).mono j.zero_le))
      fun n j hj ↦ ?_
    exact (hX.integrable hj).bdd_mul (c := 2) (hmeas 0).aestronglyMeasurable (ae_of_all _ hb0)
  · simp only [mul_left_comm (ξ 0 _)]
    refine ⟨T * 4, fun n ↦ lintegral_sq_sup_nnnorm_inv_sqrt_mul_le
      (Y := fun j ω ↦ ξ 0 ω * ξ (j + 1) ω)
      (fun j _ ↦ .of_bound (by fun_prop) 2 (ae_of_all _ (hb j))) (fun j _ ↦ ?_)
      (Nat.floor_le zero_le)⟩
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (integrable_const 4)
      (ae_of_all _ fun ω ↦ ?_)).trans_eq (by simp)
    exact (sq_abs _).symm.le.trans
      ((pow_le_pow_left₀ (abs_nonneg _) (hb j ω) 2).trans_eq (by norm_num))
  · refine tendstoInMeasure_of_tendsto_ae (fun n ↦ by fun_prop) (ae_of_all _ fun ω ↦ ?_)
    simp only [mul_left_comm (ξ 0 ω)]
    refine Tendsto.sum_range_floor_mul_inv_sqrt_mul_sq (x := fun j ↦ ξ 0 ω * ξ (j + 1) ω)
      (tendsto_const_nhds.congr' ?_) t
    filter_upwards [eventually_ne_atTop 0] with n hn
    simp only [← sq_abs (ξ 0 ω * _), abs_mul, hsign, mul_one, sq_abs, sum_const, card_range,
      nsmul_eq_mul]
    field_simp
  · refine not_tendstoInDistribution_mul_inv_sqrt_mul_sum hm hind h0 hsign hid hmean h1 h2 σ2 ?_
    simpa [mul_sum] using h

include hm hind h0 hsign hid hmean in
/-- The step paths of the array `ξ 0 * (n^{-1/2} ξ (j + 1))` do not converge in law to `σ B`, for
any `σ`. By the previous example, only the limit of the sums of squares violates the hypotheses of
the functional martingale central limit theorem: it is not deterministic. -/
example [IsProbabilityMeasure μ] (h1 : μ {ω | ξ 0 ω = 1} ≠ 0) (h2 : μ {ω | ξ 0 ω = 2} ≠ 0)
    {W : Measure C(ℝ≥0, ℝ)} [IsProbabilityMeasure W]
    (hW : IsBrownianReal (fun t (ω : C(ℝ≥0, ℝ)) ↦ ω t) W) (σ2 : ℝ≥0) :
    ¬ TendstoInDistribution (fun (n : ℕ) ω ↦ Cadlag.stepPath n
      fun i ↦ ∑ j ∈ range i, ξ 0 ω * ((√n)⁻¹ * ξ (j + 1) ω)) atTop
      (fun ω : C(ℝ≥0, ℝ) ↦ Cadlag.ofContinuous (√σ2 • ω)) (fun _ ↦ μ) W := by
  intro h
  have hlaw : HasLaw (fun ω : C(ℝ≥0, ℝ) ↦ √σ2 * ω 1) (gaussianReal 0 σ2) W := by
    simpa using gaussianReal_const_mul (hW.hasLaw_eval 1) √σ2
  have h' := h.cadlag_eval_apply (t := 1) (.of_forall fun ω ↦
    (Cadlag.mem_range_ofContinuous.1 (Set.mem_range_self _)).continuousAt)
  have hmeas (j : ℕ) := (hm j).measurable
  refine not_tendstoInDistribution_mul_inv_sqrt_mul_sum hm hind h0 hsign hid hmean h1 h2 σ2
    ⟨fun n ↦ by fun_prop, aemeasurable_id, ?_⟩
  simpa [Function.comp_def, mul_sum, hlaw.map_eq] using h'.tendsto

end Mixture

end TauCeti.Examples.SkorokhodMartingaleArray
