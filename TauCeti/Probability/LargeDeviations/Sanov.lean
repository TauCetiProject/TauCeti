/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.MetricSpace.Polish
public import TauCeti.Probability.LargeDeviations.Weak
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.LargestTerm
import TauCeti.Data.EReal.Operations
import TauCeti.InformationTheory.KullbackLeibler.Pi
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Basic
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.Probability.Exchangeability.ConditionallyIID.Const
import TauCeti.Probability.Exchangeability.ConditionallyIID.WeakConvergence
import TauCeti.Probability.LargeDeviations.ExponentialChebyshev

/-!
# Sanov's theorem

Let `μ` be a probability measure on a measurable space `E`. The *empirical law*
`empiricalLaw μ n` is the law of the empirical measure of `n + 1` independent observations with
common law `μ`, a probability measure on the space `ProbabilityMeasure E` with its weak topology.

On a Polish space, the empirical laws are exponentially tight at speed `n + 1`, and *Sanov's
theorem* holds: they satisfy a large deviation principle at speed `n + 1`, that is at inverse
speed `(n + 1)⁻¹`, with the relative entropy `ν ↦ klDiv ν μ` as good rate function.

The upper bound on compact sets is the exponential Chebyshev bound for the integrals
`ν ↦ ∫ f dν` of bounded continuous functions `f`, whose exponential moments under the empirical
law are exactly `(∫ exp f dμ) ^ (n + 1)`, together with the Donsker–Varadhan formula. Exponential
tightness extends it to closed sets and makes the rate good. The lower bound at `ν` changes
measure from `μ ^ (n + 1)` to `ν ^ (n + 1)`: by the entropy inequality for events and the weak
law for the empirical measures of `ν`, a weak neighbourhood of `ν` has probability at least
`exp (-(n + 1) (klDiv ν μ + o(1)))`.

## Main definitions

* `TauCeti.Probability.empiricalLaw μ n`: the law of the empirical measure of `n + 1`
  independent observations with law `μ`; `TauCeti.Probability.empiricalLaw_zero` identifies the
  law of a single observation as the image of `μ` under `x ↦ δ_x`.

## Main results

* `ProbabilityTheory.iIndepFun.map_empiricalMeasure`: the empirical measure of the first `n + 1`
  of independent random variables with common law `μ` has law `empiricalLaw μ n`.
* `TauCeti.Probability.tendsto_empiricalLaw_of_mem_nhds`: on a second countable space, the
  empirical law of `ν` concentrates on every weak neighbourhood of `ν`.
* `TauCeti.Probability.isExponentiallyTight_empiricalLaw_of_isTightMeasureSet`: on a Hausdorff
  space whose closed sets are approximated by bounded continuous functions, the empirical laws of
  a tight `μ` are exponentially tight at speed `n + 1`;
  `TauCeti.Probability.isExponentiallyTight_empiricalLaw` is the case of a Polish space.
* `TauCeti.Probability.limsup_coe_mul_log_empiricalLaw_le_of_isCompact`: the upper bound on
  compact sets.
* `TauCeti.Probability.neg_klDiv_le_liminf_coe_mul_log_empiricalLaw`: the lower bound on
  neighbourhoods.
* `TauCeti.Probability.sanov`: **Sanov's theorem** on a Polish space.

## References

* A. Dembo, O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer
  (1998), Lemma 6.2.6 and Theorem 6.2.10.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer (2021), Lemma 24.17 and
  Theorem 24.15.

The proofs are adapted from the file `CKMA/Probability/LargeDeviations/Sanov.lean` of the
Core Knowledge in Mathematical Analysis project, https://github.com/bjbraams/lean-CKMA
(Apache 2.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti.Probability

variable {E : Type*} [MeasurableSpace E]

section Law

/-- The law of the empirical measure of `n + 1` independent observations with common law `μ`:
the image of the product measure `μ ^ (n + 1)` on `Fin (n + 1) → E` under
`empiricalMeasureOfFintype`, a measure on `ProbabilityMeasure E`. -/
def empiricalLaw (μ : Measure E) (n : ℕ) : Measure (ProbabilityMeasure E) :=
  (Measure.pi fun _ : Fin (n + 1) ↦ μ).map empiricalMeasureOfFintype

/-- The empirical law is the image of the product measure under the empirical measure. -/
theorem empiricalLaw_def (μ : Measure E) (n : ℕ) :
    empiricalLaw μ n = (Measure.pi fun _ : Fin (n + 1) ↦ μ).map empiricalMeasureOfFintype :=
  (rfl)

/-- The empirical law of a probability measure is a probability measure. -/
instance isProbabilityMeasure_empiricalLaw (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (empiricalLaw μ n) :=
  by rw [empiricalLaw_def]; infer_instance

/-- The empirical law of a single observation is the image of `μ` under `x ↦ δ_x`. -/
theorem empiricalLaw_zero (μ : Measure E) :
    empiricalLaw μ 0 = μ.map diracProba := by
  have h := (measurePreserving_funUnique μ (Fin 1)).symm.map_eq
  rw [empiricalLaw_def]
  refine (congrArg (Measure.map empiricalMeasureOfFintype) h.symm).trans ?_
  rw [Measure.map_map measurable_empiricalMeasureOfFintype
    (MeasurableEquiv.funUnique (Fin 1) E).symm.measurable]
  congr 1
  funext x
  refine ProbabilityMeasure.toMeasure_injective ?_
  simp [diracProba]

end Law

/-- The empirical measure of the first `n + 1` of independent random variables `X i` with common
law `μ` has law `empiricalLaw μ n`. -/
theorem _root_.ProbabilityTheory.iIndepFun.map_empiricalMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → E} {μ : Measure E} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) μ P) (n : ℕ) :
    P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n) = empiricalLaw μ n := by
  have hZ : AEMeasurable (fun ω (i : Fin (n + 1)) ↦ X i ω) P :=
    aemeasurable_pi_iff.2 fun i ↦ (hX i).aemeasurable
  have hpi : P.map (fun ω (i : Fin (n + 1)) ↦ X i ω) = Measure.pi fun _ ↦ μ := by
    rw [iIndepFun.map_fun_eq_pi_map (f := fun (i : Fin (n + 1)) ↦ X i)
      (fun i ↦ (hX i).aemeasurable) (hind.precomp Fin.val_injective)]
    simp only [(hX _).map_eq]
  simp_rw [empiricalMeasure_def]
  rw [empiricalLaw_def, ← hpi, AEMeasurable.map_map_of_aemeasurable
    measurable_empiricalMeasureOfFintype.aemeasurable hZ]
  (rfl)

/-- **Weak law of large numbers for empirical measures.** On a second countable space, the
empirical law of a probability measure `ν` concentrates on every weak neighbourhood `U` of `ν`:
`empiricalLaw ν n U → 1`. -/
theorem tendsto_empiricalLaw_of_mem_nhds [TopologicalSpace E] [SecondCountableTopology E]
    [OpensMeasurableSpace E] (ν : ProbabilityMeasure E) {U : Set (ProbabilityMeasure E)}
    (hU : U ∈ 𝓝 ν) : Tendsto (fun n ↦ empiricalLaw (ν : Measure E) n U) atTop (𝓝 1) := by
  set P := Measure.infinitePi fun _ : ℕ ↦ (ν : Measure E)
  have hm (i : ℕ) : Measurable fun x : ℕ → E ↦ x i := measurable_pi_apply i
  have hlaw (i : ℕ) : HasLaw (fun x : ℕ → E ↦ x i) (ν : Measure E) P :=
    ⟨(hm i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have hind : iIndepFun (fun i (x : ℕ → E) ↦ x i) P :=
    iIndepFun_infinitePi (X := fun _ : ℕ ↦ id) fun _ ↦ measurable_id
  have hae := (conditionallyIIDWith_const_iff_iIndepFun_and_map_eq.2
    ⟨fun i ↦ (hm i).aemeasurable, hind, fun i ↦ (hlaw i).map_eq⟩).tendsto_empiricalMeasure_ae
  -- The samples whose empirical measure lies in the interior of `U`.
  have hcont (n : ℕ) : Continuous fun x : ℕ → E ↦ empiricalMeasure x n := by
    simp_rw [empiricalMeasure_def]
    exact continuous_empiricalMeasureOfFintype.comp (continuous_pi fun i ↦ continuous_apply _)
  set A : ℕ → Set (ℕ → E) := fun n ↦ (fun x ↦ empiricalMeasure x n) ⁻¹' interior U
  have hA (n : ℕ) : MeasurableSet (A n) := (isOpen_interior.preimage (hcont n)).measurableSet
  have hPA : Tendsto (fun n ↦ P (A n)) atTop (𝓝 1) := by
    simpa only [measure_univ] using tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure
      atTop MeasurableSet.univ hA (hae.mono fun x hx ↦
        (hx.eventually (interior_mem_nhds.2 hU)).mono fun n hn ↦ iff_of_true hn trivial)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hPA tendsto_const_nhds (fun n ↦ ?_)
    fun n ↦ prob_le_one
  rw [← hind.map_empiricalMeasure hlaw n]
  exact (measure_mono (preimage_mono interior_subset)).trans
    (Measure.le_map_apply
      (measurable_empiricalMeasure n fun i _ ↦ measurable_pi_apply i).aemeasurable U)

/-- **Chernoff bound for empirical averages.** Let `f` be measurable and bounded above, with
`∫ exp f dμ ≤ exp L` for a finite measure `μ`. Then the samples of size `n + 1` whose empirical
average of `f` is at least `b` have `μ ^ (n + 1)`-measure at most `exp ((n + 1) (L - b))`. -/
theorem measure_pi_le_integral_empiricalMeasureOfFintype_le (μ : Measure E) [IsFiniteMeasure μ]
    (n : ℕ) {f : E → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, f x ≤ C) {L : ℝ}
    (hL : ∫ x, Real.exp (f x) ∂μ ≤ Real.exp L) (b : ℝ) :
    Measure.pi (fun _ : Fin (n + 1) ↦ μ)
        {x | b ≤ ∫ y, f y ∂(empiricalMeasureOfFintype x : Measure E)} ≤
      ENNReal.ofReal (Real.exp ((n + 1) * (L - b))) := by
  set P := Measure.pi fun _ : Fin (n + 1) ↦ μ
  set g : (Fin (n + 1) → E) → ℝ := fun x ↦ ∏ i, Real.exp (f (x i))
  have hN : (0 : ℝ) < n + 1 := by positivity
  -- The empirical average of `f` is at least `b` exactly when `g ≥ exp ((n + 1) b)`.
  have hsub : {x | b ≤ ∫ y, f y ∂(empiricalMeasureOfFintype x : Measure E)} ⊆
      {x | Real.exp ((n + 1) * b) ≤ g x} := fun x hx ↦ by
    simp only [mem_ofPred_eq, integral_empiricalMeasureOfFintype hf.stronglyMeasurable,
      Fintype.card_fin, smul_eq_mul, Nat.cast_add, Nat.cast_one] at hx
    simp only [mem_ofPred_eq, g, ← Real.exp_sum, Real.exp_le_exp]
    rwa [← le_inv_mul_iff₀ hN]
  have hexp : Integrable (fun x ↦ Real.exp (f x)) μ :=
    .of_mem_Icc 0 (Real.exp C) hf.exp.aemeasurable
      (ae_of_all _ fun x ↦ ⟨(Real.exp_pos _).le, Real.exp_le_exp.2 (hC x)⟩)
  have hg : Integrable g P := Integrable.fintype_prod fun _ ↦ hexp
  have hgint : ∫ x, g x ∂P ≤ Real.exp ((n + 1) * L) := by
    rw [integral_fintype_prod_eq_pow (fun y ↦ Real.exp (f y)), Fintype.card_fin, mul_comm,
      Real.exp_mul, ← Nat.cast_succ, Real.rpow_natCast]
    exact pow_le_pow_left₀ (integral_nonneg fun _ ↦ (Real.exp_pos _).le) hL _
  -- Markov's inequality for `g`.
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun x ↦ Finset.prod_nonneg fun i _ ↦ (Real.exp_pos (f (x i))).le) hg
    (Real.exp ((n + 1) * b))
  have hreal : P.real {x | Real.exp ((n + 1) * b) ≤ g x} ≤ Real.exp ((n + 1) * (L - b)) := by
    rw [mul_sub, Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact hmarkov.trans hgint
  exact (measure_mono hsub).trans (by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal hreal)

/-- If `μ(B) ≤ exp (-s / d)`, the set of probability measures giving `B` mass more than `d` has
empirical-law mass at most `exp (-(n + 1) (s - 1))`. -/
private theorem empiricalLaw_lt_measure_le (μ : Measure E) [IsProbabilityMeasure μ]
    (n : ℕ) {B : Set E} {d s : ℝ} (hd : 0 < d) (hμ : μ.real B ≤ Real.exp (-(s / d))) :
    empiricalLaw μ n {ν | ENNReal.ofReal d < (ν : Measure E) B} ≤
      ENNReal.ofReal (Real.exp (-((n + 1) * (s - 1)))) := by
  rcases le_or_gt s 0 with hs | hs
  · -- The bound exceeds `1`.
    exact prob_le_one.trans (ENNReal.one_le_ofReal.2 (Real.one_le_exp (by nlinarith)))
  -- Pass to a measurable hull `T` of `B` with the same `μ`-measure.
  set T := toMeasurable μ B
  have hT : MeasurableSet T := measurableSet_toMeasurable μ B
  have hU : MeasurableSet {ν : ProbabilityMeasure E | ENNReal.ofReal d < (ν : Measure E) T} :=
    measurableSet_lt measurable_const ((Measure.measurable_coe hT).comp measurable_subtypeVal)
  have hsd : 0 < s / d := div_pos hs hd
  -- The exponential moment of `(s / d) 1_T` is at most `1 + μ(T) exp (s / d) ≤ 2 ≤ e`.
  have hmgf : ∫ x, Real.exp (T.indicator (fun _ ↦ s / d) x) ∂μ ≤ Real.exp 1 := by
    have hind : (fun x ↦ Real.exp (T.indicator (fun _ ↦ s / d) x)) =
        fun x ↦ 1 + T.indicator (fun _ ↦ Real.exp (s / d) - 1) x := by
      ext x
      by_cases hx : x ∈ T <;> simp [hx]
    rw [hind, integral_add (integrable_const 1) ((integrable_const _).indicator hT),
      integral_indicator_const _ hT, integral_const, probReal_univ, smul_eq_mul, smul_eq_mul,
      one_mul, measureReal_def, measure_toMeasurable, ← measureReal_def]
    calc 1 + μ.real B * (Real.exp (s / d) - 1) ≤ 1 + Real.exp (-(s / d)) * Real.exp (s / d) := by
          nlinarith [Real.exp_pos (s / d), measureReal_nonneg (μ := μ) (s := B)]
      _ = 2 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]; norm_num
      _ ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hBT : {ν : ProbabilityMeasure E | ENNReal.ofReal d < (ν : Measure E) B} ⊆
      {ν | ENNReal.ofReal d < (ν : Measure E) T} := fun ν hν ↦
    (mem_ofPred.1 hν).trans_le (measure_mono (subset_toMeasurable μ B))
  refine (measure_mono hBT).trans ?_
  rw [empiricalLaw_def, Measure.map_apply measurable_empiricalMeasureOfFintype hU]
  refine (measure_mono fun x hx ↦ ?_).trans
    ((measure_pi_le_integral_empiricalMeasureOfFintype_le μ n (measurable_const.indicator hT)
      (C := s / d) (fun x ↦ ?_) hmgf s).trans_eq
      (by rw [show (n + 1 : ℝ) * (1 - s) = -((n + 1) * (s - 1)) by ring]))
  · simp only [mem_preimage, mem_ofPred_eq] at hx ⊢
    rw [integral_indicator_const _ hT, smul_eq_mul]
    have h := (ENNReal.ofReal_lt_iff_lt_toReal hd.le (measure_ne_top _ _)).1 hx
    rw [← measureReal_def] at h
    calc s = d * (s / d) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h.le hsd.le
  · by_cases hx : x ∈ T <;> simp [hx, hsd.le]

/-- The inverse speed `(n + 1)⁻¹` tends to `0`. -/
private theorem tendsto_natCast_add_one_inv :
    Tendsto (fun n : ℕ ↦ ((n : ℝ≥0) + 1)⁻¹) atTop (𝓝 0) := by
  simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)

/-- `exp (-((n + 1) (m + 1))) ≤ 2⁻¹ ^ m`. -/
private theorem ofReal_exp_neg_mul_le_inv_two_pow (n m : ℕ) :
    ENNReal.ofReal (Real.exp (-((n + 1) * (m + 1)))) ≤ 2⁻¹ ^ m := by
  have h2 : Real.exp (-1) ≤ 2⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
  calc ENNReal.ofReal (Real.exp (-((n + 1) * (m + 1))))
      ≤ ENNReal.ofReal (Real.exp (-1) ^ m) := by
        rw [← Real.exp_natCast_mul]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith))
    _ ≤ ENNReal.ofReal (2⁻¹ ^ m) := ENNReal.ofReal_le_ofReal (by gcongr)
    _ = 2⁻¹ ^ m := by
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos,
          ENNReal.ofReal_ofNat]

section Tight

variable [TopologicalSpace E] [T2Space E] [BorelSpace E] [HasOuterApproxClosed E]

/-- For a tight probability measure `μ` and a real `a`, there is a compact set `K` of probability
measures with `empiricalLaw μ n Kᶜ ≤ 2 exp (-(n + 1) a)` for every `n`. -/
private theorem exists_isCompact_empiricalLaw_compl_le (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : IsTightMeasureSet {μ}) (a : ℝ) :
    ∃ K : Set (ProbabilityMeasure E), IsCompact K ∧
      ∀ n : ℕ, empiricalLaw μ n Kᶜ ≤ 2 * ENNReal.ofReal (Real.exp (-((n + 1) * a))) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hμ
  set d : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
  have hd (m : ℕ) : 0 < d m := by positivity
  -- Compacts `L m` with `μ (L m)ᶜ ≤ exp (-(a + m + 2) / d m)`.
  choose L hL hLμ using fun m : ℕ ↦ hμ (ENNReal.ofReal (Real.exp (-((a + m + 2) / d m))))
    (ENNReal.ofReal_pos.2 (Real.exp_pos _))
  set U : ℕ → Set (ProbabilityMeasure E) := fun m ↦
    {ν | ENNReal.ofReal (d m) < (ν : Measure E) (L m)ᶜ}
  have hK : IsClosed (⋃ m, U m)ᶜ := isClosed_compl_iff.2 <| isOpen_iUnion fun m ↦
    (ProbabilityMeasure.lowerSemicontinuous_measure_of_isOpen
      (hL m).isClosed.isOpen_compl).isOpen_preimage _
  have hd0 : Tendsto (fun m ↦ ENNReal.ofReal (d m)) atTop (𝓝 0) := by
    simpa only [d, Function.comp_def, ENNReal.ofReal_zero, one_div] using
      (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have htight : IsTightMeasureSet {((ν : ProbabilityMeasure E) : Measure E) | ν ∈ (⋃ m, U m)ᶜ} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨m, hm⟩ := (hd0.eventually (gt_mem_nhds hε)).exists
    refine ⟨L m, hL m, ?_⟩
    rintro _ ⟨ν, hν, rfl⟩
    simp only [U, mem_compl_iff, mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at hν
    exact (hν m).trans hm.le
  refine ⟨_, hK.closure_eq ▸ isCompact_closure_of_isTightMeasureSet htight, fun n ↦ ?_⟩
  rw [compl_compl]
  refine (measure_iUnion_le _).trans ?_
  have hbound (m : ℕ) : empiricalLaw μ n (U m) ≤
      ENNReal.ofReal (Real.exp (-((n + 1) * a))) * 2⁻¹ ^ m := by
    refine (empiricalLaw_lt_measure_le μ n (hd m)
      (ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le (hLμ m μ rfl))).trans ?_
    rw [show -((n + 1 : ℝ) * (a + m + 2 - 1)) = -((n + 1) * a) + -((n + 1) * (m + 1)) by ring,
      Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul_right (ofReal_exp_neg_mul_le_inv_two_pow n m) _
  calc ∑' m, empiricalLaw μ n (U m)
      ≤ ∑' m, ENNReal.ofReal (Real.exp (-((n + 1) * a))) * 2⁻¹ ^ m := tsum_le_tsum hbound
    _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, mul_comm]

/-- **Exponential tightness of empirical laws.** On a Hausdorff space whose closed sets are
approximated from outside by bounded continuous functions, for instance a metrizable space, the
empirical laws of a tight probability measure `μ` are exponentially tight at speed `n + 1`. -/
theorem isExponentiallyTight_empiricalLaw_of_isTightMeasureSet (μ : Measure E)
    [IsProbabilityMeasure μ] (hμ : IsTightMeasureSet {μ}) :
    IsExponentiallyTight atTop (fun n : ℕ ↦ ((n : ℝ≥0) + 1)⁻¹) (empiricalLaw μ) := by
  refine isExponentiallyTight_iff.2 fun a ↦ ?_
  obtain ⟨K, hK, hKn⟩ := exists_isCompact_empiricalLaw_compl_le μ hμ a
  refine ⟨K, hK, ?_⟩
  -- `exp (-(n + 1) a) = exp (-a / ε n)` at the inverse speed `ε n = (n + 1)⁻¹`.
  have hle (n : ℕ) : empiricalLaw μ n Kᶜ ≤
      2 * (ENNReal.ofReal (Real.exp (-a / (((n : ℝ≥0) + 1)⁻¹ : ℝ≥0))) * 1) := by
    rw [mul_one]
    refine (hKn n).trans_eq ?_
    congr 3
    rw [NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, div_inv_eq_mul]
    ring
  calc limsup (fun n : ℕ ↦ (((((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (empiricalLaw μ n Kᶜ)) atTop
      ≤ limsup (fun n : ℕ ↦ (((((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (2 * (ENNReal.ofReal (Real.exp (-a / (((n : ℝ≥0) + 1)⁻¹ : ℝ≥0))) * 1)))
          atTop := TauCeti.ENNReal.limsup_coe_mul_log_mono (.of_forall hle)
    _ = limsup (fun n : ℕ ↦ (((((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal (Real.exp (-a / (((n : ℝ≥0) + 1)⁻¹ : ℝ≥0))) * 1)) atTop :=
        TauCeti.ENNReal.limsup_coe_mul_log_const_mul tendsto_natCast_add_one_inv two_ne_zero
          ENNReal.ofNat_ne_top _
    _ = limsup (fun _ : ℕ ↦ -(a : EReal)) atTop := by
        congr 1
        funext n
        rw [TauCeti.ENNReal.coe_mul_log_ofReal_exp_div_mul (by positivity), ENNReal.log_one,
          mul_zero, add_zero, EReal.coe_neg]
    _ = -(a : EReal) := limsup_const _

end Tight

/-- **Exponential tightness of empirical laws** on a Polish space: the empirical laws of a
probability measure are exponentially tight at speed `n + 1`. -/
theorem isExponentiallyTight_empiricalLaw [TopologicalSpace E] [PolishSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] :
    IsExponentiallyTight atTop (fun n : ℕ ↦ ((n : ℝ≥0) + 1)⁻¹) (empiricalLaw μ) :=
  letI := TopologicalSpace.upgradeIsCompletelyMetrizable E
  isExponentiallyTight_empiricalLaw_of_isTightMeasureSet μ isTightMeasureSet_singleton

/-- One step of the lower bound: if `klDiv ν μ` is finite and the empirical law of `ν` gives
`U` positive mass `q`, then `(n + 1)⁻¹ log (empiricalLaw μ n U) ≥ -(klDiv ν μ + (n + 1)⁻¹) / q`. -/
private theorem neg_div_le_coe_mul_log_empiricalLaw (μ : Measure E) [IsProbabilityMeasure μ]
    (ν : ProbabilityMeasure E) (hI : klDiv (ν : Measure E) μ ≠ ∞)
    {U : Set (ProbabilityMeasure E)} {n : ℕ} (hq : 0 < (empiricalLaw (ν : Measure E) n).real U) :
    ((-((klDiv (ν : Measure E) μ).toReal + ((n : ℝ) + 1)⁻¹) /
        (empiricalLaw (ν : Measure E) n).real U : ℝ) : EReal) ≤
      (((((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (empiricalLaw μ n U) := by
  set P := empiricalLaw μ n
  set Q := empiricalLaw (ν : Measure E) n
  -- Relative entropy tensorizes and decreases under the empirical measure map.
  have hKL : klDiv Q P ≤ ((n + 1 : ℕ) : ℝ≥0∞) * klDiv (ν : Measure E) μ :=
    (klDiv_map_le _ _ measurable_empiricalMeasureOfFintype).trans_eq
      (Measure.klDiv_pi_const _ _)
  have hne : ((n + 1 : ℕ) : ℝ≥0∞) * klDiv (ν : Measure E) μ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hI
  have hKLne : klDiv Q P ≠ ∞ := ne_top_of_le_ne_top hne hKL
  have hp0 : P U ≠ 0 := fun h ↦ by
    simp [measureReal_def, (klDiv_ne_top_iff.1 hKLne).1 h] at hq
  have hp : 0 < P.real U := ENNReal.toReal_pos hp0 (measure_ne_top _ _)
  -- The entropy inequality for `U` at `t = -log (P U)`.
  have hreal : -Real.log (P.real U) * Q.real U - (Real.exp (-Real.log (P.real U)) - 1) *
      P.real U ≤ (n + 1) * (klDiv (ν : Measure E) μ).toReal := by
    refine ((ENNReal.ofReal_le_iff_le_toReal hKLne).1
      (TauCeti.ofReal_mul_measureReal_sub_le_klDiv _)).trans ?_
    refine (ENNReal.toReal_mono hne hKL).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_succ]
  rw [Real.exp_neg, Real.exp_log hp, sub_mul, inv_mul_cancel₀ hp.ne', one_mul] at hreal
  rw [ENNReal.log_pos_real hp0 (measure_ne_top _ _), ← measureReal_def, ← EReal.coe_mul,
    EReal.coe_le_coe_iff, div_le_iff₀ hq, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast,
    NNReal.coe_one]
  have hlog : -((n + 1) * (klDiv (ν : Measure E) μ).toReal + 1) ≤
      Q.real U * Real.log (P.real U) := by
    nlinarith
  calc -((klDiv (ν : Measure E) μ).toReal + ((n : ℝ) + 1)⁻¹)
      = ((n : ℝ) + 1)⁻¹ * -((n + 1) * (klDiv (ν : Measure E) μ).toReal + 1) := by
        field_simp
    _ ≤ ((n : ℝ) + 1)⁻¹ * (Q.real U * Real.log (P.real U)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ := by ring

/-- **The lower bound in Sanov's theorem.** On a second countable space, for every probability
measure `ν` and every weak neighbourhood `U` of `ν`,
`-klDiv ν μ ≤ liminf (n + 1)⁻¹ log (empiricalLaw μ n U)`. -/
theorem neg_klDiv_le_liminf_coe_mul_log_empiricalLaw [TopologicalSpace E]
    [SecondCountableTopology E] [OpensMeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (ν : ProbabilityMeasure E) {U : Set (ProbabilityMeasure E)} (hU : U ∈ 𝓝 ν) :
    -(klDiv (ν : Measure E) μ : EReal) ≤ liminf (fun n : ℕ ↦
      (((((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (empiricalLaw μ n U)) atTop := by
  by_cases hI : klDiv (ν : Measure E) μ = ∞
  · simp [hI]
  set I := (klDiv (ν : Measure E) μ).toReal
  set q : ℕ → ℝ := fun n ↦ (empiricalLaw (ν : Measure E) n).real U
  have hq : Tendsto q atTop (𝓝 1) := by
    simpa [q, measureReal_def, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp (tendsto_empiricalLaw_of_mem_nhds ν hU)
  have hlim : Tendsto (fun n : ℕ ↦ -(I + ((n : ℝ) + 1)⁻¹) / q n) atTop (𝓝 (-I)) := by
    have h := ((tendsto_const_nhds (x := I)).add
      (by simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).neg.div
      hq one_ne_zero
    rwa [add_zero, div_one] at h
  have hbound : ∀ᶠ n : ℕ in atTop, ((-(I + ((n : ℝ) + 1)⁻¹) / q n : ℝ) : EReal) ≤
      (((((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (empiricalLaw μ n U) := by
    filter_upwards [hq.eventually (lt_mem_nhds zero_lt_one)] with n hn
    exact neg_div_le_coe_mul_log_empiricalLaw μ ν hI hn
  calc -(klDiv (ν : Measure E) μ : EReal) = ((-I : ℝ) : EReal) := by
        rw [EReal.coe_neg, EReal.coe_ennreal_toReal hI]
    _ = liminf (fun n : ℕ ↦ ((-(I + ((n : ℝ) + 1)⁻¹) / q n : ℝ) : EReal)) atTop :=
        ((EReal.tendsto_coe.2 hlim).liminf_eq).symm
    _ ≤ _ := liminf_le_liminf hbound

section Polish

variable [TopologicalSpace E] [PolishSpace E] [BorelSpace E]

/-- The exponential moments of `ν ↦ ∫ f dν` under the empirical law at the inverse speed
`ε = (n + 1)⁻¹` are `(∫ exp f dμ) ^ (n + 1) = exp (log (∫ exp f dμ) / ε)`. -/
private theorem lintegral_exp_integral_empiricalLaw (μ : Measure E) [IsFiniteMeasure μ] [NeZero μ]
    (f : E →ᵇ ℝ) (n : ℕ) :
    ∫⁻ ν, ENNReal.ofReal (Real.exp ((∫ x, f x ∂(ν : Measure E)) /
        (((n : ℝ≥0) + 1)⁻¹ : ℝ≥0))) ∂empiricalLaw μ n =
      ENNReal.ofReal (Real.exp (Real.log (∫ x, Real.exp (f x) ∂μ) /
        (((n : ℝ≥0) + 1)⁻¹ : ℝ≥0))) := by
  have hε : ((((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ) = ((n : ℝ) + 1)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
  have hm : Measurable fun ν : ProbabilityMeasure E ↦ ENNReal.ofReal (Real.exp
      ((∫ x, f x ∂(ν : Measure E)) / (((n : ℝ≥0) + 1)⁻¹ : ℝ≥0))) :=
    (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
      ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).div_const
        _))).measurable
  have hexp : Integrable (fun x ↦ Real.exp (f x)) μ :=
    .of_mem_Icc 0 (Real.exp ‖f‖) f.continuous.measurable.exp.aemeasurable (ae_of_all _ fun x ↦
      ⟨(Real.exp_pos _).le, Real.exp_le_exp.2 ((Real.le_norm_self _).trans (f.norm_coe_le_norm x))⟩)
  have hsum (x : Fin (n + 1) → E) : (∫ y, f y ∂(empiricalMeasureOfFintype x : Measure E)) /
      (((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) = ∑ i, f (x i) := by
    rw [integral_empiricalMeasureOfFintype f.continuous.measurable.stronglyMeasurable,
      Fintype.card_fin, smul_eq_mul, hε, Nat.cast_succ]
    field_simp
  rw [empiricalLaw_def, lintegral_map hm measurable_empiricalMeasureOfFintype]
  simp_rw [hsum, Real.exp_sum]
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod fun _ ↦ hexp)
    (ae_of_all _ fun x ↦ Finset.prod_nonneg fun i _ ↦ (Real.exp_pos (f (x i))).le),
    integral_fintype_prod_eq_pow (fun y ↦ Real.exp (f y)), Fintype.card_fin, hε, div_inv_eq_mul,
    Real.exp_mul, Real.exp_log (integral_exp_pos hexp), ← Nat.cast_succ, Real.rpow_natCast]

/-- The Donsker–Varadhan formula gives `klDiv ν μ` as a supremum in `EReal` over bounded
continuous functions `f` of `∫ f dν - log ∫ exp f dμ`. -/
private theorem coe_klDiv_le_iSup (μ : Measure E) [IsProbabilityMeasure μ]
    (ν : ProbabilityMeasure E) :
    (klDiv (ν : Measure E) μ : EReal) ≤ ⨆ f : E →ᵇ ℝ,
      (((∫ x, f x ∂(ν : Measure E) : ℝ) : EReal) - ((Real.log (∫ x, Real.exp (f x) ∂μ) : ℝ))) := by
  simp_rw [← EReal.coe_sub]
  have h0 : (0 : EReal) ≤ ⨆ f : E →ᵇ ℝ,
      (((∫ x, f x ∂(ν : Measure E)) - Real.log (∫ x, Real.exp (f x) ∂μ) : ℝ) : EReal) :=
    le_iSup_of_le 0 (by simp)
  rw [klDiv_eq_iSup_boundedContinuousFunction_integral_sub_log_integral_exp,
    ← EReal.coe_toENNReal h0, EReal.coe_ennreal_le_coe_ennreal_iff]
  exact iSup_le fun f ↦ (EReal.real_coe_toENNReal _).symm.trans_le
    (EReal.toENNReal_le_toENNReal (le_iSup (fun g : E →ᵇ ℝ ↦
      (((∫ x, g x ∂(ν : Measure E)) - Real.log (∫ x, Real.exp (g x) ∂μ) : ℝ) : EReal)) f))

/-- **The upper bound in Sanov's theorem on compact sets.** On a Polish space, every compact set
`K` of probability measures satisfies
`limsup (n + 1)⁻¹ log (empiricalLaw μ n K) ≤ -inf_{ν ∈ K} klDiv ν μ`. -/
theorem limsup_coe_mul_log_empiricalLaw_le_of_isCompact (μ : Measure E) [IsProbabilityMeasure μ]
    {K : Set (ProbabilityMeasure E)} (hK : IsCompact K) :
    limsup (fun n : ℕ ↦ (((((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (empiricalLaw μ n K)) atTop ≤
      -((⨅ ν ∈ K, klDiv (ν : Measure E) μ : ℝ≥0∞) : EReal) := by
  refine (limsup_coe_mul_log_measure_le_of_isCompact tendsto_natCast_add_one_inv
    (.of_forall fun n ↦ by positivity) (fun (f : E →ᵇ ℝ) (ν : ProbabilityMeasure E) ↦
      ∫ x, f x ∂(ν : Measure E))
    (fun f ↦
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).lowerSemicontinuous)
    (fun f ↦ ((Real.log (∫ x, Real.exp (f x) ∂μ) : ℝ) : EReal)) (fun f ↦ ?_) hK).trans ?_
  · -- The scaled logarithmic exponential moments are constant in `n`.
    refine (limsup_congr (.of_forall fun n ↦ ?_)).trans_le (limsup_const _).le
    rw [lintegral_exp_integral_empiricalLaw, ← mul_one (ENNReal.ofReal _),
      TauCeti.ENNReal.coe_mul_log_ofReal_exp_div_mul (by positivity), ENNReal.log_one, mul_zero,
      add_zero]
  · rw [EReal.neg_le_neg_iff]
    exact le_iInf₂ fun ν hν ↦ (EReal.coe_ennreal_le_coe_ennreal_iff.2 (biInf_le _ hν)).trans
      (coe_klDiv_le_iSup μ ν)

/-- **Sanov's theorem** on a Polish space: the relative entropy `ν ↦ klDiv ν μ` is a good rate
function on the probability measures with the weak topology, and the empirical laws of `μ`
satisfy a large deviation principle at speed `n + 1`, that is at inverse speed `(n + 1)⁻¹`, with
this rate function. -/
theorem sanov (μ : Measure E) [IsProbabilityMeasure μ] :
    IsGoodRateFunction (fun ν : ProbabilityMeasure E ↦ klDiv (ν : Measure E) μ) ∧
      HasLDP atTop (fun n : ℕ ↦ ((n : ℝ≥0) + 1)⁻¹) (empiricalLaw μ)
        (fun ν ↦ klDiv (ν : Measure E) μ) := by
  let μ' : ProbabilityMeasure E := ⟨μ, inferInstance⟩
  have hlsc : LowerSemicontinuous fun ν : ProbabilityMeasure E ↦ klDiv (ν : Measure E) μ :=
    lowerSemicontinuous_klDiv_probabilityMeasure.comp
      (continuous_id.prodMk (continuous_const (y := μ')))
  have hweak : HasWeakLDP atTop (fun n : ℕ ↦ ((n : ℝ≥0) + 1)⁻¹) (empiricalLaw μ)
      (fun ν ↦ klDiv (ν : Measure E) μ) :=
    ⟨hlsc, fun G hG ↦ TauCeti.EReal.neg_coe_ennreal_biInf_le_iff.2 fun ν hν ↦
      neg_klDiv_le_liminf_coe_mul_log_empiricalLaw μ ν (hG.mem_nhds hν),
      fun _ hK ↦ limsup_coe_mul_log_empiricalLaw_le_of_isCompact μ hK⟩
  have ht := isExponentiallyTight_empiricalLaw μ
  exact ⟨hweak.isGoodRateFunction ht, hweak.hasLDP ht tendsto_natCast_add_one_inv⟩

end Polish

end TauCeti.Probability
