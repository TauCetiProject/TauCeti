/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Process.HittingTime
public import TauCeti.Probability.Process.Markov.Chain
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.MarkovChain.HittingPGF
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.WithTop

/-!
# Geometric entrance times

Let `A` be a measurable set which a Markov chain enters at each step with the same probability `p`,
whatever its present state: `κ y A = p` for every `y`. The first time `T = hittingAfter w A 1` at
which the chain is in `A` at a positive time is then the index of the first success in independent
trials of success probability `p`. From every initial law `ℙ(T > n) = (1 - p) ^ n`, and for `p ≠ 0`
the time `T` is almost surely finite and `T - 1` has Mathlib's geometric law, which counts the
failures before the first success.

If the chain is only known to enter `A` with probability `p` from the states outside `A`, the same
holds for the first time `hittingAfter w A 0` at which it is in `A`, counting time zero, provided
that it starts outside `A`. What the chain does after it has entered `A` is then irrelevant.

## Main statements

* `MeasureTheory.Measure.markovChainLaw_setOf_natCast_lt_hittingAfter_one`: the tail
  `ν univ * (1 - p) ^ n` of the entrance time, for every initial measure `ν`.
* `MeasureTheory.Measure.ae_hittingAfter_one_ne_top_of_forall_apply_eq`: for `p ≠ 0` the entrance
  time is almost surely finite, for every initial measure.
* `MeasureTheory.Measure.hasLaw_hittingAfter_one_geometricMeasure`: the law of the entrance time.
* `MeasureTheory.Measure.hasLaw_untopD_hittingAfter_one_geometricMeasure`: the law of the entrance
  time read as a natural number.
* `MeasureTheory.Measure.memLp_untopD_hittingAfter_one`: the entrance time has moments of all
  orders.
* `MeasureTheory.Measure.hasLaw_hittingAfter_zero_geometricMeasure`: the law of the entrance time
  of a chain started outside `A`, under the hypothesis on the states outside `A` only.

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, §§1.3–1.4.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] {κ : Kernel α α} [IsMarkovKernel κ] {A : Set α}

/-- **The tail of a geometric entrance time.** If the chain enters `A` with probability `p` from
every state, then from every initial measure `ν` the mass of the paths that are not in `A` at any of
the times `1, …, n` is `ν univ * (1 - p) ^ n`. -/
theorem markovChainLaw_setOf_natCast_lt_hittingAfter_one (hA : MeasurableSet A) {p : ℝ≥0∞}
    (h : ∀ y, κ y A = p) (ν : Measure α) (n : ℕ) :
    markovChainLaw ν κ {w | (n : WithTop ℕ) < Function.hittingAfter w A 1} =
      ν Set.univ * (1 - p) ^ n := by
  induction n with
  | zero =>
    have huniv : {w : ℕ → α | ((0 : ℕ) : WithTop ℕ) < Function.hittingAfter w A 1} = Set.univ :=
      Set.eq_univ_of_forall fun w =>
        (WithTop.coe_lt_coe.2 zero_lt_one).trans_le (Function.start_le_hittingAfter w A 1)
    rw [huniv, pow_zero, mul_one, markovChainLaw_eq_comp, comp_apply_univ]
  | succ n ih =>
    have hB : MeasurableSet[Filtration.piLE n]
        {w : ℕ → α | (n : WithTop ℕ) < Function.hittingAfter w A 1} :=
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 1) hA).measurableSet_gt n
    have hset : {w : ℕ → α | ((n + 1 : ℕ) : WithTop ℕ) < Function.hittingAfter w A 1} =
        {w | (n : WithTop ℕ) < Function.hittingAfter w A 1} ∩ (fun w => w (n + 1)) ⁻¹' Aᶜ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
        ← not_le, Nat.cast_withTop, Function.hittingAfter_le_iff, Set.mem_Icc]
      grind
    rw [hset, markovChainLaw_inter_preimage_eval_add ν κ n 1 hB hA.compl, pow_one]
    simp only [prob_compl_eq_one_sub hA, h]
    rw [setLIntegral_const, ih, pow_succ]
    ring

/-- **A geometric entrance time is almost surely finite.** If the chain enters `A` with probability
`p ≠ 0` from every state, then from every initial measure it is almost surely in `A` at some
positive time. -/
theorem ae_hittingAfter_one_ne_top_of_forall_apply_eq (ν : Measure α) (hA : MeasurableSet A)
    {p : ℝ≥0∞} (hp : p ≠ 0) (h : ∀ y, κ y A = p) :
    ∀ᵐ w ∂markovChainLaw ν κ, Function.hittingAfter w A 1 ≠ ⊤ := by
  -- Mix the conclusions for the chains started at a point over the arbitrary initial measure.
  rw [markovChainLaw_eq_comp]
  refine ae_comp_of_ae_ae (measurableSet_hittingAfter_coord_ne_top hA 1) (ae_of_all _ fun y => ?_)
  rw [Kernel.markovChainKernel_apply, ae_iff]
  simp only [not_not]
  have hlt : 1 - p < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp
  refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt)
    fun n => ?_) bot_le
  calc markovChainLaw (dirac y) κ {w | Function.hittingAfter w A 1 = ⊤}
      ≤ markovChainLaw (dirac y) κ {w | (n : WithTop ℕ) < Function.hittingAfter w A 1} :=
        measure_mono fun w (hw : Function.hittingAfter w A 1 = ⊤) =>
          (WithTop.coe_lt_top n).trans_eq hw.symm
    _ = (1 - p) ^ n := by
        rw [markovChainLaw_setOf_natCast_lt_hittingAfter_one hA h, measure_univ, one_mul]

variable {p : unitInterval} (ν : Measure α) [IsProbabilityMeasure ν]

/-- **The law of a geometric entrance time.** If the chain enters `A` with probability `p ≠ 0` from
every state, then from every initial probability the first positive time in `A` is one more than a
geometric variable of parameter `p`; in particular it is almost surely finite. -/
theorem hasLaw_hittingAfter_one_geometricMeasure (hA : MeasurableSet A) (hp : p ≠ 0)
    (h : ∀ y, κ y A = ENNReal.ofReal p) :
    HasLaw (fun w => Function.hittingAfter w A 1)
      ((geometricMeasure p).map fun n : ℕ => ((n + 1 : ℕ) : WithTop ℕ)) (markovChainLaw ν κ) := by
  have hT := measurable_hittingAfter_coord hA 1
  refine ⟨hT.aemeasurable, Measure.ext_of_Iic _ _ fun t => ?_⟩
  induction t using WithTop.recTopCoe with
  | top => simp
  | coe k =>
    rw [← Set.compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi,
      prob_compl_eq_one_sub measurableSet_Ioi, Measure.map_apply hT measurableSet_Ioi]
    congr 1
    refine (markovChainLaw_setOf_natCast_lt_hittingAfter_one hA h ν k).trans ?_
    have hpre : (fun n : ℕ => ((n + 1 : ℕ) : WithTop ℕ)) ⁻¹' Set.Ioi (WithTop.some k) =
        {n | k ≤ n} := by
      ext n
      simp only [Set.mem_preimage, Set.mem_Ioi, Nat.cast_withTop, WithTop.coe_lt_coe,
        Nat.lt_succ_iff, Set.mem_ofPred_eq]
    rw [measure_univ, one_mul, Measure.map_apply (by fun_prop) measurableSet_Ioi, hpre,
      geometricMeasure_Ici hp]

/-- If the chain enters `A` with probability `p ≠ 0` from every state, then from every initial
probability its first positive time in `A`, read as a natural number, is one more than a geometric
variable of parameter `p`. -/
theorem hasLaw_untopD_hittingAfter_one_geometricMeasure (hA : MeasurableSet A) (hp : p ≠ 0)
    (h : ∀ y, κ y A = ENNReal.ofReal p) :
    HasLaw (fun w => (Function.hittingAfter w A 1).untopD 0) ((geometricMeasure p).map (· + 1))
      (markovChainLaw ν κ) := by
  have hT := hasLaw_hittingAfter_one_geometricMeasure ν hA hp h
  refine hasLaw_untopD_of_map_eq_map_coe hT.aemeasurable ?_ 0
  rw [hT.map_eq, Measure.map_map WithTop.measurable_coe (by fun_prop)]
  simp only [Function.comp_def, Nat.cast_withTop]

/-- If the chain enters `A` with probability `p ≠ 0` from every state, then from every initial
probability its first positive time in `A` has moments of all orders. -/
theorem memLp_untopD_hittingAfter_one (hA : MeasurableSet A) (hp : p ≠ 0)
    (h : ∀ y, κ y A = ENNReal.ofReal p) (q : ℝ≥0) :
    MemLp (fun w => (((Function.hittingAfter w A 1).untopD 0 : ℕ) : ℝ)) q (markovChainLaw ν κ) := by
  refine (hasLaw_untopD_hittingAfter_one_geometricMeasure ν hA hp h).memLp_comp
    (f := (Nat.cast : ℕ → ℝ)) ?_
  rw [memLp_map_measure_iff (by fun_prop) (by fun_prop)]
  refine ((memLp_natCast_geometricMeasure (p := p) q).add (memLp_const (1 : ℝ))).congr_norm
    (by fun_prop) (.of_forall fun n => ?_)
  simp

/-- **The law of a geometric entrance time, from outside the set.** If the chain enters `A` with
probability `p ≠ 0` from every state outside `A`, then from every initial probability carried by the
complement of `A` the first time in `A` is one more than a geometric variable of parameter `p`; in
particular it is almost surely finite. -/
theorem hasLaw_hittingAfter_zero_geometricMeasure (hA : MeasurableSet A) (hp : p ≠ 0)
    (hν : ν A = 0) (h : ∀ y ∉ A, κ y A = ENNReal.ofReal p) :
    HasLaw (fun w => Function.hittingAfter w A 0)
      ((geometricMeasure p).map fun n : ℕ => ((n + 1 : ℕ) : WithTop ℕ)) (markovChainLaw ν κ) := by
  classical
  refine ⟨(measurable_hittingAfter_coord hA 0).aemeasurable, ?_⟩
  have hmap : (geometricMeasure p).map (fun n : ℕ => ((n + 1 : ℕ) : WithTop ℕ)) =
      ((geometricMeasure p).map (· + 1)).map (Nat.cast : ℕ → WithTop ℕ) :=
    (Measure.map_map .of_discrete .of_discrete).symm
  rw [hmap, Kernel.map_hittingAfter_eq_map_natCast_iff hA]
  intro s hs
  have hq : |(1 - (p : ℝ)) * s| < 1 := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 p.property.2)]
    nlinarith [p.property.1, p.property.2, abs_nonneg s]
  -- The generating function is constant off `A`, with the value `c` that solves the first-step
  -- equation there.
  set c : ℝ := p * s / (1 - (1 - p) * s) with hc
  have hc' : c * (1 - (1 - p) * s) = p * s :=
    div_mul_cancel₀ _ (sub_pos.2 (abs_lt.1 hq).2).ne'
  have hgf (x : α) : A.piecewise (fun _ ↦ 1) (fun _ ↦ c) x = κ.hittingPGF (dirac x) A s := by
    refine Kernel.eq_hittingPGF_dirac hA hs (measurable_const.piecewise hA measurable_const)
      (C := max 1 |c|) (fun y ↦ ?_) (fun y hy ↦ Set.piecewise_eq_of_mem _ _ _ hy)
      (fun y hy ↦ ?_) x
    · by_cases hy : y ∈ A <;> simp [hy]
    · have hyA : (κ y).real A = p := by simp [measureReal_def, h y hy, p.property.1]
      rw [Set.piecewise_eq_of_notMem _ _ _ hy, integral_piecewise hA integrableOn_const
        integrableOn_const, setIntegral_const, setIntegral_const, probReal_compl_eq_one_sub hA,
        hyA, smul_eq_mul, smul_eq_mul]
      linear_combination hc'
  rw [Kernel.hittingPGF_eq_integral hA ν hs.le, pgf_map (by fun_prop), pgf_def]
  simp_rw [← hgf, pow_succ]
  have hpgf := pgf_geometricMeasure hp hq
  simp only [pgf_def, id_eq] at hpgf
  rw [integral_mul_const, hpgf, integral_congr_ae (g := fun _ ↦ c), integral_const, probReal_univ,
    one_smul, hc]
  · ring
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hν] with x hx
    exact Set.piecewise_eq_of_notMem _ _ _ hx

end MeasureTheory.Measure
