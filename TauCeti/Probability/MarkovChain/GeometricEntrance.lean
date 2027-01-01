/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Process.HittingTime
public import TauCeti.Probability.Process.Markov.Chain
import TauCeti.MeasureTheory.Measure.Domination
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.Process.HittingTime.Basic
import TauCeti.Probability.WithTop

/-!
# Geometric entrance times

Let `A` be a measurable set which a Markov chain enters at each step with the same probability `p`,
whatever its present state outside `A`: `κ y A = p` for every `y ∉ A`. Suppose that the first step
also enters `A` with probability `p`, that is, `κ y A = p` for almost every `y` under the initial
law `ν`. The first time `T = hittingAfter w A 1` at which the chain is in `A` at a positive time is
then the index of the first success in independent trials of success probability `p`: what the chain
does after it has entered `A` is irrelevant. So `ℙ(T > n) = (1 - p) ^ n`, and for `p ≠ 0` the time
`T` is almost surely finite and `T - 1` has Mathlib's geometric law, which counts the failures
before the first success.

The condition on the first step holds in two common cases: when `κ y A = p` for every `y`, in `A` or
not, and when the chain starts outside `A`. In the second case `T` is also the first time
`hittingAfter w A 0` at which the chain is in `A`, counting time zero. Without this condition
`ℙ(T > n + 1) ≤ (1 - p) ^ n` still holds, so for `p ≠ 0` the time `T` is almost surely finite and
has moments of all orders from every initial law.

## Main statements

* `MeasureTheory.Measure.markovChainLaw_setOf_natCast_lt_hittingAfter_one`: the tail
  `ν univ * (1 - p) ^ n` of the entrance time, for an initial measure `ν`.
* `MeasureTheory.Measure.markovChainLaw_setOf_natCast_add_one_lt_hittingAfter_one_le`: the bound
  `ν univ * (1 - p) ^ n` of the tail at `n + 1`, without a condition on the first step.
* `MeasureTheory.Measure.ae_hittingAfter_one_ne_top_of_forall_notMem_apply_eq`: for `p ≠ 0` the
  entrance time is almost surely finite, for every initial measure.
* `MeasureTheory.Measure.memLp_untopD_hittingAfter_one`: the entrance time has moments of all
  orders, for every finite initial measure.
* `MeasureTheory.Measure.hasLaw_hittingAfter_one_geometricMeasure`: the law of the entrance time.
* `MeasureTheory.Measure.hasLaw_untopD_hittingAfter_one_geometricMeasure`: the law of the entrance
  time read as a natural number.
* `MeasureTheory.Measure.hasLaw_hittingAfter_zero_geometricMeasure`: the law of the entrance time
  of a chain started outside `A`, counted from time zero.

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, §§1.3–1.4.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] {κ : Kernel α α} [IsMarkovKernel κ] {A : Set α}

/-- If the chain enters `C` with the same probability `c` from almost every state in which it is at
time `n` on an event `B` of the history up to time `n`, then the mass of the paths of `B` that are
in `C` at time `n + 1` is `c` times the mass of `B`. -/
private theorem markovChainLaw_inter_preimage_eval_add_one_of_ae (ν : Measure α) {n : ℕ}
    {B : Set (ℕ → α)} (hB : MeasurableSet[Filtration.piLE n] B) {C : Set α} (hC : MeasurableSet C)
    {c : ℝ≥0∞} (h : ∀ᵐ w ∂markovChainLaw ν κ, w ∈ B → κ (w n) C = c) :
    markovChainLaw ν κ (B ∩ (fun w => w (n + 1)) ⁻¹' C) = markovChainLaw ν κ B * c := by
  rw [markovChainLaw_inter_preimage_eval_add ν κ n 1 hB hC, pow_one,
    setLIntegral_congr_fun_ae (g := fun _ => c) (Filtration.piLE.le n _ hB) h, setLIntegral_const,
    mul_comm]

/-- The event that the chain is not in `A` at any of the times `1, …, n` is an event of the history
up to time `n`. -/
private theorem measurableSet_piLE_setOf_natCast_lt_hittingAfter_one (hA : MeasurableSet A)
    (n : ℕ) : MeasurableSet[Filtration.piLE n]
      {w : ℕ → α | (n : WithTop ℕ) < Function.hittingAfter w A 1} :=
  (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 1) hA).measurableSet_gt n

/-- If the chain enters `A` with probability `p` from almost every state that it visits at time `n`
without having been in `A` at any of the times `1, …, n`, then the mass of the paths that are not in
`A` at any of these times is multiplied by `1 - p` at the next step. -/
private theorem markovChainLaw_setOf_natCast_add_one_lt_hittingAfter_one (ν : Measure α)
    (hA : MeasurableSet A) {p : ℝ≥0∞} {n : ℕ} (h : ∀ᵐ w ∂markovChainLaw ν κ,
      (n : WithTop ℕ) < Function.hittingAfter w A 1 → κ (w n) A = p) :
    markovChainLaw ν κ {w | ((n + 1 : ℕ) : WithTop ℕ) < Function.hittingAfter w A 1} =
      markovChainLaw ν κ {w | (n : WithTop ℕ) < Function.hittingAfter w A 1} * (1 - p) := by
  have hset : {w : ℕ → α | ((n + 1 : ℕ) : WithTop ℕ) < Function.hittingAfter w A 1} =
      {w | (n : WithTop ℕ) < Function.hittingAfter w A 1} ∩ (fun w => w (n + 1)) ⁻¹' Aᶜ := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
      ← not_le, Nat.cast_withTop, Function.hittingAfter_le_iff, Set.mem_Icc]
    grind
  rw [hset, markovChainLaw_inter_preimage_eval_add_one_of_ae ν
    (measurableSet_piLE_setOf_natCast_lt_hittingAfter_one hA n) hA.compl]
  exact h.mono fun w hw hwB => by rw [prob_compl_eq_one_sub hA, hw hwB]

/-- **The tail of a geometric entrance time.** If the chain enters `A` with probability `p` at the
first step, from almost every initial state, and from every state outside `A`, then the mass of the
paths that are not in `A` at any of the times `1, …, n` is `ν univ * (1 - p) ^ n`, where `ν` is the
initial measure. -/
theorem markovChainLaw_setOf_natCast_lt_hittingAfter_one (ν : Measure α) (hA : MeasurableSet A)
    {p : ℝ≥0∞} (hν : ∀ᵐ y ∂ν, κ y A = p) (h : ∀ y ∉ A, κ y A = p) (n : ℕ) :
    markovChainLaw ν κ {w | (n : WithTop ℕ) < Function.hittingAfter w A 1} =
      ν Set.univ * (1 - p) ^ n := by
  induction n with
  | zero =>
    have huniv : {w : ℕ → α | ((0 : ℕ) : WithTop ℕ) < Function.hittingAfter w A 1} = Set.univ :=
      Set.eq_univ_of_forall fun w =>
        (WithTop.coe_lt_coe.2 zero_lt_one).trans_le (Function.start_le_hittingAfter w A 1)
    rw [huniv, pow_zero, mul_one, markovChainLaw_eq_comp, comp_apply_univ]
  | succ n ih =>
    rw [markovChainLaw_setOf_natCast_add_one_lt_hittingAfter_one ν hA ?_, ih, pow_succ, mul_assoc]
    -- At time `0` the chain has its initial law; at a later time `n` it is still outside `A`.
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · rw [← markovChainLaw_map_eval_zero ν κ] at hν
      filter_upwards [ae_of_ae_map (measurable_pi_apply 0).aemeasurable hν] with w hw _ using hw
    · exact ae_of_all _ fun w hw => h _ (Function.notMem_of_lt_hittingAfter hn hw)

/-- If the chain enters `A` with probability `p` from every state outside `A`, then from every
initial measure `ν` the mass of the paths that are not in `A` at any of the times `1, …, n + 1` is
at most `ν univ * (1 - p) ^ n`. Nothing is assumed on the first step. -/
theorem markovChainLaw_setOf_natCast_add_one_lt_hittingAfter_one_le (ν : Measure α)
    (hA : MeasurableSet A) {p : ℝ≥0∞} (h : ∀ y ∉ A, κ y A = p) (n : ℕ) :
    markovChainLaw ν κ {w | ((n + 1 : ℕ) : WithTop ℕ) < Function.hittingAfter w A 1} ≤
      ν Set.univ * (1 - p) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, mul_one]
    exact (measure_mono (Set.subset_univ _)).trans_eq (by
      rw [markovChainLaw_eq_comp, comp_apply_univ])
  | succ n ih =>
    rw [markovChainLaw_setOf_natCast_add_one_lt_hittingAfter_one ν hA (ae_of_all _ fun w hw =>
      h _ (Function.notMem_of_lt_hittingAfter n.succ_pos hw)), pow_succ, ← mul_assoc]
    gcongr

/-- If the chain enters `A` with probability `p` from every state outside `A`, then from every
initial measure `ν` the mass of the paths whose first positive time in `A` is `n + 2` is at most
`ν univ * ((1 - p) ^ n * p)`. -/
private theorem markovChainLaw_setOf_hittingAfter_one_eq_natCast_add_two_le (ν : Measure α)
    (hA : MeasurableSet A) {p : ℝ≥0∞} (h : ∀ y ∉ A, κ y A = p) (n : ℕ) :
    markovChainLaw ν κ {w | Function.hittingAfter w A 1 = ((n + 2 : ℕ) : WithTop ℕ)} ≤
      ν Set.univ * ((1 - p) ^ n * p) := by
  calc markovChainLaw ν κ {w | Function.hittingAfter w A 1 = ((n + 2 : ℕ) : WithTop ℕ)}
      ≤ markovChainLaw ν κ ({w | ((n + 1 : ℕ) : WithTop ℕ) < Function.hittingAfter w A 1} ∩
          (fun w => w (n + 1 + 1)) ⁻¹' A) := by
        refine measure_mono fun w hw => ⟨?_, (Function.hittingAfter_eq_natCast_iff.1 hw).2.1⟩
        rw [Set.mem_ofPred_eq] at hw ⊢
        rw [hw]
        exact WithTop.coe_lt_coe.2 (Nat.lt_succ_self _)
    _ = markovChainLaw ν κ {w | ((n + 1 : ℕ) : WithTop ℕ) < Function.hittingAfter w A 1} * p :=
        markovChainLaw_inter_preimage_eval_add_one_of_ae ν
          (measurableSet_piLE_setOf_natCast_lt_hittingAfter_one hA (n + 1)) hA (ae_of_all _
            fun w hw => h _ (Function.notMem_of_lt_hittingAfter n.succ_pos hw))
    _ ≤ ν Set.univ * ((1 - p) ^ n * p) := by
        rw [← mul_assoc]
        gcongr
        exact markovChainLaw_setOf_natCast_add_one_lt_hittingAfter_one_le ν hA h n

/-- **A geometric entrance time is almost surely finite.** If the chain enters `A` with probability
`p ≠ 0` from every state outside `A`, then from every initial measure it is almost surely in `A` at
some positive time. -/
theorem ae_hittingAfter_one_ne_top_of_forall_notMem_apply_eq (ν : Measure α) (hA : MeasurableSet A)
    {p : ℝ≥0∞} (hp : p ≠ 0) (h : ∀ y ∉ A, κ y A = p) :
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
      ≤ markovChainLaw (dirac y) κ {w | ((n + 1 : ℕ) : WithTop ℕ) < Function.hittingAfter w A 1} :=
        measure_mono fun w (hw : Function.hittingAfter w A 1 = ⊤) =>
          (WithTop.coe_lt_top (n + 1)).trans_eq hw.symm
    _ ≤ (1 - p) ^ n := by
        simpa using markovChainLaw_setOf_natCast_add_one_lt_hittingAfter_one_le (dirac y) hA h n

/-- If the chain enters `A` with the same probability `p` from every state outside `A`, then from
every finite initial measure its first positive time in `A`, read as `0` if there is none, has
moments of all orders. -/
theorem memLp_untopD_hittingAfter_one (ν : Measure α) [IsFiniteMeasure ν] (hA : MeasurableSet A)
    {p : unitInterval} (h : ∀ y ∉ A, κ y A = ENNReal.ofReal p) (q : ℝ≥0) :
    MemLp (fun w => (((Function.hittingAfter w A 1).untopD 0 : ℕ) : ℝ)) q (markovChainLaw ν κ) := by
  have hT : Measurable fun w : ℕ → α => (Function.hittingAfter w A 1).untopD 0 :=
    (measurable_of_countable (WithTop.untopD 0)).comp (measurable_hittingAfter_coord hA 1)
  -- Up to the factor `ν univ`, the law of the time is dominated by point masses at `0` and `1` and
  -- a geometric law shifted by `2`.
  let D : Measure ℕ := dirac 0 + dirac 1 + (geometricMeasure p).map (· + 2)
  have hD : MemLp (Nat.cast : ℕ → ℝ) q D := by
    refine ((memLp_dirac (by simp)).add_measure (memLp_dirac (by simp))).add_measure ?_
    rw [memLp_map_measure_iff (by fun_prop) (by fun_prop)]
    refine ((memLp_natCast_geometricMeasure (p := p) q).add (memLp_const (2 : ℝ))).congr_norm
      (by fun_prop) (.of_forall fun n => ?_)
    simp
  have hle : (markovChainLaw ν κ).map (fun w => (Function.hittingAfter w A 1).untopD 0) ≤
      ν Set.univ • D := by
    refine Measure.le_iff_singleton.2 fun t => ?_
    rw [Measure.map_apply hT (measurableSet_singleton t), _root_.smul_apply, smul_eq_mul]
    match t with
    | 0 | 1 =>
      refine (measure_mono (Set.subset_univ _)).trans ?_
      rw [markovChainLaw_eq_comp, comp_apply_univ]
      exact le_mul_of_one_le_right' (by simp [D])
    | k + 2 =>
      have hpre : (· + 2) ⁻¹' ({k + 2} : Set ℕ) = {k} := by ext; simp
      have hmass : (1 - ENNReal.ofReal p) ^ k * ENNReal.ofReal p ≤ D {k + 2} := by
        simp only [D, _root_.add_apply]
        rw [Measure.map_apply .of_discrete (measurableSet_singleton _), hpre]
        refine le_add_left ?_
        obtain rfl | hp := eq_or_ne p 0
        · simp
        · rw [geometricMeasure_singleton_eq_ofReal_mul_pow hp, mul_comm,
            ENNReal.ofReal_sub _ p.property.1, ENNReal.ofReal_one]
      refine (measure_mono fun w hw => ?_).trans
        ((markovChainLaw_setOf_hittingAfter_one_eq_natCast_add_two_le ν hA h k).trans
          (by gcongr))
      exact WithTop.untopD_eq_iff.1 hw |>.resolve_right (by simp)
  exact (memLp_map_measure_iff (by fun_prop) hT.aemeasurable).1
    (.mono_measure hle (hD.smul_measure (measure_ne_top ν _)))

variable {p : unitInterval} (ν : Measure α) [IsProbabilityMeasure ν]

/-- **The law of a geometric entrance time.** If the chain enters `A` with probability `p ≠ 0` at
the first step, from almost every initial state, and from every state outside `A`, then the first
positive time in `A` is one more than a geometric variable of parameter `p`; in particular it is
almost surely finite. -/
theorem hasLaw_hittingAfter_one_geometricMeasure (hA : MeasurableSet A) (hp : p ≠ 0)
    (hν : ∀ᵐ y ∂ν, κ y A = ENNReal.ofReal p) (h : ∀ y ∉ A, κ y A = ENNReal.ofReal p) :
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
    refine (markovChainLaw_setOf_natCast_lt_hittingAfter_one ν hA hν h k).trans ?_
    have hpre : (fun n : ℕ => ((n + 1 : ℕ) : WithTop ℕ)) ⁻¹' Set.Ioi (WithTop.some k) =
        {n | k ≤ n} := by
      ext n
      simp only [Set.mem_preimage, Set.mem_Ioi, Nat.cast_withTop, WithTop.coe_lt_coe,
        Nat.lt_succ_iff, Set.mem_ofPred_eq]
    rw [measure_univ, one_mul, Measure.map_apply (by fun_prop) measurableSet_Ioi, hpre,
      geometricMeasure_Ici hp]

/-- If the chain enters `A` with probability `p ≠ 0` at the first step, from almost every initial
state, and from every state outside `A`, then its first positive time in `A`, read as a natural
number, is one more than a geometric variable of parameter `p`. -/
theorem hasLaw_untopD_hittingAfter_one_geometricMeasure (hA : MeasurableSet A) (hp : p ≠ 0)
    (hν : ∀ᵐ y ∂ν, κ y A = ENNReal.ofReal p) (h : ∀ y ∉ A, κ y A = ENNReal.ofReal p) :
    HasLaw (fun w => (Function.hittingAfter w A 1).untopD 0) ((geometricMeasure p).map (· + 1))
      (markovChainLaw ν κ) := by
  have hT := hasLaw_hittingAfter_one_geometricMeasure ν hA hp hν h
  refine hasLaw_untopD_of_map_eq_map_coe hT.aemeasurable ?_ 0
  rw [hT.map_eq, Measure.map_map WithTop.measurable_coe (by fun_prop)]
  simp only [Function.comp_def, Nat.cast_withTop]

/-- **The law of a geometric entrance time, from outside the set.** If the chain enters `A` with
probability `p ≠ 0` from every state outside `A`, then from every initial probability carried by the
complement of `A` the first time in `A` is one more than a geometric variable of parameter `p`; in
particular it is almost surely finite. -/
theorem hasLaw_hittingAfter_zero_geometricMeasure (hA : MeasurableSet A) (hp : p ≠ 0)
    (hν : ν A = 0) (h : ∀ y ∉ A, κ y A = ENNReal.ofReal p) :
    HasLaw (fun w => Function.hittingAfter w A 0)
      ((geometricMeasure p).map fun n : ℕ => ((n + 1 : ℕ) : WithTop ℕ)) (markovChainLaw ν κ) := by
  have hnotMem : ∀ᵐ y ∂ν, y ∉ A := measure_eq_zero_iff_ae_notMem.1 hν
  refine (hasLaw_hittingAfter_one_geometricMeasure ν hA hp (hnotMem.mono h) h).congr ?_
  -- Off `A` at time `0`, the first time in `A` is the first positive time in `A`.
  rw [← markovChainLaw_map_eval_zero ν κ] at hnotMem
  filter_upwards [ae_of_ae_map (measurable_pi_apply 0).aemeasurable hnotMem] with w hw
  exact (hittingAfter_succ_of_notMem (u := fun n (ω : ℕ → α) => ω n) hw).symm

end MeasureTheory.Measure
