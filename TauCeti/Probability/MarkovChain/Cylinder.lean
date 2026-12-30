/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Analysis.SpecialFunctions.Log.Summable
import TauCeti.Probability.Process.Cylinder
import TauCeti.Topology.MetricSpace.PiNat

/-!
# Cylinder and path probabilities of a homogeneous chain

The path law `markovChainLaw ν κ` is characterized by its consecutive prefix laws. This file
computes its laws at arbitrary finite sets of times `t 0 ≤ t 1 ≤ … ≤ t k`, which need not be
consecutive: between two observed times, the chain moves by the kernel power `κ ^ d` over the
gap `d`.

The input is the `k`-step Markov property of `TauCeti.Probability.MarkovChain.MarkovProperty`:
`MeasureTheory.Measure.markovChainLaw_map_prefix_eval_add_eq_compProd` (the joint law of the prefix
`(X 0, …, X n)` and of `X (n + k)`) and its event form
`MeasureTheory.Measure.markovChainLaw_inter_preimage_eval_add`. Taking for the history event a
cylinder `{X (t 0) ∈ A 0, …, X (t j) ∈ A j}` with `t j ≤ n` and measurable sets `A i` reduces each
cylinder probability to an integral over a cylinder with one fewer time. This file proves:

* `MeasureTheory.Measure.markovChainLaw_map_pair_add`: the pair `(X n, X (n + k))` has law
  `((κ ^ n) ∘ₘ ν) ⊗ₘ κ ^ k`.
* `MeasureTheory.Measure.markovChainLaw_map_comp_init_last_eq_compProd`: for nondecreasing times
  `t : Fin (k + 2) → ℕ`, the law of `(X (t 0), …, X (t (k + 1)))` is obtained from the law of its
  first `k + 1` coordinates by one `κ ^ (t (k + 1) - t k)`-step out of the last one. Together with
  the time-`n` marginals this determines every finite-dimensional law of the chain.
* `MeasureTheory.Measure.markovChainLaw_setOf_forall_apply_eq`: with measurable singletons, the
  product formula

  ```text
  ℙ(X (t 0) = w 0, …, X (t k) = w k)
    = ((κ ^ t 0) ∘ₘ ν) {w 0} * ∏ i, (κ ^ (t (i + 1) - t i)) (w i) {w (i + 1)},
  ```

  for every initial measure `ν`.
* `MeasureTheory.Measure.markovChainLaw_setOf_forall_apply_eq_and_mem`: the same product times
  `(κ ^ d) (w (Fin.last k)) B` for the event that additionally `X (t (Fin.last k) + d) ∈ B`.
* `MeasureTheory.Measure.markovChainLaw_singleton`: the mass of a single infinite path `a` is
  `ν {a 0} * ∏' n, κ (a n) {a (n + 1)}`. By
  `MeasureTheory.Measure.markovChainLaw_singleton_ne_zero`, it is nonzero when the initial weight
  and every step of `a` have positive mass and the probabilities of leaving `a` are summable.

* `ProbabilityTheory.Kernel.markovChainLaw_dirac_setOf_apply_zero_mem_inter`: for the chain started
  at a state, a condition on the state at time `0` factors out of a probability as an indicator.
* `ProbabilityTheory.Kernel.markovChainLaw_dirac_setOf_forall_lt_succ_apply_mem`: for the chain
  started at a state, the first-step decomposition of the probability that its states at the times
  `0, …, n` lie in given measurable sets.

The forms for a process on an arbitrary measure space whose path has law `markovChainLaw ν κ` are
`ProbabilityTheory.HasLaw.pair_add_markovChainLaw`,
`ProbabilityTheory.HasLaw.measure_setOf_forall_eq_markovChainLaw`, and
`ProbabilityTheory.HasLaw.measure_setOf_forall_eq_and_mem_markovChainLaw`.

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, §1.1, Theorem 1.1.3, for
  multi-step transition probabilities and the finite-dimensional distributions of a chain.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

variable {α : Type*} [MeasurableSpace α] (ν : Measure α) (κ : Kernel α α) [IsMarkovKernel κ]

/-- **The `k`-step transition law of the chain.** The joint law of the states at times `n` and
`n + k` is the time-`n` law extended by the `k`-step kernel `κ ^ k`. -/
theorem _root_.MeasureTheory.Measure.markovChainLaw_map_pair_add [SFinite ν] (n k : ℕ) :
    (markovChainLaw ν κ).map (fun x => (x n, x (n + k))) =
      ((κ ^ n : Kernel α α) ∘ₘ ν) ⊗ₘ (κ ^ k : Kernel α α) := by
  have hlast : Measurable fun w : Fin (n + 1) → α => w (Fin.last n) :=
    measurable_pi_apply (Fin.last n)
  have hprod : Measurable
      fun x : ℕ → α => ((fun i : Fin (n + 1) => x i.val), x (n + k)) := by fun_prop
  calc (markovChainLaw ν κ).map (fun x => (x n, x (n + k)))
      = ((markovChainLaw ν κ).map
          fun x => ((fun i : Fin (n + 1) => x i.val), x (n + k))).map
          (Prod.map (fun w : Fin (n + 1) → α => w (Fin.last n)) id) := by
        rw [Measure.map_map (hlast.prodMap measurable_id) hprod]
        -- Both maps send `x` to `(x n, x (n + k))`, the right one written as a composite.
        rfl
    _ = ((markovChainLaw ν κ).map fun x (i : Fin (n + 1)) => x i.val).map
          (fun w : Fin (n + 1) → α => w (Fin.last n)) ⊗ₘ (κ ^ k : Kernel α α) := by
        rw [Measure.markovChainLaw_map_prefix_eval_add_eq_compProd,
          Measure.map_prodMap_compProd_comap _ _ hlast]
    _ = _ := by
        rw [Measure.map_map hlast (by fun_prop), ← Measure.markovChainLaw_map_eval]
        -- The last coordinate of the prefix `(x 0, …, x n)` is `x n`.
        rfl

/-- **The finite-dimensional laws of the chain at arbitrary times.** For nondecreasing times
`t 0 ≤ … ≤ t (k + 1)`, the joint law of `(X (t 0), …, X (t k))` and of `X (t (k + 1))` is the law
of the first `k + 1` observations extended by the kernel `κ ^ (t (k + 1) - t k)` of the last gap,
out of the last of them. With `MeasureTheory.Measure.markovChainLaw_map_eval` for the first
observation, this recursion determines the law of the chain at every finite set of times. -/
theorem _root_.MeasureTheory.Measure.markovChainLaw_map_comp_init_last_eq_compProd [SFinite ν]
    {k : ℕ} {t : Fin (k + 2) → ℕ} (ht : Monotone t) :
    (markovChainLaw ν κ).map
        (fun x => ((fun i : Fin (k + 1) => x (t i.castSucc)), x (t (Fin.last (k + 1))))) =
      ((markovChainLaw ν κ).map fun x (i : Fin (k + 1)) => x (t i.castSucc)) ⊗ₘ
        (κ ^ (t (Fin.last (k + 1)) - t (Fin.last k).castSucc)).comap
          (fun w : Fin (k + 1) → α => w (Fin.last k)) (measurable_pi_apply _) := by
  set n := t (Fin.last k).castSucc
  set d := t (Fin.last (k + 1)) - n
  have hle : ∀ i : Fin (k + 1), t i.castSucc < n + 1 := fun i =>
    Nat.lt_succ_of_le (ht (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i)))
  have hnd : n + d = t (Fin.last (k + 1)) :=
    Nat.add_sub_cancel' (ht (Fin.le_last _))
  -- Subsample the prefix `(X 0, …, X n)` at the first `k + 1` observation times.
  let f : (Fin (n + 1) → α) → (Fin (k + 1) → α) := fun w i => w ⟨t i.castSucc, hle i⟩
  have hf : Measurable f := by fun_prop
  have hpre : Measurable fun x : ℕ → α => fun i : Fin (n + 1) => x i.val := by fun_prop
  have hkern : (κ ^ d).comap (fun w : Fin (n + 1) → α => w (Fin.last n)) (measurable_pi_apply _) =
      ((κ ^ d).comap (fun w : Fin (k + 1) → α => w (Fin.last k)) (measurable_pi_apply _)).comap
        f hf := by
    ext w s _
    simp only [Kernel.comap_apply, f]
    -- `Fin.last n` is `⟨t (Fin.last k).castSucc, _⟩` by definition of `n`.
    rfl
  have hobs : (fun x : ℕ → α => ((fun i : Fin (k + 1) => x (t i.castSucc)),
      x (t (Fin.last (k + 1))))) =
      Prod.map f id ∘ fun x => ((fun i : Fin (n + 1) => x i.val), x (n + d)) := by
    funext x
    simp only [Function.comp_apply, Prod.map, f, hnd, id]
  rw [hobs, ← Measure.map_map (hf.prodMap measurable_id) (hpre.prodMk (measurable_pi_apply _)),
    Measure.markovChainLaw_map_prefix_eval_add_eq_compProd, hkern,
    Measure.map_prodMap_compProd_comap _ _ hf, Measure.map_map hf hpre]
  -- Subsampling the prefix at the observation times reads off `x (t i)` for `i ≤ k`.
  rfl

/-- **Cylinder measures of the chain.** On a state space with measurable singletons, for
nondecreasing times `t 0 ≤ … ≤ t k`, the measure of the event that the chain visits `w 0, …, w k`
at those times is the time-`t 0` weight of `w 0` times the product of the multi-step transition
weights over the gaps. This holds for every initial measure `ν`. -/
theorem _root_.MeasureTheory.Measure.markovChainLaw_setOf_forall_apply_eq
    [MeasurableSingletonClass α] (k : ℕ) {t : Fin (k + 1) → ℕ} (ht : Monotone t)
    (w : Fin (k + 1) → α) :
    markovChainLaw ν κ {x | ∀ i, x (t i) = w i} =
      ((κ ^ t 0 : Kernel α α) ∘ₘ ν) {w 0} *
        ∏ i : Fin k, (κ ^ (t i.succ - t i.castSucc)) (w i.castSucc) {w i.succ} := by
  induction k with
  | zero =>
    have hset : {x : ℕ → α | ∀ i : Fin 1, x (t i) = w i} = {x | x (t 0) = w 0} := by
      ext x
      simp [Fin.forall_fin_one]
    rw [hset, Measure.markovChainLaw_setOf_apply_eq_comp]
    simp
  | succ k ih =>
    set n := t (Fin.last k).castSucc
    have hle : ∀ i : Fin (k + 1), t i.castSucc ≤ n := fun i =>
      ht (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i))
    have hnd : n + (t (Fin.last (k + 1)) - n) = t (Fin.last (k + 1)) :=
      Nat.add_sub_cancel' (ht (Fin.le_last _))
    set C := {x : ℕ → α | ∀ i : Fin (k + 1), x (t i.castSucc) = w i.castSucc}
    have hC : MeasurableSet[Filtration.piLE n] C := by
      rw [show C = blockCylinder (fun j (x : ℕ → α) => x j) (fun i => t i.castSucc)
          (fun i => {w i.castSucc}) by ext x; simp [C]]
      exact @measurableSet_blockCylinder _ _ (Filtration.piLE n) _ _ _ _ _
        (fun i => Filtration.adapted_piLE.measurable_le (hle i))
        (fun _ => measurableSet_singleton _)
    have hset : {x : ℕ → α | ∀ i, x (t i) = w i} =
        C ∩ (fun x => x (n + (t (Fin.last (k + 1)) - n))) ⁻¹' {w (Fin.last (k + 1))} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        hnd, C]
      exact Fin.forall_fin_succ'
    rw [hset,
      Measure.markovChainLaw_inter_preimage_eval_add_of_const ν κ hC (fun x hx => hx (Fin.last k))
        (measurableSet_singleton _),
      ih (t := fun i => t i.castSucc) (ht.comp Fin.strictMono_castSucc.monotone)
        (fun i => w i.castSucc), Fin.prod_univ_castSucc]
    simp only [Fin.castSucc_zero, Fin.succ_last, Fin.succ_castSucc, n]
    ring

/-- **Cylinder-and-event measures of the chain.** On a state space with measurable singletons,
for nondecreasing times `t 0 ≤ … ≤ t k`, gap `d`, and a measurable set `B`, the measure of the
event that the chain visits `w 0, …, w k` at times `t 0, …, t k` and lies in `B` at time
`t k + d` is the cylinder mass multiplied by `(κ ^ d) (w k) B`. This holds for every initial
measure `ν`. -/
theorem _root_.MeasureTheory.Measure.markovChainLaw_setOf_forall_apply_eq_and_mem
    [MeasurableSingletonClass α] (k : ℕ) {t : Fin (k + 1) → ℕ} (ht : Monotone t) (d : ℕ)
    (w : Fin (k + 1) → α) {B : Set α} (hB : MeasurableSet B) :
    markovChainLaw ν κ {x | (∀ i, x (t i) = w i) ∧ x (t (Fin.last k) + d) ∈ B} =
      ((κ ^ t 0 : Kernel α α) ∘ₘ ν) {w 0} *
        (∏ i : Fin k, (κ ^ (t i.succ - t i.castSucc)) (w i.castSucc) {w i.succ}) *
        (κ ^ d : Kernel α α) (w (Fin.last k)) B := by
  have hC : MeasurableSet[Filtration.piLE (t (Fin.last k))] {x : ℕ → α | ∀ i, x (t i) = w i} := by
    rw [show {x : ℕ → α | ∀ i, x (t i) = w i} =
        blockCylinder (fun j (x : ℕ → α) => x j) t (fun i => {w i}) by ext x; simp]
    exact @measurableSet_blockCylinder _ _ (Filtration.piLE (t (Fin.last k))) _ _ _ _ _
      (fun i => Filtration.adapted_piLE.measurable_le (ht (Fin.le_last i)))
      (fun _ => measurableSet_singleton _)
  -- Splitting the conjunction turns the trailing membership into a preimage.
  have hset : {x : ℕ → α | (∀ i, x (t i) = w i) ∧ x (t (Fin.last k) + d) ∈ B} =
      {x | ∀ i, x (t i) = w i} ∩ (fun x => x (t (Fin.last k) + d)) ⁻¹' B := rfl
  rw [hset,
    Measure.markovChainLaw_inter_preimage_eval_add_of_const ν κ hC (fun x hx => hx (Fin.last k)) hB,
    Measure.markovChainLaw_setOf_forall_apply_eq ν κ k ht w]

/-- For the chain started at `a`, the probability of an event `F` together with the state at time
`0` being in `B` is the indicator of `B` at `a` times the probability of `F`. The event `F` need not
be measurable. -/
theorem _root_.ProbabilityTheory.Kernel.markovChainLaw_dirac_setOf_apply_zero_mem_inter
    {B : Set α} (hB : MeasurableSet B) (a : α) (F : Set (ℕ → α)) :
    markovChainLaw (Measure.dirac a) κ ({x | x 0 ∈ B} ∩ F) =
      B.indicator 1 a * markovChainLaw (Measure.dirac a) κ F := by
  have h0 := markovChainLaw_dirac_ae_apply_zero_mem_iff κ hB a
  by_cases ha : a ∈ B
  · rw [Set.indicator_of_mem ha, Pi.one_apply, one_mul]
    exact measure_congr (inter_ae_eq_right_of_ae_eq_univ
      (Filter.eventuallyEqSet_univ.2 (h0.mono fun x hx => hx.2 ha)))
  · rw [Set.indicator_of_notMem ha, zero_mul]
    exact measure_eq_zero_iff_ae_notMem.2 (h0.mono fun x hx hx' => ha (hx.1 hx'.1))

/-- **First-step decomposition of a cylinder.** For the chain started at `a`, the probability that
its states at the times `0, …, n` lie in `B 0, …, B n` is the indicator of `B 0` at `a` times the
probability that the states of the chain at the times `0, …, n - 1` lie in `B 1, …, B n`, averaged
over the first step from `a`. -/
theorem _root_.ProbabilityTheory.Kernel.markovChainLaw_dirac_setOf_forall_lt_succ_apply_mem
    {n : ℕ} {B : ℕ → Set α} (hB : ∀ i, MeasurableSet (B i)) (a : α) :
    markovChainLaw (Measure.dirac a) κ {x | ∀ i < n + 1, x i ∈ B i} =
      (B 0).indicator 1 a *
        ∫⁻ y, markovChainLaw (Measure.dirac y) κ {x | ∀ i < n, x i ∈ B (i + 1)} ∂κ a := by
  have hF : MeasurableSet {x : ℕ → α | ∀ i < n, x i ∈ B (i + 1)} := by
    simp only [Set.ofPred_forall]
    exact .iInter fun i => .iInter fun _ => measurable_pi_apply i (hB _)
  have h1 := markovChainLaw_dirac_preimage_shift_iterate (κ := κ) 1 hF a
  rw [pow_one, Function.iterate_one] at h1
  rw [← h1, ← κ.markovChainLaw_dirac_setOf_apply_zero_mem_inter (hB 0)]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, shift_apply,
    Nat.forall_lt_succ_left']

/-! ### The mass of a single infinite path -/

/-- The mass of an infinite path for a finite initial measure. -/
private theorem markovChainLaw_singleton_of_isFiniteMeasure [MeasurableSingletonClass α]
    [IsFiniteMeasure ν] (a : ℕ → α) :
    markovChainLaw ν κ {a} = ν {a 0} * ∏' n, κ (a n) {a (n + 1)} := by
  -- The cylinder of length `n + 1` around `a` is the event that the prefix up to time `n` agrees.
  have hcyl (n : ℕ) : PiNat.cylinder a (n + 1) =
      (fun x (i : Fin (n + 1)) => x i.val) ⁻¹' {fun i => a i.val} := by
    ext x
    simp [PiNat.mem_cylinder_iff, funext_iff, Fin.forall_iff]
  have hmeas (n : ℕ) : MeasurableSet (PiNat.cylinder a n) := by
    rw [PiNat.cylinder_eq_pi]
    exact .pi (Finset.countable_toSet _) fun _ _ => measurableSet_singleton _
  -- The path `a` is the decreasing intersection of its cylinders.
  have hlim := tendsto_measure_iInter_atTop (μ := markovChainLaw ν κ)
    (fun n => (hmeas n).nullMeasurableSet) (fun _ _ h => PiNat.cylinder_anti a h)
    ⟨0, measure_ne_top _ _⟩
  rw [PiNat.iInter_cylinder, ← Filter.tendsto_add_atTop_iff_nat 1] at hlim
  refine tendsto_nhds_unique hlim ?_
  have hprod := (ENNReal.multipliable_of_le_one
    (f := fun n => κ (a n) {a (n + 1)}) fun _ => prob_le_one).hasProd.tendsto_prod_nat
  refine (ENNReal.Tendsto.const_mul hprod (.inr (measure_ne_top ν {a 0}))).congr fun n => ?_
  rw [Finset.prod_range, Function.comp_apply, hcyl, ← Measure.map_apply (by fun_prop)
    (measurableSet_singleton _), markovChainLaw_map_prefix_apply_singleton]
  simp

/-- **The mass of an infinite path.** On a state space with measurable singletons, the mass that a
homogeneous Markov chain gives to a single infinite path is the initial weight of its first state
times the infinite product of the transition weights along it. This holds for every initial
measure `ν`. -/
theorem _root_.MeasureTheory.Measure.markovChainLaw_singleton [MeasurableSingletonClass α]
    (a : ℕ → α) :
    markovChainLaw ν κ {a} = ν {a 0} * ∏' n, κ (a n) {a (n + 1)} := by
  rw [Measure.markovChainLaw_eq_comp,
    Measure.bind_apply (measurableSet_singleton a) (Kernel.aemeasurable _)]
  have hx (x : α) : κ.markovChainKernel x {a} =
      ({a 0} : Set α).indicator (fun _ => ∏' n, κ (a n) {a (n + 1)}) x := by
    rw [Kernel.markovChainKernel_apply, markovChainLaw_singleton_of_isFiniteMeasure,
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    by_cases h : x = a 0 <;> simp [h]
  rw [lintegral_congr hx, lintegral_indicator (measurableSet_singleton _), setLIntegral_const,
    mul_comm]

variable {ν κ} in
/-- **An infinite path of positive probability.** A homogeneous Markov chain follows the infinite
path `a` with positive mass when it starts at `a 0` with positive mass, every step of `a` has
positive probability, and the probabilities `κ (a n) {a (n + 1)}ᶜ` of leaving `a` are summable. -/
theorem _root_.MeasureTheory.Measure.markovChainLaw_singleton_ne_zero [MeasurableSingletonClass α]
    {a : ℕ → α} (h₀ : ν {a 0} ≠ 0) (hstep : ∀ n, κ (a n) {a (n + 1)} ≠ 0)
    (hsum : ∑' n, κ (a n) {a (n + 1)}ᶜ ≠ ∞) :
    markovChainLaw ν κ {a} ≠ 0 := by
  rw [Measure.markovChainLaw_singleton]
  refine mul_ne_zero h₀ (ENNReal.tprod_ne_zero_of_tsum_one_sub_ne_top hstep ?_)
  simpa only [prob_compl_eq_one_sub (measurableSet_singleton _)] using hsum

section Process

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → α}

/-- **The `k`-step transition law of a Markov chain.** If the path of `X` has law
`markovChainLaw ν κ`, then the pair `(X n, X (n + k))` has law `((κ ^ n) ∘ₘ ν) ⊗ₘ κ ^ k`. -/
theorem _root_.ProbabilityTheory.HasLaw.pair_add_markovChainLaw [SFinite ν]
    (h : HasLaw (fun ω n => X n ω) (markovChainLaw ν κ) μ) (n k : ℕ) :
    HasLaw (fun ω => (X n ω, X (n + k) ω))
      (((κ ^ n : Kernel α α) ∘ₘ ν) ⊗ₘ (κ ^ k : Kernel α α)) μ := by
  rw [← Measure.markovChainLaw_map_pair_add]
  exact (hasLaw_map
    ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + k))).aemeasurable).comp h

/-- **Cylinder probabilities of a Markov chain.** If the path of `X` has law
`markovChainLaw ν κ` on a state space with measurable singletons, then for nondecreasing times
`t 0 ≤ … ≤ t k` the probability that `X` visits `w 0, …, w k` at those times is given by the
product formula of `MeasureTheory.Measure.markovChainLaw_setOf_forall_apply_eq`. -/
theorem _root_.ProbabilityTheory.HasLaw.measure_setOf_forall_eq_markovChainLaw
    [MeasurableSingletonClass α] (h : HasLaw (fun ω n => X n ω) (markovChainLaw ν κ) μ) (k : ℕ)
    {t : Fin (k + 1) → ℕ} (ht : Monotone t) (w : Fin (k + 1) → α) :
    μ {ω | ∀ i, X (t i) ω = w i} =
      ((κ ^ t 0 : Kernel α α) ∘ₘ ν) {w 0} *
        ∏ i : Fin k, (κ ^ (t i.succ - t i.castSucc)) (w i.castSucc) {w i.succ} := by
  have hS : MeasurableSet {x : ℕ → α | ∀ i, x (t i) = w i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurable_pi_apply _ (measurableSet_singleton _)
  rw [← Measure.markovChainLaw_setOf_forall_apply_eq ν κ k ht w, ← h.map_eq,
    Measure.map_apply₀ h.aemeasurable hS.nullMeasurableSet]
  -- The preimage of the path cylinder under the path map is the cylinder event of `X`.
  rfl

variable {ν κ} in
/-- **Cylinder-and-event measures of a Markov chain.** If the path of `X` has law
`markovChainLaw ν κ` on a state space with measurable singletons, then for nondecreasing times
`t 0 ≤ … ≤ t k`, gap `d`, and a measurable set `B`, the measure of the event that `X` visits
`w 0, …, w k` at those times and lies in `B` at time `t k + d` is given by
`MeasureTheory.Measure.markovChainLaw_setOf_forall_apply_eq_and_mem`. -/
theorem _root_.ProbabilityTheory.HasLaw.measure_setOf_forall_eq_and_mem_markovChainLaw
    [MeasurableSingletonClass α] (h : HasLaw (fun ω n => X n ω) (markovChainLaw ν κ) μ) (k : ℕ)
    {t : Fin (k + 1) → ℕ} (ht : Monotone t) (d : ℕ) (w : Fin (k + 1) → α) {B : Set α}
    (hB : MeasurableSet B) :
    μ {ω | (∀ i, X (t i) ω = w i) ∧ X (t (Fin.last k) + d) ω ∈ B} =
      ((κ ^ t 0 : Kernel α α) ∘ₘ ν) {w 0} *
        (∏ i : Fin k, (κ ^ (t i.succ - t i.castSucc)) (w i.castSucc) {w i.succ}) *
        (κ ^ d : Kernel α α) (w (Fin.last k)) B := by
  have hC : MeasurableSet {x : ℕ → α | ∀ i, x (t i) = w i} := by
    rw [show {x : ℕ → α | ∀ i, x (t i) = w i} =
        blockCylinder (fun j (x : ℕ → α) => x j) t (fun i => {w i}) by ext x; simp]
    exact measurableSet_blockCylinder (fun i => measurable_pi_apply (t i))
      (fun _ => measurableSet_singleton _)
  have hS : MeasurableSet {x : ℕ → α | (∀ i, x (t i) = w i) ∧ x (t (Fin.last k) + d) ∈ B} :=
    hC.inter (measurable_pi_apply _ hB)
  rw [h.measure_eq hS, Measure.markovChainLaw_setOf_forall_apply_eq_and_mem ν κ k ht d w hB]

end Process

end TauCeti.Probability
