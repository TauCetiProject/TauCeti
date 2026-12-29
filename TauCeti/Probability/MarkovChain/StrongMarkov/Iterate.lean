/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.StrongMarkov.Basic
public import Mathlib.Probability.ProductMeasure

/-!
# A Markov chain watched at the iterates of a stopping time

Let `τ` be a stopping time of a Markov chain and restart the path at time `τ` over and over: with
`θ ω` the path `ω` seen from time `τ ω`, the paths `ω, θ ω, θ (θ ω), …` are `ω` seen from the times
`0, D₀, D₀ + D₁, …`, where `D_k = τ (θ^k ω)`. The *skeleton* of `ω` is the sequence of states
`s_k = (θ^k ω) 0` at these times, and the `D_k` are its *durations*.

By the strong Markov property the skeleton and the durations form a Markov renewal process. This
file treats the case in which, from every state of the skeleton, the state reached at time `τ` is
independent of `τ`, and the law `ρ` of `τ` is the same for all of them. Then, for a chain started
from a probability measure, the skeleton is itself a Markov chain, the durations are independent
with law `ρ`, and the whole sequence of durations is independent of the skeleton. For an arbitrary
initial measure the joint law of the skeleton and the durations is still a product measure, which is
the form in which the result is stated.

The states of the skeleton may form a proper subset of the state space, as when `τ` is an entrance
time of that subset. They are given by a map `ι : β → α` from another state space `β`, on which the
skeleton has its own transition kernel `η`, and only starting points `ι b` are considered.

This is how the simple random walks on two successive graphs approximating a self-similar set are
compared: the walk on the finer graph, watched at its successive hits of new vertices of the
coarser one, is the walk on the coarser graph run with independent random durations.

## Main results

* `TauCeti.Probability.iterate_stoppedValue_shift_iterate`: the path `θ^k ω` is `ω` seen from time
  `D₀ + ⋯ + D_(k-1)`, as long as these durations are finite.
* `MeasureTheory.Measure.markovChainLaw_map_prodMk_iterate_stoppedValue_eq_prod`: the joint law of
  the skeleton and the durations is the product of the image under `ι` of the path law of `η` and of
  the infinite power of `ρ`, for any initial measure.

## References

* M. T. Barlow, *Diffusions on fractals*, in *Lectures on probability theory and statistics*
  (Saint-Flour, 1995), Lecture Notes in Mathematics 1690, Springer, 1998, §2, Lemma 2.15 and the
  paragraph after Lemma 2.16.
* S. Asmussen, *Applied Probability and Queues*, 2nd edition, Springer, 2003, Chapter VII, §4, for
  Markov renewal processes.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti.Probability

/-- **The iterated restart is one shift.** Restarting the path `ω` at the time `τ`, `k` times in a
row, gives `ω` seen from the sum of the `k` durations, provided that these are finite. -/
theorem iterate_stoppedValue_shift_iterate {α : Type*} {τ : (ℕ → α) → WithTop ℕ} {ω : ℕ → α}
    {k : ℕ} (h : ∀ i < k, τ ((stoppedValue (fun n => (shift α)^[n]) τ)^[i] ω) ≠ ⊤) :
    (stoppedValue (fun n => (shift α)^[n]) τ)^[k] ω =
      (shift α)^[∑ i ∈ Finset.range k,
        (τ ((stoppedValue (fun n => (shift α)^[n]) τ)^[i] ω)).untopD 0] ω := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (h k k.lt_succ_self)
    rw [Function.iterate_succ_apply', Finset.sum_range_succ, add_comm, Function.iterate_add_apply,
      ← ih fun i hi => h i (hi.trans k.lt_succ_self), stoppedValue_of_eq hn.symm, ← hn,
      WithTop.untopD_coe]

/-- The whole path space is a cylinder, so a finite measure is spanned by cylinders. -/
private def finiteSpanningSetsInSquareCylinders {γ : Type*} [MeasurableSpace γ]
    (μ : Measure (ℕ → γ)) [IsFiniteMeasure μ] :
    μ.FiniteSpanningSetsIn (squareCylinders fun _ : ℕ => {s : Set γ | MeasurableSet s}) :=
  ⟨fun _ => univ, fun _ => ⟨∅, fun _ => univ, fun _ _ => .univ, by simp⟩,
    fun _ => measure_lt_top _ _, iUnion_const _⟩

/-- A cylinder over a set of coordinates below `n`, written with a condition on each of the first
`n` coordinates. -/
private theorem mem_pi_iff_forall_lt {γ : Type*} {u : Finset ℕ} {n : ℕ} (hu : u ⊆ Finset.range n)
    (D : ℕ → Set γ) (z : ℕ → γ) :
    z ∈ (u : Set ℕ).pi D ↔ ∀ i < n, z i ∈ u.piecewise D (fun _ => univ) i := by
  refine ⟨fun H i _ => ?_, fun H i hi => ?_⟩
  · by_cases hi : i ∈ u
    · simpa [hi] using H i hi
    · simp [hi]
  · simpa [Finset.mem_coe.1 hi] using H i (Finset.mem_range.1 (hu hi))

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {κ : Kernel α α} [IsMarkovKernel κ]
  {η : Kernel β β} [IsMarkovKernel η] {τ : (ℕ → α) → WithTop ℕ} {ι : β → α} {ρ : Measure ℕ}
  [IsProbabilityMeasure ρ]

/-- The skeleton and the durations are measurable functions of the path. -/
private theorem measurable_skeleton_durations (hτ : Measurable τ) :
    Measurable fun ω => (fun k => (stoppedValue (fun n => (shift α)^[n]) τ)^[k] ω 0,
      fun k => (τ ((stoppedValue (fun n => (shift α)^[n]) τ)^[k] ω)).untopD 0) := by
  have hθ : Measurable (stoppedValue (fun n => (shift α)^[n]) τ) :=
    measurable_stoppedValue_of_countable (fun n => measurable_shift_iterate n) hτ
  exact (Measurable.of_eval fun k => (measurable_pi_apply 0).comp (hθ.iterate k)).prodMk
    (.of_eval fun k => (Measurable.of_discrete (f := fun t : WithTop ℕ => t.untopD 0)).comp
      (hτ.comp (hθ.iterate k)))

omit [IsMarkovKernel η] [IsProbabilityMeasure ρ] in
/-- The strong Markov property at `τ`, for the first duration and an event of the restarted path. -/
private theorem markovChainLaw_dirac_durations_zero_mem_inter
    (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => α)) τ) (hι : Measurable ι) {b : β}
    (h : (markovChainLaw (Measure.dirac (ι b)) κ).map
        (fun ω => (stoppedValue (fun n x => x n) τ ω, τ ω)) =
      ((η b).map ι).prod (ρ.map WithTop.some))
    (C : Set ℕ) {E : Set (ℕ → α)} (hE : MeasurableSet E) :
    markovChainLaw (Measure.dirac (ι b)) κ
        (τ ⁻¹' {t | t.untopD 0 ∈ C} ∩ {ω | τ ω ≠ ⊤} ∩
          stoppedValue (fun n => (shift α)^[n]) τ ⁻¹' E) =
      (∫⁻ y, markovChainLaw (Measure.dirac (ι y)) κ E ∂η b) * ρ C := by
  have hsome : Measurable (WithTop.some : ℕ → WithTop ℕ) := .of_discrete
  have hY : Measurable (stoppedValue (fun n (x : ℕ → α) => x n) τ) :=
    (Filtration.adapted_piLE.measurable_stoppedValue hτ).mono hτ.measurableSpace_le le_rfl
  let C' : Set (WithTop ℕ) := {t | t.untopD 0 ∈ C ∧ t ≠ ⊤}
  have hC' : MeasurableSet C' := .of_discrete
  have hρ : (ρ.map WithTop.some) C' = ρ C := by
    rw [Measure.map_apply hsome hC']
    congr 1
    ext n
    simp only [C', mem_preimage, mem_ofPred_eq, WithTop.untopD_coe, ne_eq, WithTop.coe_ne_top,
      not_false_eq_true, and_true]
  let f : α × WithTop ℕ → ℝ≥0∞ := fun p =>
    markovChainLaw (Measure.dirac p.1) κ E * C'.indicator 1 p.2
  have hg : Measurable fun x => markovChainLaw (Measure.dirac x) κ E :=
    (Measure.measurable_coe hE).comp κ.measurable_markovChainLaw_dirac
  have hC'm : Measurable (C'.indicator (1 : WithTop ℕ → ℝ≥0∞)) := measurable_one.indicator hC'
  have hf : Measurable f := (hg.comp measurable_fst).mul (hC'm.comp measurable_snd)
  rw [Measure.markovChainLaw_inter_preimage_stoppedValue_shift_iterate _ κ hτ
      (hτ.measurable (.of_discrete)) hE, ← lintegral_indicator (by exact hτ.measurable' hC')]
  calc
    _ = ∫⁻ ω, f (stoppedValue (fun n x => x n) τ ω, τ ω)
          ∂markovChainLaw (Measure.dirac (ι b)) κ := by
      refine lintegral_congr fun ω => ?_
      by_cases hω : (τ ω).untopD 0 ∈ C <;> by_cases hω' : τ ω = ⊤ <;>
        simp [f, C', indicator, hω, hω']
    _ = _ := by
      rw [← lintegral_map hf (hY.prodMk hτ.measurable'), h,
        lintegral_prod_mul hg.aemeasurable hC'm.aemeasurable, lintegral_map hg hι,
        lintegral_indicator_one hC', hρ]

omit [IsMarkovKernel η] [IsProbabilityMeasure ρ] in
/-- One step of the induction: the first state and the first duration, followed by an event of the
restarted path. -/
private theorem markovChainLaw_dirac_setOf_apply_zero_mem_and_durations_zero_mem
    (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => α)) τ) (hι : Measurable ι) {b : β}
    (h : (markovChainLaw (Measure.dirac (ι b)) κ).map
        (fun ω => (stoppedValue (fun n x => x n) τ ω, τ ω)) =
      ((η b).map ι).prod (ρ.map WithTop.some))
    {B : Set α} (hB : MeasurableSet B) (C : Set ℕ) {E : Set (ℕ → α)} (hE : MeasurableSet E) :
    markovChainLaw (Measure.dirac (ι b)) κ
        {ω | ω 0 ∈ B ∧ (τ ω).untopD 0 ∈ C ∧ stoppedValue (fun n => (shift α)^[n]) τ ω ∈ E} =
      B.indicator 1 (ι b) * ((∫⁻ y, markovChainLaw (Measure.dirac (ι y)) κ E ∂η b) * ρ C) := by
  -- The law of `τ` is carried by `ℕ`, so `τ` is almost surely finite.
  have hfin : ∀ᵐ ω ∂markovChainLaw (Measure.dirac (ι b)) κ, τ ω ≠ ⊤ := by
    have hY : Measurable (stoppedValue (fun n (x : ℕ → α) => x n) τ) :=
      (Filtration.adapted_piLE.measurable_stoppedValue hτ).mono hτ.measurableSpace_le le_rfl
    refine ae_of_ae_map (p := fun p : α × WithTop ℕ => p.2 ≠ ⊤)
      (hY.prodMk hτ.measurable').aemeasurable ?_
    rw [h]
    refine Measure.quasiMeasurePreserving_snd.ae (p := fun t : WithTop ℕ => t ≠ ⊤) ?_
    exact (ae_map_iff (Measurable.of_discrete.aemeasurable) (.of_discrete)).2
      (.of_forall fun n => WithTop.coe_ne_top)
  have h0 := markovChainLaw_dirac_ae_apply_zero_mem_iff κ hB (ι b)
  by_cases hb : ι b ∈ B
  · rw [indicator_of_mem hb, Pi.one_apply, one_mul,
      ← markovChainLaw_dirac_durations_zero_mem_inter hτ hι h C hE]
    refine measure_congr ?_
    filter_upwards [hfin, h0] with ω h1 h2
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, h1, h2, hb, ne_eq, not_false_eq_true,
      true_and, and_true]
  · rw [indicator_of_notMem hb, zero_mul]
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h0] with ω h2 hω
    exact hb (h2.1 hω.1)

/-- The first-step decomposition of the mass of a cylinder, for the image under `ι` of a chain. -/
private theorem markovChainLaw_dirac_setOf_forall_lt_succ (hι : Measurable ι) {n : ℕ}
    {B : ℕ → Set α} (hB : ∀ i, MeasurableSet (B i)) (b : β) :
    markovChainLaw (Measure.dirac b) η {z | ∀ i < n + 1, ι (z i) ∈ B i} =
      (B 0).indicator 1 (ι b) *
        ∫⁻ y, markovChainLaw (Measure.dirac y) η {z | ∀ i < n, ι (z i) ∈ B (i + 1)} ∂η b := by
  have hF : MeasurableSet {z : ℕ → β | ∀ i < n, ι (z i) ∈ B (i + 1)} := by
    simp only [ofPred_forall]
    exact .iInter fun i => .iInter fun _ => (hι.comp (measurable_pi_apply i)) (hB _)
  have h0 := markovChainLaw_dirac_ae_apply_zero_mem_iff η (hι (hB 0)) b
  have h1 := markovChainLaw_dirac_preimage_shift_iterate (κ := η) 1 hF b
  rw [pow_one, Function.iterate_one] at h1
  by_cases hb : ι b ∈ B 0
  · rw [indicator_of_mem hb, Pi.one_apply, one_mul, ← h1]
    refine measure_congr ?_
    filter_upwards [h0] with z hz
    have hz0 : ι (z 0) ∈ B 0 := hz.2 hb
    simp only [mem_ofPred_eq, mem_preimage, shift_apply, Nat.forall_lt_succ_left', hz0, true_and]
  · rw [indicator_of_notMem hb, zero_mul]
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h0] with z hz hz'
    exact hb (hz.1 (hz' 0 n.succ_pos))

/-- The masses of cylinders under the joint law of the skeleton and the durations. -/
private theorem markovChainLaw_dirac_setOf_forall_lt_skeleton_mem_and_durations_mem
    (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => α)) τ) (hι : Measurable ι)
    (h : ∀ b, (markovChainLaw (Measure.dirac (ι b)) κ).map
        (fun ω => (stoppedValue (fun n x => x n) τ ω, τ ω)) =
      ((η b).map ι).prod (ρ.map WithTop.some))
    (n : ℕ) {B : ℕ → Set α} (hB : ∀ i, MeasurableSet (B i)) (C : ℕ → Set ℕ) (b : β) :
    markovChainLaw (Measure.dirac (ι b)) κ
        {ω | ∀ i < n, (stoppedValue (fun n => (shift α)^[n]) τ)^[i] ω 0 ∈ B i ∧
          (τ ((stoppedValue (fun n => (shift α)^[n]) τ)^[i] ω)).untopD 0 ∈ C i} =
      markovChainLaw (Measure.dirac b) η {z | ∀ i < n, ι (z i) ∈ B i} *
        ∏ i ∈ Finset.range n, ρ (C i) := by
  have hθ : Measurable (stoppedValue (fun n => (shift α)^[n]) τ) :=
    measurable_stoppedValue_of_countable (fun n => measurable_shift_iterate n) hτ.measurable'
  induction n generalizing B C b with
  | zero => simp
  | succ n ih =>
    have hE : MeasurableSet {ω | ∀ i < n,
        (stoppedValue (fun n => (shift α)^[n]) τ)^[i] ω 0 ∈ B (i + 1) ∧
          (τ ((stoppedValue (fun n => (shift α)^[n]) τ)^[i] ω)).untopD 0 ∈ C (i + 1)} := by
      simp only [ofPred_forall, ofPred_and]
      refine .iInter fun i => .iInter fun _ => .inter ?_ ?_
      · exact ((measurable_pi_apply 0).comp (hθ.iterate i)) (hB _)
      · exact (hτ.measurable'.comp (hθ.iterate i))
          (.of_discrete (s := {t | t.untopD 0 ∈ C (i + 1)}))
    rw [markovChainLaw_dirac_setOf_forall_lt_succ hι hB b, Finset.prod_range_succ']
    calc
      _ = markovChainLaw (Measure.dirac (ι b)) κ {ω | ω 0 ∈ B 0 ∧ (τ ω).untopD 0 ∈ C 0 ∧
            stoppedValue (fun n => (shift α)^[n]) τ ω ∈ {ω | ∀ i < n,
              (stoppedValue (fun n => (shift α)^[n]) τ)^[i] ω 0 ∈ B (i + 1) ∧
                (τ ((stoppedValue (fun n => (shift α)^[n]) τ)^[i] ω)).untopD 0 ∈ C (i + 1)}} := by
        congr 1
        ext ω
        simp only [mem_ofPred_eq, ← Function.iterate_succ_apply, Nat.forall_lt_succ_left',
          and_assoc, Function.iterate_zero_apply]
      _ = _ := by
        rw [markovChainLaw_dirac_setOf_apply_zero_mem_and_durations_zero_mem hτ hι (h b)
          (hB 0) (C 0) hE]
        simp only [ih (fun i => hB (i + 1)) (fun i => C (i + 1))]
        rw [lintegral_mul_const' _ _ (ENNReal.prod_ne_top fun i _ => measure_ne_top _ _)]
        ring

/-- The joint law of the skeleton and the durations, for the chain started at a state `ι b`. -/
private theorem markovChainLaw_dirac_map_skeleton_durations
    (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => α)) τ) (hι : Measurable ι)
    (h : ∀ b, (markovChainLaw (Measure.dirac (ι b)) κ).map
        (fun ω => (stoppedValue (fun n x => x n) τ ω, τ ω)) =
      ((η b).map ι).prod (ρ.map WithTop.some)) (b : β) :
    (markovChainLaw (Measure.dirac (ι b)) κ).map
        (fun ω => (fun k => (stoppedValue (fun n => (shift α)^[n]) τ)^[k] ω 0,
          fun k => (τ ((stoppedValue (fun n => (shift α)^[n]) τ)^[k] ω)).untopD 0)) =
      ((markovChainLaw (Measure.dirac b) η).map fun z k => ι (z k)).prod
        (Measure.infinitePi fun _ => ρ) := by
  classical
  have hJ : Measurable fun (z : ℕ → β) k => ι (z k) := by fun_prop
  have := (Measure.isProbabilityMeasure_map_iff (μ := markovChainLaw (Measure.dirac b) η)
    hJ.aemeasurable).2 inferInstance
  refine (Measure.prod_eq_generateFrom generateFrom_squareCylinders generateFrom_squareCylinders
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet)
      fun _ => .univ)
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet)
      fun _ => .univ)
    (finiteSpanningSetsInSquareCylinders _) (finiteSpanningSetsInSquareCylinders _) ?_).symm
  rintro _ ⟨s, B, hB, rfl⟩ _ ⟨t, C, -, rfl⟩
  -- Both cylinders constrain only the coordinates below some `n`.
  obtain ⟨n, hn⟩ := (s ∪ t).exists_nat_subset_range
  let B' : ℕ → Set α := s.piecewise B fun _ => univ
  let C' : ℕ → Set ℕ := t.piecewise C fun _ => univ
  have hB' (i : ℕ) : MeasurableSet (B' i) := by
    by_cases hi : i ∈ s <;> simp [B', hi, show MeasurableSet (B i) from hB i trivial]
  have hs := Finset.union_subset_left hn
  have ht := Finset.union_subset_right hn
  have hG := measurable_skeleton_durations hτ.measurable'
  have hBm : MeasurableSet ((s : Set ℕ).pi B) := .pi s.countable_toSet fun i _ => hB i trivial
  have hCm : MeasurableSet ((t : Set ℕ).pi C) := .pi t.countable_toSet fun _ _ => .of_discrete
  rw [Measure.map_apply hG (hBm.prod hCm), Measure.map_apply hJ hBm,
    Measure.infinitePi_pi _ fun _ _ => .of_discrete]
  have hprod : ∏ i ∈ t, ρ (C i) = ∏ i ∈ Finset.range n, ρ (C' i) := by
    rw [← Finset.prod_subset ht fun i _ hi => by simp [C', hi]]
    exact Finset.prod_congr rfl fun i hi => by simp [C', hi]
  rw [hprod, show (fun (z : ℕ → β) k => ι (z k)) ⁻¹' (s : Set ℕ).pi B =
    {z | ∀ i < n, ι (z i) ∈ B' i} from ext fun z => mem_pi_iff_forall_lt hs B _,
    ← markovChainLaw_dirac_setOf_forall_lt_skeleton_mem_and_durations_mem hτ hι h n hB' C' b]
  congr 1
  ext ω
  simp only [mem_preimage, mem_prod, mem_pi_iff_forall_lt hs, mem_pi_iff_forall_lt ht,
    mem_ofPred_eq, forall_and, B', C']

/-- **A Markov chain watched at the iterates of a stopping time.** Let `τ` be a stopping time of
the chain of `κ` and let `θ ω` be the path `ω` seen from time `τ ω`. Suppose that, for the chain
started at any of the states `ι b`, the state at time `τ` and the time `τ` are independent, the
first with the law of `ι` under `η b` and the second with a law `ρ` on `ℕ`, the same for all `b`;
in particular `τ` is almost surely finite. Start the chain from the image under `ι` of a measure
`ν`. Then the joint law of the skeleton `(θ^k ω) 0` and the durations `τ (θ^k ω)` is the product of
the image under `ι` of the path law of `η` from `ν` and of the infinite power of `ρ`.

This identity holds for any measure `ν`. When `ν` is a probability measure, it says that the
skeleton is the image under `ι` of the chain of `η` started from `ν`, that the durations are
independent with law `ρ`, and that the skeleton and the durations are independent of each other. In
general the law of the durations is the infinite power of `ρ` multiplied by the total mass of `ν`.
-/
theorem _root_.MeasureTheory.Measure.markovChainLaw_map_prodMk_iterate_stoppedValue_eq_prod
    (ν : Measure β) (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => α)) τ)
    (hι : Measurable ι)
    (h : ∀ b, (markovChainLaw (Measure.dirac (ι b)) κ).map
        (fun ω => (stoppedValue (fun n x => x n) τ ω, τ ω)) =
      ((η b).map ι).prod (ρ.map WithTop.some)) :
    (markovChainLaw (ν.map ι) κ).map
        (fun ω => (fun k => (stoppedValue (fun n => (shift α)^[n]) τ)^[k] ω 0,
          fun k => (τ ((stoppedValue (fun n => (shift α)^[n]) τ)^[k] ω)).untopD 0)) =
      ((markovChainLaw ν η).map fun z k => ι (z k)).prod (Measure.infinitePi fun _ => ρ) := by
  have hJ : Measurable fun (z : ℕ → β) k => ι (z k) := by fun_prop
  have hG := measurable_skeleton_durations hτ.measurable'
  -- Both sides are mixtures over `ν` of the laws for the chains started at one state.
  ext s hs
  rw [Measure.markovChainLaw_eq_comp, Measure.map_comp _ _ hG,
    Measure.bind_apply hs (Kernel.aemeasurable _), lintegral_map (Kernel.measurable_coe _ hs) hι,
    Measure.markovChainLaw_eq_comp, Measure.map_comp _ _ hJ, Measure.prod_apply hs,
    Measure.lintegral_bind (Kernel.aemeasurable _) (measurable_measure_prodMk_left hs).aemeasurable]
  refine lintegral_congr fun b => ?_
  rw [Kernel.map_apply _ hG, Kernel.map_apply _ hJ, Kernel.markovChainKernel_apply,
    Kernel.markovChainKernel_apply, ← Measure.prod_apply hs,
    markovChainLaw_dirac_map_skeleton_durations hτ hι h b]

end TauCeti.Probability
