/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.FiniteEntrance
public import TauCeti.Probability.MarkovChain.Reachability
public import TauCeti.Probability.Kernel.ClosedClass.Basic
public import TauCeti.Probability.MarkovChain.MarkovProperty
public import TauCeti.Probability.MarkovChain.Recurrence
import TauCeti.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.Probability.Process.HittingTime.Basic

/-!
# Entrance into closed communicating classes and restriction of path laws

Every finite-state Markov chain almost surely enters a closed communicating class.
More precisely, almost every path has a finite time after which it stays in one such
class. The class and entrance time may depend on the path, and no irreducibility
assumption is made. Both assertions hold for arbitrary initial measures and transfer
to processes on arbitrary measurable sample spaces through their path laws.

The structural accessibility theorem for finite kernels and the finite-state hitting
theorem supply entrance. Reachability along almost every chain path then supplies
permanence in the entered class; no stopping-time or conditional-law choice is needed.

Almost every path that has entered a measurable closed set stays there, so the measures of the
events of being in that set at time `n` converge to the measure of the event of ever entering it,
and almost every path enters it exactly when the path seen from any later time does. These
statements hold on every state space. For an absorbing state they are the case of a closed
singleton, and need only that singleton to be measurable.

Restricting a Markov kernel to a measurable closed set preserves the entire trajectory law
under the inclusion of paths, not just its finite-time transition probabilities. In particular,
entrance and positive-return times have the same laws and the same extended nonnegative means
(`Kernel.meanReturnTime_subtype`). Recurrence and transience are therefore unchanged by
restriction, without requiring measurable singletons.

These identities allow results for chains on a finite closed communicating class to be used
in an ambient, possibly infinite state space. The initial law may be any measure on the
subtype. No countability, measurable singletons, or topology on the state space are needed for
subtype restriction. The Markov instance for the restricted kernel is equivalent to closedness by
`Kernel.isMarkovKernel_subtype_iff_isClosedSet`.

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press (1997), §§1.2–1.3 and 1.5.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S] [Finite S] [MeasurableSingletonClass S]

omit [MeasurableSingletonClass S] in
private theorem exists_pow_apply_isClosedSet_communicatingClass_pos (κ : Kernel S S)
    (x : S) :
    ∃ n, 0 < (κ ^ n) x {y | κ.IsClosedSet (κ.communicatingClass y)} := by
  obtain ⟨y, hxy, hy⟩ := κ.exists_reaches_isClosedSet_communicatingClass x
  obtain ⟨n, hn⟩ := (reaches_def x y).mp hxy
  exact ⟨n, hn.trans_le (measure_mono (singleton_subset_iff.2 hy))⟩

/-- A finite-state chain almost surely enters the union of its closed communicating
classes. Entrance includes time zero, and the initial measure need not be finite. -/
theorem ae_hittingAfter_isClosedSet_communicatingClass_ne_top (κ : Kernel S S)
    [IsMarkovKernel κ] (ν : Measure S) :
    ∀ᵐ w ∂markovChainLaw ν κ,
      Function.hittingAfter w {x | κ.IsClosedSet (κ.communicatingClass x)} 0 ≠ ⊤ := by
  exact κ.ae_hittingAfter_ne_top_of_finite (Set.toFinite _).measurableSet
    (κ.exists_pow_apply_isClosedSet_communicatingClass_pos) ν

/-- Almost every path of a finite-state chain eventually stays in a single closed
communicating class. Both its representative and the time may depend on the path. -/
theorem ae_exists_forall_mem_isClosedSet_communicatingClass (κ : Kernel S S)
    [IsMarkovKernel κ] (ν : Measure S) :
    ∀ᵐ w ∂markovChainLaw ν κ, ∃ n,
      κ.IsClosedSet (κ.communicatingClass (w n)) ∧
        ∀ m, n ≤ m → w m ∈ κ.communicatingClass (w n) := by
  filter_upwards [κ.ae_hittingAfter_isClosedSet_communicatingClass_ne_top ν,
    κ.ae_forall_reaches ν] with w hhit hreach
  have hex : ∃ n, κ.IsClosedSet (κ.communicatingClass (w n)) := by
    simpa only [ne_eq, Function.hittingAfter_eq_top_iff, zero_le, forall_const, mem_ofPred_eq,
      not_forall, not_not] using hhit
  obtain ⟨n, hn⟩ := hex
  refine ⟨n, hn, fun m hnm => ?_⟩
  exact isClosedSet_iff_forall_reaches_mem.mp hn (w n)
    (by simp) (w m) (hreach n m hnm)

end ProbabilityTheory.Kernel

namespace ProbabilityTheory.HasLaw

variable {S Ω : Type*} [MeasurableSpace S] [Finite S] [MeasurableSingletonClass S]
  [MeasurableSpace Ω] {κ : Kernel S S} [IsMarkovKernel κ]
  {ν : Measure S} {μ : Measure Ω} {X : ℕ → Ω → S}

/-- Every realization of a finite-state chain almost surely enters the union of its
closed communicating classes. The entrance time is zero if the initial state is in it. -/
theorem ae_hittingAfter_isClosedSet_communicatingClass_ne_top
    (h : HasLaw (fun ω n => X n ω) (markovChainLaw ν κ) μ) :
    ∀ᵐ ω ∂μ,
      Function.hittingAfter (X · ω) {x | κ.IsClosedSet (κ.communicatingClass x)} 0 ≠ ⊤ := by
  exact h.ae_hittingAfter_ne_top_of_finite (Set.toFinite _).measurableSet
    (κ.exists_pow_apply_isClosedSet_communicatingClass_pos)

/-- Almost every path of any realization of a finite-state chain eventually stays in
one closed communicating class. No canonical sample space is imposed. -/
theorem ae_exists_forall_mem_isClosedSet_communicatingClass
    (h : HasLaw (fun ω n => X n ω) (markovChainLaw ν κ) μ) :
    ∀ᵐ ω ∂μ, ∃ n,
      κ.IsClosedSet (κ.communicatingClass (X n ω)) ∧
        ∀ m, n ≤ m → X m ω ∈ κ.communicatingClass (X n ω) := by
  have hm : MeasurableSet {w : ℕ → S | ∃ n,
      κ.IsClosedSet (κ.communicatingClass (w n)) ∧
        ∀ m, n ≤ m → w m ∈ κ.communicatingClass (w n)} := by
    simp only [ofPred_exists, ofPred_and, ofPred_forall]
    measurability
  exact (h.ae_iff (measurableSet_setOfPred.1 hm)).2
    (κ.ae_exists_forall_mem_isClosedSet_communicatingClass ν)

end ProbabilityTheory.HasLaw

/-! ### Permanence in a closed set -/

namespace ProbabilityTheory.Kernel

open Filter
open scoped Topology

variable {S : Type*} [MeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ] {s : Set S}

/-- A closed set of states is never left: almost every chain path that is in a measurable closed
set `s` at some time is in `s` at every later time. -/
theorem IsClosedSet.ae_markovChainLaw_mem_of_le (hclosed : κ.IsClosedSet s) (hs : MeasurableSet s)
    (ν : Measure S) :
    ∀ᵐ w ∂markovChainLaw ν κ, ∀ m n, m ≤ n → w m ∈ s → w n ∈ s := by
  have hset : MeasurableSet {w : ℕ → S | ∀ m n, m ≤ n → w m ∈ s → w n ∈ s} := by
    simp only [ofPred_forall]
    measurability
  have hdirac (x : S) : ∀ᵐ w ∂markovChainLaw (Measure.dirac x) κ,
      ∀ m n, m ≤ n → w m ∈ s → w n ∈ s := by
    -- a single step never leaves `s`
    have hstep : ∀ᵐ w ∂markovChainLaw (Measure.dirac x) κ, ∀ n, w n ∈ s → w (n + 1) ∈ s := by
      refine ae_all_iff.2 fun n => ?_
      have hp : MeasurableSet {p : S × S | p.1 ∈ s → p.2 ∈ s} := by measurability
      apply (ae_map_iff (μ := markovChainLaw (Measure.dirac x) κ)
        (p := fun p : S × S => p.1 ∈ s → p.2 ∈ s)
        (f := fun w : ℕ → S => (w n, w (n + 1))) (by fun_prop) hp).1
      rw [markovChainLaw_map_pair_succ, Measure.ae_compProd_iff hp]
      refine ae_of_all _ fun y => ?_
      by_cases hy : y ∈ s
      · filter_upwards [ae_iff.2 ((isClosedSet_def κ s).1 hclosed y hy)] with z hz _ using hz
      · exact ae_of_all _ fun z h => absurd h hy
    filter_upwards [hstep] with w hw m n hmn hm
    induction n, hmn using Nat.le_induction with
    | base => exact hm
    | succ n _ ih => exact hw n ih
  rw [Measure.markovChainLaw_eq_comp]
  exact Measure.ae_comp_of_ae_ae hset (ae_of_all _ fun x => by
    simpa only [markovChainKernel_apply] using hdirac x)

/-- Almost every chain path enters a measurable closed set `s` exactly when the path seen from time
`n` does. -/
theorem IsClosedSet.setOf_exists_mem_ae_eq_preimage_shift_iterate (hclosed : κ.IsClosedSet s)
    (hs : MeasurableSet s) (ν : Measure S) (n : ℕ) :
    {w : ℕ → S | ∃ m, w m ∈ s} =ᵐ[markovChainLaw ν κ] (shift S)^[n] ⁻¹' {w | ∃ m, w m ∈ s} := by
  filter_upwards [hclosed.ae_markovChainLaw_mem_of_le hs ν] with w hw
  simp only [preimage_ofPred_eq, shift_iterate_apply]
  exact ⟨fun ⟨m, hm⟩ => ⟨m, hw m (m + n) (by omega) hm⟩, fun ⟨m, hm⟩ => ⟨m + n, hm⟩⟩

/-- The measures of the events of being in a measurable closed set `s` at time `n` converge to the
measure of the event of ever entering `s`, for every initial measure. -/
theorem IsClosedSet.tendsto_markovChainLaw_setOf_mem (hclosed : κ.IsClosedSet s)
    (hs : MeasurableSet s) (ν : Measure S) :
    Tendsto (fun n => markovChainLaw ν κ {w | w n ∈ s}) atTop
      (𝓝 (markovChainLaw ν κ {w | ∃ n, w n ∈ s})) := by
  have hU : {w : ℕ → S | ∃ n, w n ∈ s} = ⋃ n, {w | w n ∈ s} := by ext; simp
  rw [hU]
  refine (tendsto_measure_iUnion_accumulate (μ := markovChainLaw ν κ)).congr fun n => ?_
  refine measure_congr ?_
  filter_upwards [hclosed.ae_markovChainLaw_mem_of_le hs ν] with w hw
  simp only [mem_accumulate, mem_ofPred_eq]
  exact ⟨fun ⟨k, hk, hw0⟩ => hw k n hk hw0, fun h => ⟨n, le_rfl, h⟩⟩

/-- Absorption is permanent: if one step of `κ` keeps the state `a` fixed, almost every chain path
that is at `a` at some time stays at `a` at every later time. -/
theorem ae_markovChainLaw_eq_of_le {a : S} (haMeas : MeasurableSet ({a} : Set S))
    (ha : κ a = Measure.dirac a) (ν : Measure S) :
    ∀ᵐ w ∂markovChainLaw ν κ, ∀ m n, m ≤ n → w m = a → w n = a := by
  simpa only [Set.mem_singleton_iff] using
    (isClosedSet_singleton_of_apply_eq_dirac haMeas ha).ae_markovChainLaw_mem_of_le haMeas ν

/-- If one step of `κ` keeps the state `a` fixed, almost every chain path reaches `a` exactly when
the path seen from time `n` does. -/
theorem setOf_exists_eq_ae_eq_preimage_shift_iterate (κ : Kernel S S) [IsMarkovKernel κ] {a : S}
    (haMeas : MeasurableSet ({a} : Set S)) (ha : κ a = Measure.dirac a) (ν : Measure S) (n : ℕ) :
    {w : ℕ → S | ∃ m, w m = a} =ᵐ[markovChainLaw ν κ] (shift S)^[n] ⁻¹' {w | ∃ m, w m = a} := by
  simpa only [Set.mem_singleton_iff] using
    IsClosedSet.setOf_exists_mem_ae_eq_preimage_shift_iterate
      (isClosedSet_singleton_of_apply_eq_dirac haMeas ha) haMeas ν n

/-- If one step of `κ` keeps the state `a` fixed, the measures of the events of being at `a` at
time `n` converge to the measure of the event of ever reaching `a`, for every initial measure. -/
theorem tendsto_markovChainLaw_setOf_eq_of_absorbing {a : S}
    (haMeas : MeasurableSet ({a} : Set S)) (ha : κ a = Measure.dirac a) (ν : Measure S) :
    Tendsto (fun n => markovChainLaw ν κ {w | w n = a}) atTop
      (𝓝 (markovChainLaw ν κ {w | ∃ n, w n = a})) := by
  simpa only [Set.mem_singleton_iff] using
    (isClosedSet_singleton_of_apply_eq_dirac haMeas ha).tendsto_markovChainLaw_setOf_mem haMeas ν

end ProbabilityTheory.Kernel

noncomputable section

open MeasureTheory ProbabilityTheory Set
open TauCeti.Probability
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S] {s : Set S}
  (κ : Kernel S S) [IsMarkovKernel κ] (hs : MeasurableSet s)
  [hκs : IsMarkovKernel (κ.subtype hs)]

/-- Including paths of the restricted chain into the ambient space recovers the ambient
chain law, with the initial measure pushed forward by inclusion. -/
theorem markovChainLaw_map_subtype (ν : Measure s) :
    (markovChainLaw ν (κ.subtype hs)).map (fun ω n => (ω n).val) =
      markovChainLaw (ν.map Subtype.val) κ := by
  apply Measure.markovChainLaw_map_comp ν (κ.subtype hs) κ measurable_subtypeVal
  intro x
  have h := congrArg (fun η : Kernel s S => η x)
    (κ.map_subtype hs ((Kernel.isMarkovKernel_subtype_iff_isClosedSet hs).mp inferInstance))
  simpa only [Kernel.map_apply _ measurable_subtypeVal, Kernel.comap_apply] using h

include hs hκs in
/-- A chain whose initial measure is carried by a closed subtype stays in that set at all
natural times, on one event of full measure. -/
theorem ae_forall_mem_markovChainLaw_map_subtype (ν : Measure s) :
    ∀ᵐ ω ∂markovChainLaw (ν.map Subtype.val) κ, ∀ n, ω n ∈ s := by
  rw [← markovChainLaw_map_subtype κ hs ν]
  have hi : Measurable (fun ω : ℕ → s => fun n => (ω n).val) :=
    measurable_pi_iff.2 fun n => measurable_subtypeVal.comp (measurable_pi_apply n)
  exact (ae_map_iff hi.aemeasurable
    (by simpa only [ofPred_forall, preimage] using
      MeasurableSet.iInter fun n : ℕ => hs.preimage (measurable_pi_apply n))).2
      (ae_of_all _ fun ω n => (ω n).property)

/-- Entrance-time laws are preserved by restriction to a closed set. The target is pulled
back along inclusion; the lower index `m` may be zero (entrance) or one (positive return).
Nonentrance retains its value `⊤`. -/
theorem map_hittingAfter_markovChainLaw_subtype (ν : Measure s)
    {t : Set S} (ht : MeasurableSet t) (m : ℕ) :
    (markovChainLaw ν (κ.subtype hs)).map
        (fun ω ↦ Function.hittingAfter ω (Subtype.val ⁻¹' t) m) =
      (markovChainLaw (ν.map Subtype.val) κ).map
        (fun ω ↦ Function.hittingAfter ω t m) := by
  have hhit : Measurable (fun ω : ℕ → S ↦ Function.hittingAfter ω t m) :=
    measurable_hittingAfter_coord ht m
  have hi : Measurable (fun ω : ℕ → s => fun n => (ω n).val) :=
    measurable_pi_iff.2 fun n => measurable_subtypeVal.comp (measurable_pi_apply n)
  rw [← markovChainLaw_map_subtype κ hs ν, Measure.map_map hhit hi]
  -- Both hitting times use exactly the same set of indices, by target preimage membership.
  congr 1

/-- Extended mean entrance times are preserved by restriction. In particular `m = 1` and
`t = {x.val}` compare positive-return means at `x`; nonreturn contributes infinite mean. -/
theorem lintegral_hittingAfter_markovChainLaw_subtype (ν : Measure s)
    {t : Set S} (ht : MeasurableSet t) (m : ℕ) :
    (∫⁻ ω, (Function.hittingAfter ω (Subtype.val ⁻¹' t) m).recTopCoe ⊤
      (fun n => (n : ℝ≥0∞)) ∂markovChainLaw ν (κ.subtype hs)) =
    ∫⁻ ω, (Function.hittingAfter ω t m).recTopCoe ⊤
      (fun n => (n : ℝ≥0∞)) ∂markovChainLaw (ν.map Subtype.val) κ := by
  have hhit : Measurable (fun ω : ℕ → S ↦ Function.hittingAfter ω t m) :=
    measurable_hittingAfter_coord ht m
  have hhit' : Measurable (fun ω : ℕ → s ↦ Function.hittingAfter ω (Subtype.val ⁻¹' t) m) :=
    measurable_hittingAfter_coord (ht.preimage measurable_subtypeVal) m
  have hmean : Measurable (fun n : WithTop ℕ =>
      (n.recTopCoe ⊤ (fun k => (k : ℝ≥0∞)) : ℝ≥0∞)) := measurable_of_countable _
  rw [← MeasureTheory.lintegral_map hmean hhit',
    map_hittingAfter_markovChainLaw_subtype κ hs ν ht, MeasureTheory.lintegral_map hmean hhit]

private theorem markovChainLaw_dirac_subtype_map (x : s) :
    (markovChainLaw (Measure.dirac x) (κ.subtype hs)).map
        (Pi.map fun _ : ℕ => (Subtype.val : s → S)) =
      markovChainLaw (Measure.dirac x.val) κ := by
  rw [← Measure.map_dirac' measurable_subtypeVal x]
  exact markovChainLaw_map_subtype κ hs (Measure.dirac x)

/-- Restricting a Markov kernel to a closed set preserves the extended mean positive return time
of each of its states. -/
@[simp]
theorem meanReturnTime_subtype (x : s) :
    (κ.subtype hs).meanReturnTime x = κ.meanReturnTime x.val := by
  rw [meanReturnTime_def, meanReturnTime_def, ← markovChainLaw_dirac_subtype_map κ hs x,
    (MeasurableEmbedding.piMap (fun _ : ℕ => MeasurableEmbedding.subtypeVal hs)
      (Set.to_countable _)).lintegral_map]
  congr 1
  funext ω
  exact congrArg ENat.toENNReal
    (congrFun (Subtype.coe_injective.hittingAfter_singleton
      (fun n (w : ℕ → s) => w n) x 1) ω).symm

/-- Restricting to a closed set preserves and reflects recurrence of each of its states. -/
@[simp]
theorem isRecurrent_subtype_iff (x : s) :
    (κ.subtype hs).IsRecurrent x ↔ κ.IsRecurrent x.val := by
  rw [isRecurrent_iff, isRecurrent_iff, ← markovChainLaw_dirac_subtype_map κ hs x,
    (MeasurableEmbedding.piMap (fun _ : ℕ => MeasurableEmbedding.subtypeVal hs)
      (Set.to_countable _)).map_apply]
  have heq : (Pi.map fun _ : ℕ => (Subtype.val : s → S)) ⁻¹'
      {ω : ℕ → S | Function.hittingAfter ω {x.val} 1 ≠ ⊤} =
      {ω : ℕ → s | Function.hittingAfter ω {x} 1 ≠ ⊤} := by
    ext ω
    exact iff_of_eq (congrArg (· ≠ ⊤)
      (congrFun (Subtype.coe_injective.hittingAfter_singleton
        (fun n (w : ℕ → s) => w n) x 1) ω))
  rw [heq]

/-- Restricting to a closed set preserves and reflects transience of each of its states. -/
@[simp]
theorem isTransient_subtype_iff (x : s) :
    (κ.subtype hs).IsTransient x ↔ κ.IsTransient x.val := by
  simp only [isTransient_iff, isRecurrent_subtype_iff]

end ProbabilityTheory.Kernel
