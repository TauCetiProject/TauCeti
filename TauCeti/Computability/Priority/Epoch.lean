/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Priority.Initialization
public import TauCeti.Computability.Priority.Injury.Basic
public import Mathlib.Order.Bounds.Basic
import Mathlib.Algebra.Order.Interval.Set.Monoid
import Mathlib.Algebra.Order.Interval.Set.SuccPred
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Order.SuccPred.Archimedean

/-!
# Epochs of a priority requirement

Under blanket initialization, each action of a higher-priority requirement starts a new epoch.
The action scheduled at time `u` takes effect at run index `u + 1`, which belongs to the new
epoch. Stage zero starts the initial epoch even if the requirement is never initialized.

The epochs partition the run into half-open intervals. A requirement has an infinite final epoch
exactly when every higher-priority requirement acts finitely often. The interval description also
relates the separation hypothesis of the attention bounds in
`TauCeti.Priority.finite_attentionStages_and_ncard_le_succ_initializationStages` to the number of
attention stages within each epoch.

The record and injury conclusions have different hypotheses. A reset clears the record at the
start of the new epoch. For enumerations respecting higher-priority restraints, an injury to
`e` can still occur when `e` itself acts. We characterize which epoch interiors are free of
injury by containment of the injury stages in the corresponding initialization stages.

## References

* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987, Chapters VII.1–2.
-/

public section

open Set

namespace TauCeti.Priority

/-- The run indices in the epoch of priority `e` beginning at `s`. This set is empty unless
`s` is zero or an initialization stage. -/
def epoch (action : ℕ → Option ℕ) (e s : ℕ) : Set ℕ :=
  {t | IsGreatest (insert 0 (initializationStages action e) ∩ Iic t) s}

variable {action : ℕ → Option ℕ} {e s t : ℕ}

/-- The epoch start is the latest initialization through `t`, with default zero. -/
theorem mem_epoch :
    t ∈ epoch action e s ↔ IsGreatest (insert 0 (initializationStages action e) ∩ Iic t) s :=
  Iff.rfl

/-- After the start, there is no further initialization through the tested stage. -/
theorem mem_epoch_iff :
    t ∈ epoch action e s ↔ s ∈ insert 0 (initializationStages action e) ∧ s ≤ t ∧
      ∀ u ∈ Ioc s t, u ∉ initializationStages action e := by
  rw [mem_epoch]
  refine ⟨fun h => ⟨h.1.1, h.1.2, fun u hu hi =>
    hu.1.not_ge (h.2 ⟨mem_insert_of_mem _ hi, hu.2⟩)⟩, ?_⟩
  rintro ⟨hs, hst, h⟩
  refine ⟨⟨hs, hst⟩, ?_⟩
  rintro u ⟨hu, hut⟩
  rcases mem_insert_iff.mp hu with rfl | hi
  · exact Nat.zero_le _
  · exact le_of_not_gt fun hsu => h u ⟨hsu, hut⟩ hi

/-- In schedule coordinates the excluded higher-priority actions lie in `[s,t)`. -/
theorem mem_epoch_iff_forall_action_ne :
    t ∈ epoch action e s ↔ s ∈ insert 0 (initializationStages action e) ∧ s ≤ t ∧
      ∀ u ∈ Ico s t, ∀ i < e, action u ≠ some i := by
  rw [mem_epoch_iff, ← Ico_add_one_add_one_eq_Ioc, ← image_add_const_Ico, forall_mem_image]
  simp only [succ_mem_initializationStages, not_exists, not_and]

/-- A stage starts its own epoch exactly at zero and at resets. -/
@[simp] theorem self_mem_epoch_iff :
    s ∈ epoch action e s ↔ s ∈ insert 0 (initializationStages action e) := by
  simp [mem_epoch_iff]

/-- The nonempty epochs are indexed by zero and the initialization stages. -/
@[simp] theorem epoch_nonempty_iff :
    (epoch action e s).Nonempty ↔ s ∈ insert 0 (initializationStages action e) :=
  ⟨fun ⟨_, ht⟩ => (mem_epoch_iff.mp ht).1, fun hs => ⟨s, self_mem_epoch_iff.mpr hs⟩⟩

/-- Stage zero belongs only to the initial epoch. -/
@[simp] theorem zero_mem_epoch_iff : 0 ∈ epoch action e s ↔ s = 0 := by
  simp +contextual [mem_epoch_iff]

/-- Priority zero has a single epoch, starting at zero. -/
@[simp] theorem mem_epoch_zero_iff : t ∈ epoch action 0 s ↔ s = 0 := by
  simp +contextual [mem_epoch_iff]

/-- Every stage belongs to exactly one epoch, even for infinitely many initializations. -/
theorem existsUnique_mem_epoch (action : ℕ → Option ℕ) (e t : ℕ) :
    ∃! s, t ∈ epoch action e s := by
  have hb : BddAbove (insert 0 (initializationStages action e) ∩ Iic t) :=
    ⟨t, fun _ h => h.2⟩
  obtain ⟨s, hs⟩ := hb.exists_isGreatest_of_nonempty ⟨0, mem_insert _ _, Nat.zero_le _⟩
  exact ⟨s, mem_epoch.mpr hs, fun _ hu => (mem_epoch.mp hu).unique hs⟩

/-- Between consecutive starts the epoch includes the first endpoint and excludes the next. -/
theorem epoch_eq_Ico (hs : s ∈ insert 0 (initializationStages action e))
    (ht : IsLeast (initializationStages action e ∩ Ioi s) t) :
    epoch action e s = Ico s t := by
  ext u
  rw [mem_epoch_iff]
  exact ⟨fun h => ⟨h.2.1, lt_of_not_ge fun htu => h.2.2 t ⟨ht.1.2, htu⟩ ht.1.1⟩,
    fun h => ⟨hs, h.1, fun _ hv hi => h.2.not_ge ((ht.2 ⟨hi, hv.1⟩).trans hv.2)⟩⟩

/-- The last start, if there is one, begins a full tail of the run. -/
theorem epoch_eq_Ici (hs : IsGreatest (insert 0 (initializationStages action e)) s) :
    epoch action e s = Ici s := by
  ext t
  rw [mem_epoch]
  exact ⟨fun h => h.1.2, fun h => ⟨⟨hs.1, h⟩, fun _ hu => hs.2 hu.1⟩⟩

/-- An infinite epoch must start at the last initialization, or at zero if there is none. -/
theorem infinite_epoch_iff :
    (epoch action e s).Infinite ↔ IsGreatest (insert 0 (initializationStages action e)) s := by
  refine ⟨fun h => ⟨epoch_nonempty_iff.mp h.nonempty, ?_⟩,
    fun hs => epoch_eq_Ici hs ▸ Ici_infinite s⟩
  intro u hu
  obtain ⟨t, ht, hut⟩ := h.exists_gt u
  exact (mem_epoch.mp ht).2 ⟨hu, hut.le⟩

/-- Finite initialization is equivalent to the existence of a unique infinite epoch. -/
theorem finite_initializationStages_iff_existsUnique_infinite_epoch :
    (initializationStages action e).Finite ↔ ∃! s, (epoch action e s).Infinite := by
  simp_rw [infinite_epoch_iff]
  constructor
  · intro h
    have hb := finite_iff_bddAbove.mp (h.insert 0)
    obtain ⟨s, hs⟩ := hb.exists_isGreatest_of_nonempty (insert_nonempty _ _)
    exact ⟨s, hs, fun _ hu => hu.unique hs⟩
  · rintro ⟨s, hs, -⟩
    exact finite_iff_bddAbove.mpr (hs.bddAbove.mono (subset_insert _ _))

/-- A final infinite epoch exists exactly when each higher priority acts finitely often.
No bound on attention to `e` itself is needed. -/
theorem existsUnique_infinite_epoch_iff :
    (∃! s, (epoch action e s).Infinite) ↔ ∀ i < e, (attentionStages action i).Finite := by
  rw [← finite_initializationStages_iff_existsUnique_infinite_epoch]
  refine ⟨fun h i hi => h.subset ?_, finite_initializationStages_of_attention⟩
  rw [initializationStages_eq_biUnion]
  exact subset_biUnion_of_mem (Finset.mem_range.mpr hi)

/-! ### Attention within an epoch -/

/-- Two ordered run indices share an epoch exactly when no higher priority acts between them.
The update out of `s` counts and the update out of `t` does not. -/
theorem exists_mem_epoch_and_mem_epoch_iff (hst : s ≤ t) :
    (∃ a, s ∈ epoch action e a ∧ t ∈ epoch action e a) ↔
      ∀ u ∈ Ico s t, ∀ i < e, action u ≠ some i := by
  constructor
  · rintro ⟨a, hs, ht⟩ u hu
    exact (mem_epoch_iff_forall_action_ne.mp ht).2.2 u
      (Ico_subset_Ico_left (mem_epoch_iff.mp hs).2.1 hu)
  · intro h
    obtain ⟨a, ha, -⟩ := existsUnique_mem_epoch action e s
    obtain ⟨hstart, has, hno⟩ := mem_epoch_iff_forall_action_ne.mp ha
    refine ⟨a, ha, mem_epoch_iff_forall_action_ne.mpr ⟨hstart, has.trans hst, ?_⟩⟩
    rw [← Ico_union_Ico_eq_Ico has hst, forall_mem_union]
    exact ⟨hno, h⟩

/-- The separation hypothesis of the exponential attention bound is exactly the rule that
each epoch contains at most one attention stage of the requirement. -/
theorem subsingleton_epoch_inter_attentionStages_iff :
    (∀ a, (epoch action e a ∩ attentionStages action e).Subsingleton) ↔
      ∀ s t, s < t → action s = some e → action t = some e →
        ∃ u, s < u ∧ u < t ∧ ∃ i < e, action u = some i := by
  constructor
  · intro h s t hst hs ht
    by_contra! hno
    obtain ⟨a, ha, hb⟩ := (exists_mem_epoch_and_mem_epoch_iff
      (action := action) (e := e) (Nat.succ_le_succ hst.le)).mpr (by
        intro u hu i hi hu'
        have hut : u < t := lt_of_le_of_ne (Nat.le_of_lt_succ hu.2) fun heq =>
          hi.ne (Option.some.inj (hu'.symm.trans (heq.symm ▸ ht)))
        exact hno u hu.1 hut i hi hu')
    exact (Nat.succ_lt_succ hst).ne (h a ⟨ha, mem_attentionStages.mpr ⟨s, rfl, hs⟩⟩
      ⟨hb, mem_attentionStages.mpr ⟨t, rfl, ht⟩⟩)
  · intro h a
    apply Set.not_nontrivial_iff.mp
    intro hn
    obtain ⟨_, ⟨ha, h₁⟩, _, ⟨hb, h₂⟩, hst⟩ := hn.exists_lt
    obtain ⟨s, rfl, hs⟩ := mem_attentionStages.mp h₁
    obtain ⟨t, rfl, ht⟩ := mem_attentionStages.mp h₂
    obtain ⟨u, hsu, hut, i, hi, hu⟩ := h s t (Nat.lt_of_succ_lt_succ hst) hs ht
    exact (exists_mem_epoch_and_mem_epoch_iff hst.le).mp
      ⟨a, ha, hb⟩ u ⟨hsu, Nat.lt_succ_of_lt hut⟩ i hi hu

/-! ### Records under blanket reset -/

variable {α : Type*} {sched : ℕ → Option (Update α)} {init : List α}

/-- Throughout an epoch of `e`, the prefix of records of priorities strictly above `e` is fixed.
Updates of `e` itself are allowed. -/
theorem take_run_eq_of_mem_epoch
    (ht : t ∈ epoch (fun u => (sched u).map Update.prio) e s) :
    (run sched init t).take e = (run sched init s).take e := by
  obtain ⟨-, hst, hno⟩ := mem_epoch_iff_forall_action_ne.mp ht
  exact take_run_eq_of_forall_action_ne hst hno

/-! ### Locality of injuries -/

open TauCeti.Enumeration

variable {A : ℕ → Finset ℕ} {r : ℕ → ℕ → Option ℕ}

/-- Suppose every fresh entry is made by the scheduled priority and respects all strictly
higher priorities. An injury to `e` is then either a reset or an action of `e` itself. -/
theorem injuryStages_subset_initializationStages_union_attentionStages
    (h : ∀ s x, x ∈ fresh A s → ∃ k, action s = some k ∧
      ∀ i < k, ∀ b, r i s = some b → b < x) :
    injuryStages A r e ⊆ initializationStages action e ∪ attentionStages action e := by
  rw [← initializationStages_succ]
  intro t ht
  obtain ⟨s, rfl, x, hx⟩ := mem_injuryStages.mp ht
  have hf := injuriesAt_subset_fresh hx
  obtain ⟨k, hk, hlt⟩ := h s x hf
  exact succ_mem_initializationStages.mpr ⟨k, Nat.lt_succ_of_le
    (le_of_not_gt fun he => (forall_notMem_injuriesAt_iff hf).mpr hlt e he hx), hk⟩

/-- Injuries to `e` are confined to initialization stages of `k` exactly when every transition
internal to a `k`-epoch is injury-free for `e`. The incoming transition at the epoch start is
excluded. Use `k = e + 1` when actions of `e` may injure `e` itself, and `k = e` when only
strictly higher priorities can injure it. -/
theorem injuryStages_subset_initializationStages_iff {k : ℕ} :
    injuryStages A r e ⊆ initializationStages action k ↔
      ∀ s t, t ∈ epoch action k s → ∀ u ∈ Ico s t, injuriesAt A r e u = ∅ := by
  constructor
  · intro h s t ht u hu
    exact Finset.not_nonempty_iff_eq_empty.mp fun hn =>
      (mem_epoch_iff.mp ht).2.2 (u + 1) ⟨Nat.lt_succ_of_le hu.1, hu.2⟩
        (h (succ_mem_injuryStages.mpr hn))
  · intro h t ht
    obtain ⟨u, rfl, hinj⟩ := mem_injuryStages.mp ht
    obtain ⟨s, hs, -⟩ := existsUnique_mem_epoch action k (u + 1)
    obtain ⟨hstart, hle, -⟩ := mem_epoch_iff.mp hs
    rcases hle.eq_or_lt with rfl | hlt
    · exact (mem_insert_iff.mp hstart).resolve_left (Nat.succ_ne_zero _)
    · exact (hinj.ne_empty (h s (u + 1) hs u
        ⟨Nat.le_of_lt_succ hlt, Nat.lt_succ_self u⟩)).elim

end TauCeti.Priority
