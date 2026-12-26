/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Debut
public import Mathlib.Data.Set.Card
import TauCeti.Order.WellFounded.Set

/-!
# Successive debuts and the exhaustion of thin sets

The successive debuts of a set `E ⊆ ι × Ω` are the random times obtained by taking the debut of
`E`, then the debut of the part of `E` lying strictly after it, and so on. When the section
`{t | (t, ω) ∈ E}` has finitely many points before each of its points, `TauCeti.nthDebut E n ω` is
the `n`-th point of the section, counted from `0`, or `⊤` when there are at most `n` points. The
graphs of the successive debuts are then pairwise disjoint and their union is `E`. The points of the
section may accumulate at a time outside the section, as the times `1 - 1 / (n + 1)` do at `1`.

If `E` is progressive and the filtration satisfies the usual conditions, the successive debuts are
stopping times by the debut theorem. Hence a *thin* set, that is a countable union of progressive
sets whose sections have finitely many points before each of their points, is the disjoint union of
the graphs of countably many stopping times. If the sets are predictable, so are the graphs. The set
of jump times of an adapted càdlàg real-valued process indexed by `ℝ≥0` is the typical thin set: the
jumps whose size lies in a given compact subset of `(0, ∞)` do not accumulate at a finite time. A
consequence is that a thin set is evanescent as soon as it meets the graph of every stopping time in
an evanescent set.

The pathwise results hold when time is any conditionally complete linear order with a least element.
The stopping time, predictability, exhaustion and evanescence results also assume that time is a
standard Borel space with measurable open sets and a second-countable order topology. No density of
the order is assumed.

## Main definitions and results

* `TauCeti.nthDebut E n`: the `n`-th debut of `E`.
* `TauCeti.nthDebut_eq_top_iff`: the `n`-th debut is `⊤` if and only if the section has at most `n`
  points.
* `TauCeti.iUnion_stochGraph_nthDebut`, `TauCeti.pairwise_disjoint_stochGraph_nthDebut`: the graphs
  of the successive debuts partition a set whose sections have finitely many points before each of
  their points.
* `MeasurableSet.isStoppingTime_nthDebut`: the successive debuts of a progressive set are stopping
  times.
* `MeasurableSet.measurableSet_predictable_stochGraph_nthDebut`: for a predictable set with
  well-founded sections, their graphs are predictable.
* `MeasureTheory.Measure.exists_isStoppingTime_iUnion_stochGraph_eq`: exhaustion of thin sets by
  stopping times.
* `MeasureTheory.Measure.exists_isStoppingTime_predictable_iUnion_stochGraph_eq`: exhaustion of
  predictable thin sets by stopping times with predictable graphs.
* `MeasureTheory.Measure.measure_snd_image_iUnion_eq_zero_iff`: a thin set is evanescent if and only
  if its intersection with the graph of every stopping time is.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, 4.16 and 7.6.
* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition,
  Springer, 2003, I.1.32.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/GeneralTheory/JumpTimes.lean` by Rémy Degenne, section on successive débuts and
declarations `isStoppingTime_nthDebut`, `stochGraph_debut_bot_eq`,
`pairwise_disjoint_stochGraph_nthDebut_prod`, `iUnion_stochGraph_nthDebut_prod`,
`exists_isStoppingTime_iUnion_eq` and `exists_isPredictableTime_iUnion_eq`.
-/

public section

open Set MeasureTheory Function

namespace TauCeti

variable {ι Ω : Type*} [ConditionallyCompleteLinearOrderBot ι]

/-! ### Successive debuts -/

/-- The `n`-th debut of a set `E ⊆ ι × Ω`: `nthDebut E 0` is the debut of `E`, and
`nthDebut E (n + 1)` is the debut of the part of `E` lying strictly after `nthDebut E n`.

If the section of `E` over `ω` has finitely many points before each of its points, `nthDebut E n ω`
is the `n`-th point of this section, counted from `0`, or `⊤` if the section has at most `n`
points. -/
noncomputable def nthDebut (E : Set (ι × Ω)) : ℕ → Ω → WithTop ι
  | 0 => debut E
  | n + 1 => debut (E ∩ stochIoo (nthDebut E n) fun _ ↦ ⊤)

variable {E : Set (ι × Ω)} {ω : Ω} {n m : ℕ} {t : ι}

@[simp]
theorem nthDebut_zero (E : Set (ι × Ω)) : nthDebut E 0 = debut E := (rfl)

/-- The next debut is the debut of the part of the set strictly after the current one. -/
theorem nthDebut_succ (E : Set (ι × Ω)) (n : ℕ) :
    nthDebut E (n + 1) = debut (E ∩ stochIoo (nthDebut E n) fun _ ↦ ⊤) := (rfl)

/-- All the successive debuts of the empty set are infinite. -/
@[simp]
theorem nthDebut_empty (n : ℕ) : nthDebut (∅ : Set (ι × Ω)) n = fun _ ↦ ⊤ := by
  cases n <;> simp [nthDebut_succ]

/-- The next debut is infinite exactly when no point of `E` is strictly after the current one. -/
theorem nthDebut_succ_eq_top_iff :
    nthDebut E (n + 1) ω = ⊤ ↔ ∀ t, (t, ω) ∈ E → (t : WithTop ι) ≤ nthDebut E n ω := by
  simp [nthDebut_succ, stochIoo_top_eq]

/-- Once a debut is infinite, so is the next one. -/
@[simp]
theorem nthDebut_succ_eq_top (h : nthDebut E n ω = ⊤) : nthDebut E (n + 1) ω = ⊤ :=
  nthDebut_succ_eq_top_iff.2 fun _ _ ↦ h ▸ le_top

/-- The successive debuts of any set are nondecreasing. -/
theorem monotone_nthDebut (E : Set (ι × Ω)) : Monotone (nthDebut E) :=
  monotone_nat_of_le_succ fun n _ ↦ by
    rw [nthDebut_succ, le_debut_iff]
    exact fun _ ht ↦ (mem_stochIoo.1 ht.2).1.le

/-- Every point of `E` strictly after the `n`-th debut is at or after the next one. -/
theorem nthDebut_succ_le_of_mem (ht : (t, ω) ∈ E) (hn : nthDebut E n ω < t) :
    nthDebut E (n + 1) ω ≤ t := by
  rw [nthDebut_succ]
  exact debut_le_of_mem ⟨ht, mem_stochIoo.2 ⟨hn, WithTop.coe_lt_top t⟩⟩

/-- A finite successor debut is a point of `E` strictly after the preceding debut. -/
private theorem mem_of_nthDebut_succ_eq (hE : {s | (s, ω) ∈ E}.IsWF)
    (h : nthDebut E (n + 1) ω = t) : (t, ω) ∈ E ∩ stochIoo (nthDebut E n) fun _ ↦ ⊤ := by
  rw [nthDebut_succ] at h
  refine (isLeast_of_debut_eq ?_ h).1
  exact hE.mono fun _ hs ↦ hs.1

/-- If the section of `E` over `ω` is well-founded, every finite debut belongs to it. -/
theorem mem_of_nthDebut_eq (hE : {s | (s, ω) ∈ E}.IsWF) (h : nthDebut E n ω = t) :
    (t, ω) ∈ E := by
  cases n with
  | zero => exact (isLeast_of_debut_eq hE h).1
  | succ n => exact (mem_of_nthDebut_succ_eq hE h).1

/-- If the section of `E` over `ω` is well-founded, the successive debuts are strictly increasing as
long as they are finite. -/
theorem nthDebut_lt_of_lt (hE : {s | (s, ω) ∈ E}.IsWF) (hnm : n < m) (h : nthDebut E n ω ≠ ⊤) :
    nthDebut E n ω < nthDebut E m ω := by
  refine lt_of_lt_of_le ?_ (monotone_nthDebut E (Nat.succ_le_of_lt hnm) ω)
  cases h' : nthDebut E (n + 1) ω with
  | top => exact lt_top_iff_ne_top.2 h
  | coe t => exact (mem_stochIoo.1 (mem_of_nthDebut_succ_eq hE h').2).1

/-- If the section of `E` over `ω` is well-founded, its successive debuts are pairwise distinct as
long as they are finite. -/
theorem injOn_nthDebut (hE : {s | (s, ω) ∈ E}.IsWF) :
    InjOn (fun n ↦ nthDebut E n ω) {n | nthDebut E n ω ≠ ⊤} :=
  StrictMonoOn.injOn fun _ hn _ _ hnm ↦ nthDebut_lt_of_lt hE hnm hn

/-- Every point of `E` strictly before the `n`-th debut is an earlier debut. -/
theorem exists_lt_nthDebut_eq_of_lt (ht : (t, ω) ∈ E) (hn : t < nthDebut E n ω) :
    ∃ k < n, nthDebut E k ω = t := by
  induction n with
  | zero => exact absurd (debut_le_of_mem ht) hn.not_ge
  | succ n ih =>
    rcases lt_trichotomy (t : WithTop ι) (nthDebut E n ω) with h | h | h
    · obtain ⟨k, hk, hkt⟩ := ih h
      exact ⟨k, hk.trans n.lt_succ_self, hkt⟩
    · exact ⟨n, n.lt_succ_self, h.symm⟩
    · exact absurd (nthDebut_succ_le_of_mem ht h) hn.not_ge

/-- The `n`-th debut, counted from `0`, is infinite exactly when the section has at most `n`
points. -/
theorem nthDebut_eq_top_iff : nthDebut E n ω = ⊤ ↔ {s | (s, ω) ∈ E}.encard ≤ n := by
  have hcard : (Iio n).encard = n := by simp [← Finset.coe_Iio]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- The points of the section are among the first `n` debuts.
    rw [← WithTop.coe_injective.injOn.encard_image, ← hcard]
    refine (encard_le_encard ?_).trans (encard_image_le (fun k ↦ nthDebut E k ω) _)
    rintro _ ⟨t, ht, rfl⟩
    exact exists_lt_nthDebut_eq_of_lt ht (h ▸ WithTop.coe_lt_top t)
  · -- Otherwise the first `n + 1` debuts are distinct points of the section.
    by_contra hn
    have hwf : {s | (s, ω) ∈ E}.IsWF := (finite_of_encard_le_coe h).isWF
    have hne {k : ℕ} (hk : k ∈ Iic n) : nthDebut E k ω ≠ ⊤ :=
      ne_top_of_le_ne_top hn (monotone_nthDebut E hk ω)
    have hle : (Iic n).encard ≤ (((↑) : ι → WithTop ι) '' {s | (s, ω) ∈ E}).encard := by
      refine encard_le_encard_of_injOn (fun k hk ↦ ?_) ((injOn_nthDebut hwf).mono fun _ ↦ hne)
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (hne hk)
      exact ⟨s, mem_of_nthDebut_eq hwf hs.symm, hs⟩
    have := hle.trans ((encard_image_le _ _).trans h)
    rw [← Finset.coe_Iic, encard_coe_eq_coe_finsetCard, Nat.card_Iic] at this
    exact n.not_succ_le_self (by exact_mod_cast this)

/-- If the section of `E` over `ω` is well-founded and has finitely many points at or before the
time `t`, only finitely many successive debuts occur at or before `t`. -/
theorem finite_setOf_nthDebut_le (hE : {s | (s, ω) ∈ E}.IsWF)
    (ht : ({s | (s, ω) ∈ E} ∩ Iic t).Finite) : {n | nthDebut E n ω ≤ t}.Finite := by
  have hne {n : ℕ} (hn : nthDebut E n ω ≤ t) : nthDebut E n ω ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top hn
  refine Finite.of_injOn (f := fun n ↦ nthDebut E n ω) (fun n hn ↦ ?_)
    ((injOn_nthDebut hE).mono fun _ ↦ hne) (ht.image ((↑) : ι → WithTop ι))
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (hne hn)
  exact ⟨s, ⟨mem_of_nthDebut_eq hE hs.symm, WithTop.coe_le_coe.1 (hs.trans_le hn)⟩, hs⟩

/-- If the section of `E` over `ω` has finitely many points up to any time, then only finitely many
successive debuts of `E` occur up to any time. -/
theorem finite_setOf_nthDebut_le_of_forall_finite_inter_Iic
    (hE : ∀ b, ({s | (s, ω) ∈ E} ∩ Iic b).Finite) (t : ι) : {n | nthDebut E n ω ≤ t}.Finite :=
  finite_setOf_nthDebut_le (IsPWO.of_finite_inter_Iic fun b _ ↦ hE b).isWF (hE t)

/-- If the section of `E` over `ω` has finitely many points before each of its points, these points
are exactly the finite successive debuts. -/
theorem exists_nthDebut_eq_iff (hE : ∀ b, (b, ω) ∈ E → ({s | (s, ω) ∈ E} ∩ Iic b).Finite) :
    (∃ n, nthDebut E n ω = t) ↔ (t, ω) ∈ E := by
  have hwf : {s | (s, ω) ∈ E}.IsWF := (IsPWO.of_finite_inter_Iic hE).isWF
  refine ⟨fun ⟨n, hn⟩ ↦ mem_of_nthDebut_eq hwf hn, fun ht ↦ ?_⟩
  by_contra! h
  -- Otherwise all the debuts are strictly before `t`, so infinitely many occur before `t`.
  have hlt (n : ℕ) : nthDebut E n ω < t := by
    induction n with
    | zero => exact (debut_le_of_mem ht).lt_of_ne (h 0)
    | succ n ih => exact (nthDebut_succ_le_of_mem ht ih).lt_of_ne (h _)
  exact infinite_univ ((finite_setOf_nthDebut_le hwf (hE t ht)).subset fun n _ ↦ (hlt n).le)

/-! ### Graphs of the successive debuts -/

/-- If the sections of `E` are well-founded, `E` contains the graphs of its successive debuts. -/
theorem stochGraph_nthDebut_subset (hE : ∀ ω, {s | (s, ω) ∈ E}.IsWF) (n : ℕ) :
    stochGraph (nthDebut E n) ⊆ E :=
  fun p hp ↦ mem_of_nthDebut_eq (hE p.2) (mem_stochGraph.1 hp).symm

/-- If the sections of `E` are well-founded, the graphs of its successive debuts are pairwise
disjoint. -/
theorem pairwise_disjoint_stochGraph_nthDebut (hE : ∀ ω, {s | (s, ω) ∈ E}.IsWF) :
    Pairwise (Disjoint on fun n ↦ stochGraph (nthDebut E n)) := by
  refine (pairwise_disjoint_on _).2 fun n m hnm ↦ disjoint_left.2 fun p hn hm ↦ ?_
  rw [mem_stochGraph] at hn hm
  exact (nthDebut_lt_of_lt (hE p.2) hnm (hn ▸ WithTop.coe_ne_top)).ne (hn.symm.trans hm)

/-- If the sections of `E` have finitely many points before each of their points, `E` is the union
of the graphs of its successive debuts. -/
theorem iUnion_stochGraph_nthDebut
    (hE : ∀ ω b, (b, ω) ∈ E → ({s | (s, ω) ∈ E} ∩ Iic b).Finite) :
    ⋃ n, stochGraph (nthDebut E n) = E := by
  ext p
  simp only [mem_iUnion, mem_stochGraph, eq_comm (a := (p.1 : WithTop ι)),
    exists_nthDebut_eq_iff (hE p.2)]

section Family

variable {κ : Type*} {F : κ → Set (ι × Ω)}

/-- For pairwise disjoint sets with well-founded sections, the graphs of all their successive debuts
are pairwise disjoint. -/
theorem pairwise_disjoint_stochGraph_nthDebut_prod (hF_disj : Pairwise (Disjoint on F))
    (hF : ∀ k ω, {s | (s, ω) ∈ F k}.IsWF) :
    Pairwise (Disjoint on fun p : κ × ℕ ↦ stochGraph (nthDebut (F p.1) p.2)) := by
  rintro ⟨k, n⟩ ⟨l, m⟩ h
  by_cases hkl : k = l
  · subst hkl
    exact pairwise_disjoint_stochGraph_nthDebut (hF k) fun hnm ↦ h (Prod.ext rfl hnm)
  · exact (hF_disj hkl).mono (stochGraph_nthDebut_subset (hF k) n)
      (stochGraph_nthDebut_subset (hF l) m)

/-- For sets whose sections have finitely many points before each of their points, the graphs of all
their successive debuts exhaust their union. -/
theorem iUnion_stochGraph_nthDebut_prod
    (hF : ∀ k ω b, (b, ω) ∈ F k → ({s | (s, ω) ∈ F k} ∩ Iic b).Finite) :
    ⋃ p : κ × ℕ, stochGraph (nthDebut (F p.1) p.2) = ⋃ k, F k := by
  rw [iUnion_prod']
  exact iUnion_congr fun k ↦ iUnion_stochGraph_nthDebut (hF k)

/-- A countable union of measurable sets, for some σ-algebra on time × sample space, whose sections
have finitely many points before each of their points is the disjoint union of the graphs of a
sequence of random times, each of them a successive debut of a set of the same kind. -/
private theorem exists_seq_iUnion_stochGraph_eq [Countable κ] {m' : MeasurableSpace (ι × Ω)}
    {p : (Ω → WithTop ι) → Prop}
    (hp : ∀ G : Set (ι × Ω), MeasurableSet[m'] G →
      (∀ ω b, (b, ω) ∈ G → ({s | (s, ω) ∈ G} ∩ Iic b).Finite) → ∀ n, p (nthDebut G n))
    (hF : ∀ k, MeasurableSet[m'] (F k))
    (hF_fin : ∀ k ω b, (b, ω) ∈ F k → ({s | (s, ω) ∈ F k} ∩ Iic b).Finite) :
    ∃ T : ℕ → Ω → WithTop ι, (∀ n, p (T n)) ∧ Pairwise (Disjoint on fun n ↦ stochGraph (T n)) ∧
      ⋃ n, stochGraph (T n) = ⋃ k, F k := by
  -- Enumerate the family by `ℕ`, then make it disjoint.
  obtain ⟨G, hG, hG_fin, hGF⟩ : ∃ G : ℕ → Set (ι × Ω), (∀ k, MeasurableSet[m'] (G k)) ∧
      (∀ k ω b, (b, ω) ∈ G k → ({s | (s, ω) ∈ G k} ∩ Iic b).Finite) ∧ ⋃ k, G k = ⋃ k, F k := by
    rcases isEmpty_or_nonempty κ with hκ | hκ
    · exact ⟨fun _ ↦ ∅, fun _ ↦ MeasurableSet.empty, by simp, by simp⟩
    · obtain ⟨f, hf⟩ := exists_surjective_nat κ
      exact ⟨fun n ↦ F (f n), fun n ↦ hF _, fun n ↦ hF_fin _, hf.iUnion_comp F⟩
  have hD_fin (k : ℕ) (ω : Ω) (b : ι) (hb : (b, ω) ∈ disjointed G k) :
      ({s | (s, ω) ∈ disjointed G k} ∩ Iic b).Finite :=
    (hG_fin k ω b (disjointed_subset G k hb)).subset
      (inter_subset_inter_left _ fun _ hs ↦ disjointed_subset G k hs)
  refine ⟨fun n ↦ nthDebut (disjointed G (Nat.pairEquiv.symm n).1) (Nat.pairEquiv.symm n).2,
    fun n ↦ hp _ (MeasurableSet.disjointed hG _) (hD_fin _) _,
    (pairwise_disjoint_stochGraph_nthDebut_prod (disjoint_disjointed G) fun k ω ↦
      (IsPWO.of_finite_inter_Iic (hD_fin k ω)).isWF).comp_of_injective
        Nat.pairEquiv.symm.injective, ?_⟩
  rw [← hGF, ← iUnion_disjointed (f := G), ← iUnion_stochGraph_nthDebut_prod hD_fin]
  exact Nat.pairEquiv.symm.surjective.iUnion_comp
    fun q : ℕ × ℕ ↦ stochGraph (nthDebut (disjointed G q.1) q.2)

end Family

end TauCeti

/-! ### Successive debuts of progressive and predictable sets -/

namespace MeasurableSet

open TauCeti

variable {ι Ω : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι]
  [StandardBorelSpace ι] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ} {E : Set (ι × Ω)}

/-- The successive debuts of a progressive set are stopping times, for a right-continuous filtration
with complete trims of an s-finite measure `P`, in particular under `ℱ.IsComplete P`. -/
theorem isStoppingTime_nthDebut (hE : MeasurableSet[ℱ.progressive] E) (P : Measure Ω) [SFinite P]
    [ℱ.IsRightContinuous] [∀ t, (P.trim (ℱ.le t)).IsComplete] (n : ℕ) :
    IsStoppingTime ℱ (nthDebut E n) := by
  induction n with
  | zero => exact hE.isStoppingTime_debut P
  | succ n ih =>
    rw [nthDebut_succ, stochIoo_top_eq]
    exact (hE.inter (ℱ.predictable_le_progressive _
      ih.measurableSet_predictable_lt)).isStoppingTime_debut P

/-- The successive debuts of a predictable set with well-founded sections have predictable graphs,
for a right-continuous filtration with complete trims of an s-finite measure `P`, in particular
under `ℱ.IsComplete P`. -/
theorem measurableSet_predictable_stochGraph_nthDebut (hE : MeasurableSet[ℱ.predictable] E)
    (hE_wf : ∀ ω, {s | (s, ω) ∈ E}.IsWF) (P : Measure Ω) [SFinite P] [ℱ.IsRightContinuous]
    [∀ t, (P.trim (ℱ.le t)).IsComplete] (n : ℕ) :
    MeasurableSet[ℱ.predictable] (stochGraph (nthDebut E n)) := by
  cases n with
  | zero => exact hE.measurableSet_predictable_stochGraph_debut (stochGraph_debut_subset hE_wf) P
  | succ n =>
    have hray : MeasurableSet[ℱ.predictable] (stochIoo (nthDebut E n) fun _ ↦ ⊤) := by
      rw [stochIoo_top_eq]
      exact ((ℱ.predictable_le_progressive _ hE).isStoppingTime_nthDebut P n)
        |>.measurableSet_predictable_lt
    rw [nthDebut_succ]
    exact (hE.inter hray).measurableSet_predictable_stochGraph_debut
      (stochGraph_debut_subset fun ω ↦ (hE_wf ω).mono fun _ hs ↦ hs.1) P

end MeasurableSet

/-! ### Exhaustion of thin sets -/

namespace MeasureTheory.Measure

open TauCeti

variable {ι Ω κ : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι]
  [StandardBorelSpace ι] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ} [Countable κ]
  {F : κ → Set (ι × Ω)}

/-- **Exhaustion of a thin set by stopping times.** A countable union of progressive sets whose
sections have finitely many points before each of their points is the disjoint union of the graphs
of countably many stopping times, for a right-continuous filtration with complete trims of an
s-finite measure `P`, in particular under `ℱ.IsComplete P`. -/
theorem exists_isStoppingTime_iUnion_stochGraph_eq (P : Measure Ω) [SFinite P]
    [ℱ.IsRightContinuous] [∀ t, (P.trim (ℱ.le t)).IsComplete]
    (hF : ∀ k, MeasurableSet[ℱ.progressive] (F k))
    (hF_fin : ∀ k ω b, (b, ω) ∈ F k → ({s | (s, ω) ∈ F k} ∩ Iic b).Finite) :
    ∃ T : ℕ → Ω → WithTop ι, (∀ n, IsStoppingTime ℱ (T n)) ∧
      Pairwise (Disjoint on fun n ↦ stochGraph (T n)) ∧ ⋃ n, stochGraph (T n) = ⋃ k, F k :=
  exists_seq_iUnion_stochGraph_eq (fun _ hG _ ↦ hG.isStoppingTime_nthDebut P) hF hF_fin

/-- **Exhaustion of a predictable thin set.** A countable union of predictable sets whose
sections have finitely many points before each of their points is the disjoint union of the graphs
of countably many stopping times whose graphs are predictable, for a right-continuous filtration
with complete trims of an s-finite measure `P`, in particular under `ℱ.IsComplete P`. -/
theorem exists_isStoppingTime_predictable_iUnion_stochGraph_eq (P : Measure Ω) [SFinite P]
    [ℱ.IsRightContinuous] [∀ t, (P.trim (ℱ.le t)).IsComplete]
    (hF : ∀ k, MeasurableSet[ℱ.predictable] (F k))
    (hF_fin : ∀ k ω b, (b, ω) ∈ F k → ({s | (s, ω) ∈ F k} ∩ Iic b).Finite) :
    ∃ T : ℕ → Ω → WithTop ι,
      (∀ n, IsStoppingTime ℱ (T n) ∧ MeasurableSet[ℱ.predictable] (stochGraph (T n))) ∧
      Pairwise (Disjoint on fun n ↦ stochGraph (T n)) ∧ ⋃ n, stochGraph (T n) = ⋃ k, F k :=
  exists_seq_iUnion_stochGraph_eq
    (p := fun τ ↦ IsStoppingTime ℱ τ ∧ MeasurableSet[ℱ.predictable] (stochGraph τ))
    (fun _ hG hG_fin n ↦ ⟨(ℱ.predictable_le_progressive _ hG).isStoppingTime_nthDebut P n,
      hG.measurableSet_predictable_stochGraph_nthDebut
        (fun ω ↦ (IsPWO.of_finite_inter_Iic (hG_fin ω)).isWF) P n⟩) hF hF_fin

/-- **Thin sets are determined by stopping times.** A countable union of progressive sets whose
sections have finitely many points before each of their points is evanescent (its projection on the
sample space is null) if and only if its intersection with the graph of every stopping time is. The
filtration is right-continuous with complete trims of the s-finite measure `P`, in particular
under `ℱ.IsComplete P`. -/
theorem measure_snd_image_iUnion_eq_zero_iff (P : Measure Ω) [SFinite P]
    [ℱ.IsRightContinuous] [∀ t, (P.trim (ℱ.le t)).IsComplete]
    (hF : ∀ k, MeasurableSet[ℱ.progressive] (F k))
    (hF_fin : ∀ k ω b, (b, ω) ∈ F k → ({s | (s, ω) ∈ F k} ∩ Iic b).Finite) :
    P (Prod.snd '' ⋃ k, F k) = 0 ↔
      ∀ τ : Ω → WithTop ι, IsStoppingTime ℱ τ →
        P (Prod.snd '' (stochGraph τ ∩ ⋃ k, F k)) = 0 := by
  refine ⟨fun h τ _ ↦ measure_mono_null (image_mono inter_subset_right) h, fun h ↦ ?_⟩
  obtain ⟨T, hT, -, hTF⟩ := exists_isStoppingTime_iUnion_stochGraph_eq P hF hF_fin
  rw [← hTF, image_iUnion, measure_iUnion_null_iff]
  intro n
  have hn := h (T n) (hT n)
  rwa [← hTF, inter_eq_left.2 (subset_iUnion (fun n ↦ stochGraph (T n)) n)] at hn

end MeasureTheory.Measure
