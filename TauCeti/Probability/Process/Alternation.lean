/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Adapted
import Mathlib.MeasureTheory.Order.Group.Lattice
import TauCeti.Topology.Order.LiminfLimsup

/-!
# Alternations of a path and one-sided limits along a set of times

Let `X : ι → Ω → ℝ` be a real process on a linearly ordered time set. The event
`TauCeti.altSet X S a b m` is that there are `2 m` increasing times in `S` at which the path is
alternately at most `a` and at least `b`; `TauCeti.infiniteAlt X S a b` is that this holds for every
`m`. A path which is bounded along `S`, and for which this never happens for rational levels
`a < b`, has a limit along `S` on each side of every time: this is Doob's criterion for the
regularity of paths.

For a set of times `T`, the event `TauCeti.regularitySet T X d` is that the path is regular in this
sense along the times of `T` up to `d`. The events decrease with `d`, and the path has one-sided
limits along `T` up to `d` on them. `TauCeti.IsRegularityFamily T X R` records exactly these two
properties of a family of events `R d`, for a process with values in any topological space: this is
all that is needed to take the right limits of the path along a countable dense set of times.

When `T` is countable and `X` is adapted, `regularitySet T X d` is known at time `d`.

## Main definitions

* `TauCeti.altSet`, `TauCeti.infiniteAlt`: finitely many, infinitely many alternations.
* `TauCeti.regularitySet`: bounded paths with finitely many alternations.
* `TauCeti.IsRegularityFamily`: decreasing events on which the path has one-sided limits.

## Main statements

* `TauCeti.mem_altSet_succ_iff`: alternations are counted by adding a last one.
* `TauCeti.altSet_eq_iUnion_finset`: alternations along `S` are alternations along a finite subset.
* `TauCeti.exists_tendsto_nhdsGT_of_notMem_infiniteAlt`,
  `TauCeti.exists_tendsto_nhdsLT_of_notMem_infiniteAlt`: Doob's criterion.
* `TauCeti.isRegularityFamily_regularitySet`: `regularitySet T X` is a regularity family.
* `TauCeti.exists_tendsto_nhdsGT_of_forall_mem_regularitySet`,
  `TauCeti.exists_tendsto_nhdsLT_of_forall_mem_regularitySet`: a path which is regular between any
  two times has one-sided limits at every time.
* `MeasureTheory.StronglyAdapted.measurableSet_regularitySet`: measurability at time `d`.

## References

* C. Dellacherie, P.-A. Meyer, *Probabilities and potential B*, North-Holland, 1982, Chapter VI.
* S. He, J. Wang, J. Yan, *Semimartingale theory and stochastic calculus*, 1992, Chapter II.

## Provenance

The definitions of `altSet`, `infiniteAlt`, `regularitySet` and `IsRegularityFamily` follow
brownian-motion (https://github.com/RemyDegenne/brownian-motion, commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0), files
`BrownianMotion/StochasticIntegral/Quasimartingale/MaximalInequality.lean`, by Rohit Manokaran and
Rémy Degenne, and `CadlagModification.lean` in the same directory, by Kexing Ying, Rohit Manokaran
and Rémy Degenne. Here alternations are along any set of times, not only a finite one. The
statements and proofs were written for this file from the mathematics.
-/

public section

open Filter MeasureTheory Set Topology

namespace TauCeti

variable {ι Ω : Type*} {X : ι → Ω → ℝ} {S S' T : Set ι} {a a' b b' : ℝ} {m n : ℕ} {ω : Ω}

section Alternation

/-- The event that there are `2 m` strictly increasing times in `S` at which the path of `X` is
alternately at most `a` and at least `b`. -/
def altSet [Preorder ι] (X : ι → Ω → ℝ) (S : Set ι) (a b : ℝ) (m : ℕ) : Set Ω :=
  {ω | ∃ c : ℕ → ι, StrictMonoOn c (Iio (2 * m)) ∧ (∀ i < 2 * m, c i ∈ S) ∧
    (∀ i < m, X (c (2 * i)) ω ≤ a) ∧ ∀ i < m, b ≤ X (c (2 * i + 1)) ω}

/-- The event that the path of `X` along `S` has infinitely many alternations between `a` and `b`,
that is, at least `m` alternations for every `m`. -/
def infiniteAlt [Preorder ι] (X : ι → Ω → ℝ) (S : Set ι) (a b : ℝ) : Set Ω :=
  ⋂ m : ℕ, altSet X S a b m

variable [Preorder ι]

/-- Membership in `altSet`: the alternations are listed by a strictly increasing sequence. -/
theorem mem_altSet_iff : ω ∈ altSet X S a b m ↔
    ∃ c : ℕ → ι, StrictMonoOn c (Iio (2 * m)) ∧ (∀ i < 2 * m, c i ∈ S) ∧
      (∀ i < m, X (c (2 * i)) ω ≤ a) ∧ ∀ i < m, b ≤ X (c (2 * i + 1)) ω := (Iff.rfl)

/-- Infinitely many alternations are arbitrarily many alternations. -/
theorem mem_infiniteAlt_iff : ω ∈ infiniteAlt X S a b ↔ ∀ m, ω ∈ altSet X S a b m := by
  simp [infiniteAlt]

/-- Every path has at least zero alternations. -/
@[simp]
theorem altSet_zero [Nonempty ι] : altSet X S a b 0 = univ :=
  eq_univ_of_forall fun _ ↦ mem_altSet_iff.2
    ⟨fun _ ↦ Classical.arbitrary ι, fun i hi ↦ by simp at hi, by simp, by simp, by simp⟩

/-- Along no times, no path has a positive number of alternations. -/
@[simp]
theorem altSet_empty (hm : m ≠ 0) : altSet X ∅ a b m = ∅ :=
  eq_empty_of_forall_notMem fun _ hω ↦ by
    obtain ⟨_, _, hc, _⟩ := mem_altSet_iff.1 hω
    exact hc 0 (by omega)

/-- With an empty time set, `altSet` is empty, even for zero alternations: there is no sequence of
times. -/
theorem altSet_of_isEmpty [IsEmpty ι] : altSet X S a b m = ∅ :=
  eq_empty_of_forall_notMem fun _ hω ↦ isEmptyElim ((mem_altSet_iff.1 hω).choose 0)

/-- There are more alternations along more times, and between closer levels. -/
@[gcongr]
theorem altSet_subset_altSet (h : S ⊆ S') (ha : a ≤ a') (hb : b' ≤ b) :
    altSet X S a b m ⊆ altSet X S' a' b' m :=
  fun _ ⟨c, hc, hcS, hca, hcb⟩ ↦ ⟨c, hc, fun i hi ↦ h (hcS i hi), fun i hi ↦ (hca i hi).trans ha,
    fun i hi ↦ hb.trans (hcb i hi)⟩

/-- A path with `n` alternations has `m` alternations for every `m ≤ n`. -/
theorem altSet_antitone : Antitone (altSet X S a b) :=
  fun m n hmn _ ⟨c, hc, hcS, hca, hcb⟩ ↦ ⟨c, hc.mono (Iio_subset_Iio (by omega)),
    fun i hi ↦ hcS i (by omega), fun i hi ↦ hca i (by omega), fun i hi ↦ hcb i (by omega)⟩

/-- There are more infinite alternations along more times, and between closer levels. -/
@[gcongr]
theorem infiniteAlt_subset_infiniteAlt (h : S ⊆ S') (ha : a ≤ a') (hb : b' ≤ b) :
    infiniteAlt X S a b ⊆ infiniteAlt X S' a' b' :=
  iInter_mono fun _ ↦ altSet_subset_altSet h ha hb

/-- A path has `m + 1` alternations along `S` if and only if there are times `u < v` in `S` at which
it is at most `a` and at least `b`, with `m` alternations along `S` before `u`. -/
theorem mem_altSet_succ_iff : ω ∈ altSet X S a b (m + 1) ↔
    ∃ u ∈ S, ∃ v ∈ S, u < v ∧ ω ∈ altSet X (S ∩ Iio u) a b m ∧ X u ω ≤ a ∧ b ≤ X v ω := by
  constructor
  · rintro ⟨c, hc, hcS, hca, hcb⟩
    refine ⟨c (2 * m), hcS _ (by omega), c (2 * m + 1), hcS _ (by omega),
      hc (by simp) (by simp; omega) (by omega), ⟨c, hc.mono (Iio_subset_Iio (by omega)),
        fun i hi ↦ ⟨hcS i (by omega), hc (by simp; omega) (by simp) hi⟩,
        fun i hi ↦ hca i (by omega), fun i hi ↦ hcb i (by omega)⟩,
      hca m (by omega), hcb m (by omega)⟩
  · rintro ⟨u, hu, v, hv, huv, ⟨c, hc, hcS, hca, hcb⟩, hua, hvb⟩
    let c' : ℕ → ι := fun i ↦ if i < 2 * m then c i else if i = 2 * m then u else v
    have h0 {i : ℕ} (hi : i < 2 * m) : c' i = c i := ite_eq_left hi
    have h1 : c' (2 * m) = u := by simp [c']
    have h2 : c' (2 * m + 1) = v := by simp [c']
    refine ⟨c', ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · intro i hi j hj hij
      simp only [mem_Iio] at hi hj
      obtain hj' | rfl | rfl : j < 2 * m ∨ j = 2 * m ∨ j = 2 * m + 1 := by omega
      · rw [h0 hj', h0 (hij.trans hj')]
        exact hc (hij.trans hj') hj' hij
      · rw [h1, h0 hij]
        exact (hcS i hij).2
      · obtain hi' | rfl : i < 2 * m ∨ i = 2 * m := by omega
        · rw [h2, h0 hi']
          exact (hcS i hi').2.trans huv
        · rwa [h1, h2]
    · obtain hi' | rfl | rfl : i < 2 * m ∨ i = 2 * m ∨ i = 2 * m + 1 := by omega
      · exact h0 hi' ▸ (hcS i hi').1
      · rwa [h1]
      · rwa [h2]
    · obtain hi' | rfl : i < m ∨ i = m := by omega
      · exact h0 (i := 2 * i) (by omega) ▸ hca i hi'
      · rwa [h1]
    · obtain hi' | rfl : i < m ∨ i = m := by omega
      · exact h0 (i := 2 * i + 1) (by omega) ▸ hcb i hi'
      · rwa [h2]

/-- Alternations along a set of times are alternations along one of its finite subsets. -/
theorem altSet_eq_iUnion_finset :
    altSet X S a b m = ⋃ F : {F : Finset ι // ↑F ⊆ S}, altSet X F.val a b m := by
  classical
  refine Subset.antisymm ?_ (iUnion_subset fun F ↦ altSet_subset_altSet F.property le_rfl le_rfl)
  rintro ω ⟨c, hc, hcS, hca, hcb⟩
  refine mem_iUnion.2 ⟨⟨(Finset.range (2 * m)).image c, ?_⟩, c, hc, fun i hi ↦ ?_, hca, hcb⟩
  · simpa [subset_def] using hcS
  · simpa using ⟨i, hi, rfl⟩

/-- Along a countable set of times, alternations of a process are measurable for any σ-algebra for
which the values of the process at these times are. -/
theorem measurableSet_altSet {mΩ : MeasurableSpace Ω} (hS : S.Countable)
    (hX : ∀ s ∈ S, Measurable (X s)) : MeasurableSet (altSet X S a b m) := by
  induction m generalizing S with
  | zero =>
    cases isEmpty_or_nonempty ι
    · simp [altSet_of_isEmpty]
    · simp
  | succ m ih =>
    have h : altSet X S a b (m + 1) = ⋃ u ∈ S, ⋃ v ∈ S ∩ Ioi u,
        altSet X (S ∩ Iio u) a b m ∩ {ω | X u ω ≤ a} ∩ {ω | b ≤ X v ω} := by
      ext ω
      simp only [mem_altSet_succ_iff, mem_iUnion, mem_inter_iff, mem_ofPred_eq, mem_Ioi,
        exists_prop]
      grind
    rw [h]
    refine .biUnion hS fun u hu ↦ .biUnion (hS.mono inter_subset_left) fun v hv ↦ ?_
    exact ((ih (hS.mono inter_subset_left) fun s hs ↦ hX s hs.1).inter
      (measurableSet_le (hX u hu) measurable_const)).inter
        (measurableSet_le measurable_const (hX v hv.1))

/-- Along a countable set of times, infinite alternation is a measurable event for any σ-algebra for
which the values of the process at these times are measurable. -/
theorem measurableSet_infiniteAlt {_ : MeasurableSpace Ω} (hS : S.Countable)
    (hX : ∀ s ∈ S, Measurable (X s)) : MeasurableSet (infiniteAlt X S a b) :=
  .iInter fun _ ↦ measurableSet_altSet hS hX

end Alternation

section Limits

variable [LinearOrder ι] [TopologicalSpace ι] [OrderClosedTopology ι] {x d : ι}

/-- If a path is frequently at most `a` and frequently at least `b` at the times of `S` just after
`x`, it has infinitely many alternations along `S`, at times arbitrarily close to `x`. -/
theorem mem_infiniteAlt_of_frequently_nhdsGT (ha : ∃ᶠ s in 𝓝[S ∩ Ioi x] x, X s ω ≤ a)
    (hb : ∃ᶠ s in 𝓝[S ∩ Ioi x] x, b ≤ X s ω) (hxd : x < d) :
    ω ∈ infiniteAlt X (S ∩ Ioo x d) a b := by
  have : Nonempty ι := ⟨x⟩
  rw [mem_infiniteAlt_iff]
  intro m
  induction m generalizing d with
  | zero => simp
  | succ m ih =>
    have hev {y : ι} (hy : x < y) : ∀ᶠ s in 𝓝[S ∩ Ioi x] x, s ∈ S ∩ Ioo x y := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hy)]
        with s hs hsy using ⟨hs.1, hs.2, hsy⟩
    -- the last alternation is chosen first, and the others before it
    obtain ⟨v, hvb, hvS, hxv, hvd⟩ := (hb.and_eventually (hev hxd)).exists
    obtain ⟨u, hua, huS, hxu, huv⟩ := (ha.and_eventually (hev hxv)).exists
    refine mem_altSet_succ_iff.2 ⟨u, ⟨huS, hxu, huv.trans hvd⟩, v, ⟨hvS, hxv, hvd⟩, huv, ?_,
      hua, hvb⟩
    have hsub : S ∩ Ioo x u ⊆ S ∩ Ioo x d ∩ Iio u :=
      fun s hs ↦ ⟨⟨hs.1, hs.2.1, hs.2.2.trans (huv.trans hvd)⟩, hs.2.2⟩
    exact altSet_subset_altSet hsub le_rfl le_rfl (ih hxu)

/-- If a path is frequently at most `a` and frequently at least `b` at the times of `S` just before
`x`, it has infinitely many alternations along `S` before `x`. -/
theorem mem_infiniteAlt_of_frequently_nhdsLT (ha : ∃ᶠ s in 𝓝[S ∩ Iio x] x, X s ω ≤ a)
    (hb : ∃ᶠ s in 𝓝[S ∩ Iio x] x, b ≤ X s ω) :
    ω ∈ infiniteAlt X (S ∩ Iio x) a b := by
  have : Nonempty ι := ⟨x⟩
  have hev {y : ι} (hy : y < x) : ∀ᶠ s in 𝓝[S ∩ Iio x] x, s ∈ S ∩ Ioo y x := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hy)]
      with s hs hsy using ⟨hs.1, hsy, hs.2⟩
  obtain ⟨y, -, -, hy⟩ := (ha.and_eventually self_mem_nhdsWithin).exists
  -- `m` alternations occur before some time `z < x`, which leaves room for one more
  have key (m : ℕ) : ∃ z < x, ω ∈ altSet X (S ∩ Iic z) a b m := by
    induction m with
    | zero => exact ⟨y, hy, by simp⟩
    | succ m ih =>
      obtain ⟨z, hzx, hz⟩ := ih
      obtain ⟨u, hua, huS, hzu, hux⟩ := (ha.and_eventually (hev hzx)).exists
      obtain ⟨v, hvb, hvS, huv, hvx⟩ := (hb.and_eventually (hev hux)).exists
      refine ⟨v, hvx, mem_altSet_succ_iff.2 ⟨u, ⟨huS, huv.le⟩, v, ⟨hvS, le_rfl⟩, huv, ?_, hua, hvb⟩⟩
      have hsub : S ∩ Iic z ⊆ S ∩ Iic v ∩ Iio u :=
        fun s hs ↦ ⟨⟨hs.1, hs.2.trans (hzu.trans huv).le⟩, hs.2.trans_lt hzu⟩
      exact altSet_subset_altSet hsub le_rfl le_rfl hz
  refine mem_infiniteAlt_iff.2 fun m ↦ ?_
  obtain ⟨z, hzx, hz⟩ := key m
  have hsub : S ∩ Iic z ⊆ S ∩ Iio x := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hzx⟩
  exact altSet_subset_altSet hsub le_rfl le_rfl hz

/-- A path which is bounded and does not have infinitely many alternations between rational levels
at the times of `S` in `(x, d)` has a limit along `S` at `x` from the right. -/
theorem exists_tendsto_nhdsGT_of_notMem_infiniteAlt {M : ℝ} (hxd : x < d)
    (hM : ∀ s ∈ S ∩ Ioo x d, |X s ω| ≤ M)
    (h : ∀ q r : ℚ, q < r → ω ∉ infiniteAlt X (S ∩ Ioo x d) q r) :
    ∃ y, Tendsto (X · ω) (𝓝[S ∩ Ioi x] x) (𝓝 y) := by
  refine exists_tendsto_of_no_rat_upcrossings (M := M) ?_ fun q r hqr hf ↦
    h q r hqr (mem_infiniteAlt_of_frequently_nhdsGT hf.1 hf.2 hxd)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hxd)]
    with s hs hsd using hM s ⟨hs.1, hs.2, hsd⟩

/-- A path which is bounded and does not have infinitely many alternations between rational levels
at the times of `S` before `x` has a limit along `S` at `x` from the left. -/
theorem exists_tendsto_nhdsLT_of_notMem_infiniteAlt {M : ℝ}
    (hM : ∀ s ∈ S ∩ Iio x, |X s ω| ≤ M)
    (h : ∀ q r : ℚ, q < r → ω ∉ infiniteAlt X (S ∩ Iio x) q r) :
    ∃ y, Tendsto (X · ω) (𝓝[S ∩ Iio x] x) (𝓝 y) := by
  refine exists_tendsto_of_no_rat_upcrossings (M := M) ?_ fun q r hqr hf ↦
    h q r hqr (mem_infiniteAlt_of_frequently_nhdsLT hf.1 hf.2)
  filter_upwards [self_mem_nhdsWithin] with s hs using hM s hs

end Limits

section Regularity

/-- The event that the path of `X` along the times of `T` up to `d` is bounded and has finitely many
alternations between any two rational numbers. -/
def regularitySet [Preorder ι] (T : Set ι) (X : ι → Ω → ℝ) (d : ι) : Set Ω :=
  {ω | (∀ q r : ℚ, q < r → ω ∉ infiniteAlt X (T ∩ Iic d) q r) ∧
    ∃ M : ℝ, ∀ s ∈ T ∩ Iic d, |X s ω| ≤ M}

/-- Membership in the regularity set: finitely many rational alternations and boundedness. -/
theorem mem_regularitySet_iff [Preorder ι] {d : ι} : ω ∈ regularitySet T X d ↔
    (∀ q r : ℚ, q < r → ω ∉ infiniteAlt X (T ∩ Iic d) q r) ∧
      ∃ M : ℝ, ∀ s ∈ T ∩ Iic d, |X s ω| ≤ M := (Iff.rfl)

/-- A **regularity family** for a process `X` along a set of times `T`: a decreasing family of
events `R d` on which the path of `X` along `T` has a limit from the right at every time before `d`,
and a limit from the left at every time up to `d`. -/
structure IsRegularityFamily [Preorder ι] [TopologicalSpace ι] {E : Type*} [TopologicalSpace E]
    (T : Set ι) (X : ι → Ω → E) (R : ι → Set Ω) : Prop where
  /-- The events decrease with time. -/
  antitone : Antitone R
  /-- On `R d`, the path along `T` has a limit from the right at every time before `d`. -/
  exists_tendsto_nhdsGT ⦃x d : ι⦄ ⦃ω : Ω⦄ (hxd : x < d) (hω : ω ∈ R d) :
    ∃ y, Tendsto (X · ω) (𝓝[T ∩ Ioi x] x) (𝓝 y)
  /-- On `R d`, the path along `T` has a limit from the left at every time up to `d`. -/
  exists_tendsto_nhdsLT ⦃x d : ι⦄ ⦃ω : Ω⦄ (hxd : x ≤ d) (hω : ω ∈ R d) :
    ∃ y, Tendsto (X · ω) (𝓝[T ∩ Iio x] x) (𝓝 y)

/-- A path which is regular along the times of `S` up to `e` is regular along any smaller set of
times. -/
theorem regularitySet_subset_regularitySet [Preorder ι] {S : Set ι} {d e : ι}
    (h : T ∩ Iic d ⊆ S ∩ Iic e) : regularitySet S X e ⊆ regularitySet T X d :=
  fun _ ⟨hω, M, hM⟩ ↦ ⟨fun q r hqr hT ↦
    hω q r hqr (infiniteAlt_subset_infiniteAlt h le_rfl le_rfl hT), M, fun s hs ↦ hM s (h hs)⟩

/-- A path which is regular up to a time is regular up to every earlier time. -/
theorem regularitySet_antitone [Preorder ι] (T : Set ι) (X : ι → Ω → ℝ) :
    Antitone (regularitySet T X) :=
  fun _ _ hde ↦ regularitySet_subset_regularitySet
    (inter_subset_inter_right _ (Iic_subset_Iic.2 hde))

/-- Bounded paths with finitely many alternations between rational numbers have one-sided limits. -/
theorem isRegularityFamily_regularitySet [LinearOrder ι] [TopologicalSpace ι]
    [OrderClosedTopology ι] (T : Set ι) (X : ι → Ω → ℝ) :
    IsRegularityFamily T X (regularitySet T X) where
  antitone := regularitySet_antitone T X
  exists_tendsto_nhdsGT := by
    rintro x d ω hxd ⟨hω, M, hM⟩
    have hsub : T ∩ Ioo x d ⊆ T ∩ Iic d := fun s hs ↦ ⟨hs.1, hs.2.2.le⟩
    exact exists_tendsto_nhdsGT_of_notMem_infiniteAlt hxd (fun s hs ↦ hM s (hsub hs))
      fun q r hqr h ↦ hω q r hqr (infiniteAlt_subset_infiniteAlt hsub le_rfl le_rfl h)
  exists_tendsto_nhdsLT := by
    rintro x d ω hxd ⟨hω, M, hM⟩
    have hsub : T ∩ Iio x ⊆ T ∩ Iic d := fun s hs ↦ ⟨hs.1, hs.2.le.trans hxd⟩
    exact exists_tendsto_nhdsLT_of_notMem_infiniteAlt (fun s hs ↦ hM s (hsub hs))
      fun q r hqr h ↦ hω q r hqr (infiniteAlt_subset_infiniteAlt hsub le_rfl le_rfl h)

/-- If the path of `X` along `T` is regular between any two times, then it has a limit along `T`
from the right at every time. -/
theorem exists_tendsto_nhdsGT_of_forall_mem_regularitySet [LinearOrder ι] [TopologicalSpace ι]
    [OrderClosedTopology ι] (h : ∀ r d, ω ∈ regularitySet (T ∩ Ici r) X d) (x : ι) :
    ∃ y, Tendsto (X · ω) (𝓝[T ∩ Ioi x] x) (𝓝 y) := by
  obtain hT | ⟨d, -, hxd⟩ := (T ∩ Ioi x).eq_empty_or_nonempty
  · simp [hT]
  · have hsub : T ∩ Ioi x ⊆ T ∩ Ici x ∩ Ioi x := fun s hs ↦ ⟨⟨hs.1, hs.2.le⟩, hs.2⟩
    obtain ⟨y, hy⟩ := (isRegularityFamily_regularitySet _ X).exists_tendsto_nhdsGT hxd (h x d)
    exact ⟨y, hy.mono_left (nhdsWithin_mono _ hsub)⟩

/-- If the path of `X` along `T` is regular between any two times, then it has a limit along `T`
from the left at every time. -/
theorem exists_tendsto_nhdsLT_of_forall_mem_regularitySet [LinearOrder ι] [TopologicalSpace ι]
    [OrderClosedTopology ι] (h : ∀ r d, ω ∈ regularitySet (T ∩ Ici r) X d) (x : ι) :
    ∃ y, Tendsto (X · ω) (𝓝[T ∩ Iio x] x) (𝓝 y) := by
  obtain hT | ⟨r, -, hrx⟩ := (T ∩ Iio x).eq_empty_or_nonempty
  · simp [hT]
  · obtain ⟨y, hy⟩ := (isRegularityFamily_regularitySet _ X).exists_tendsto_nhdsLT le_rfl (h r x)
    refine ⟨y, hy.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_))⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hrx)]
      with s hs hrs using ⟨⟨hs.1, hrs.le⟩, hs.2⟩

/-- Along a countable set of times, the regularity set at `d` is measurable for any σ-algebra for
which the values of the process at these times up to `d` are. -/
theorem measurableSet_regularitySet [Preorder ι] {mΩ : MeasurableSpace Ω} {d : ι}
    (hT : (T ∩ Iic d).Countable) (hX : ∀ s ∈ T ∩ Iic d, Measurable (X s)) :
    MeasurableSet (regularitySet T X d) := by
  have : Countable ↥(T ∩ Iic d) := hT.to_subtype
  have h : regularitySet T X d =
      (⋂ q : ℚ, ⋂ r : ℚ, ⋂ _ : q < r, (infiniteAlt X (T ∩ Iic d) q r)ᶜ) ∩
        {ω | BddAbove (range fun s : ↥(T ∩ Iic d) ↦ |X s ω|)} := by
    ext ω
    rw [mem_regularitySet_iff, mem_inter_iff]
    exact and_congr (by simp) (by simp [bddAbove_def])
  rw [h]
  exact .inter (.iInter fun q ↦ .iInter fun r ↦ .iInter fun _ ↦
    (measurableSet_infiniteAlt hT hX).compl)
    (measurableSet_bddAbove_range fun s ↦ (hX s s.property).abs)

/-- The regularity set at `d` of an adapted process along a countable set of times is known at
time `d`. -/
theorem _root_.MeasureTheory.StronglyAdapted.measurableSet_regularitySet [Preorder ι]
    {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} (hX : StronglyAdapted 𝓕 X) (hT : T.Countable)
    (d : ι) : MeasurableSet[𝓕 d] (regularitySet T X d) :=
  TauCeti.measurableSet_regularitySet (mΩ := 𝓕 d) (hT.mono inter_subset_left)
    fun s hs ↦ ((hX s).mono (𝓕.mono hs.2)).measurable

end Regularity

end TauCeti
