/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
public import TauCeti.MeasureTheory.Constructions.Setoid
public import TauCeti.MeasureTheory.Measure.AddContent.Compact

/-!
# Measures on partitions of `ℕ` from consistent finite weights

Let `a n p ∈ [0, ∞]` be a weight on each partition `p` of the initial segment `Fin n`. The family
is *consistent* when every weight is the sum of the weights of the partitions of `Fin (n + 1)`
that restrict to it on deleting the last label:
`a n p = ∑' q : comap Fin.castSucc ⁻¹' {p}, a (n + 1) q`.

For such a family, `Setoid.extensionMeasure a ha` is a measure on partitions of `ℕ` giving each
cylinder `comap Fin.val ⁻¹' {p}`, the event that the restriction to the first `n` labels is `p`,
the mass `a n p` (`Setoid.extensionMeasure_preimage_comap_val_singleton`). Its total mass is the
weight `a 0 ⊤` of the unique partition of `Fin 0` (`Setoid.extensionMeasure_univ`). When this is
finite there is no other measure with these cylinder masses (`Setoid.existsUnique_extension`).
Conversely the cylinder masses of any measure form a consistent family
(`Setoid.measure_preimage_comap_val_singleton_eq_tsum`, in
`TauCeti.MeasureTheory.Constructions.Setoid`), and a finite measure is the extension of its own
cylinder masses (`Setoid.extensionMeasure_measure_preimage_comap_val_singleton`). No symmetry of
the weights is assumed.

This is how laws of random partitions of `ℕ` are built from their finite restrictions.

## Construction

The events determined by the restriction to some initial segment form a ring of sets. Consistency
makes the weight of such an event independent of the segment used to describe it, which gives a
finitely additive content. Every event of the ring is clopen in the compact space of partitions
of `ℕ`, so a countable disjoint cover of one of them by others has only finitely many nonempty
members; hence the content is σ-additive, and Mathlib's `MeasureTheory.AddContent.measure`
extends it. The cylinders generate the σ-algebra and form a π-system, which gives uniqueness for
finite total mass.

## References

* J. Bertoin, *Random Fragmentation and Coagulation Processes*, Cambridge University Press,
  2006, Section 2.3.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Setoid

/-! ### Events determined by a finite restriction -/

/-- The events determined by the restriction to some initial segment. -/
private def levelSets : Set (Set (Setoid ℕ)) :=
  {s | ∃ (n : ℕ) (S : Set (Setoid (Fin n))), s = comap Fin.val ⁻¹' S}

/-- Two events determined by finite restrictions are determined by a common one. -/
private theorem exists_common_level {s t : Set (Setoid ℕ)} (hs : s ∈ levelSets)
    (ht : t ∈ levelSets) :
    ∃ (n : ℕ) (S T : Set (Setoid (Fin n))), s = comap Fin.val ⁻¹' S ∧
      t = comap Fin.val ⁻¹' T := by
  obtain ⟨m, S, rfl⟩ := hs
  obtain ⟨k, T, rfl⟩ := ht
  exact ⟨max m k, _, _, preimage_comap_val_eq_preimage_comap_castLE (le_max_left m k) S,
    preimage_comap_val_eq_preimage_comap_castLE (le_max_right m k) T⟩

private theorem isClopen_of_mem_levelSets {s : Set (Setoid ℕ)} (hs : s ∈ levelSets) :
    IsClopen s := by
  obtain ⟨n, S, rfl⟩ := hs
  exact isClopen_preimage_comap_val S

private theorem isSetRing_levelSets : IsSetRing levelSets where
  empty_mem := ⟨0, ∅, by rw [preimage_empty]⟩
  union_mem s t hs ht := by
    obtain ⟨n, S, T, rfl, rfl⟩ := exists_common_level hs ht
    exact ⟨n, S ∪ T, by rw [preimage_union]⟩
  sdiff_mem s t hs ht := by
    obtain ⟨n, S, T, rfl, rfl⟩ := exists_common_level hs ht
    exact ⟨n, S \ T, by rw [preimage_sdiff]⟩

/-- The events determined by finite restrictions generate the σ-algebra on partitions of `ℕ`. -/
private theorem generateFrom_levelSets :
    MeasurableSpace.generateFrom levelSets = (inferInstance : MeasurableSpace (Setoid ℕ)) := by
  refine le_antisymm (MeasurableSpace.generateFrom_le ?_) ?_
  · exact fun s hs => (isClopen_of_mem_levelSets hs).isOpen.measurableSet
  · rw [← generateFrom_finCylinders]
    refine MeasurableSpace.generateFrom_mono ?_
    intro s hs
    obtain ⟨n, p, rfl⟩ := mem_finCylinders.1 hs
    exact ⟨n, {p}, rfl⟩

/-! ### The content of consistent weights -/

variable {a : ∀ n, Setoid (Fin n) → ℝ≥0∞}
  (ha : ∀ n (p : Setoid (Fin n)), a n p = ∑' q : comap Fin.castSucc ⁻¹' {p}, a (n + 1) q)
include ha

/-- Under consistency, the total weight of a set of partitions of `Fin n` equals the total weight
of the partitions of `Fin (n + 1)` restricting into it. -/
private theorem tsum_preimage_comap_castSucc {n : ℕ} (S : Set (Setoid (Fin n))) :
    ∑' p : S, a n p = ∑' q : comap Fin.castSucc ⁻¹' S, a (n + 1) q := by
  rw [tsum_subtype, tsum_subtype, ← tsum_fiberwise _ (comap Fin.castSucc)]
  refine tsum_congr fun p => ?_
  by_cases hp : p ∈ S
  · rw [indicator_of_mem hp, ha n p]
    refine tsum_congr fun q => (indicator_of_mem ?_ _).symm
    rw [mem_preimage, (mem_singleton_iff.1 q.prop : comap Fin.castSucc q.val = p)]
    exact hp
  · rw [indicator_of_notMem hp]
    refine (tsum_eq_zero_iff.2 fun q => indicator_of_notMem ?_ _).symm
    rw [mem_preimage, (mem_singleton_iff.1 q.prop : comap Fin.castSucc q.val = p)]
    exact hp

/-- Under consistency, the total weight of a set of partitions of `Fin m` equals the total weight
of the partitions of `Fin n`, `m ≤ n`, restricting into it. -/
private theorem tsum_preimage_comap_castLE {m n : ℕ} (h : m ≤ n) (S : Set (Setoid (Fin m))) :
    ∑' p : S, a m p = ∑' q : comap (Fin.castLE h) ⁻¹' S, a n q := by
  induction n, h using Nat.le_induction with
  | base =>
    -- Restricting along `castLE` from a segment to itself changes nothing.
    have hS : comap (Fin.castLE (le_refl m)) ⁻¹' S = S := by
      have hid : comap (Fin.castLE (le_refl m)) = id :=
        funext fun q => Setoid.ext fun i j => by rw [comap_rel, Fin.castLE_refl, Fin.castLE_refl]
      rw [hid, preimage_id]
    rw [hS]
  | succ n hmn ih =>
    -- Restricting along `castLE` and then along `castSucc` is restricting along `castLE`.
    have hS : comap Fin.castSucc ⁻¹' (comap (Fin.castLE hmn) ⁻¹' S) =
        comap (Fin.castLE (hmn.trans n.le_succ)) ⁻¹' S := by
      ext q
      simp only [mem_preimage, ← comap_comp, Function.comp_def, Fin.castSucc_castLE]
    rw [ih, tsum_preimage_comap_castSucc ha, hS]

/-- Under consistency, two descriptions of the same event by finite restrictions have the same
total weight. -/
private theorem tsum_eq_of_preimage_comap_val_eq {m k : ℕ} {S : Set (Setoid (Fin m))}
    {T : Set (Setoid (Fin k))}
    (h : comap (Fin.val : Fin m → ℕ) ⁻¹' S = comap (Fin.val : Fin k → ℕ) ⁻¹' T) :
    ∑' p : S, a m p = ∑' q : T, a k q := by
  rw [tsum_preimage_comap_castLE ha (le_max_left m k),
    tsum_preimage_comap_castLE ha (le_max_right m k)]
  have hST : comap (Fin.castLE (le_max_left m k)) ⁻¹' S =
      comap (Fin.castLE (le_max_right m k)) ⁻¹' T := by
    refine preimage_comap_val_injective (max m k) ?_
    dsimp only
    rw [← preimage_comap_val_eq_preimage_comap_castLE,
      ← preimage_comap_val_eq_preimage_comap_castLE, h]
  rw [hST]

omit ha in
open Classical in
/-- The weight of an event determined by a finite restriction, and zero for other events. -/
private noncomputable def levelWeight (a : ∀ n, Setoid (Fin n) → ℝ≥0∞) (s : Set (Setoid ℕ)) :
    ℝ≥0∞ :=
  if h : s ∈ levelSets then ∑' p : h.choose_spec.choose, a h.choose p else 0

private theorem levelWeight_preimage_comap_val {n : ℕ} (S : Set (Setoid (Fin n))) :
    levelWeight a (comap Fin.val ⁻¹' S) = ∑' p : S, a n p := by
  have h : comap Fin.val ⁻¹' S ∈ levelSets := ⟨n, S, rfl⟩
  simp only [levelWeight, h, ↓reduceDIte]
  exact (tsum_eq_of_preimage_comap_val_eq ha h.choose_spec.choose_spec).symm

/-- The finitely additive content of a consistent family on the events determined by finite
restrictions. -/
private noncomputable def levelContent : AddContent ℝ≥0∞ levelSets :=
  isSetRing_levelSets.addContent_of_union (levelWeight a)
    (by
      rw [← preimage_empty (f := comap (Fin.val : Fin 0 → ℕ)), levelWeight_preimage_comap_val ha]
      exact tsum_empty)
    fun hs ht hst => by
      obtain ⟨n, S, T, rfl, rfl⟩ := exists_common_level hs ht
      have hST : Disjoint S T :=
        (disjoint_preimage_iff (comap_surjective _ Fin.val_injective)).1 hst
      rw [← preimage_union, levelWeight_preimage_comap_val ha, levelWeight_preimage_comap_val ha,
        levelWeight_preimage_comap_val ha, tsum_union_of_disjoint hST]

/-! ### The extension -/

variable (a) in
/-- The measure on partitions of `ℕ` extending a consistent family of weights on the partitions
of the initial segments: the cylinder of partitions restricting to `p` on `Fin n` has mass
`a n p` (`Setoid.extensionMeasure_preimage_comap_val_singleton`). -/
noncomputable def extensionMeasure : Measure (Setoid ℕ) :=
  (levelContent ha).measure isSetRing_levelSets.isSetSemiring generateFrom_levelSets.symm.le
    ((levelContent ha).isSigmaSubadditive_of_isOpen_of_isCompact isSetRing_levelSets
      (fun _ hs => (isClopen_of_mem_levelSets hs).isOpen)
      fun _ hs => (isClopen_of_mem_levelSets hs).isClosed.isCompact)

/-- The mass of an event determined by the restriction to the first `n` labels is the total
weight of the restrictions it allows. -/
theorem extensionMeasure_preimage_comap_val {n : ℕ} (S : Set (Setoid (Fin n))) :
    extensionMeasure a ha (comap Fin.val ⁻¹' S) = ∑' p : S, a n p := by
  rw [extensionMeasure, AddContent.measure_eq _ _ generateFrom_levelSets.symm _ ⟨n, S, rfl⟩]
  exact levelWeight_preimage_comap_val ha S

-- Not `@[simp]`: the `simpNF` linter simplifies the left-hand side with the hypothesis `ha` as a
-- rewrite rule, which unfolds `a n p` into weights at ever longer segments without end.
/-- The cylinder of partitions of `ℕ` restricting to `p` on the first `n` labels has mass
`a n p`. -/
theorem extensionMeasure_preimage_comap_val_singleton {n : ℕ} (p : Setoid (Fin n)) :
    extensionMeasure a ha (comap Fin.val ⁻¹' {p}) = a n p := by
  rw [extensionMeasure_preimage_comap_val, tsum_singleton]

-- Not `@[simp]`, for the same reason.
/-- The total mass of the extension is the weight of the unique partition of `Fin 0`. -/
theorem extensionMeasure_univ : extensionMeasure a ha univ = a 0 ⊤ := by
  rw [← extensionMeasure_preimage_comap_val_singleton ha (⊤ : Setoid (Fin 0))]
  congr 1
  exact (Set.eq_univ_of_forall fun r => Setoid.ext fun i => i.elim0).symm

/-- The extension is a finite measure when the weight of the partition of `Fin 0` is finite. -/
theorem isFiniteMeasure_extensionMeasure (h0 : a 0 ⊤ ≠ ∞) :
    IsFiniteMeasure (extensionMeasure a ha) :=
  ⟨by rw [extensionMeasure_univ]; exact h0.lt_top⟩

/-- The extension is a probability measure when the weight of the partition of `Fin 0` is one. -/
theorem isProbabilityMeasure_extensionMeasure (h0 : a 0 ⊤ = 1) :
    IsProbabilityMeasure (extensionMeasure a ha) :=
  ⟨by rw [extensionMeasure_univ, h0]⟩

/-- **Extension of consistent finite weights.** A consistent family of weights on the partitions
of the initial segments, with finite total weight, gives the masses of the cylinders of exactly
one measure on partitions of `ℕ`. -/
theorem existsUnique_extension (h0 : a 0 ⊤ ≠ ∞) :
    ∃! μ : Measure (Setoid ℕ), ∀ n (p : Setoid (Fin n)), μ (comap Fin.val ⁻¹' {p}) = a n p := by
  refine ⟨extensionMeasure a ha, fun n p => extensionMeasure_preimage_comap_val_singleton ha p,
    fun μ hμ => ?_⟩
  have := isFiniteMeasure_extensionMeasure ha h0
  refine (measure_ext_of_finCylinders fun s hs => ?_).symm
  obtain ⟨n, p, rfl⟩ := mem_finCylinders.1 hs
  rw [extensionMeasure_preimage_comap_val_singleton, hμ]

/-- **Characterization of the extension.** When the total weight is finite, a measure on
partitions of `ℕ` is the extension exactly when it gives every cylinder its weight. -/
theorem eq_extensionMeasure_iff (h0 : a 0 ⊤ ≠ ∞) {μ : Measure (Setoid ℕ)} :
    μ = extensionMeasure a ha ↔ ∀ n (p : Setoid (Fin n)), μ (comap Fin.val ⁻¹' {p}) = a n p := by
  refine ⟨?_, fun hμ => (existsUnique_extension ha h0).unique hμ
    fun n p => extensionMeasure_preimage_comap_val_singleton ha p⟩
  rintro rfl _ p
  exact extensionMeasure_preimage_comap_val_singleton ha p

omit ha

/-- A finite measure on partitions of `ℕ` is the extension of its own cylinder masses. -/
theorem extensionMeasure_measure_preimage_comap_val_singleton (μ : Measure (Setoid ℕ))
    [IsFiniteMeasure μ] :
    extensionMeasure (fun _ p => μ (comap Fin.val ⁻¹' {p}))
      (fun _ p => measure_preimage_comap_val_singleton_eq_tsum μ p) = μ :=
  ((eq_extensionMeasure_iff _ (measure_ne_top μ _)).2 fun _ _ => rfl).symm

end Setoid
