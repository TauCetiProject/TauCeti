/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Preorder.Chain
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.Enumerative.PPartition
public import TauCeti.Order.UpperLower.Grade
import Mathlib.Data.Fintype.Fin

/-!
# Chains of lower sets and linear extensions with prescribed descents

Let `Q` be a finite poset with `n` elements and `ω : Q → L` a *natural labelling*: an injective
map to a linear order with `ω x < ω y` whenever `x < y`. Grade the lattice of lower sets of `Q` by
cardinality (`LowerSet.instGradeMinOrderNat`). For a set `T ⊆ {0, …, n}` of grades, this file
proves that the chains `I₁ ⊂ ⋯ ⊂ I_r` of lower sets whose set of grades is exactly `T` are
equinumerous with the linear extensions `w : Fin n ≃ Q` of `Q` whose word `ω (w 0) ⋯ ω (w (n - 1))`
descends only at positions in `T`: a descent `i` of the word (`TauCeti.descentSet`, counted from
`0`, so between the letters `i` and `i + 1`) must have `i + 1 ∈ T`
(`TauCeti.natCard_lowerSet_chain_eq_natCard_linearExtension`).

The number of chains of a graded poset with a given set `T` of grades is the flag f-vector `α(T)`,
so this is the statement that `α(T)` of the lattice of lower sets counts the linear extensions with
descent set in `T`. Inclusion–exclusion over the subsets of `T` then expresses the flag h-vector
`β(S)` of the lattice of lower sets as the number of linear extensions with descent set exactly
`S` [Stanley, EC1, Thm. 3.13.1].

The bijection sends a linear extension `w` to its initial segments `{w 0, …, w (a - 1)}` for
`a ∈ T`. Its inverse rests on the fundamental theorem of P-partitions
(`TauCeti.existsUnique_isPPartition_comp`). A chain `C` gives the monotone map
`x ↦ #{I ∈ C | x ∉ I}`, which is a `(Q, ω)`-partition since `ω` is natural; the unique linear
extension `w` along which it is a partition of the labelled chain lists the elements of `Q` by
increasing number of members of `C` avoiding them, and in increasing order of `ω` between
consecutive members. Along `w` this map is `i ↦ #{a ∈ T | a ≤ i}`, which is a partition of the
chain labelled by the word of `w` exactly when the descents of the word lie in `T`
(`TauCeti.isPPartition_card_filter_le_iff`).

## Main results

* `TauCeti.isPPartition_card_filter_le_iff`: on the chain `Fin n` labelled by a word `u`, the
  sequence `i ↦ #{a ∈ T | a ≤ i}` is a P-partition exactly when every descent `i` of `u` has
  `i + 1 ∈ T`.
* `TauCeti.natCard_lowerSet_chain_eq_natCard_linearExtension`: the chains of lower sets with set
  of grades `T` are as many as the linear extensions whose word descends only at positions in `T`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.13, Thm. 3.13.1.
-/

public section

namespace TauCeti

open Finset Function

variable {Q L : Type*} [PartialOrder Q] [LinearOrder L]

/-- **P-partitions of a labelled chain that jump at prescribed positions**: on the chain `Fin n`
labelled by a word `u`, the weakly increasing sequence `i ↦ #{a ∈ T | a ≤ i}`, which increases
from `i` to `i + 1` exactly when `i + 1 ∈ T`, is a `(Fin n, u)`-partition exactly when
`i + 1 ∈ T` for every descent `i` of `u`. -/
theorem isPPartition_card_filter_le_iff {n : ℕ} {u : Fin n → L} {T : Finset ℕ} :
    IsPPartition u (fun i : Fin n => #{a ∈ T | a ≤ (i : ℕ)}) ↔
      (descentSet u).image (· + 1) ⊆ T := by
  have hmono : Monotone fun i : Fin n => #{a ∈ T | a ≤ (i : ℕ)} := fun i j hij =>
    card_le_card fun a ha => mem_filter.2 ⟨(mem_filter.1 ha).1, (mem_filter.1 ha).2.trans hij⟩
  -- the count increases from `i` to `i + 1` exactly when `i + 1 ∈ T`
  have hlt (i : ℕ) : #{a ∈ T | a ≤ i} < #{a ∈ T | a ≤ i + 1} ↔ i + 1 ∈ T := by
    refine ⟨fun h => by_contra fun hT => h.ne (congrArg card (filter_congr fun a ha => ?_)),
      fun h => card_lt_card ((ssubset_iff_of_subset fun a ha => mem_filter.2
        ⟨(mem_filter.1 ha).1, (mem_filter.1 ha).2.trans i.le_succ⟩).2
          ⟨i + 1, mem_filter.2 ⟨h, le_rfl⟩, fun hm => by simp at hm⟩)⟩
    have : a ≠ i + 1 := fun hai => hT (hai ▸ ha)
    constructor <;> intro <;> omega
  rw [isPPartition_fin_iff_monotone_descentSet, subset_iff]
  simp only [hmono, true_and, mem_image]
  constructor
  · rintro h _ ⟨i, hi, rfl⟩
    have hi' := lt_of_mem_descentSet hi
    exact (hlt i).1 (h ⟨i, by omega⟩ ⟨i + 1, hi'⟩ hi rfl)
  · intro h i j hi hij
    simp only [hij]
    exact (hlt i).2 (h ⟨i, hi, rfl⟩)

open Classical in
/-- The number of members of a family `C` of lower sets that do not contain `x`, a monotone
function of `x`. -/
private noncomputable def numNotMem (C : Finset (LowerSet Q)) (x : Q) : ℕ :=
  #{I ∈ C | x ∉ I}

/-- For a natural labelling `ω`, the map `x ↦ #{I ∈ C | x ∉ I}` is a `(Q, ω)`-partition. -/
private theorem isPPartition_numNotMem {ω : Q → L} (hω : StrictMono ω)
    (C : Finset (LowerSet Q)) : IsPPartition ω (numNotMem C) where
  monotone x y hxy := by
    classical
    rw [numNotMem, numNotMem]
    exact card_le_card fun I hI => mem_filter.2
      ⟨(mem_filter.1 hI).1, fun hy => (mem_filter.1 hI).2 (I.lower hxy hy)⟩
  lt _ _ hst hγ := absurd hγ (hω hst).not_gt

variable [Fintype Q]

/-- The lower set of the first `a` elements `w 0, …, w (a - 1)` of a linear extension `w`. -/
private def initialLowerSet {w : Fin (Fintype.card Q) ≃ Q} (hw : StrictMono w.symm) (a : ℕ) :
    LowerSet Q where
  carrier := {x | (w.symm x : ℕ) < a}
  lower' _ _ hyx hx := lt_of_le_of_lt (Fin.le_def.1 (hw.monotone hyx)) hx

private theorem mem_initialLowerSet {w : Fin (Fintype.card Q) ≃ Q} (hw : StrictMono w.symm)
    {a : ℕ} {x : Q} : x ∈ initialLowerSet hw a ↔ (w.symm x : ℕ) < a :=
  Iff.rfl

private theorem grade_initialLowerSet {w : Fin (Fintype.card Q) ≃ Q} (hw : StrictMono w.symm)
    {a : ℕ} (ha : a ≤ Fintype.card Q) : grade ℕ (initialLowerSet hw a) = a := by
  classical
  rw [LowerSet.grade, Set.ncard_eq_toFinset_card']
  have : (initialLowerSet hw a : Set Q).toFinset = univ.filter fun x => (w.symm x : ℕ) < a := by
    ext x
    simp [mem_initialLowerSet]
  rw [this, card_equiv w.symm (t := {i : Fin (Fintype.card Q) | (i : ℕ) < a}) (by simp),
    Fin.card_filter_val_lt, min_eq_right ha]

open Classical in
/-- The chain of the initial segments of a linear extension `w` with `a ∈ T` elements. -/
private noncomputable def initialChain {w : Fin (Fintype.card Q) ≃ Q} (hw : StrictMono w.symm)
    (T : Finset ℕ) : Finset (LowerSet Q) :=
  T.image (initialLowerSet hw)

private theorem isChain_initialChain {w : Fin (Fintype.card Q) ≃ Q} (hw : StrictMono w.symm)
    (T : Finset ℕ) : IsChain (· ≤ ·) (initialChain hw T : Set (LowerSet Q)) := by
  classical
  have hmono : Monotone (initialLowerSet hw) := fun a b hab x hx =>
    lt_of_lt_of_le ((mem_initialLowerSet hw).1 hx) hab
  refine hmono.isChain_range.mono ?_
  rw [initialChain, coe_image]
  exact Set.image_subset_range _ _

private theorem image_grade_initialChain {w : Fin (Fintype.card Q) ≃ Q} (hw : StrictMono w.symm)
    {T : Finset ℕ} (hT : ∀ a ∈ T, a ≤ Fintype.card Q) :
    (initialChain hw T).image (grade ℕ) = T := by
  classical
  rw [initialChain, image_image]
  exact (image_congr fun a ha => grade_initialLowerSet hw (hT a ha)).trans image_id

/-- Along a linear extension `w`, the number of initial segments of `w` with `a ∈ T` elements that
avoid `w i` is `#{a ∈ T | a ≤ i}`. -/
private theorem numNotMem_initialChain {w : Fin (Fintype.card Q) ≃ Q} (hw : StrictMono w.symm)
    {T : Finset ℕ} (hT : ∀ a ∈ T, a ≤ Fintype.card Q) (i : Fin (Fintype.card Q)) :
    numNotMem (initialChain hw T) (w i) = #{a ∈ T | a ≤ (i : ℕ)} := by
  classical
  rw [numNotMem, initialChain, filter_image, card_image_of_injOn]
  · refine congrArg card (filter_congr fun a _ => ?_)
    simp [mem_initialLowerSet]
  · intro a ha b hb hab
    rw [← grade_initialLowerSet hw (hT a (mem_filter.1 ha).1), hab,
      grade_initialLowerSet hw (hT b (mem_filter.1 hb).1)]

/-- If `x ↦ #{J ∈ C | x ∉ J}` increases weakly along `w`, then each member `I` of the chain `C`
is the set of the first `grade ℕ I` elements of `w`. -/
private theorem mem_iff_lt_grade {C : Finset (LowerSet Q)}
    (hC : IsChain (· ≤ ·) (C : Set (LowerSet Q))) {w : Fin (Fintype.card Q) ≃ Q}
    (hw : StrictMono w.symm) (hmono : Monotone (numNotMem C ∘ w)) {I : LowerSet Q} (hI : I ∈ C)
    (x : Q) : x ∈ I ↔ (w.symm x : ℕ) < grade ℕ I := by
  classical
  -- an element of `I` is avoided by fewer members of `C` than an element outside `I`
  have hnum {x y : Q} (hx : x ∈ I) (hy : y ∉ I) : numNotMem C x < numNotMem C y := by
    refine card_lt_card ((ssubset_iff_of_subset fun J hJ => ?_).2
      ⟨I, mem_filter.2 ⟨hI, hy⟩, fun h => (mem_filter.1 h).2 hx⟩)
    obtain ⟨hJC, hxJ⟩ := mem_filter.1 hJ
    refine mem_filter.2 ⟨hJC, fun hyJ => ?_⟩
    rcases hC.total hJC hI with hJI | hIJ
    · exact hy (hJI hyJ)
    · exact hxJ (hIJ hx)
  -- so `w` lists the elements of `I` before the others
  have hpos {x y : Q} (hx : x ∈ I) (hy : y ∉ I) : w.symm x < w.symm y :=
    lt_of_not_ge fun h => (hnum hx hy).not_ge (by simpa using hmono h)
  have hgrade (x : Q) : grade ℕ (initialLowerSet hw (w.symm x)) = w.symm x :=
    grade_initialLowerSet hw (w.symm x).is_lt.le
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · refine hgrade x ▸ grade_strictMono (LowerSet.coe_ssubset_coe.1 ((Set.ssubset_iff_of_subset
      fun y hy => ?_).2 ⟨x, hx, fun h => lt_irrefl _ ((mem_initialLowerSet hw).1 h)⟩))
    by_contra hyI
    exact (hpos hx hyI).not_gt ((mem_initialLowerSet hw).1 hy)
  · by_contra hxI
    refine (hgrade x ▸ grade_mono fun y hy => ?_ : grade ℕ I ≤ w.symm x).not_gt hx
    exact (mem_initialLowerSet hw).2 (hpos hy hxI)

/-- **Chains of lower sets and linear extensions with prescribed descents.** Let `Q` be a finite
poset with `n` elements and `ω` a natural labelling of `Q` (injective, with `ω x < ω y` whenever
`x < y`), and let `T` be a set of grades `a ≤ n`. The chains of lower sets of `Q` whose set of
grades is exactly `T` are as many as the linear extensions `w` of `Q` whose word
`ω (w 0) ⋯ ω (w (n - 1))` descends only at positions in `T`: `i + 1 ∈ T` for each descent `i`.

The left side is the flag f-vector `α(T)` of the lattice of lower sets graded by cardinality. -/
theorem natCard_lowerSet_chain_eq_natCard_linearExtension {ω : Q → L} (hωi : Injective ω)
    (hω : StrictMono ω) {T : Finset ℕ} (hT : ∀ a ∈ T, a ≤ Fintype.card Q) :
    Nat.card {C : Finset (LowerSet Q) //
        IsChain (· ≤ ·) (C : Set (LowerSet Q)) ∧ C.image (grade ℕ) = T} =
      Nat.card {w : Fin (Fintype.card Q) ≃ Q //
        StrictMono w.symm ∧ (descentSet (ω ∘ w)).image (· + 1) ⊆ T} := by
  classical
  -- along a linear extension with descents in `T`, the map `numNotMem` of its chain of initial
  -- segments is a partition of the labelled chain
  have hpart {w : Fin (Fintype.card Q) ≃ Q} (hw : StrictMono w.symm)
      (hwT : (descentSet (ω ∘ w)).image (· + 1) ⊆ T) :
      IsPPartition (ω ∘ w) (numNotMem (initialChain hw T) ∘ w) := by
    rw [← isPPartition_card_filter_le_iff] at hwT
    convert hwT using 1
    exact funext (numNotMem_initialChain hw hT)
  symm
  refine Nat.card_eq_of_bijective (fun w => ⟨initialChain w.property.1 T,
    isChain_initialChain w.property.1 T, image_grade_initialChain w.property.1 hT⟩) ⟨?_, ?_⟩
  · -- the fundamental theorem of P-partitions recovers `w` from its chain of initial segments
    rintro ⟨w, hw, hwT⟩ ⟨w', hw', hw'T⟩ h
    have hC : initialChain hw' T = initialChain hw T := (congrArg Subtype.val h).symm
    have := (existsUnique_isPPartition_comp hωi
      (isPPartition_numNotMem hω (initialChain hw T))).unique (y₁ := ⟨w, hw⟩) (y₂ := ⟨w', hw'⟩)
      (hpart hw hwT) (hC ▸ hpart hw' hw'T)
    exact Subtype.ext (by simpa using this)
  · -- a chain `C` is the chain of initial segments of the linear extension sorting `numNotMem C`
    rintro ⟨C, hC, hCT⟩
    obtain ⟨⟨w, hw⟩, hwC, -⟩ := existsUnique_isPPartition_comp hωi (isPPartition_numNotMem hω C)
    have hinit (I : LowerSet Q) (hI : I ∈ C) : initialLowerSet hw (grade ℕ I) = I :=
      SetLike.ext fun x => (mem_iff_lt_grade hC hw hwC.monotone hI x).symm
    have hTC : initialChain hw T = C := by
      rw [initialChain, ← hCT, image_image]
      exact (image_congr fun I hI => hinit I hI).trans image_id
    refine ⟨⟨w, hw, ?_⟩, Subtype.ext hTC⟩
    rw [← isPPartition_card_filter_le_iff]
    convert hwC using 1
    exact funext fun i => hTC ▸ (numNotMem_initialChain hw hT i).symm

end TauCeti
