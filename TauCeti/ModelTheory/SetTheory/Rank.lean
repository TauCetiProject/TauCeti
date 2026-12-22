/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Recursion
public import TauCeti.SetTheory.ZFC.Rank

/-!
# Ranks and ordinals of a transitive model of ZF

Let `M` be a transitive set satisfying ZF, with the inherited membership. The rank of a set,
written as a von Neumann ordinal, is defined by the `∈`-recursion
`(rank y).toZFSet = C ∪ ⋃₀ C`, where `C` is the set of the ranks of the elements of `y`
(`ZFSet.toZFSet_rank_eq_union_sUnion`). The step `C ↦ C ∪ ⋃₀ C` of this recursion is definable
over every transitive set, and a transitive model of ZF is closed under it, so by the internal
recursion theorem `ZFSet.IsTransitive.apply_mem_of_recursion` the model contains the rank of each
of its elements, and the graph of the rank is definable over `M`.

This identifies the ordinals of `M`: they are exactly the ordinals smaller than the rank of `M`
(`ZFSet.IsTransitive.toZFSet_mem_iff`), that is, the ordinals of `M` form the von Neumann ordinal
`(rank M).toZFSet` (`ZFSet.IsTransitive.sep_isOrdinal_eq`). An ordinal of `M` is its own rank,
which is smaller than the rank of `M`. Conversely an ordinal smaller than the rank of `M` is at
most the rank of some element of `M`, so it is that rank or one of its elements, and belongs to `M`
by transitivity. Ordinals are compared with a model through their ranks in this way, for instance
to show that a generic extension, whose sets all have rank smaller than that of the ground, has the
same ordinals as the ground. The same comparison shows that `M` contains `ω`
(`ZFSet.IsTransitive.toZFSet_omega0_mem`): by Infinity, `M` contains a set containing `∅` and
closed under `y ↦ y ∪ {y}`, which contains every natural number, so its rank, and hence the rank
of `M`, is larger than every natural number.

The recursion theorem also gives the *rank slices* of `M`: the elements of `M` of rank smaller than
that of an element `y` of `M` form the set `M ∩ V_(rank y)`, computed by the `∈`-recursion
`M ∩ V_(rank y) = {x ∈ M | ∃ z ∈ y, x ⊆ M ∩ V_(rank z)}`, whose step is definable over `M` and,
by Power Set, maps elements of `M` to elements of `M`
(`ZFSet.IsTransitive.inter_vonNeumann_rank_eq_sep`,
`ZFSet.IsTransitive.inter_vonNeumann_rank_mem`). These slices bound recursions that run on the
ranks of several sets at once, such as the recursion defining forcing for pairs of names.

They also make predicates defined by recursion on rank definable
(`ZFSet.IsTransitive.definable_of_rank_recursion`). Suppose that whether an element `x` of `M`
satisfies `Φ` is decided, by a relation definable over `M`, from `x` and the set
`(M ∩ V_(rank x)).sep Φ` of the elements of `M` of smaller rank satisfying `Φ`. Then the sets
`(M ∩ V_(rank y)).sep Φ` are computed by an `∈`-recursion on `y` whose step is definable over `M`,
and `x` satisfies `Φ` exactly when it belongs to the set computed at `⟨x, x⟩`, a set of larger rank
than `x`. Being a name code for a forcing notion coded in `M` is such a predicate.

The ranks also give Collection in `M` for relations definable over `M`
(`ZFSet.IsTransitive.collection_of_definable`). For each element `a` of an element `x` of `M`, the
least rank of an element `b` of `M` with `R a b` is, as a von Neumann ordinal, an element of `M`
with a definable graph, so Replacement collects these ranks into an element `C` of `M`. The
elements `b` of `M` of rank smaller than that of `C` with `R a b` for some `a ∈ x` then form an
element of `M` containing a witness of least rank for each `a ∈ x` that has a witness in `M`.

## Main declarations

* `ZFSet.IsTransitive.toZFSet_rank_mem`: a transitive model of ZF contains the rank of each of
  its elements.
* `ZFSet.IsTransitive.definable_eq_toZFSet_rank`: the graph of the rank is definable over it.
* `ZFSet.IsTransitive.toZFSet_mem_iff`, `ZFSet.IsTransitive.mem_iff_mem_toZFSet_rank`,
  `ZFSet.IsTransitive.sep_isOrdinal_eq`: its ordinals are exactly the ordinals smaller than its
  rank.
* `ZFSet.IsTransitive.toZFSet_omega0_mem`: it contains `ω`.
* `ZFSet.IsTransitive.inter_vonNeumann_rank_mem`,
  `ZFSet.IsTransitive.definable_eq_inter_vonNeumann_rank`,
  `ZFSet.IsTransitive.inter_vonNeumann_mem`: its rank slices `M ∩ V_α` belong to it, with a
  definable graph.
* `ZFSet.IsTransitive.definable_of_rank_recursion`: predicates defined by recursion on rank, with a
  definable recursion clause, are definable over it.
* `ZFSet.IsTransitive.collection_of_definable`: Collection in it, for relations definable over
  it.

## References

* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 12 (absoluteness
  of the rank function for transitive models, and the ordinals of a transitive model of ZF form
  an ordinal), and Chapter 6 (the Collection Principle, derived from Replacement by bounding the
  ranks of witnesses).
* Kenneth Kunen, *Set Theory*, Studies in Logic 34, College Publications (2011), Chapter II.4
  (absoluteness of functions defined by recursion, such as the rank, for transitive models).
-/

public section

universe u

open FirstOrder Language

open scoped Ordinal

namespace ZFSet

variable {M : ZFSet.{u}} (hM : M.IsTransitive)
include hM

/-- In a transitive set, the graph of the step `C ↦ C ∪ ⋃₀ C` of the recursion computing ranks,
taken as a function of an ignored argument `v 0` and of `C = v 1`, is definable over the set. -/
private theorem definable_eq_union_sUnion :
    (Set.univ : Set M).Definable Language.set
      {v : Fin 3 → M | (v 2 : ZFSet.{u}) = (v 1 : ZFSet.{u}) ∪ ⋃₀ (v 1 : ZFSet.{u})} := by
  have hdef : (Set.univ : Set M).Definable Language.set {v : Fin 3 → M | ∀ w : M,
      (w : ZFSet.{u}) ∈ (v 2 : ZFSet.{u}) ↔ ((w : ZFSet.{u}) ∈ (v 1 : ZFSet.{u}) ∨
        ∃ c : M, (c : ZFSet.{u}) ∈ (v 1 : ZFSet.{u}) ∧ (w : ZFSet.{u}) ∈ (c : ZFSet.{u}))} := by
    refine Set.Definable.ofPred_forall (L := Language.set) ?_
    refine (definable_mem Set.univ _ _).ofPred_iff ?_
    rw [Set.ofPred_or]
    exact (definable_mem Set.univ _ _).union (Set.Definable.ofPred_exists
      ((definable_mem Set.univ _ _).inter (definable_mem Set.univ _ _)))
  convert hdef using 1
  ext v
  have hsub : (v 1 : ZFSet.{u}) ∪ ⋃₀ (v 1 : ZFSet.{u}) ⊆ M := fun w hw ↦ by
    rcases mem_union.1 hw with hw | hw
    · exact hM.mem_trans hw (v 1).prop
    · obtain ⟨c, hc, hwc⟩ := mem_sUnion.1 hw
      exact hM.mem_trans hwc (hM.mem_trans hc (v 1).prop)
  simp only [Set.mem_ofPred_eq, hM.coe_eq_iff_forall_mem (v 2) hsub, mem_union, mem_sUnion,
    Subtype.exists, exists_prop, hM.exists_mem_and_iff_exists_mem (v 1).prop]

variable [M ⊨ Theory.zf]

/-- **Ranks in a transitive model of ZF.** A transitive model `M` of ZF contains the rank, as a
von Neumann ordinal, of each of its elements. -/
theorem IsTransitive.toZFSet_rank_mem {y : ZFSet.{u}} (hy : y ∈ M) : (rank y).toZFSet ∈ M :=
  hM.apply_mem_of_recursion toZFSet_rank_eq_union_sUnion (definable_eq_union_sUnion hM)
    (fun _ _ _ hC ↦ hM.union_mem hC (hM.sUnion_mem hC)) hy

/-- In a transitive model of ZF, the graph of the rank, as a von Neumann ordinal, is definable
over the model. -/
theorem IsTransitive.definable_eq_toZFSet_rank :
    (Set.univ : Set M).Definable Language.set
      {v : Fin 2 → M | (v 1 : ZFSet.{u}) = (rank (v 0 : ZFSet.{u})).toZFSet} :=
  hM.definable_eq_apply_of_recursion toZFSet_rank_eq_union_sUnion (definable_eq_union_sUnion hM)
    (fun _ _ _ hC ↦ hM.union_mem hC (hM.sUnion_mem hC))

/-- **The ordinals of a transitive model of ZF.** An ordinal belongs to a transitive model `M` of
ZF, as a von Neumann ordinal, exactly when it is smaller than the rank of `M`. -/
theorem IsTransitive.toZFSet_mem_iff (o : Ordinal.{u}) : o.toZFSet ∈ M ↔ o < rank M := by
  refine ⟨fun h ↦ Ordinal.rank_toZFSet o ▸ rank_lt_of_mem h, fun h ↦ ?_⟩
  -- The ordinal `o` is at most the rank of some `y ∈ M`, which `M` contains.
  obtain ⟨y, hy, hoy⟩ := lt_rank_iff.1 h
  rcases hoy.eq_or_lt with rfl | hoy
  · exact hM.toZFSet_rank_mem hy
  · exact hM.mem_trans (Ordinal.toZFSet_mem_toZFSet_iff.2 hoy) (hM.toZFSet_rank_mem hy)

/-- **`ω` belongs to a transitive model of ZF.** The von Neumann ordinal `ω` is an element of
every transitive model `M` of ZF. -/
theorem IsTransitive.toZFSet_omega0_mem : (ω : Ordinal.{u}).toZFSet ∈ M := by
  -- The set `x` given by Infinity contains every natural number, so its rank, and hence the rank
  -- of `M`, is larger than every natural number.
  obtain ⟨x, ⟨e, he, he0⟩, hx⟩ :=
    set.realize_infinity.1 (Theory.realize_sentence_of_mem (M := M) Theory.zf (by simp))
  simp only [relMap_mem_coe, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    at he he0 hx
  have he' : (e : ZFSet.{u}) = ∅ :=
    (eq_empty _).2 fun z hz ↦ he0 ⟨z, hM.mem_trans hz e.prop⟩ hz
  have hnat (n : ℕ) : (n : Ordinal.{u}).toZFSet ∈ (x : ZFSet.{u}) := by
    induction n with
    | zero => simpa [he'] using he
    | succ n ih =>
      obtain ⟨s, hs, hsy⟩ := hx ⟨_, hM.mem_trans ih x.prop⟩ ih
      have hins : insert (n : Ordinal.{u}).toZFSet (n : Ordinal.{u}).toZFSet ⊆ M := fun z hz ↦ by
        rcases mem_insert_iff.1 hz with rfl | hz
        exacts [hM.mem_trans ih x.prop, hM.mem_trans hz (hM.mem_trans ih x.prop)]
      rw [Nat.cast_succ, Ordinal.toZFSet_add_one,
        ← (hM.coe_eq_iff_forall_mem s hins).2 fun t ↦ (by simp [hsy, Subtype.ext_iff, or_comm])]
      exact hs
  refine (hM.toZFSet_mem_iff _).2 (lt_of_le_of_lt (Ordinal.omega0_le.2 fun n ↦ ?_)
    (rank_lt_of_mem x.prop))
  simpa only [Ordinal.rank_toZFSet] using (rank_lt_of_mem (hnat n)).le

/-- **The ordinals of a transitive model of ZF.** A von Neumann ordinal `x` belongs to a
transitive model `M` of ZF exactly when it belongs to the rank of `M`, as a von Neumann
ordinal. -/
theorem IsTransitive.mem_iff_mem_toZFSet_rank {x : ZFSet.{u}} (hx : x.IsOrdinal) :
    x ∈ M ↔ x ∈ (rank M).toZFSet := by
  rw [← hx.toZFSet_rank_eq, hM.toZFSet_mem_iff, Ordinal.toZFSet_mem_toZFSet_iff]

/-- **The ordinals of a transitive model of ZF form an ordinal.** The von Neumann ordinals that
belong to a transitive model `M` of ZF are exactly the elements of the rank of `M`, as a von
Neumann ordinal. -/
theorem IsTransitive.sep_isOrdinal_eq : M.sep IsOrdinal = (rank M).toZFSet := by
  ext x
  rw [mem_sep]
  refine ⟨fun ⟨hxM, hx⟩ ↦ (hM.mem_iff_mem_toZFSet_rank hx).1 hxM, fun hx ↦ ?_⟩
  have hx' : x.IsOrdinal := (isOrdinal_toZFSet _).mem hx
  exact ⟨(hM.mem_iff_mem_toZFSet_rank hx').2 hx, hx'⟩

/-- **Rank slices of a transitive model of ZF.** For each element `y` of a transitive model `M` of
ZF, the elements of `M` of rank smaller than that of `y` form an element of `M`. -/
theorem IsTransitive.inter_vonNeumann_rank_mem {y : ZFSet.{u}} (hy : y ∈ M) :
    M ∩ V_ (rank y) ∈ M :=
  hM.apply_mem_of_recursion (F := fun y ↦ M ∩ V_ (rank y)) hM.inter_vonNeumann_rank_eq_sep
    (by simpa using hM.definable_eq_sep_exists_subset.preimage_comp ![1, 2])
    (fun _ _ _ hC ↦ hM.sep_exists_subset_mem hC) hy

/-- In a transitive model `M` of ZF, the graph of `y ↦ M ∩ V_ (rank y)`, which sends `y` to the
elements of `M` of rank smaller than that of `y`, is definable over `M`. -/
theorem IsTransitive.definable_eq_inter_vonNeumann_rank :
    (Set.univ : Set M).Definable Language.set
      {v : Fin 2 → M | (v 1 : ZFSet.{u}) = M ∩ V_ (rank (v 0 : ZFSet.{u}))} :=
  hM.definable_eq_apply_of_recursion (F := fun y ↦ M ∩ V_ (rank y))
    hM.inter_vonNeumann_rank_eq_sep
    (by simpa using hM.definable_eq_sep_exists_subset.preimage_comp ![1, 2])
    (fun _ _ _ hC ↦ hM.sep_exists_subset_mem hC)

/-- **The von Neumann hierarchy of a transitive model of ZF.** For an ordinal `o` smaller than
the rank of a transitive model `M` of ZF, the elements of `M` of rank smaller than `o` form an
element of `M`, the set `V_o` as computed in `M`. -/
theorem IsTransitive.inter_vonNeumann_mem {o : Ordinal.{u}} (ho : o < rank M) : M ∩ V_ o ∈ M := by
  -- The ordinal `o` belongs to `M`, as a von Neumann ordinal, and is its own rank.
  have h := hM.inter_vonNeumann_rank_mem ((hM.toZFSet_mem_iff o).2 ho)
  rwa [Ordinal.rank_toZFSet] at h

/-! ### Predicates defined by recursion on rank -/

section RankRecursion

variable {Φ : ZFSet.{u} → Prop} {R : ZFSet.{u} → ZFSet.{u} → Prop}

omit hM [M ⊨ Theory.zf] in
/-- For `x` of rank smaller than that of `y`, the elements of `M` of rank smaller than that of `x`
satisfying `Φ` are the members of rank smaller than that of `x` of the union of the corresponding
sets for the elements of `y`. -/
private theorem sep_inter_vonNeumann_rank_eq {x y : ZFSet.{u}} (hxy : rank x < rank y) :
    (M ∩ V_ (rank x)).sep Φ =
      ⋃₀ (range fun z : y ↦ (M ∩ V_ (rank z.val)).sep Φ) ∩ (M ∩ V_ (rank x)) := by
  ext s
  simp only [mem_sep, mem_inter, mem_vonNeumann, mem_sUnion, mem_range, Subtype.exists,
    exists_prop, exists_exists_and_eq_and]
  constructor
  · rintro ⟨⟨hsM, hsx⟩, hs⟩
    obtain ⟨z, hz, hxz⟩ := lt_rank_iff.1 hxy
    exact ⟨⟨z, hz, ⟨hsM, hsx.trans_le hxz⟩, hs⟩, hsM, hsx⟩
  · rintro ⟨⟨z, -, -, hs⟩, hsM, hsx⟩
    exact ⟨⟨hsM, hsx⟩, hs⟩

omit hM [M ⊨ Theory.zf] in
variable (M R) in
/-- The step of the recursion computing the elements of `M` of rank smaller than that of `y`
satisfying a predicate `Φ` with `Φ x ↔ R x ((M ∩ V_ (rank x)).sep Φ)`: the elements `x` of `M` of
rank smaller than that of `y` satisfying `R x S`, where `S` consists of the members of `⋃₀ C` of
rank smaller than that of `x`. -/
private noncomputable def rankSepStep (y C : ZFSet.{u}) : ZFSet.{u} :=
  (M ∩ V_ (rank y)).sep fun x ↦ R x (⋃₀ C ∩ (M ∩ V_ (rank x)))

/-- In a transitive model of ZF, the relation `R x (⋃₀ C ∩ (M ∩ V_ (rank x)))` between entries
`x` and `C` of a tuple is definable over `M` when `R` is. -/
private theorem definable_sUnion_inter_vonNeumann_rank
    (hR : (Set.univ : Set M).Definable Language.set {v : Fin 2 → M | R (v 0) (v 1)})
    {α : Type} (i l : α) :
    (Set.univ : Set M).Definable Language.set {v : α → M |
      R (v i) (⋃₀ (v l : ZFSet.{u}) ∩ (M ∩ V_ (rank (v i : ZFSet.{u}))))} := by
  -- The set `⋃₀ C ∩ (M ∩ V_ (rank x))` is named by two existential quantifiers over `M`.
  have hW {β : Type} (i j : β) : (Set.univ : Set M).Definable Language.set
      {v : β → M | (v j : ZFSet.{u}) = M ∩ V_ (rank (v i : ZFSet.{u}))} := by
    simpa using hM.definable_eq_inter_vonNeumann_rank.preimage_comp ![i, j]
  have hS {β : Type} (i j k : β) : (Set.univ : Set M).Definable Language.set {v : β → M |
      ∀ s : M, (s : ZFSet.{u}) ∈ (v k : ZFSet.{u}) ↔
        (∃ c : M, (c : ZFSet.{u}) ∈ (v i : ZFSet.{u}) ∧ (s : ZFSet.{u}) ∈ (c : ZFSet.{u})) ∧
          (s : ZFSet.{u}) ∈ (v j : ZFSet.{u})} :=
    Set.Definable.ofPred_forall (L := Language.set) <| (definable_mem _ _ _).ofPred_iff <|
      (Set.Definable.ofPred_exists (L := Language.set)
        ((definable_mem _ _ _).inter (definable_mem _ _ _))).inter (definable_mem _ _ _)
  have hdef : (Set.univ : Set M).Definable Language.set {v : α → M | ∃ W S : M,
      (W : ZFSet.{u}) = M ∩ V_ (rank (v i : ZFSet.{u})) ∧
      (∀ s : M, (s : ZFSet.{u}) ∈ (S : ZFSet.{u}) ↔
        (∃ c : M, (c : ZFSet.{u}) ∈ (v l : ZFSet.{u}) ∧ (s : ZFSet.{u}) ∈ (c : ZFSet.{u})) ∧
          (s : ZFSet.{u}) ∈ (W : ZFSet.{u})) ∧ R (v i) S} :=
    Set.Definable.ofPred_exists (L := Language.set) <|
      Set.Definable.ofPred_exists (L := Language.set) <| (hW _ _).inter <| (hS _ _ _).inter <|
        by simpa using hR.preimage_comp ![(Sum.inl (Sum.inl i) : (α ⊕ Unit) ⊕ Unit), Sum.inr ()]
  convert hdef using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  have hWM := hM.inter_vonNeumann_rank_mem (v i).prop
  have hSM := hM.inter_mem (hM.sUnion_mem (v l).prop) hWM
  constructor
  · intro h
    exact ⟨⟨_, hWM⟩, ⟨_, hSM⟩, rfl, fun s ↦ by
      simp only [mem_inter (x := ⋃₀ _), mem_sUnion, Subtype.exists, exists_prop,
        hM.exists_mem_and_iff_exists_mem (v l).prop], h⟩
  · rintro ⟨W, S, hW, hS, h⟩
    have hSsub : ⋃₀ (v l : ZFSet.{u}) ∩ (W : ZFSet.{u}) ⊆ M :=
      fun s hs ↦ hM.mem_trans (mem_inter.1 hs).2 W.prop
    rw [hW] at hS hSsub
    rwa [← (hM.coe_eq_iff_forall_mem S hSsub).2 fun s ↦ by
      simpa only [mem_inter (x := ⋃₀ _), mem_sUnion, Subtype.exists, exists_prop,
        hM.exists_mem_and_iff_exists_mem (v l).prop] using hS s]

/-- In a transitive model of ZF, the graph of the step `rankSepStep` is definable. -/
private theorem definable_eq_rankSepStep
    (hR : (Set.univ : Set M).Definable Language.set {v : Fin 2 → M | R (v 0) (v 1)}) :
    (Set.univ : Set M).Definable Language.set
      {v : Fin 3 → M | (v 2 : ZFSet.{u}) = rankSepStep M R (v 0) (v 1)} := by
  have hW : (Set.univ : Set M).Definable Language.set {w : (Fin 3 ⊕ Unit) ⊕ Unit → M |
      (w (Sum.inr ()) : ZFSet.{u}) = M ∩ V_ (rank (w (Sum.inl (Sum.inl 0)) : ZFSet.{u}))} := by
    simpa using hM.definable_eq_inter_vonNeumann_rank.preimage_comp
      ![Sum.inl (Sum.inl 0), Sum.inr ()]
  have hdef : (Set.univ : Set M).Definable Language.set {v : Fin 3 → M | ∀ t : M,
      (t : ZFSet.{u}) ∈ (v 2 : ZFSet.{u}) ↔
        (∃ W : M, (W : ZFSet.{u}) = M ∩ V_ (rank (v 0 : ZFSet.{u})) ∧
          (t : ZFSet.{u}) ∈ (W : ZFSet.{u})) ∧
        R t (⋃₀ (v 1 : ZFSet.{u}) ∩ (M ∩ V_ (rank (t : ZFSet.{u}))))} :=
    Set.Definable.ofPred_forall (L := Language.set) <| (definable_mem _ _ _).ofPred_iff <|
      (Set.Definable.ofPred_exists (L := Language.set) <| hW.inter (definable_mem _ _ _)).inter
      (definable_sUnion_inter_vonNeumann_rank hM hR _ _)
  convert hdef using 1
  ext v
  have hsub : rankSepStep M R (v 0) (v 1) ⊆ M :=
    fun t ht ↦ (mem_inter.1 (mem_sep.1 ht).1).1
  simp only [Set.mem_ofPred_eq]
  rw [hM.coe_eq_iff_forall_mem (v 2) hsub]
  refine forall_congr' fun t ↦ iff_congr Iff.rfl ?_
  rw [rankSepStep, mem_sep]
  refine and_congr_left' ?_
  exact ⟨fun h ↦ ⟨⟨_, hM.inter_vonNeumann_rank_mem (v 0).prop⟩, rfl, h⟩,
    fun ⟨_, hW, h⟩ ↦ hW ▸ h⟩

/-- A transitive model of ZF is closed under the step `rankSepStep`. -/
private theorem rankSepStep_mem
    (hR : (Set.univ : Set M).Definable Language.set {v : Fin 2 → M | R (v 0) (v 1)})
    {y C : ZFSet.{u}} (hy : y ∈ M) (hC : C ∈ M) : rankSepStep M R y C ∈ M :=
  hM.sep_mem_of_definable (p := fun x ↦ R x (⋃₀ C ∩ (M ∩ V_ (rank x))))
    (Set.Definable.ofPred_const (L := Language.set)
    (p := fun (v : Fin 1 → M) (C : M) ↦
      R (v 0) (⋃₀ (C : ZFSet.{u}) ∩ (M ∩ V_ (rank (v 0 : ZFSet.{u})))))
    (definable_sUnion_inter_vonNeumann_rank hM hR _ _) (Set.mem_univ ⟨C, hC⟩))
    (hM.inter_vonNeumann_rank_mem hy)

/-- **Predicates defined by recursion on rank are definable.** Let `M` be a transitive model of
ZF and `Φ` a predicate on sets such that, for each element `x` of `M`, whether `Φ x` holds is
determined by a relation `R` definable over `M` from `x` and the set `(M ∩ V_ (rank x)).sep Φ` of
the elements of `M` of rank smaller than that of `x` satisfying `Φ`. Then `Φ` is definable over
`M`. -/
theorem IsTransitive.definable_of_rank_recursion
    (hΦ : ∀ x ∈ M, Φ x ↔ R x ((M ∩ V_ (rank x)).sep Φ))
    (hR : (Set.univ : Set M).Definable Language.set {v : Fin 2 → M | R (v 0) (v 1)}) :
    (Set.univ : Set M).Definable Language.set {v : Fin 1 → M | Φ (v 0)} := by
  -- The sets `(M ∩ V_ (rank y)).sep Φ` are computed by `∈`-recursion on `y` with step
  -- `rankSepStep M R`.
  have hrec (y : ZFSet.{u}) : (M ∩ V_ (rank y)).sep Φ =
      rankSepStep M R y (range fun z : y ↦ (M ∩ V_ (rank z.val)).sep Φ) := by
    ext x
    simp only [rankSepStep, mem_sep]
    refine and_congr_right fun hx ↦ ?_
    obtain ⟨hxM, hxy⟩ := mem_inter.1 hx
    rw [hΦ x hxM, ← sep_inter_vonNeumann_rank_eq (mem_vonNeumann.1 hxy)]
  have hgraph := hM.definable_eq_apply_of_recursion hrec (definable_eq_rankSepStep hM hR)
    (fun _ hy _ hC ↦ rankSepStep_mem hM hR hy hC)
  have he : (Set.univ : Set M).Definable Language.set {w : (Fin 1 ⊕ Unit) ⊕ Unit → M |
      (w (Sum.inr ()) : ZFSet.{u}) =
        (M ∩ V_ (rank (w (Sum.inl (Sum.inr ())) : ZFSet.{u}))).sep Φ} := by
    simpa using hgraph.preimage_comp ![Sum.inl (Sum.inr ()), Sum.inr ()]
  -- `Φ x` holds exactly when `x` belongs to the set computed at `⟨x, x⟩`, of larger rank.
  have hdef : (Set.univ : Set M).Definable Language.set {v : Fin 1 → M | ∃ y e : M,
      (y : ZFSet.{u}) = pair (v 0 : ZFSet.{u}) (v 0) ∧
        (e : ZFSet.{u}) = (M ∩ V_ (rank (y : ZFSet.{u}))).sep Φ ∧
        (v 0 : ZFSet.{u}) ∈ (e : ZFSet.{u})} :=
    Set.Definable.ofPred_exists (L := Language.set) <|
      Set.Definable.ofPred_exists (L := Language.set) <|
      (hM.definable_eq_pair _ _ _ _).inter <| he.inter (definable_mem _ _ _)
  convert hdef using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h
    have hy := hM.pair_mem (v 0).prop (v 0).prop
    exact ⟨⟨_, hy⟩, ⟨_, hM.apply_mem_of_recursion hrec (definable_eq_rankSepStep hM hR)
      (fun _ hy _ hC ↦ rankSepStep_mem hM hR hy hC) hy⟩, rfl, rfl,
      mem_sep.2 ⟨mem_inter.2 ⟨(v 0).prop, mem_vonNeumann.2 (rank_lt_rank_pair_left _ _)⟩, h⟩⟩
  · rintro ⟨y, e, -, he, hmem⟩
    rw [he] at hmem
    exact (mem_sep.1 hmem).2

end RankRecursion

/-! ### Collection -/

section Collection

variable {R : ZFSet.{u} → ZFSet.{u} → Prop}

omit hM [M ⊨ Theory.zf] in
variable (M R) in
/-- The least rank of an element `b` of `M` with `R a b`, as a von Neumann ordinal: the set of the
elements of `M` that belong to the rank of each such `b`. It is empty when there is no such `b`. -/
private noncomputable def leastWitnessRank (a : ZFSet.{u}) : ZFSet.{u} :=
  M.sep fun t ↦ (∃ b ∈ M, R a b) ∧ ∀ b ∈ M, R a b → t ∈ (rank b).toZFSet

/-- When some element `b` of `M` satisfies `R a b`, some such `b₀` has least rank, and that rank
is `leastWitnessRank M R a`. -/
private theorem exists_leastWitnessRank_eq {a b : ZFSet.{u}} (hbM : b ∈ M) (hb : R a b) :
    ∃ b₀ ∈ M, R a b₀ ∧ leastWitnessRank M R a = (rank b₀).toZFSet := by
  obtain ⟨o, ⟨b₀, hb₀M, hb₀, rfl⟩, hmin⟩ := wellFounded_lt.has_min
    {o : Ordinal.{u} | ∃ b ∈ M, R a b ∧ rank b = o} ⟨_, b, hbM, hb, rfl⟩
  refine ⟨b₀, hb₀M, hb₀, ext fun t ↦ ?_⟩
  simp only [leastWitnessRank, mem_sep]
  refine ⟨fun ⟨_, _, h⟩ ↦ h b₀ hb₀M hb₀, fun ht ↦ ⟨hM.mem_trans ht (hM.toZFSet_rank_mem hb₀M),
    ⟨b₀, hb₀M, hb₀⟩, fun b hbM hb ↦ ?_⟩⟩
  exact Ordinal.toZFSet_subset_toZFSet_iff.2 (not_lt.1 (hmin _ ⟨b, hbM, hb, rfl⟩)) ht

/-- A transitive model of ZF contains the least witness rank of every set. -/
private theorem leastWitnessRank_mem (a : ZFSet.{u}) : leastWitnessRank M R a ∈ M := by
  by_cases h : ∃ b ∈ M, R a b
  · obtain ⟨b, hbM, hb⟩ := h
    obtain ⟨b₀, hb₀M, -, he⟩ := exists_leastWitnessRank_eq hM hbM hb
    rw [he]
    exact hM.toZFSet_rank_mem hb₀M
  · convert hM.empty_mem
    exact (eq_empty _).2 fun t ht ↦ h (mem_sep.1 ht).2.1

/-- In a transitive model of ZF, the graph of `leastWitnessRank M R` is definable when `R` is. -/
private theorem definable_eq_leastWitnessRank
    (hR : (Set.univ : Set M).Definable Language.set {v : Fin 2 → M | R (v 0) (v 1)}) :
    (Set.univ : Set M).Definable Language.set
      {v : Fin 2 → M | (v 1 : ZFSet.{u}) = leastWitnessRank M R (v 0)} := by
  have hR' {β : Type} (i j : β) : (Set.univ : Set M).Definable Language.set
      {w : β → M | R (w i) (w j)} := by
    simpa using hR.preimage_comp ![i, j]
  have hrank {β : Type} (i j : β) : (Set.univ : Set M).Definable Language.set
      {w : β → M | (w j : ZFSet.{u}) = (rank (w i : ZFSet.{u})).toZFSet} := by
    simpa using hM.definable_eq_toZFSet_rank.preimage_comp ![i, j]
  have hdef : (Set.univ : Set M).Definable Language.set {v : Fin 2 → M | ∀ t : M,
      (t : ZFSet.{u}) ∈ (v 1 : ZFSet.{u}) ↔ (∃ b : M, R (v 0) b) ∧
        ∀ b : M, R (v 0) b → ∃ o : M, (o : ZFSet.{u}) = (rank (b : ZFSet.{u})).toZFSet ∧
          (t : ZFSet.{u}) ∈ (o : ZFSet.{u})} :=
    Set.Definable.ofPred_forall (L := Language.set) <| (definable_mem _ _ _).ofPred_iff <|
      (Set.Definable.ofPred_exists (L := Language.set) (hR' _ _)).inter <|
      Set.Definable.ofPred_forall (L := Language.set) <| (hR' _ _).ofPred_imp <|
      Set.Definable.ofPred_exists (L := Language.set) <| (hrank _ _).inter (definable_mem _ _ _)
  convert hdef using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  rw [hM.coe_eq_iff_forall_mem (v 1) (y := leastWitnessRank M R (v 0)) sep_subset]
  refine forall_congr' fun t ↦ iff_congr Iff.rfl ?_
  simp only [leastWitnessRank, mem_sep, t.prop, true_and, Subtype.exists, Subtype.forall,
    exists_prop]
  refine and_congr_right fun _ ↦ forall₂_congr fun b hbM ↦ imp_congr_right fun _ ↦
    ⟨fun ht ↦ ⟨_, hM.toZFSet_rank_mem hbM, rfl, ht⟩, fun ⟨_, _, ho, ht⟩ ↦ ho ▸ ht⟩

/-- **Collection in a transitive model of ZF.** Let `M` be a transitive model of ZF and `R` a
relation definable over `M`. For each element `x` of `M`, some element `B` of `M` contains, for
each `a ∈ x` related by `R` to an element of `M`, an element related to `a`, and each element of
`B` is related to an element of `x`. -/
theorem IsTransitive.collection_of_definable
    (hR : (Set.univ : Set M).Definable Language.set {v : Fin 2 → M | R (v 0) (v 1)})
    {x : ZFSet.{u}} (hx : x ∈ M) :
    ∃ B ∈ M, (∀ b ∈ B, ∃ a ∈ x, R a b) ∧ ∀ a ∈ x, (∃ b ∈ M, R a b) → ∃ b ∈ B, R a b := by
  have hC := hM.range_mem_of_definable (definable_eq_leastWitnessRank hM hR) hx
    fun a _ ↦ leastWitnessRank_mem hM a
  refine ⟨_, hM.sep_mem_of_definable (p := fun b ↦ ∃ a ∈ x, R a b) ?_
    (hM.inter_vonNeumann_rank_mem hC), fun b hb ↦ (mem_sep.1 hb).2, ?_⟩
  · exact hM.definable_exists_mem hx (by simpa using hR.preimage_comp ![Sum.inr (), Sum.inl 0])
  · rintro a ha ⟨b, hbM, hb⟩
    -- A witness `b₀` of least rank has rank smaller than that of the collected ranks.
    obtain ⟨b₀, hb₀M, hb₀, he⟩ := exists_leastWitnessRank_eq hM hbM hb
    have hlt := rank_lt_of_mem (mem_range.2 ⟨⟨a, ha⟩, he⟩ :
      (rank b₀).toZFSet ∈ range fun z : x ↦ leastWitnessRank M R z.val)
    rw [Ordinal.rank_toZFSet] at hlt
    exact ⟨b₀, mem_sep.2 ⟨mem_inter.2 ⟨hb₀M, mem_vonNeumann.2 hlt⟩, a, ha, hb₀⟩, hb₀⟩

end Collection

end ZFSet
