/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Atoms
public import Mathlib.Order.KrullDimension
public import Mathlib.Order.SupIndep
public import TauCeti.Combinatorics.Matroid.Flat.Lattice
public import TauCeti.Combinatorics.Matroid.OfClosure
import TauCeti.Order.ModularLattice.Exchange
import TauCeti.Order.ModularLattice.Height

/-!
# Geometric lattices are the lattices of flats of simple matroids

A finite lattice is *geometric* when it is upper semimodular and every element is a join of atoms.
The lattice of flats of a matroid is upper semimodular
(`Matroid.Flat.instIsUpperModularLattice`), and this file shows that it is atomistic, its atoms
being the flats of rank one. So the lattice of flats of a finite matroid is geometric.

Conversely, let `L` be an upper semimodular lattice with a least element. The atoms of `L` carry a
finitary matroid `TauCeti.atomMatroid L`, in which an atom lies in the closure of a set `S` of atoms
when it lies below the join of a finite subset of `S`. A finite set of atoms is independent when
each of its elements is disjoint from the join of the others. The matroid is simple: the empty set
and the one-element sets are flats. If moreover `L` is atomistic and has finitely many atoms, then
sending `x` to the set of atoms below `x` is an isomorphism from `L` onto the lattice of flats of
this matroid, and the rank of that flat is the height of `x`. Thus the finite geometric lattices
are, up to isomorphism, the lattices of flats of finite simple matroids.

## Main definitions

* `TauCeti.atomMatroid L`: the matroid on the atoms of an upper semimodular lattice `L`.
* `TauCeti.orderIsoFlatAtomMatroid L`: a geometric lattice `L` is the lattice of flats of
  `TauCeti.atomMatroid L`.

## Main results

* `Matroid.Flat.isAtom_iff_eRk_eq_one`: the atoms of the lattice of flats are the flats of rank one.
* `Matroid.Flat.isAtom_iff_exists_isNonloop`: they are also the closures of the nonloops.
* `Matroid.Flat.bot_covBy_top_iff_eRank_eq_one`: the minimal flat is covered by the ground set
  exactly when the matroid has rank one.
* `Matroid.Flat.instIsAtomistic`: the lattice of flats is atomistic.
* `TauCeti.mem_atomMatroid_closure_iff`, `TauCeti.atomMatroid_indep_iff`: the closure and the
  independent sets of `TauCeti.atomMatroid L`.
* `TauCeti.isFlat_atomMatroid_empty`, `TauCeti.isFlat_atomMatroid_singleton`: the matroid
  `TauCeti.atomMatroid L` is simple.
* `TauCeti.atomMatroid_eRk_coe`, `TauCeti.atomMatroid_eRk_eq_height_of_isLUB`: the rank of a finite
  set of atoms, or of any set of atoms with a least upper bound, is the height of its join.
* `TauCeti.atomMatroid_eRk_setOf_le`: in an atomistic lattice the rank of the set of atoms below `x`
  is the height of `x`.
* `TauCeti.atomMatroid_indep_coe_iff_height_sup_eq_card`: a finite set of atoms is independent
  exactly when the height of its join is its number of elements.

## References

* J. G. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011, §1.7, Theorem 1.7.5.
* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  §3.3, Proposition 3.3.3 and the discussion of geometric lattices after it.
-/

public section

open Set

namespace Matroid.Flat

variable {α : Type*} {M : Matroid α} {F : M.Flat} {e : α}

/-- The atoms of the lattice of flats are the flats of rank one. -/
theorem isAtom_iff_eRk_eq_one : IsAtom F ↔ M.eRk F = 1 := by
  have hbot : M.eRk (⊥ : M.Flat) = 0 := eRk_eq_zero_iff.2 rfl
  rw [← bot_covBy_iff, covBy_iff_le_and_eRk_eq (by simp [← eRk_lt_top_iff]), hbot, zero_add,
    and_iff_right bot_le]

/-- The minimal flat is covered by the ground set exactly when the matroid has rank one. -/
theorem bot_covBy_top_iff_eRank_eq_one : (⊥ : M.Flat) ⋖ ⊤ ↔ M.eRank = 1 := by
  rw [bot_covBy_iff, isAtom_iff_eRk_eq_one, coe_top, eRk_ground]

/-- The closure of an element is an atom of the lattice of flats exactly when the element is a
nonloop. -/
@[simp]
theorem isAtom_closure_singleton_iff : IsAtom (Flat.closure M {e}) ↔ M.IsNonloop e := by
  rw [isAtom_iff_eRk_eq_one, coe_closure, eRk_closure_eq, eRk_singleton_eq_one_iff]

/-- The atoms of the lattice of flats are the closures of the nonloops. -/
theorem isAtom_iff_exists_isNonloop :
    IsAtom F ↔ ∃ e, M.IsNonloop e ∧ Flat.closure M {e} = F := by
  refine ⟨fun hF ↦ ?_, fun ⟨e, he, heF⟩ ↦ heF ▸ isAtom_closure_singleton_iff.2 he⟩
  obtain ⟨e, heF, he⟩ := not_le_iff_exists_mem_notMem.1 (le_bot_iff.not.2 hF.ne_bot)
  have he : M.IsNonloop e := (not_isLoop_iff (F.coe_subset_ground heF)).1 he
  exact ⟨e, he, (hF.le_iff_eq (isAtom_closure_singleton_iff.2 he).ne_bot).1
    (closure_le_of_subset (singleton_subset_iff.2 heF))⟩

/-- The lattice of flats is atomistic: a flat is the join of the closures of its nonloops. -/
instance instIsAtomistic : IsAtomistic M.Flat where
  isLUB_atoms F := by
    refine ⟨{A | IsAtom A ∧ A ≤ F}, ⟨fun A hA ↦ hA.2, fun G hG e he ↦ ?_⟩, fun A hA ↦ hA.1⟩
    have heE : e ∈ M.E := F.coe_subset_ground he
    by_cases hloop : M.IsLoop e
    · exact hloop.mem_of_isFlat G.isFlat
    · exact hG ⟨isAtom_closure_singleton_iff.2 ((not_isLoop_iff heE).1 hloop),
        closure_le_of_subset (singleton_subset_iff.2 he)⟩
        (mem_closure.2 (M.mem_closure_self e heE))

/-- A flat is the least upper bound of the flats of rank one below it. -/
theorem isLUB_eRk_eq_one_le (F : M.Flat) : IsLUB {G : M.Flat | M.eRk G = 1 ∧ G ≤ F} F := by
  simpa only [isAtom_iff_eRk_eq_one] using isLUB_atoms_le F

end Matroid.Flat

namespace TauCeti

variable {L : Type*} [Lattice L] [OrderBot L]

/-- The closure operator on sets of atoms: an atom lies in the closure of `S` when it lies below the
join of a finite subset of `S`. -/
private def atomClosure (L : Type*) [Lattice L] [OrderBot L] :
    ClosureOperator (Set {a : L // IsAtom a}) :=
  .mk₂ (fun S ↦ {a | ∃ T : Finset {a : L // IsAtom a}, (T : Set _) ⊆ S ∧ (a : L) ≤ T.sup (↑)})
    (fun S a ha ↦ ⟨{a}, by simpa using ha, by simp⟩)
    (by
      classical
      rintro S S' h a ⟨T, hT, ha⟩
      choose! U hUS' hU using fun t (ht : t ∈ T) ↦ h (hT ht)
      refine ⟨T.biUnion U, by simpa using hUS', ha.trans (Finset.sup_le fun t ht ↦ ?_)⟩
      exact (hU t ht).trans (Finset.sup_mono (Finset.subset_biUnion_of_mem U ht)))

private theorem mem_atomClosure_iff {S : Set {a : L // IsAtom a}} {a : {a : L // IsAtom a}} :
    a ∈ atomClosure L S ↔
      ∃ T : Finset {a : L // IsAtom a}, (T : Set {a : L // IsAtom a}) ⊆ S ∧ (a : L) ≤ T.sup (↑) :=
  Iff.rfl

variable [IsUpperModularLattice L]

variable (L) in
/-- The matroid on the atoms of an upper semimodular lattice. An atom lies in the closure of a set
`S` of atoms when it lies below the join of a finite subset of `S`. -/
def atomMatroid : Matroid {a : L // IsAtom a} :=
  (atomClosure L).matroid
    (by
      classical
      intro S a b hab haS
      rw [mem_atomClosure_iff] at hab haS ⊢
      obtain ⟨T, hT, ha⟩ := hab
      have hTS : ((T.erase b : Finset _) : Set {a : L // IsAtom a}) ⊆ S := by
        simpa [sdiff_subset_iff] using hT
      refine ⟨insert a (T.erase b), by simpa using insert_subset_insert hTS, ?_⟩
      rw [Finset.sup_insert]
      refine b.property.le_sup_of_le_sup (ha.trans ?_) fun h ↦ haS ⟨_, hTS, h⟩
      rw [← Finset.sup_insert (f := ((↑) : {a : L // IsAtom a} → L))]
      exact Finset.sup_mono (Finset.insert_erase_subset b T))
    fun _ _ h ↦
      let ⟨T, hT, ha⟩ := mem_atomClosure_iff.1 h
      ⟨T, hT, T.finite_toSet, mem_atomClosure_iff.2 ⟨T, Subset.rfl, ha⟩⟩

variable {S F : Set {a : L // IsAtom a}} {a : {a : L // IsAtom a}}

variable (L) in
/-- The ground set of `atomMatroid L` consists of all atoms. -/
@[simp]
theorem atomMatroid_ground : (atomMatroid L).E = univ := ClosureOperator.matroid_ground

/-- The matroid on the atoms is finitary. -/
instance instFinitaryAtomMatroid : (atomMatroid L).Finitary := ClosureOperator.matroid_finitary

/-- An atom lies in the closure of a set `S` of atoms in `atomMatroid L` exactly when it lies below
the join of a finite subset of `S`. -/
theorem mem_atomMatroid_closure_iff : a ∈ (atomMatroid L).closure S ↔
    ∃ T : Finset {a : L // IsAtom a}, (T : Set {a : L // IsAtom a}) ⊆ S ∧ (a : L) ≤ T.sup (↑) := by
  rw [atomMatroid, ClosureOperator.matroid_closure, mem_atomClosure_iff]

/-- The closure of a finite set of atoms in `atomMatroid L` is the set of atoms below its join. -/
@[simp]
theorem atomMatroid_closure_coe (S : Finset {a : L // IsAtom a}) :
    (atomMatroid L).closure S = {a : {a : L // IsAtom a} | (a : L) ≤ S.sup (↑)} := by
  ext a
  rw [mem_atomMatroid_closure_iff]
  exact ⟨fun ⟨T, hT, ha⟩ ↦ ha.trans (Finset.sup_mono (Finset.coe_subset.1 hT)),
    fun ha ↦ ⟨S, Subset.rfl, ha⟩⟩

/-- A finite set of atoms is independent in `atomMatroid L` exactly when each of its elements is
disjoint from the join of the others. -/
@[simp]
theorem atomMatroid_indep_coe_iff {I : Finset {a : L // IsAtom a}} :
    (atomMatroid L).Indep I ↔ I.SupIndep ((↑) : {a : L // IsAtom a} → L) := by
  classical
  rw [Matroid.indep_iff_forall_notMem_closure_sdiff (by simp), Finset.supIndep_iff_disjoint_erase]
  refine forall₂_congr fun a _ ↦ ?_
  rw [← Finset.coe_erase, atomMatroid_closure_coe, mem_ofPred_eq, a.property.not_le_iff_disjoint]

/-- A set of atoms is independent in `atomMatroid L` exactly when each of its finite subsets is
supremum independent. -/
theorem atomMatroid_indep_iff : (atomMatroid L).Indep S ↔
    ∀ T : Finset {a : L // IsAtom a}, (T : Set {a : L // IsAtom a}) ⊆ S →
      T.SupIndep ((↑) : {a : L // IsAtom a} → L) := by
  refine ⟨fun h T hT ↦ atomMatroid_indep_coe_iff.1 (h.subset hT), fun h ↦
    Matroid.indep_iff_forall_finite_subset_indep.2 fun T hT hfin ↦ ?_⟩
  lift T to Finset {a : L // IsAtom a} using hfin
  exact atomMatroid_indep_coe_iff.2 (h T hT)

/-- The atoms below an element of `L` form a flat of `atomMatroid L`. -/
theorem isFlat_atomMatroid_setOf_le (x : L) :
    (atomMatroid L).IsFlat {a : {a : L // IsAtom a} | (a : L) ≤ x} := by
  rw [Matroid.isFlat_iff_closure_eq]
  refine Subset.antisymm (fun a ha ↦ ?_) (Matroid.subset_closure _ _ (by simp))
  obtain ⟨T, hT, haT⟩ := mem_atomMatroid_closure_iff.1 ha
  exact haT.trans (Finset.sup_le hT)

/-- The empty set is a flat of `atomMatroid L`. -/
theorem isFlat_atomMatroid_empty : (atomMatroid L).IsFlat ∅ := by
  have h : {a : {a : L // IsAtom a} | (a : L) ≤ ⊥} = ∅ :=
    eq_empty_of_forall_notMem fun a ha ↦ a.property.ne_bot (le_bot_iff.1 ha)
  exact h ▸ isFlat_atomMatroid_setOf_le ⊥

/-- The matroid on the atoms has no loops. -/
instance instLooplessAtomMatroid : (atomMatroid L).Loopless :=
  ⟨isFlat_atomMatroid_empty.closure⟩

/-- The one-element sets are flats of `atomMatroid L`. Together with
`TauCeti.isFlat_atomMatroid_empty` this says that `atomMatroid L` is a simple matroid. -/
theorem isFlat_atomMatroid_singleton (a : {a : L // IsAtom a}) : (atomMatroid L).IsFlat {a} := by
  have h : {b : {a : L // IsAtom a} | (b : L) ≤ a} = {a} := by
    ext b
    rw [mem_ofPred_eq, mem_singleton_iff, Subtype.ext_iff, a.property.le_iff_eq b.property.ne_bot]
  exact h ▸ isFlat_atomMatroid_setOf_le (a : L)

/-- The rank of a finite set of atoms in `atomMatroid L` is the height of its join in `L`. The
lattice `L` need not be atomistic. -/
@[simp]
theorem atomMatroid_eRk_coe (S : Finset {a : L // IsAtom a}) :
    (atomMatroid L).eRk S = Order.height (S.sup (↑) : L) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S _ ih =>
    rw [Finset.coe_insert, Finset.sup_insert]
    by_cases ha : (a : L) ≤ S.sup (↑)
    · have hcl : a ∈ (atomMatroid L).closure S := by simpa using ha
      rw [← Matroid.eRk_closure_eq, Matroid.closure_insert_eq_of_mem_closure hcl,
        Matroid.eRk_closure_eq, ih, sup_eq_right.2 ha]
    · rw [Matroid.eRk_insert_eq_add_one (by simpa using ha), ih, a.property.height_sup ha]

/-- A finite set of atoms is independent in `atomMatroid L` exactly when the height of its join is
its number of elements. -/
theorem atomMatroid_indep_coe_iff_height_sup_eq_card {I : Finset {a : L // IsAtom a}} :
    (atomMatroid L).Indep I ↔ Order.height (I.sup (↑) : L) = I.card := by
  rw [Matroid.indep_iff_eRk_eq_encard_of_finite I.finite_toSet, atomMatroid_eRk_coe,
    Set.encard_coe_eq_coe_finsetCard]

/-- If a set `S` of atoms, finite or not, has least upper bound `x` in `L`, then its rank in
`atomMatroid L` is the height of `x`. The lattice `L` need not be atomistic. -/
theorem atomMatroid_eRk_eq_height_of_isLUB {x : L} (h : IsLUB ((↑) '' S : Set L) x) :
    (atomMatroid L).eRk S = Order.height x := by
  refine le_antisymm ?_ ?_
  · -- a finite independent subset of `S` has a join below `x`
    refine ENat.forall_natCast_le_iff_le.1 fun n hn ↦ ?_
    obtain ⟨I, hIS, hI, hIn⟩ := Matroid.le_eRk_iff.1 hn
    lift I to Finset {a : L // IsAtom a} using Set.finite_of_encard_eq_coe hIn
    rw [← hIn, ← hI.eRk_eq_encard, atomMatroid_eRk_coe]
    exact Order.height_mono (Finset.sup_le fun a ha ↦ h.1 (mem_image_of_mem _ (hIS ha)))
  · by_cases hfin : (atomMatroid L).IsRkFinite S
    · -- a basis of `S` is finite and its join is an upper bound of `S`
      obtain ⟨I, hI⟩ := hfin.exists_finset_isBasis'
      rw [← hI.eRk_eq_eRk, atomMatroid_eRk_coe]
      refine Order.height_mono (h.2 (forall_mem_image.2 fun a ha ↦ ?_))
      have hcl : a ∈ (atomMatroid L).closure I := by
        rw [hI.closure_eq_closure]
        exact Matroid.mem_closure_of_mem' _ ha (by simp)
      simpa using hcl
    · rw [Matroid.eRk_eq_top_iff.2 hfin]
      exact le_top

/-- In an atomistic upper semimodular lattice `L`, the rank in `atomMatroid L` of the set of atoms
below `x` is the height of `x`. For finite `L` this says that `TauCeti.orderIsoFlatAtomMatroid L`
takes height to matroid rank. -/
@[simp]
theorem atomMatroid_eRk_setOf_le [IsAtomistic L] (x : L) :
    (atomMatroid L).eRk {a : {a : L // IsAtom a} | (a : L) ≤ x} = Order.height x := by
  refine atomMatroid_eRk_eq_height_of_isLUB ?_
  convert isLUB_atoms_le x using 1
  ext a
  simp [and_comm]

/-- If `L` is atomistic and has a greatest element, then the rank of `atomMatroid L` is the height
of that element. -/
@[simp]
theorem atomMatroid_eRank [IsAtomistic L] [OrderTop L] :
    (atomMatroid L).eRank = Order.height (⊤ : L) := by
  rw [← Matroid.eRk_univ_eq]
  exact atomMatroid_eRk_eq_height_of_isLUB (by simpa using isLUB_atoms_top)

section OrderIso

variable [Finite {a : L // IsAtom a}]

/-- If `L` has finitely many atoms, then every flat of `atomMatroid L` consists of the atoms below
its join. -/
theorem setOf_le_sup_eq_of_isFlat_atomMatroid (hF : (atomMatroid L).IsFlat F) :
    {a : {a : L // IsAtom a} | (a : L) ≤ F.toFinite.toFinset.sup (↑)} = F := by
  rw [← atomMatroid_closure_coe, Finite.coe_toFinset, hF.closure]

variable [IsAtomistic L]

variable (L) in
/-- A geometric lattice `L` is the lattice of flats of the matroid `atomMatroid L` on its atoms: an
element corresponds to the set of atoms below it, and a flat to its join. -/
noncomputable def orderIsoFlatAtomMatroid : L ≃o (atomMatroid L).Flat where
  toFun x := ⟨{a : {a : L // IsAtom a} | (a : L) ≤ x}, isFlat_atomMatroid_setOf_le x⟩
  invFun F := (F : Set {a : L // IsAtom a}).toFinite.toFinset.sup (↑)
  left_inv x := le_antisymm (Finset.sup_le fun a ha ↦ by simpa using ha) <|
    le_iff_atom_le_imp.2 fun a ha hax ↦
      Finset.le_sup (f := ((↑) : {a : L // IsAtom a} → L)) (b := ⟨a, ha⟩) (by simpa using hax)
  right_inv F := SetLike.coe_injective (setOf_le_sup_eq_of_isFlat_atomMatroid F.isFlat)
  map_rel_iff' {x y} := by
    rw [← SetLike.coe_subset_coe, le_iff_atom_le_imp (a := x)]
    simp only [Equiv.coe_fn_mk, Matroid.Flat.coe_mk, ofPred_subset_ofPred, Subtype.forall]

/-- The flat corresponding to `x` consists of the atoms below `x`. -/
@[simp]
theorem coe_orderIsoFlatAtomMatroid_apply (x : L) :
    (orderIsoFlatAtomMatroid L x : Set {a : L // IsAtom a}) =
      {a : {a : L // IsAtom a} | (a : L) ≤ x} := (rfl)

/-- An atom lies in the flat corresponding to `x` exactly when it lies below `x`. -/
@[simp]
theorem mem_orderIsoFlatAtomMatroid_apply {x : L} :
    a ∈ orderIsoFlatAtomMatroid L x ↔ (a : L) ≤ x := (Iff.rfl)

/-- The element corresponding to a flat is the join of the atoms in it. -/
theorem orderIsoFlatAtomMatroid_symm_apply (F : (atomMatroid L).Flat) :
    (orderIsoFlatAtomMatroid L).symm F =
      (F : Set {a : L // IsAtom a}).toFinite.toFinset.sup (↑) := (rfl)

/-- An atom lies below the element corresponding to a flat exactly when it lies in the flat. -/
@[simp]
theorem coe_le_orderIsoFlatAtomMatroid_symm_iff {F : (atomMatroid L).Flat} :
    (a : L) ≤ (orderIsoFlatAtomMatroid L).symm F ↔ a ∈ F := by
  rw [← mem_orderIsoFlatAtomMatroid_apply, OrderIso.apply_symm_apply]

end OrderIso

end TauCeti
