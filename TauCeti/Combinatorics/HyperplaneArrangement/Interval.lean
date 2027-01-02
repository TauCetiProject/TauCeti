/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.HyperplaneArrangement.Geometric
import TauCeti.Combinatorics.HyperplaneArrangement.Localization
import TauCeti.Order.Atoms.Interval
import TauCeti.Order.Interval.Set.OrdConnected
import TauCeti.Order.ModularLattice.Grade

/-!
# Intervals of the intersection poset are geometric lattices

The intersection poset of a hyperplane arrangement is in general not a lattice: two parallel
hyperplanes have no upper bound. Its closed intervals are lattices when the index type is finite.
Two flats in the interval `[X, Y]` both contain the nonempty flat `Y`, so their intersection is a
flat, and it is their join. With this join and the meet of the intersection poset, `[X, Y]` is
atomistic and upper semimodular, hence a geometric lattice. General results on geometric lattices
thus apply to all finite arrangements, central or not. The join and the atomisticity of `[X, Y]` do
not need the index type to be finite.

## Main definitions

* `TauCeti.Arrangement.IntersectionPoset.instSemilatticeSupIcc`: the join on `[X, Y]`, for any
  index type.
* `TauCeti.Arrangement.IntersectionPoset.instLatticeIcc`: the lattice structure on `[X, Y]`, for a
  finite index type.

## Main results

* `TauCeti.Arrangement.IntersectionPoset.val_sup_Icc`: the join in `[X, Y]` is the intersection of
  flats.
* `TauCeti.Arrangement.IntersectionPoset.instIsUpperModularLatticeIcc`: `[X, Y]` is upper
  semimodular, for a finite index type.
* `TauCeti.Arrangement.IntersectionPoset.instIsAtomisticIcc`: `[X, Y]` is atomistic, for any index
  type.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Proposition 3.11.2.
-/

public section

open OrderDual

namespace TauCeti.Arrangement.IntersectionPoset

section Semiring

variable {K ι d : Type*} [Semiring K] [Fintype d] {A : Arrangement K ι d}
  {X Y : A.IntersectionPoset}

/-- Any two flats in a closed interval of the intersection poset have a join, their intersection.
The arrangement need be neither central nor finite. -/
instance instSemilatticeSupIcc : SemilatticeSup (Set.Icc X Y) where
  sup Z W := ⟨⟨toDual (ofDual Z.val.val ∩ ofDual W.val.val), toDual_inter_mem <|
      (nonempty Y).mono (Set.subset_inter (le_iff.1 Z.property.2) (le_iff.1 W.property.2))⟩,
    Z.property.1.trans Set.inter_subset_left,
    Set.subset_inter (le_iff.1 Z.property.2) (le_iff.1 W.property.2)⟩
  le_sup_left _ _ := Set.inter_subset_left
  le_sup_right _ _ := Set.inter_subset_right
  sup_le _ _ _ hZ hW := Set.subset_inter hZ hW

/-- The join of two flats in a closed interval of the intersection poset is their intersection. -/
@[simp]
theorem val_sup_Icc (Z W : Set.Icc X Y) :
    ofDual (Z ⊔ W).val.val = ofDual Z.val.val ∩ ofDual W.val.val :=
  (rfl)

end Semiring

variable {K ι d : Type*} [Field K] [Fintype d] {A : Arrangement K ι d} {X Y : A.IntersectionPoset}

/-- The closed intervals of the intersection poset of a finite arrangement are lattices, also when
the arrangement is not central. The join is the intersection of flats, and the meet is that of the
intersection poset. -/
noncomputable instance instLatticeIcc [Finite ι] : Lattice (Set.Icc X Y) where
  __ := instSemilatticeSupIcc
  __ := Set.Icc.semilatticeInf

/-- The closed intervals of the intersection poset of a finite arrangement are upper
semimodular. -/
instance instIsUpperModularLatticeIcc [Finite ι] : IsUpperModularLattice (Set.Icc X Y) :=
  isUpperModularLattice_iff_isSubmodular_grade.2 <| (isSubmodular_def _).2 fun Z W ↦ by
    simp only [← Set.OrdConnected.grade_coe, grade_eq_codim, Set.Icc.coe_inf]
    exact codim_add_codim_inf_le (val_sup_Icc Z W)

/-- The closed intervals of the intersection poset are atomistic: a flat `Z` in `[X, Y]` is the
join of the flats `X ∩ H_i` over the hyperplanes `H_i` that contain `Z` but not `X`. -/
instance instIsAtomisticIcc [Fact (X ≤ Y)] : IsAtomistic (Set.Icc X Y) where
  isLUB_atoms Z := by
    refine ⟨{H | IsAtom H ∧ H ≤ Z}, ⟨fun H hH ↦ hH.2, fun W hW ↦ ?_⟩, fun H hH ↦ hH.1⟩
    obtain ⟨B, hB⟩ := exists_flat_eq Z.val
    suffices h : ofDual W.val.val ⊆ A.flat B from le_iff.2 (h.trans_eq hB)
    refine subset_flat_iff.2 fun i hi ↦ ?_
    have hZi : ofDual Z.val.val ⊆ A.hyperplane i := hB ▸ subset_flat_iff.1 le_rfl i hi
    by_cases hXi : ofDual X.val ⊆ A.hyperplane i
    · exact (le_iff.1 W.property.1).trans hXi
    -- `X ∩ H_i` covers `X` and lies below `Z`.
    obtain ⟨H, hlt, hHZ, hH⟩ := exists_lt_le_ofDual_eq_inter_hyperplane Z.property.1 hZi hXi
    have hXH : X ⋖ H := by
      refine covBy_iff_codim_eq_add_one.2 ⟨hlt.le, ?_⟩
      have h := finrank_vectorSpan_inter_hyperplane_add_one hXi (hH ▸ nonempty H)
      have h₁ := codim_add_finrank X
      have h₂ := codim_add_finrank H
      rw [hH] at h₂
      omega
    have hHW : (⟨H, hXH.le, hHZ.trans Z.property.2⟩ : Set.Icc X Y) ≤ W :=
      hW ⟨Set.Icc.isAtom_iff.2 hXH, hHZ⟩
    exact (le_iff.1 hHW).trans (hH.trans_subset Set.inter_subset_right)

end TauCeti.Arrangement.IntersectionPoset
