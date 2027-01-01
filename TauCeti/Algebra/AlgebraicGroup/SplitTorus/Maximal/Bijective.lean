/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.Over
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Reductive.Over
import TauCeti.Algebra.Coalgebra.Cocommutative

/-!
# Groups which are equal to a split maximal torus

Let `G` be an affine group of finite type over a commutative ring `R` with a chosen split maximal
torus `T`. This file studies the case `T = G`, in which the defining ideal of `T` is zero and its
coordinate map is an isomorphism. Then `G` is commutative and reductive. Conversely an isomorphism
of `G` with a split torus makes `G` its own split maximal torus.

## Main definitions

* `TauCeti.SplitMaximalTorus.isoOfDefiningIdealEqBot`: if `T = G`, the isomorphism of `G` with the
  standard split torus.
* `TauCeti.SplitMaximalTorus.ofBijective`: the split maximal torus of a group which is isomorphic to
  a split torus.

## Main results

* `TauCeti.SplitMaximalTorus.bijective_coordinateMap_iff`: the coordinate map of `T` is bijective
  exactly when `T = G`.
* `TauCeti.SplitMaximalTorus.reductive_of_definingIdeal_eq_bot`: if `T = G`, then `G` is reductive.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 3.2.1 and Example 3.2.3.
-/

public section

open CategoryTheory

namespace TauCeti.SplitMaximalTorus

universe u

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}

/-- The coordinate map of a chosen split maximal torus is bijective exactly when the torus is the
whole group. -/
theorem bijective_coordinateMap_iff (T : SplitMaximalTorus R H r) :
    Function.Bijective T.coordinateMap.hom ↔ T.definingIdeal = ⊥ := by
  rw [definingIdeal_eq_kerOfSurjective, HopfIdeal.kerOfSurjective_eq_bot_iff]
  exact and_iff_left T.surjective

/-- **A group which is equal to a chosen split maximal torus is the standard split torus.** The
isomorphism of coordinate rings is the coordinate map of the torus. -/
noncomputable def isoOfDefiningIdealEqBot (T : SplitMaximalTorus R H r) (h : T.definingIdeal = ⊥) :
    H ≅ (DiagonalizableGroup.coordinateRing R
      (SplitTorus.characterGroup (ULift.{u} (Fin r)))).obj :=
  _root_.CommHopfAlgCat.isoMk
    (.ofBijective T.coordinateMap.hom (T.bijective_coordinateMap_iff.mpr h))

/-- The isomorphism of a group with its torus is the coordinate map of the torus. -/
@[simp]
theorem isoOfDefiningIdealEqBot_hom (T : SplitMaximalTorus R H r) (h : T.definingIdeal = ⊥) :
    (T.isoOfDefiningIdealEqBot h).hom = T.coordinateMap := by
  ext x
  -- By definition, both sides are the coordinate map evaluated at `x`.
  rfl

/-- The coordinate map of the torus is a left inverse of the inverse isomorphism. -/
@[reassoc (attr := simp)]
theorem isoOfDefiningIdealEqBot_inv_comp_coordinateMap (T : SplitMaximalTorus R H r)
    (h : T.definingIdeal = ⊥) : (T.isoOfDefiningIdealEqBot h).inv ≫ T.coordinateMap = 𝟙 _ := by
  rw [← T.isoOfDefiningIdealEqBot_hom h, Iso.inv_hom_id]

/-- The coordinate map of the torus is a right inverse of the inverse isomorphism. -/
@[reassoc (attr := simp)]
theorem coordinateMap_comp_isoOfDefiningIdealEqBot_inv (T : SplitMaximalTorus R H r)
    (h : T.definingIdeal = ⊥) : T.coordinateMap ≫ (T.isoOfDefiningIdealEqBot h).inv = 𝟙 _ := by
  rw [← T.isoOfDefiningIdealEqBot_hom h, Iso.hom_inv_id]

/-- A group which is equal to a chosen split maximal torus is commutative. -/
theorem isCocomm_of_definingIdeal_eq_bot (T : SplitMaximalTorus R H r)
    (h : T.definingIdeal = ⊥) : Coalgebra.IsCocomm R H :=
  Coalgebra.IsCocomm.of_surjective (T.isoOfDefiningIdealEqBot h).inv.hom
    (ConcreteCategory.bijective_of_isIso (T.isoOfDefiningIdealEqBot h).inv).2

/-- A group which is equal to a chosen split maximal torus is reductive. -/
theorem reductive_of_definingIdeal_eq_bot (T : SplitMaximalTorus R H r)
    (h : T.definingIdeal = ⊥) :
    reductiveCommHopfAlgPropertyOver R (FiniteTypeCommHopfAlgCat.of R H) :=
  (reductiveCommHopfAlgPropertyOver R).prop_of_iso
    (ObjectProperty.isoMk _ (T.isoOfDefiningIdealEqBot h)).symm
    (SplitTorus.reductiveCommHopfAlgPropertyOver_coordinateRing R r)

section OfBijective

variable (π : H ⟶ (DiagonalizableGroup.coordinateRing R
  (SplitTorus.characterGroup (ULift.{u} (Fin r)))).obj) (hπ : Function.Bijective π.hom)

/-- **A split torus is its own split maximal torus**: an isomorphism of a group with the standard
split torus of rank `r` presents the group as its own split maximal torus. -/
noncomputable def ofBijective : SplitMaximalTorus R H r where
  coordinateMap := π
  surjective := hπ.2
  maximal k _ _ _ := by
    rw [(HopfIdeal.kerOfSurjective_eq_bot_iff _ hπ.2).mpr hπ.1,
      CommHopfAlgCat.baseChangeHopfIdeal_bot]
    have e : FiniteTypeCommHopfAlgCat.of R H ≅ DiagonalizableGroup.coordinateRing R
        (SplitTorus.characterGroup (ULift.{u} (Fin r))) :=
      ObjectProperty.isoMk _ (_root_.CommHopfAlgCat.isoMk (.ofBijective π.hom hπ))
    have hsplit : splitTorusCommHopfAlgProperty R (FiniteTypeCommHopfAlgCat.of R H) :=
      (splitTorusCommHopfAlgProperty_iff R _).mpr ⟨r, ⟨e.symm⟩⟩
    exact HopfIdeal.isMaximalTorus_bot ((hsplit.baseChange k).torus k _)

/-- The coordinate map of `ofBijective` is the given one. -/
@[simp]
theorem ofBijective_coordinateMap : (ofBijective π hπ).coordinateMap = π := (rfl)

/-- The split maximal torus `ofBijective` is the whole group. -/
@[simp]
theorem definingIdeal_ofBijective : (ofBijective π hπ).definingIdeal = ⊥ :=
  (bijective_coordinateMap_iff _).mp hπ

end OfBijective

end TauCeti.SplitMaximalTorus
