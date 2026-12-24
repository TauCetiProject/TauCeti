/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

/-!
# Maps of cochain complexes of degree `n` in homology

A morphism `f : K ⟶ L⟦n⟧` of cochain complexes induces, for `n + a = a'`, the map
`(homologyFunctor C _ 0).shiftMap f a a' : K.homology a ⟶ L.homology a'` through Mathlib's shift
sequence of the homology functor. This file unfolds that map into `HomologicalComplex.homologyMap`,
compares Mathlib's two identifications of the shift by `n = 0` with the identity, and records how
the map induced in homology by a morphism `U : A ⟶ B⟦s⟧` with `s = 0` behaves under conjugation by
isomorphisms `A ≅ A'` and `B ≅ B'`.

## Main results

* `CochainComplex.homologyFunctor_shift_map`, `CochainComplex.homologyFunctor_shiftMap_eq`: the
  shift sequence of the homology functor in terms of `HomologicalComplex.homologyMap`.
* `CochainComplex.shiftFunctorZero'_eq_shiftFunctorZero'`: the degreewise identification of the
  shift by `0` with the identity is the one of a general shift.
* `CochainComplex.homologyMap_conj_eq_of_shiftFunctorZero'`,
  `CochainComplex.homologyMap_conj_comp_eq_smul_of_shiftFunctorZero'`: conjugating a morphism of
  degree zero by isomorphisms conjugates the map it induces in homology.
-/

public section

open CategoryTheory HomologicalComplex

namespace CochainComplex

variable {C : Type*} [Category* C] [Preadditive C]

/-- For cochain complexes, the two identifications of the shift by `s = 0` with the identity, the
one given degreewise and the one of a general shift, agree. -/
theorem shiftFunctorZero'_eq_shiftFunctorZero' {s : ℤ} (hs : s = 0) :
    CochainComplex.shiftFunctorZero' C s hs =
      CategoryTheory.shiftFunctorZero' (CochainComplex C ℤ) s hs := by
  subst hs
  rw [shiftFunctorZero'_eq_shiftFunctorZero, CochainComplex.shiftFunctorZero_eq]

variable [CategoryWithHomology C]

/-- The functor in degree `a` of the shift sequence of the homology functor maps a morphism to the
map it induces in homology in degree `a`. -/
theorem homologyFunctor_shift_map (a : ℤ) {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    ((homologyFunctor C (ComplexShape.up ℤ) 0).shift a).map f = homologyMap f a :=
  rfl

/-- The map `K.homology a ⟶ L.homology a'` induced by a morphism `f : K ⟶ L⟦n⟧` is the map induced
by `f` in homology in degree `a`, followed by the identification
`(L⟦n⟧).homology a ≅ L.homology a'`. -/
theorem homologyFunctor_shiftMap_eq {K L : CochainComplex C ℤ} {n : ℤ} (f : K ⟶ L⟦n⟧)
    (a a' : ℤ) (ha' : n + a = a') :
    (homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap f a a' ha' =
      homologyMap f a ≫
        ((homologyFunctor C (ComplexShape.up ℤ) 0).shiftIso n a a' ha').hom.app L :=
  rfl

variable {A A' B B' : CochainComplex C ℤ} (e₁ : A ≅ A') (e₀ : B ≅ B') {s : ℤ} (hs : s = 0)
  (U : A ⟶ B⟦s⟧)

/-- If `U : A ⟶ B⟦s⟧`, with `s = 0`, is in homology a morphism `a : A ⟶ B`, then its conjugate by
isomorphisms `A ≅ A'` and `B ≅ B'` is in homology the conjugate `a'` of `a`. -/
theorem homologyMap_conj_eq_of_shiftFunctorZero' (a : A ⟶ B) (a' : A' ⟶ B')
    (ha : e₁.hom ≫ a' = a ≫ e₀.hom) (n : ℤ)
    (hU : homologyMap U n = homologyMap
      (a ≫ (CategoryTheory.shiftFunctorZero' (CochainComplex C ℤ) s hs).inv.app B) n) :
    homologyMap (e₁.inv ≫ U ≫ e₀.hom⟦s⟧') n = homologyMap
      (a' ≫ (CategoryTheory.shiftFunctorZero' (CochainComplex C ℤ) s hs).inv.app B') n := by
  rw [homologyMap_comp, homologyMap_comp, hU, ← homologyMap_comp, ← homologyMap_comp]
  congr 1
  rw [Iso.inv_comp_eq, reassoc_of% ha, Category.assoc,
    ← (CategoryTheory.shiftFunctorZero' (CochainComplex C ℤ) s hs).inv.naturality e₀.hom,
    Functor.id_map]

/-- If `U : A ⟶ B⟦s⟧`, with `s = 0`, followed by `d : B ⟶ A` is multiplication by `r` in homology,
then so is the conjugate of `U` by isomorphisms `A ≅ A'` and `B ≅ B'` followed by that of `d`. -/
theorem homologyMap_conj_comp_eq_smul_of_shiftFunctorZero' {R : Type*} [Semiring R] [Linear R C]
    (d : B ⟶ A) (d' : B' ⟶ A') (hd : d ≫ e₁.hom = e₀.hom ≫ d') (r : R) (n : ℤ)
    (hr : homologyMap (U ≫ (CochainComplex.shiftFunctorZero' C s hs).hom.app B ≫ d) n =
      r • 𝟙 _) :
    homologyMap ((e₁.inv ≫ U ≫ e₀.hom⟦s⟧') ≫
      (CategoryTheory.shiftFunctorZero' (CochainComplex C ℤ) s hs).hom.app B' ≫ d') n =
        r • 𝟙 _ := by
  have h : (e₁.inv ≫ U ≫ e₀.hom⟦s⟧') ≫
      (CategoryTheory.shiftFunctorZero' (CochainComplex C ℤ) s hs).hom.app B' ≫ d' =
      e₁.inv ≫ (U ≫ (CochainComplex.shiftFunctorZero' C s hs).hom.app B ≫ d) ≫ e₁.hom := by
    rw [shiftFunctorZero'_eq_shiftFunctorZero', Category.assoc, Category.assoc,
      NatTrans.naturality_assoc, Functor.id_map, Category.assoc, Category.assoc, hd]
  rw [h, homologyMap_comp, homologyMap_comp, hr, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, ← homologyMap_comp, e₁.inv_hom_id, homologyMap_id]

end CochainComplex
