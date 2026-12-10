/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Lax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Terminal
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Functor.Lax

/-!
# Non-normal lax double functor counterexample for companion preservation

For any monoid object `M : Type u` (`MonObj M`), the constant lax double functor
`LaxDoubleFunctor.ofMonObj M` from the terminal pseudo double category `Discrete PUnit.{1}` to
`MonoidalDouble.{0} (Type u)` sends the unique loose arrow to `M`, `mapUnit` to `MonObj.one`, and
`mapComp` to `MonObj.mul`. When `M` is nontrivial (such as
`(monTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X`), `M` cannot carry a companion of the
identity tight arrow, because any such companion must be isomorphic to the loose identity
`𝟙_ (Type u) = PUnit` and hence subsingleton; in particular `ofMonObj M` is not normal. This shows
that invertibility of the unit comparison cannot be omitted from `LaxDoubleFunctor.mapCompanion`.

## Main declarations

* `TauCeti.LaxDoubleFunctor.ofMonObj`: the lax double functor `Discrete PUnit.{1} →
  MonoidalDouble.{0} (Type u)` picking a monoid object `M`.
* `TauCeti.LaxDoubleFunctor.not_exists_companion_loose_eq_ofMonObj_mapLoose_looseId`: any nontrivial
  `M` cannot support a companion of the identity tight arrow.
* `TauCeti.LaxDoubleFunctor.not_isNormal_ofMonObj`: non-normality of `ofMonObj M` when `M` is
  nontrivial, derived from companion non-preservation.
* `TauCeti.LaxDoubleFunctor.natMonoid`,
  `TauCeti.LaxDoubleFunctor.not_exists_companion_loose_eq_natMonoid_mapLoose_looseId`, and
  `TauCeti.LaxDoubleFunctor.not_isNormal_natMonoid`: concrete specialization to `(ℕ, 1, *)`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  §6, the paragraph after Example 6.4.
-/

public section

universe u

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct MonoidalCategory

namespace LaxDoubleFunctor

/-- The lax double functor from the terminal pseudo double category `Discrete PUnit.{1}` to
`MonoidalDouble.{0} (Type u)` picking a monoid object `M : Type u`. -/
@[expose] noncomputable def ofMonObj (M : Type u) [MonObj M] :
    LaxDoubleFunctor.{0, 0, 0, 0, 0, 0, u + 1, u}
      (Discrete PUnit.{1}) (MonoidalDouble.{0} (Type u)) where
  obj _ := MonoidalDouble.star (Type u)
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  mapLoose _ := M
  mapCell _ := 𝟙 M
  mapCell_id _ := by simp [MonoidalDouble.cellId_def, Cell.cast_rfl]
  mapCell_vcomp _ _ _ _ := by simp [MonoidalDouble.vcomp_def]
  mapUnit _ := MonObj.one
  mapComp _ _ := MonObj.mul
  mapUnit_naturality _ := by
    simp only [MonoidalDouble.vcomp_def, MonoidalDouble.unitCell_def]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  mapComp_naturality _ _ := by
    rw [MonoidalDouble.vcomp_def, MonoidalDouble.hcomp_def, MonoidalCategory.id_tensorHom_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  mapComp_assoc _ _ _ := by
    simp only [PrelaxDoubleFunctor.mapGlobular_def, Cell.cast_rfl, Globular.comp_def,
      Globular.whiskerLeft_def, Globular.whiskerRight_def, MonoidalDouble.vcomp_def,
      MonoidalDouble.hcomp_def, MonoidalDouble.cellId_def, MonoidalDouble.associator_def,
      MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom, Category.comp_id,
      MonObj.mul_assoc]
  mapUnit_left _ := by
    simp only [PrelaxDoubleFunctor.mapGlobular_def, Cell.cast_rfl, Globular.comp_def,
      Globular.whiskerRight_def, MonoidalDouble.vcomp_def, MonoidalDouble.hcomp_def,
      MonoidalDouble.cellId_def, MonoidalDouble.leftUnitor_def,
      MonoidalCategory.tensorHom_id, Category.comp_id, MonObj.one_mul]
  mapUnit_right _ := by
    simp only [PrelaxDoubleFunctor.mapGlobular_def, Cell.cast_rfl, Globular.comp_def,
      Globular.whiskerLeft_def, MonoidalDouble.vcomp_def, MonoidalDouble.hcomp_def,
      MonoidalDouble.cellId_def, MonoidalDouble.rightUnitor_def,
      MonoidalCategory.id_tensorHom, Category.comp_id, MonObj.mul_one]

/-- Every loose arrow is mapped by `ofMonObj M` to `M`. -/
@[simp]
theorem ofMonObj_mapLoose (M : Type u) [MonObj M]
    {a b : Discrete PUnit.{1}} (m : Loose a b) :
    (ofMonObj M).mapLoose m = M := (rfl)

/-- Every object's unit comparison of `ofMonObj M` is `MonObj.one`. -/
@[simp]
theorem ofMonObj_mapUnit (M : Type u) [MonObj M] (a : Discrete PUnit.{1}) :
    (ofMonObj M).mapUnit a = (MonObj.one : 𝟙_ (Type u) ⟶ M) := (rfl)

/-- Every composable pair's comparison of `ofMonObj M` is `MonObj.mul`. -/
@[simp]
theorem ofMonObj_mapComp (M : Type u) [MonObj M]
    {a b c : Discrete PUnit.{1}} (m : Loose a b) (n : Loose b c) :
    (ofMonObj M).mapComp m n = (MonObj.mul : M ⊗ M ⟶ M) := (rfl)

/-- Any companion of `𝟙 (MonoidalDouble.star (Type u))` is isomorphic in `Type u` to `PUnit`,
so no nontrivial monoid object `M` can support one. -/
theorem not_exists_companion_loose_eq_ofMonObj_mapLoose_looseId (M : Type u)
    [MonObj M] [Nontrivial M] :
    ¬ ∃ C : Companion ((ofMonObj M).map (𝟙 (Discrete.mk PUnit.unit))),
      C.loose = (ofMonObj M).mapLoose (looseId (Discrete.mk PUnit.unit)) := by
  rintro ⟨C, hC⟩
  have hC' : (C.loose : Type u) = M := hC.trans (ofMonObj_mapLoose M _)
  let L : Type u := C.loose
  let e := C.uniqueUpToIso (Companion.id (MonoidalDouble.star (Type u)))
  -- In `MonoidalDouble (Type u)`, cells are morphisms in `Type u`, and `vcomp`/`cellId` identify
  -- with composition and identity in `Type u` via `MonoidalDouble.vcomp_def` and `cellId_def`.
  let iso : L ≅ 𝟙_ (Type u) :=
    { hom := e.hom
      inv := e.inv
      hom_inv_id :=
        (MonoidalDouble.vcomp_def e.hom e.inv (Category.id_comp _) (Category.id_comp _)).symm.trans
          (e.hom_inv_id.trans (MonoidalDouble.cellId_def C.loose))
      inv_hom_id :=
        (MonoidalDouble.vcomp_def e.inv e.hom (Category.id_comp _) (Category.id_comp _)).symm.trans
          (e.inv_hom_id.trans (MonoidalDouble.cellId_def _)) }
  have : Subsingleton (𝟙_ (Type u)) := inferInstanceAs (Subsingleton PUnit.{u + 1})
  have : Subsingleton L := iso.toEquiv.injective.subsingleton
  have : Subsingleton M := hC' ▸ this
  exact not_subsingleton M this

/-- For any nontrivial monoid object `M`, `ofMonObj M` is not normal, since a normal lax double
functor would map `Companion.id` to a companion on `(ofMonObj M).mapLoose (looseId _) = M`. -/
theorem not_isNormal_ofMonObj (M : Type u) [MonObj M] [Nontrivial M] :
    ¬ (ofMonObj M).IsNormal := by
  intro h
  have : IsIsoCell ((ofMonObj M).mapUnit (Discrete.mk PUnit.unit)) :=
    h.isIsoCell_mapUnit (Discrete.mk PUnit.unit)
  exact not_exists_companion_loose_eq_ofMonObj_mapLoose_looseId M
    ⟨(ofMonObj M).mapCompanion (Companion.id (Discrete.mk PUnit.unit)), rfl⟩

/-- The concrete non-normal lax double functor `Discrete PUnit.{1} → MonoidalDouble.{0} (Type 0)`
picking the multiplicative monoid `(ℕ, 1, *)`. -/
@[expose] noncomputable def natMonoid :
    LaxDoubleFunctor.{0, 0, 0, 0, 0, 0, 1, 0}
      (Discrete PUnit.{1}) (MonoidalDouble.{0} (Type 0)) :=
  ofMonObj (monTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X

/-- `(ℕ, 1, *)` cannot carry a companion of `𝟙 (MonoidalDouble.star (Type 0))` under `natMonoid`. -/
theorem not_exists_companion_loose_eq_natMonoid_mapLoose_looseId :
    ¬ ∃ C : Companion (natMonoid.map (𝟙 (Discrete.mk PUnit.unit))),
      C.loose = natMonoid.mapLoose (looseId (Discrete.mk PUnit.unit)) :=
  letI : Nontrivial (monTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X :=
    inferInstanceAs (Nontrivial ℕ)
  not_exists_companion_loose_eq_ofMonObj_mapLoose_looseId _

/-- `LaxDoubleFunctor.natMonoid` is not normal. -/
theorem not_isNormal_natMonoid : ¬ natMonoid.IsNormal :=
  letI : Nontrivial (monTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X :=
    inferInstanceAs (Nontrivial ℕ)
  not_isNormal_ofMonObj _

end LaxDoubleFunctor

end TauCeti
