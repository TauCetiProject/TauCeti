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

For any monoid object `M` in a monoidal category `C`, the constant lax double functor
`LaxDoubleFunctor.ofMonObj M` from the terminal pseudo double category to
`MonoidalDouble C` sends the unique loose arrow to `M`, `mapUnit` to `MonObj.one`, and
`mapComp` to `MonObj.mul`. For `C = Type u`, when `M` is nontrivial (such as
`(monTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X`), `M` cannot carry a companion of the
identity tight arrow, because any such companion must be isomorphic to the loose identity
`𝟙_ (Type u) = PUnit` and hence subsingleton; in particular `ofMonObj M` is not normal. This shows
that invertibility of the unit comparison cannot be omitted from `LaxDoubleFunctor.mapCompanion`.

## Main declarations

* `TauCeti.LaxDoubleFunctor.ofMonObj`: the lax double functor from the terminal double category
  to `MonoidalDouble C` picking a monoid object `M`.
* `TauCeti.LaxDoubleFunctor.not_exists_companion_loose_eq_ofMonObj_mapLoose_looseId`:
  any `M` not isomorphic to the tensor unit cannot support a companion of the identity tight arrow.
* `TauCeti.LaxDoubleFunctor.not_isNormal_ofMonObj`: non-normality of `ofMonObj M` when `M` is
  not isomorphic to the tensor unit.
* `TauCeti.LaxDoubleFunctor.natMonoid`,
  `TauCeti.LaxDoubleFunctor.not_exists_companion_loose_eq_natMonoid_mapLoose_looseId`, and
  `TauCeti.LaxDoubleFunctor.not_isNormal_natMonoid`: concrete specialization to `(ℕ, 1, *)`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  §6, the paragraph after Example 6.4.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct MonoidalCategory

namespace LaxDoubleFunctor

/-- The lax double functor from the terminal pseudo double category to `MonoidalDouble C`
picking a monoid object `M` in a monoidal category `C`. -/
@[expose] noncomputable def ofMonObj {C : Type w} [Category.{x} C] [MonoidalCategory C]
    (M : C) [MonObj M] :
    LaxDoubleFunctor.{u, u, 0, 0, v, v, w, x}
      (Discrete PUnit.{u + 1}) (MonoidalDouble.{v} C) where
  obj _ := MonoidalDouble.star C
  map _ := 𝟙 _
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

/-- Every object is mapped to the unique object of `MonoidalDouble C`. -/
@[simp]
theorem ofMonObj_obj {C : Type w} [Category.{x} C] [MonoidalCategory C] (M : C) [MonObj M]
    (a : Discrete PUnit.{u + 1}) :
    (ofMonObj.{u, v} M).obj a = MonoidalDouble.star C := (rfl)

/-- Every tight arrow is mapped to the identity. -/
@[simp]
theorem ofMonObj_map {C : Type w} [Category.{x} C] [MonoidalCategory C] (M : C) [MonObj M]
    {a b : Discrete PUnit.{u + 1}} (f : a ⟶ b) :
    (ofMonObj.{u, v} M).map f = 𝟙 (MonoidalDouble.star C) := (rfl)

/-- Every cell is mapped to the identity of `M`. -/
@[simp]
theorem ofMonObj_mapCell {C : Type w} [Category.{x} C] [MonoidalCategory C] (M : C) [MonObj M]
    {a b c d : Discrete PUnit.{u + 1}} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) :
    (ofMonObj.{u, v} M).mapCell α = 𝟙 M := (rfl)

/-- Every loose arrow is mapped by `ofMonObj M` to `M`. -/
@[simp]
theorem ofMonObj_mapLoose {C : Type w} [Category.{x} C] [MonoidalCategory C] (M : C) [MonObj M]
    {a b : Discrete PUnit.{u + 1}} (m : Loose a b) :
    (ofMonObj.{u, v} M).mapLoose m = M := (rfl)

/-- Every object's unit comparison of `ofMonObj M` is `MonObj.one`. -/
@[simp]
theorem ofMonObj_mapUnit {C : Type w} [Category.{x} C] [MonoidalCategory C] (M : C) [MonObj M]
    (a : Discrete PUnit.{u + 1}) :
    (ofMonObj.{u, v} M).mapUnit a = (MonObj.one : 𝟙_ C ⟶ M) := (rfl)

/-- Every composable pair's comparison of `ofMonObj M` is `MonObj.mul`. -/
@[simp]
theorem ofMonObj_mapComp {C : Type w} [Category.{x} C] [MonoidalCategory C] (M : C) [MonObj M]
    {a b c : Discrete PUnit.{u + 1}} (m : Loose a b) (n : Loose b c) :
    (ofMonObj.{u, v} M).mapComp m n = (MonObj.mul : M ⊗ M ⟶ M) := (rfl)

/-- A monoid object not isomorphic to the tensor unit cannot support a companion of the
image identity tight arrow with the image loose identity as its underlying loose arrow. -/
theorem not_exists_companion_loose_eq_ofMonObj_mapLoose_looseId
    {C : Type w} [Category.{x} C] [MonoidalCategory C] (M : C) [MonObj M]
    (h : ¬ Nonempty (M ≅ 𝟙_ C)) :
    ¬ ∃ K : Companion ((ofMonObj.{u, v} M).map (𝟙 (Discrete.mk PUnit.unit))),
      K.loose = (ofMonObj.{u, v} M).mapLoose (looseId (Discrete.mk PUnit.unit)) := by
  rintro ⟨K, hK⟩
  have hK' : K.loose = M := hK.trans (ofMonObj_mapLoose M _)
  let e := K.uniqueUpToIso (Companion.id (MonoidalDouble.star C))
  -- Cells and vertical composition in `MonoidalDouble C` are morphisms and composition in `C`.
  let iso : K.loose ≅ 𝟙_ C :=
    { hom := e.hom
      inv := e.inv
      hom_inv_id :=
        (MonoidalDouble.vcomp_def e.hom e.inv (Category.id_comp _) (Category.id_comp _)).symm.trans
          (e.hom_inv_id.trans (MonoidalDouble.cellId_def K.loose))
      inv_hom_id :=
        (MonoidalDouble.vcomp_def e.inv e.hom (Category.id_comp _) (Category.id_comp _)).symm.trans
          (e.inv_hom_id.trans (MonoidalDouble.cellId_def _)) }
  exact h ⟨(eqToIso hK').symm ≪≫ iso⟩

/-- A monoid object not isomorphic to the tensor unit defines a non-normal lax double functor. -/
theorem not_isNormal_ofMonObj {C : Type w} [Category.{x} C] [MonoidalCategory C]
    (M : C) [MonObj M] (h : ¬ Nonempty (M ≅ 𝟙_ C)) :
    ¬ (ofMonObj.{u, v} M).IsNormal := by
  intro hn
  have : IsIsoCell ((ofMonObj.{u, v} M).mapUnit (Discrete.mk PUnit.unit)) :=
    hn.isIsoCell_mapUnit (Discrete.mk PUnit.unit)
  exact not_exists_companion_loose_eq_ofMonObj_mapLoose_looseId M h
    ⟨(ofMonObj.{u, v} M).mapCompanion (Companion.id (Discrete.mk PUnit.unit)), rfl⟩

/-- The concrete non-normal lax double functor `Discrete PUnit.{1} → MonoidalDouble.{0} (Type 0)`
picking the multiplicative monoid `(ℕ, 1, *)`. -/
noncomputable def natMonoid :
    LaxDoubleFunctor.{0, 0, 0, 0, 0, 0, 1, 0}
      (Discrete PUnit.{1}) (MonoidalDouble.{0} (Type 0)) :=
  ofMonObj (monTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X

/-- The concrete example is the monoid-object construction applied to the natural numbers. -/
theorem natMonoid_def :
    natMonoid = ofMonObj (monTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X := (rfl)

/-- `(ℕ, 1, *)` cannot carry a companion of `𝟙 (MonoidalDouble.star (Type 0))` under `natMonoid`. -/
theorem not_exists_companion_loose_eq_natMonoid_mapLoose_looseId :
    ¬ ∃ C : Companion (natMonoid.map (𝟙 (Discrete.mk PUnit.unit))),
      C.loose = natMonoid.mapLoose (looseId (Discrete.mk PUnit.unit)) :=
  letI : Nontrivial (monTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X :=
    inferInstanceAs (Nontrivial ℕ)
  by
    rw [natMonoid_def]
    apply not_exists_companion_loose_eq_ofMonObj_mapLoose_looseId
    rintro ⟨e⟩
    have : Subsingleton (𝟙_ (Type 0)) := inferInstanceAs (Subsingleton PUnit.{1})
    exact not_subsingleton ℕ e.toEquiv.injective.subsingleton

/-- `LaxDoubleFunctor.natMonoid` is not normal. -/
theorem not_isNormal_natMonoid : ¬ natMonoid.IsNormal :=
  letI : Nontrivial (monTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).X :=
    inferInstanceAs (Nontrivial ℕ)
  by
    rw [natMonoid_def]
    apply not_isNormal_ofMonObj
    rintro ⟨e⟩
    have : Subsingleton (𝟙_ (Type 0)) := inferInstanceAs (Subsingleton PUnit.{1})
    exact not_subsingleton ℕ e.toEquiv.injective.subsingleton

end LaxDoubleFunctor

end TauCeti
