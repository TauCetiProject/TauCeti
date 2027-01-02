/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Shift.ShiftedHom
public import TauCeti.Algebra.Homology.DerivedCategory.MapShiftedHomSingle
public import TauCeti.Algebra.Homology.Monoidal.KFlat.MapDerivedTensor.Monoidal

/-!
# Exact monoidal functors on shifted morphisms out of the unit

Let `C` be an abelian monoidal category, and write `𝟙` for the unit of `C` placed in degree `0`. The
shifted morphisms `ShiftedHom 𝟙 M i = (𝟙 ⟶ M⟦i⟧)` in the derived category are the cohomology classes
`Hⁱ(M)`; for sheaves of `Λ`-modules on a site with final object `X`, they form the hypercohomology
`Hⁱ(X, M)`. An exact monoidal functor `F : C ⥤ D` sends such a class to a class in `Hⁱ(F M)`, using
the identification `CategoryTheory.Functor.mapDerivedUnitIso` of `𝟙` with `F 𝟙`. For the inverse
image of sheaves of `Λ`-modules along a morphism of sites, this is the pullback on hypercohomology.
It is the pullback `CategoryTheory.Functor.mapShiftedHomSingle` along `F` with the unit comparison
`𝟙 ⟶ F 𝟙` of `F` (`CategoryTheory.Functor.mapShiftedHomUnit_eq_mapShiftedHomSingle`), and its laws
are those of that pullback.

This map is not the functoriality of the cohomology objects of `M`, which are given by
`DerivedCategory.homologyFunctor`.

## Main declarations

* `CategoryTheory.Functor.mapShiftedHomUnit`: the map `Hⁱ(M) → Hⁱ(F M)`. It is additive, `R`-linear
  when `F` is (`CategoryTheory.Functor.mapShiftedHomUnit_smul`), natural in `M`
  (`CategoryTheory.Functor.mapShiftedHomUnit_comp`), and compatible with composition of shifted
  morphisms (`CategoryTheory.Functor.mapShiftedHomUnit_shiftedHomComp`).
* `CategoryTheory.Functor.mapShiftedHomSingle_unit`: pullback along `F` preserves the unit class,
  for any models of the two units.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open scoped MonoidalCategory

universe w₁ w₂

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [HasDerivedCategory.{w₁} C]
  {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D] [HasDerivedCategory.{w₂} D]
  (F : C ⥤ D) [F.Additive] [F.Monoidal] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {M M' : DerivedCategory C} {i j n : ℤ}

/-- The derived functor of `F`. -/
local notation "Fᴰ" => F.mapDerivedCategory

/-- The map `Hⁱ(M) → Hⁱ(F M)` induced by an exact monoidal functor `F`: apply `F` to a morphism
`𝟙 ⟶ M⟦i⟧`, and identify `F 𝟙` with `𝟙`. It is the pullback along `F` with the unit comparison
`𝟙 ⟶ F 𝟙` of `F`. -/
def mapShiftedHomUnit (x : ShiftedHom ((singleFunctor C 0).obj (𝟙_ C)) M i) :
    ShiftedHom ((singleFunctor D 0).obj (𝟙_ D)) (Fᴰ.obj M) i :=
  F.mapShiftedHomSingle (LaxMonoidal.ε F) M i x

/-- The map `Hⁱ(M) → Hⁱ(F M)` is the pullback along `F` with the unit comparison `𝟙 ⟶ F 𝟙` of `F`,
so the laws of `CategoryTheory.Functor.mapShiftedHomSingle` apply to it. -/
lemma mapShiftedHomUnit_eq_mapShiftedHomSingle
    (x : ShiftedHom ((singleFunctor C 0).obj (𝟙_ C)) M i) :
    F.mapShiftedHomUnit x = F.mapShiftedHomSingle (LaxMonoidal.ε F) M i x :=
  (rfl)

/-- The formula for the map `Hⁱ(M) → Hⁱ(F M)`. -/
lemma mapShiftedHomUnit_eq (x : ShiftedHom ((singleFunctor C 0).obj (𝟙_ C)) M i) :
    F.mapShiftedHomUnit x = F.mapDerivedUnitIso.hom ≫ x.map Fᴰ := by
  rw [mapShiftedHomUnit_eq_mapShiftedHomSingle, mapShiftedHomSingle_apply, mapDerivedUnitIso_hom,
    Category.assoc]

/-- The map `Hⁱ(M) → Hⁱ(F M)` is additive. -/
@[simp]
lemma mapShiftedHomUnit_add (x y : ShiftedHom ((singleFunctor C 0).obj (𝟙_ C)) M i) :
    F.mapShiftedHomUnit (x + y) = F.mapShiftedHomUnit x + F.mapShiftedHomUnit y :=
  _root_.map_add (F.mapShiftedHomSingle (LaxMonoidal.ε F) M i) x y

/-- The map `Hⁱ(M) → Hⁱ(F M)` sends `0` to `0`. -/
@[simp]
lemma mapShiftedHomUnit_zero :
    F.mapShiftedHomUnit (0 : ShiftedHom ((singleFunctor C 0).obj (𝟙_ C)) M i) = 0 :=
  _root_.map_zero (F.mapShiftedHomSingle (LaxMonoidal.ε F) M i)

/-- The map `Hⁱ(M) → Hⁱ(F M)` commutes with negation. -/
@[simp]
lemma mapShiftedHomUnit_neg (x : ShiftedHom ((singleFunctor C 0).obj (𝟙_ C)) M i) :
    F.mapShiftedHomUnit (-x) = -F.mapShiftedHomUnit x :=
  _root_.map_neg (F.mapShiftedHomSingle (LaxMonoidal.ε F) M i) x

/-- The map `Hⁱ(M) → Hⁱ(F M)` is `R`-linear when `F` is. -/
@[simp]
lemma mapShiftedHomUnit_smul {R : Type*} [Ring R] [CategoryTheory.Linear R C]
    [CategoryTheory.Linear R D] [F.Linear R] (r : R)
    (x : ShiftedHom ((singleFunctor C 0).obj (𝟙_ C)) M i) :
    F.mapShiftedHomUnit (r • x) = r • F.mapShiftedHomUnit x :=
  F.mapShiftedHomSingle_smul (LaxMonoidal.ε F) M r x

/-- The map `Hⁱ(M) → Hⁱ(F M)` is natural in `M`. -/
lemma mapShiftedHomUnit_comp (x : ShiftedHom ((singleFunctor C 0).obj (𝟙_ C)) M i) (f : M ⟶ M') :
    F.mapShiftedHomUnit (x ≫ f⟦i⟧' : ShiftedHom ((singleFunctor C 0).obj (𝟙_ C)) M' i) =
      F.mapShiftedHomUnit x ≫ (Fᴰ.map f)⟦i⟧' := by
  simp only [mapShiftedHomUnit_eq, ShiftedHom.map, Functor.map_comp, Category.assoc,
    Functor.commShiftIso_hom_naturality]

/-- The map `Hⁱ(M) → Hⁱ(F M)` is compatible with composition with a shifted morphism
`M ⟶ M'⟦j⟧`. -/
@[simp]
lemma mapShiftedHomUnit_shiftedHomComp (x : ShiftedHom ((singleFunctor C 0).obj (𝟙_ C)) M i)
    (y : ShiftedHom M M' j) (h : j + i = n) :
    F.mapShiftedHomUnit (x.comp y h) = (F.mapShiftedHomUnit x).comp (y.map Fᴰ) h :=
  F.mapShiftedHomSingle_naturality (LaxMonoidal.ε F) x y h

/-- **Pullback preserves the unit class.** Let `u : 𝟙 ≅ U` and `v : 𝟙 ≅ V`, and let `κ : V ⟶ F U`
correspond to the unit comparison of `F`. Then the pullback `F^*` along `F` and `κ` sends the class
`1` of degree `0` given by `U ≅ 𝟙` to the class `1` given by `V ≅ 𝟙 ≅ F 𝟙`. -/
theorem mapShiftedHomSingle_unit {U : C} {V : D} (u : 𝟙_ C ≅ U) (v : 𝟙_ D ≅ V) (κ : V ⟶ F.obj U)
    (hκ : v.hom ≫ κ = LaxMonoidal.ε F ≫ F.map u.hom) :
    F.mapShiftedHomSingle κ _ 0 (ShiftedHom.mk₀ (0 : ℤ) rfl ((singleFunctor C 0).map u.inv)) =
      ShiftedHom.mk₀ (0 : ℤ) rfl
        ((singleFunctor D 0).map v.inv ≫ F.mapDerivedUnitIso.hom) := by
  have hκ' : κ ≫ F.map u.inv = v.inv ≫ LaxMonoidal.ε F := by
    rw [Iso.eq_inv_comp, reassoc_of% hκ, ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.comp_id]
  have h := (F.mapDerivedCategorySingleFunctor 0).inv.naturality u.inv
  dsimp at h
  rw [mapShiftedHomSingle_apply, ShiftedHom.map_mk₀, mapDerivedUnitIso_hom,
    ← Functor.map_comp_assoc, ← hκ', Functor.map_comp, Category.assoc, h]
  simp [ShiftedHom.mk₀]

end CategoryTheory.Functor
