/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp

/-!
# Points of commutative group objects

Let `C` be a braided cartesian monoidal category. A homomorphism `g : G ⟶ H` of commutative group
objects of `C` acts on points `T ⟶ G.X`, written additively, by postcomposition, and this action is
additive in `g`. If a ring `R` acts on `G` through `ρ : R →+* End G`, then the points of `G` form a
presheaf of left `R`-modules.

## Main definitions

* `CategoryTheory.CommGrp.pointsPrecomp G t`: precomposition of points with a morphism `t`.
* `CategoryTheory.CommGrp.pointsPostcomp T`: postcomposition of `T`-valued points with a
  homomorphism, additively in the homomorphism.
* `TauCeti.pointsModule ρ`: the presheaf of left `R`-modules of points of `G`.
* `TauCeti.pointsModuleMap F hτ T`: the map on `T`-valued points given by a braided functor `F`.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite

open scoped CategoryTheory.MonObj

universe v u

namespace CategoryTheory.CommGrp

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {G H K : CommGrp C}

/-! ### Maps on points -/

variable (G) in
/-- Precomposition with `t : T' ⟶ T`, as an additive map from the `T`-valued points of a
commutative group object `G` to its `T'`-valued points. -/
noncomputable def pointsPrecomp {T T' : C} (t : T' ⟶ T) :
    Additive (T ⟶ G.X) →+ Additive (T' ⟶ G.X) :=
  MonoidHom.toAdditive ((yonedaMonObj G.X).map t.op).hom

@[simp]
theorem pointsPrecomp_apply {T T' : C} (t : T' ⟶ T) (f : Additive (T ⟶ G.X)) :
    pointsPrecomp G t f = .ofMul (t ≫ f.toMul) := (rfl)

/-- A homomorphism `g : G ⟶ H` of commutative group objects acts on `T`-valued points by
postcomposition, additively in the homomorphism and in the point. -/
noncomputable def pointsPostcomp (T : C) :
    (G ⟶ H) →+ Additive (T ⟶ G.X) →+ Additive (T ⟶ H.X) where
  toFun g := (IsMonHom.monoidHom g.hom.hom.hom T).toAdditive
  map_zero' := AddMonoidHom.ext fun x ↦ Additive.toMul.injective <| by simp [MonObj.comp_one]
  map_add' g h := AddMonoidHom.ext fun x ↦ Additive.toMul.injective <| by simp [MonObj.comp_mul]

@[simp]
theorem pointsPostcomp_apply {T : C} (g : G ⟶ H) (x : Additive (T ⟶ G.X)) :
    pointsPostcomp T g x = .ofMul (x.toMul ≫ g.hom.hom.hom) := (rfl)

theorem pointsPostcomp_id {T : C} (x : Additive (T ⟶ G.X)) : pointsPostcomp T (𝟙 G) x = x :=
  Additive.toMul.injective <| by simp

theorem pointsPostcomp_comp {T : C} (g : G ⟶ H) (h : H ⟶ K) (x : Additive (T ⟶ G.X)) :
    pointsPostcomp T (g ≫ h) x = pointsPostcomp T h (pointsPostcomp T g x) :=
  Additive.toMul.injective <| by simp

/-- Two homomorphisms of commutative group objects agree if they agree on all points. -/
theorem hom_ext_of_pointsPostcomp {g h : G ⟶ H}
    (hgh : ∀ (T : Cᵒᵖ) x, pointsPostcomp T.unop g x = pointsPostcomp T.unop h x) : g = h :=
  CommGrp.hom_ext _ _ <| by simpa using congrArg Additive.toMul (hgh (op G.X) (.ofMul (𝟙 G.X)))

end CategoryTheory.CommGrp

namespace TauCeti

open CategoryTheory.CommGrp

/-! ### The points of a commutative group object with a ring action -/

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {G : CommGrp C} {R : Type*} [Ring R] (ρ : R →+* End G)

/-- The presheaf of left `R`-modules of points of a commutative group object `G` with an action
`ρ : R →+* End G`: a ring element `r` acts on a point `x : T ⟶ G.X` by `x ≫ ρ r`. -/
noncomputable def pointsModule : Cᵒᵖ ⥤ ModuleCat.{v} R :=
  yonedaModule G ⋙ ModuleCat.restrictScalars ρ

/-- The elements of `pointsModule ρ` over `T` are the points `T ⟶ G.X`, written additively. -/
noncomputable def pointsModuleEquiv (T : Cᵒᵖ) : (pointsModule ρ).obj T ≃+ Additive (T.unop ⟶ G.X) :=
  AddEquiv.refl _

variable {ρ}

@[simp]
theorem pointsModuleEquiv_smul {T : Cᵒᵖ} (r : R) (x : (pointsModule ρ).obj T) :
    pointsModuleEquiv ρ T (r • x) = pointsPostcomp T.unop (ρ r).asHom (pointsModuleEquiv ρ T x) :=
  (rfl)

@[simp]
theorem toMul_pointsModuleEquiv_map {T T' : Cᵒᵖ} (t : T ⟶ T') (x : (pointsModule ρ).obj T) :
    (pointsModuleEquiv ρ T' ((pointsModule ρ).map t x)).toMul =
      t.unop ≫ (pointsModuleEquiv ρ T x).toMul := (rfl)

section Functor

open scoped CategoryTheory.Obj

variable {D : Type*} [Category* D] [CartesianMonoidalCategory D] [BraidedCategory D] (F : C ⥤ D)
  [F.Braided] {τ : R →+* End (F.mapCommGrp.obj G)}
  (hτ : ∀ r, (τ r).asHom = F.mapCommGrp.map (ρ r).asHom)

/-- A braided functor `F` sends a point `x : T ⟶ G.X` to the point `F.map x` of the image of `G`.
This is linear for the action `τ` of `R` on the image of `G` induced by `F`. -/
noncomputable def pointsModuleMap (T : C) :
    (pointsModule ρ).obj (op T) →ₗ[R] (pointsModule τ).obj (op (F.obj T)) where
  toFun x := (pointsModuleEquiv τ (op (F.obj T))).symm
    (.ofMul (F.map (pointsModuleEquiv ρ (op T) x).toMul))
  -- Addition of points is the group law `*` on morphisms, which `F` preserves.
  map_add' x y := (pointsModuleEquiv τ (op (F.obj T))).injective <|
    congrArg Additive.ofMul <| F.map_mul (pointsModuleEquiv ρ (op T) x).toMul
      (pointsModuleEquiv ρ (op T) y).toMul
  map_smul' r x := by
    rw [AddEquiv.symm_apply_eq, RingHom.id_apply, pointsModuleEquiv_smul, pointsModuleEquiv_smul,
      AddEquiv.apply_symm_apply, hτ, pointsPostcomp_apply, pointsPostcomp_apply,
      Functor.mapCommGrp_map_hom_hom_hom, toMul_ofMul, F.map_comp]
    -- The two sides now differ only in their types, by `unop (op T) = T` and
    -- `(F.mapCommGrp.obj G).X = F.obj G.X`, which hold by definition.
    rfl

@[simp]
theorem toMul_pointsModuleEquiv_pointsModuleMap {T : C} (x : (pointsModule ρ).obj (op T)) :
    (pointsModuleEquiv τ (op (F.obj T)) (pointsModuleMap F hτ T x)).toMul =
      F.map (pointsModuleEquiv ρ (op T) x).toMul := (rfl)

/-- Applying `F` to points commutes with precomposition. -/
theorem pointsModuleMap_map {T T' : C} (t : T' ⟶ T) (x : (pointsModule ρ).obj (op T)) :
    pointsModuleMap F hτ T' ((pointsModule ρ).map t.op x) =
      (pointsModule τ).map (F.map t).op (pointsModuleMap F hτ T x) :=
  (pointsModuleEquiv τ _).injective <| Additive.toMul.injective <| by
    rw [toMul_pointsModuleEquiv_pointsModuleMap, toMul_pointsModuleEquiv_map,
      toMul_pointsModuleEquiv_map, toMul_pointsModuleEquiv_pointsModuleMap, Quiver.Hom.unop_op,
      Quiver.Hom.unop_op, F.map_comp]
    -- As in `pointsModuleMap`, the two sides now differ only in their types, by definition.
    rfl

end Functor

end TauCeti
