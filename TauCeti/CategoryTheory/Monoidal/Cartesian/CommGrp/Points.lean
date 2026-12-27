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

* `CategoryTheory.CommGrp.pointsPostcomp T`: postcomposition of `T`-valued points with a
  homomorphism, additively in the homomorphism.
* `CategoryTheory.CommGrp.pointsModule ρ`: the presheaf of left `R`-modules of points of `G`.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite

open scoped CategoryTheory.MonObj

universe v u

namespace CategoryTheory.CommGrp

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {G H K : CommGrp C}

/-! ### Homomorphisms on points -/

/-- A homomorphism `g : G ⟶ H` of commutative group objects acts on `T`-valued points by
postcomposition, additively in the homomorphism and in the point. -/
noncomputable def pointsPostcomp (T : C) :
    (G ⟶ H) →+ Additive (T ⟶ G.X) →+ Additive (T ⟶ H.X) where
  toFun g := (IsMonHom.monoidHom g.hom.hom.hom T).toAdditive
  map_zero' := AddMonoidHom.ext fun x ↦ Additive.toMul.injective <| by simp [MonObj.comp_one]
  map_add' g h := AddMonoidHom.ext fun x ↦ Additive.toMul.injective <| by simp [MonObj.comp_mul]

@[simp]
theorem pointsPostcomp_apply {T : C} (g : G ⟶ H) (x : Additive (T ⟶ G.X)) :
    pointsPostcomp T g x = .ofMul (x.toMul ≫ g.hom.hom.hom) :=
  (rfl)

@[simp]
theorem pointsPostcomp_id {T : C} (x : Additive (T ⟶ G.X)) : pointsPostcomp T (𝟙 G) x = x :=
  Additive.toMul.injective <| by simp

theorem pointsPostcomp_comp {T : C} (g : G ⟶ H) (h : H ⟶ K) (x : Additive (T ⟶ G.X)) :
    pointsPostcomp T (g ≫ h) x = pointsPostcomp T h (pointsPostcomp T g x) :=
  Additive.toMul.injective <| by simp

/-- Two homomorphisms of commutative group objects agree if they agree on all points. -/
theorem hom_ext_of_pointsPostcomp {g h : G ⟶ H}
    (H : ∀ (T : Cᵒᵖ) x, pointsPostcomp T.unop g x = pointsPostcomp T.unop h x) : g = h :=
  CommGrp.hom_ext _ _ <| by simpa using congrArg Additive.toMul (H (op G.X) (.ofMul (𝟙 G.X)))

/-! ### The points of a commutative group object with a ring action -/

variable {R : Type*} [Ring R] (ρ : R →+* End G)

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
      t.unop ≫ (pointsModuleEquiv ρ T x).toMul :=
  (rfl)

end CategoryTheory.CommGrp
