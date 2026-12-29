/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
/- AI assistance: aided by Muse Spark, Codex, Claude -/

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import TauCeti.CategoryTheory.Monoidal.Action.Balanced.AdjunctionTriangles
public import TauCeti.CategoryTheory.Monoidal.Action.RegularModuleFunctor
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The regular finite-dimensional-vector-space consumer

This file checks the pure bimodule-adjunction triangle comparisons on the native regular
`FGModuleCat k` bimodule.  The left functor dual is represented by the existing
`ModuleFunctor.unitValueEquivalence`: an object `V` is sent to `z ↦ z ⊗ V`.  The right functor
dual is its right-handed counterpart `z ↦ V ⊗ z`.

The declarations below deliberately use nonidentity morphisms.  Thus this is an ordinary-import
consumer of the map-level naturality proved in `AdjunctionTriangles`, rather than merely a type
checking example on objects.

Author: jcguu95@gmail.com; aided by Muse Spark, Codex, and Claude.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction
open Functor.LaxRightLinear

universe u

namespace AdjunctionTrianglesFGModuleCat

variable {k : Type u} [Field k]

/-- The native left-dual model `V ↦ (z ↦ z ⊗ V)` supplied by unit evaluation. -/
@[expose] def leftRegularFunctor (V : FGModuleCat.{u} k) :
    ModuleFunctor k (FGModuleCat k) (FGModuleCat k) (FGModuleCat k) :=
  (ModuleFunctor.unitValueEquivalence k (FGModuleCat k) (FGModuleCat k)).functor.obj V

/-- On the regular bimodule, the left-dual pure triangle is the associator lineator. -/
def leftRegularTriangleIso (V W z n : FGModuleCat.{u} k) :
    ((z ⊗ V) ⊗ (n ⊗ W)) ≅ (((z ⊗ V) ⊗ n) ⊗ W) :=
  leftTriangleRankOneIso (leftRegularFunctor V) (leftRegularFunctor W) z n

/-- A concrete nonidentity map `k → k²`, used to test a nonactor variable. -/
def scalarDiagonal : FGModuleCat.of k k ⟶ FGModuleCat.of k (Fin 2 → k) :=
  FGModuleCat.ofHom
    { toFun := fun x _ ↦ x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Naturality of the left triangle on the explicit nonidentity `k → k²` map. -/
theorem leftRegularTriangle_naturality_scalarDiagonal (V W n : FGModuleCat.{u} k) :
    ((leftRegularFunctor V).toFunctor.map scalarDiagonal ▷
          (leftRegularFunctor W).toFunctor.obj n) ≫
        (leftRegularTriangleIso V W (FGModuleCat.of k (Fin 2 → k)) n).hom =
      (leftRegularTriangleIso V W (FGModuleCat.of k k) n).hom ≫
        (leftRegularFunctor W).toFunctor.map
          ((leftRegularFunctor V).toFunctor.map scalarDiagonal ⊵ₗ n) :=
  leftTriangleRankOneIso_naturality_evaluated
    (leftRegularFunctor V) (leftRegularFunctor W) scalarDiagonal n

/-- The same concrete map used directly in the actor variable of the left lineator. -/
theorem leftRegularTriangle_naturality_actor_scalarDiagonal (W n : FGModuleCat.{u} k) :
    (scalarDiagonal ▷ (leftRegularFunctor W).toFunctor.obj n) ≫
        (leftTrianglePureIso (leftRegularFunctor W)
          (FGModuleCat.of k (Fin 2 → k)) n).hom =
      (leftTrianglePureIso (leftRegularFunctor W) (FGModuleCat.of k k) n).hom ≫
        (leftRegularFunctor W).toFunctor.map
          (scalarDiagonal ⊵ₗ n) :=
  leftTrianglePureIso_naturality_actor (leftRegularFunctor W) scalarDiagonal n

/-- Tensoring on the left is lax right-linear, with the associator as lineator. -/
@[instance_reducible] def tensorLeftLaxRightLinear (V : FGModuleCat.{u} k) :
    (tensorLeft V).LaxRightLinear (FGModuleCat k) where
  μᵣ n x := (α_ V n x).hom
  μᵣ_naturality_right _ _ f := by intro; ext; simp
  μᵣ_naturality_left _ _ := by ext; simp
  μᵣ_associativity _ _ _ := by ext; simp
  μᵣ_unitality _ := by ext; simp

/-- The native right-dual model `V ↦ (z ↦ V ⊗ z)`. -/
@[expose] def rightRegularFunctor (V : FGModuleCat.{u} k) :
    RightModuleFunctor k (FGModuleCat k) (FGModuleCat k) (FGModuleCat k) where
  toFunctor := tensorLeft V
  isAdditive := inferInstance
  isLinear := inferInstance
  rightLinear := by
    letI := tensorLeftLaxRightLinear V
    haveI (d c : FGModuleCat k) : IsIso (μᵣ (tensorLeft V) d c) := by
      change IsIso ((α_ V d c).hom)
      infer_instance
    exact Functor.RightLinear.ofLaxRightLinear (tensorLeft V)

/-- On the regular bimodule, the right-dual pure triangle is the mirrored associator lineator. -/
def rightRegularTriangleIso (V W n z : FGModuleCat.{u} k) :
    ((V ⊗ n) ⊗ (W ⊗ z)) ≅ (V ⊗ (n ⊗ (W ⊗ z))) :=
  rightTriangleRankOneIso (rightRegularFunctor V).toFunctor
    (rightRegularFunctor W).toFunctor n z

/-- Naturality of the right triangle on the explicit nonidentity `k → k²` map. -/
theorem rightRegularTriangle_naturality_scalarDiagonal (V W n : FGModuleCat.{u} k) :
    ((rightRegularFunctor V).toFunctor.obj n ◁
          (rightRegularFunctor W).toFunctor.map scalarDiagonal) ≫
        (rightRegularTriangleIso V W n (FGModuleCat.of k (Fin 2 → k))).hom =
      (rightRegularTriangleIso V W n (FGModuleCat.of k k)).hom ≫
        (rightRegularFunctor V).toFunctor.map
          (n ⊴ᵣ (rightRegularFunctor W).toFunctor.map scalarDiagonal) :=
  rightTriangleRankOneIso_naturality_evaluated
    (rightRegularFunctor V).toFunctor (rightRegularFunctor W).toFunctor n scalarDiagonal

/-- The concrete map used directly in the actor variable of the right lineator. -/
theorem rightRegularTriangle_naturality_actor_scalarDiagonal (V n : FGModuleCat.{u} k) :
    ((rightRegularFunctor V).toFunctor.obj n ◁ scalarDiagonal) ≫
        (rightTrianglePureIso (rightRegularFunctor V).toFunctor n
          (FGModuleCat.of k (Fin 2 → k))).hom =
      (rightTrianglePureIso (rightRegularFunctor V).toFunctor n (FGModuleCat.of k k)).hom ≫
        (rightRegularFunctor V).toFunctor.map (n ⊴ᵣ scalarDiagonal) :=
  rightTrianglePureIso_naturality_actor (rightRegularFunctor V).toFunctor n scalarDiagonal

/-! ### The two units in the regular tensor model -/

/-- In the regular model, the first rank-one functor is the native unit-value equivalence.
Applying its inverse to the right-action assignment gives the first adjunction unit. -/
@[expose] def leftRegularUnit : FGModuleCat k ⥤ FGModuleCat k :=
  (ModuleFunctor.unitValueEquivalence k (FGModuleCat k) (FGModuleCat k)).functor ⋙
    (ModuleFunctor.unitValueEquivalence k (FGModuleCat k) (FGModuleCat k)).inverse

/-- The first regular unit is canonically the identity by the unit of the unit-value
equivalence. -/
def leftRegularUnitIso : leftRegularUnit (k := k) ≅ 𝟭 (FGModuleCat k) :=
  (ModuleFunctor.unitValueEquivalence k (FGModuleCat k) (FGModuleCat k)).unitIso.symm

/-- The second regular relative product is represented by the same tensor category.  Under the
right rank-one formula `V ↦ (z ↦ V ⊗ z)`, its unit is represented by the identity functor. -/
@[expose] def rightRegularUnit : FGModuleCat k ⥤ FGModuleCat k :=
  𝟭 (FGModuleCat k)

/-- The second regular unit comparison with the identity. -/
def rightRegularUnitIso : rightRegularUnit (k := k) ≅ 𝟭 (FGModuleCat k) :=
  Iso.refl _

/-- The nonidentity scalar diagonal is carried by the first unit through the actual functor maps. -/
theorem leftRegularUnit_map_scalarDiagonal :
    (leftRegularUnit (k := k)).map scalarDiagonal =
      (ModuleFunctor.unitValueEquivalence k (FGModuleCat k) (FGModuleCat k)).inverse.map
        ((ModuleFunctor.unitValueEquivalence k (FGModuleCat k) (FGModuleCat k)).functor.map
          scalarDiagonal) :=
  rfl

/-- The second regular unit carries the nonidentity scalar diagonal to itself. -/
@[simp]
theorem rightRegularUnit_map_scalarDiagonal :
    (rightRegularUnit (k := k)).map scalarDiagonal = scalarDiagonal :=
  rfl

/-! ### All four represented triangles for the regular relative product -/

/-- For the regular bimodule, the represented relative product is `FGModuleCat k` itself.  The
L-side triangle descends along its identity (hence fully faithful) representing functor. -/
def leftRegularDualTriangle (z : FGModuleCat.{u} k) :
    leftAdjunctionDualTriangleSource (k := k) (C := FGModuleCat k) z ≅
      leftAdjunctionDualTriangleTarget (k := k) (C := FGModuleCat k) z :=
  leftAdjunctionDualTriangleIso z
    (leftAdjunctionDualTriangleSource (k := k) (C := FGModuleCat k) z)
    (leftAdjunctionDualTriangleTarget (k := k) (C := FGModuleCat k) z)
    (𝟭 (FGModuleCat k)) (Functor.FullyFaithful.id (FGModuleCat k))
    (Functor.rightUnitor _) (Functor.rightUnitor _)

/-- The represented M-side triangle for `L ⊣ M` on the regular bimodule. -/
def leftRegularModuleTriangle :
    leftAdjunctionModuleTriangleEvaluation
        (k := k) (C := FGModuleCat k) (M := FGModuleCat k) ≅
      leftAdjunctionModuleTriangleEvaluation
        (k := k) (C := FGModuleCat k) (M := FGModuleCat k) :=
  leftAdjunctionModuleTriangleIso
    (leftAdjunctionModuleTriangleEvaluation
      (k := k) (C := FGModuleCat k) (M := FGModuleCat k))
    (leftAdjunctionModuleTriangleEvaluation
      (k := k) (C := FGModuleCat k) (M := FGModuleCat k))
    (𝟭 (FGModuleCat k)) (Functor.FullyFaithful.id (FGModuleCat k))
    (Functor.rightUnitor _) (Functor.rightUnitor _)

/-- The represented R-side triangle for `M ⊣ R` on the regular bimodule. -/
def rightRegularDualTriangle (z : FGModuleCat.{u} k) :
    rightAdjunctionDualTriangleSource (k := k) (D := FGModuleCat k) z ≅
      rightAdjunctionDualTriangleTarget (k := k) (D := FGModuleCat k) z :=
  rightAdjunctionDualTriangleIso z
    (rightAdjunctionDualTriangleSource (k := k) (D := FGModuleCat k) z)
    (rightAdjunctionDualTriangleTarget (k := k) (D := FGModuleCat k) z)
    (𝟭 (FGModuleCat k)) (Functor.FullyFaithful.id (FGModuleCat k))
    (Functor.rightUnitor _) (Functor.rightUnitor _)

/-- The represented M-side triangle for `M ⊣ R` on the regular bimodule. -/
def rightRegularModuleTriangle :
    rightAdjunctionModuleTriangleEvaluation
        (k := k) (D := FGModuleCat k) (M := FGModuleCat k) ≅
      rightAdjunctionModuleTriangleEvaluation
        (k := k) (D := FGModuleCat k) (M := FGModuleCat k) :=
  rightAdjunctionModuleTriangleIso
    (rightAdjunctionModuleTriangleEvaluation
      (k := k) (D := FGModuleCat k) (M := FGModuleCat k))
    (rightAdjunctionModuleTriangleEvaluation
      (k := k) (D := FGModuleCat k) (M := FGModuleCat k))
    (𝟭 (FGModuleCat k)) (Functor.FullyFaithful.id (FGModuleCat k))
    (Functor.rightUnitor _) (Functor.rightUnitor _)

end AdjunctionTrianglesFGModuleCat

end TauCeti
