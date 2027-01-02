/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
public import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.PerfectPairing

/-!
# Pairings on the values of a monoidal functor to modules

Let `F : C ⥤ ModuleCat R` be a strong monoidal functor. A morphism `e : X ⊗ Y ⟶ 𝟙_ C` induces a
bilinear pairing `F.fiberPairing e` of `F X` with `F Y`, and a morphism `c : 𝟙_ C ⟶ X ⊗ Y` induces a
tensor `F.fiberCopairing c` in `F X ⊗ F Y`. When `F` is a fibre functor, these are the pairings and
copairings on fibres whose perfectness can be tested by linear algebra. The evaluation and the
coevaluation of a duality in `C` have perfect fibres.

## Main declarations

* `CategoryTheory.Functor.fiberPairing` and `CategoryTheory.Functor.fiberCopairing`.
* `CategoryTheory.Functor.perfectFiberPairing` and `CategoryTheory.Functor.perfectFiberCopairing`:
  the objects with a perfect fibre pairing or copairing with another object. They contain the
  objects with a left dual, respectively a right dual.
* `CategoryTheory.Functor.isPerfPair_fiberPairing_evaluation`: the pairing of an evaluation is
  perfect.
* `CategoryTheory.Functor.bijective_tensorComponent_fiberCopairing_coevaluation`: the contraction
  with the tensor of a coevaluation is bijective.
-/

public section

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

universe v u u'

namespace CategoryTheory.Functor

variable {R : Type u} [CommRing R] {C : Type u'} [Category.{v} C] [MonoidalCategory C]
  (F : C ⥤ ModuleCat.{u} R) [F.Monoidal] {X Y : C}

/-- The bilinear pairing of `F X` with `F Y` induced by a morphism `X ⊗ Y ⟶ 𝟙_ C`. -/
noncomputable def fiberPairing (e : X ⊗ Y ⟶ 𝟙_ C) : F.obj X →ₗ[R] F.obj Y →ₗ[R] R :=
  TensorProduct.curry (μ F X Y ≫ F.map e ≫ η F).hom

/-- The pairing induced by `e` applies `F e` to the image of `x ⊗ y` in `F (X ⊗ Y)`. -/
theorem fiberPairing_apply (e : X ⊗ Y ⟶ 𝟙_ C) (x : F.obj X) (y : F.obj Y) :
    F.fiberPairing e x y = (η F).hom ((F.map e).hom ((μ F X Y).hom (x ⊗ₜ[R] y))) :=
  (rfl)

/-- The tensor in `F X ⊗ F Y` induced by a morphism `𝟙_ C ⟶ X ⊗ Y`. -/
noncomputable def fiberCopairing (c : 𝟙_ C ⟶ X ⊗ Y) : F.obj X ⊗[R] F.obj Y :=
  (ε F ≫ F.map c ≫ δ F X Y).hom (1 : R)

/-- The tensor induced by `c` is the image of the unit vector under `F c`. -/
theorem fiberCopairing_def (c : 𝟙_ C ⟶ X ⊗ Y) :
    F.fiberCopairing c = (δ F X Y).hom ((F.map c).hom ((ε F).hom (1 : R))) :=
  (rfl)

/-- **The evaluation of a duality has a perfect fibre.** -/
theorem isPerfPair_fiberPairing_evaluation [ExactPairing X Y] :
    (F.fiberPairing (ε_ X Y)).IsPerfPair := by
  let _ := F.mapExactPairing X Y
  have h := ModuleCat.isPerfPair_curry_evaluation (F.obj X) (F.obj Y)
  rwa [mapExactPairing_evaluation] at h

/-- **The coevaluation of a duality has a perfect fibre**: contraction with its tensor identifies
the dual of `F Y` with `F X`. -/
theorem bijective_tensorComponent_fiberCopairing_coevaluation [ExactPairing X Y] :
    Function.Bijective fun φ : Module.Dual R (F.obj Y) ↦
      LinearMap.tensorComponent φ (F.fiberCopairing (η_ X Y)) := by
  let p := F.mapExactPairing X Y
  let _ : HasLeftDual (F.obj Y) := ⟨F.obj X⟩
  obtain ⟨_, _⟩ := ModuleCat.finite_projective_of_hasLeftDual (F.obj Y)
  exact (ModuleCat.exists_exactPairing_coevaluation_eq_iff_bijective
    (Module.bijective_dual_eval R (F.obj Y)).injective _).1
      ⟨p, by rw [mapExactPairing_coevaluation]; rfl⟩

/-- The objects `X` that admit a morphism `X ⊗ Y ⟶ 𝟙_ C`, for some `Y`, whose fibre is a perfect
pairing. -/
def perfectFiberPairing : ObjectProperty C := fun X ↦
  ∃ (Y : C) (e : X ⊗ Y ⟶ 𝟙_ C), (F.fiberPairing e).IsPerfPair

/-- The objects `X` that admit a morphism `𝟙_ C ⟶ X ⊗ Y`, for some `Y`, whose fibre is a perfect
copairing: contraction with its tensor identifies the dual of `F Y` with `F X`. -/
def perfectFiberCopairing : ObjectProperty C := fun X ↦
  ∃ (Y : C) (c : 𝟙_ C ⟶ X ⊗ Y), Function.Bijective fun φ : Module.Dual R (F.obj Y) ↦
    LinearMap.tensorComponent φ (F.fiberCopairing c)

/-- Unfolding `perfectFiberPairing`. -/
theorem perfectFiberPairing_iff :
    F.perfectFiberPairing X ↔
      ∃ (Y : C) (e : X ⊗ Y ⟶ 𝟙_ C), (F.fiberPairing e).IsPerfPair :=
  Iff.rfl

/-- Unfolding `perfectFiberCopairing`. -/
theorem perfectFiberCopairing_iff :
    F.perfectFiberCopairing X ↔
      ∃ (Y : C) (c : 𝟙_ C ⟶ X ⊗ Y), Function.Bijective fun φ : Module.Dual R (F.obj Y) ↦
        LinearMap.tensorComponent φ (F.fiberCopairing c) :=
  Iff.rfl

/-- An object with a left dual has a perfect fibre pairing, the evaluation. -/
theorem perfectFiberPairing_of_hasLeftDual (X : C) [HasLeftDual X] : F.perfectFiberPairing X :=
  ⟨ᘁX, ε_ (ᘁX) X, F.isPerfPair_fiberPairing_evaluation⟩

/-- An object with a right dual has a perfect fibre copairing, the coevaluation. -/
theorem perfectFiberCopairing_of_hasRightDual (X : C) [HasRightDual X] :
    F.perfectFiberCopairing X :=
  ⟨Xᘁ, η_ X Xᘁ, F.bijective_tensorComponent_fiberCopairing_coevaluation⟩

end CategoryTheory.Functor
