/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The unit group functor

Tensor a test ring with an associative algebra and take the group of units.
The base ring, the algebra and the test rings may live in different universes.
-/

public section

noncomputable section

open scoped TensorProduct
open CategoryTheory

namespace TauCeti.UnitGroup

universe u v w

variable (R : Type u) (A : Type v) [CommRing R] [Semiring A] [Algebra R A]

private def tensorFunctor : CommAlgCat.{w} R ⥤ MonCat.{max v w} where
  obj S := MonCat.of (A ⊗[R] S)
  map {S T} g := MonCat.ofHom (Algebra.TensorProduct.map (AlgHom.id R A) g.hom :
    A ⊗[R] S →* A ⊗[R] T)
  -- Tensor maps respect identities and compositions as algebra homomorphisms.
  -- Forgetting an algebra homomorphism to a monoid homomorphism keeps both
  -- operations definitionally, which accounts for the two final reflexivity steps.
  map_id S := by
    apply MonCat.hom_ext
    rw [MonCat.hom_ofHom, MonCat.hom_id, CommAlgCat.hom_id, Algebra.TensorProduct.map_id]
    rfl
  map_comp f g := by
    apply MonCat.hom_ext
    rw [MonCat.hom_comp, MonCat.hom_ofHom, MonCat.hom_ofHom, MonCat.hom_ofHom,
      CommAlgCat.hom_comp, Algebra.TensorProduct.map_id_comp]
    rfl

/-- The functor of units of an associative algebra after extension of scalars. -/
def functor : CommAlgCat.{w} R ⥤ GrpCat.{max v w} :=
  tensorFunctor R A ⋙ MonCat.units

/-- At each test algebra the points are the units in the scalar extension. -/
@[simp]
theorem functor_obj (S : CommAlgCat.{w} R) :
    (functor R A).obj S = GrpCat.of (A ⊗[R] S)ˣ := by
  -- The object part of MonCat.units takes exactly the units of the given monoid.
  rw [functor, tensorFunctor]
  rfl

/-- A morphism acts on units by tensoring it with the identity.
Use `functorObjEquiv_map` for simplification on points, to avoid inserting transports. -/
theorem functor_map {S T : CommAlgCat.{w} R} (g : S ⟶ T) :
    (functor R A).map g = eqToHom (functor_obj R A S) ≫
      GrpCat.ofHom (Units.map
        (Algebra.TensorProduct.map (AlgHom.id R A) g.hom : A ⊗[R] S →* A ⊗[R] T)) ≫
      eqToHom (functor_obj R A T).symm := by
  -- The object equalities are reflexive, so these transports reduce to identities.
  -- The morphism part of MonCat.units is the displayed Units.map by definition.
  rfl

/-- The canonical identification used for componentwise formulas on points. -/
def functorObjEquiv (S : CommAlgCat.{w} R) :
    (functor R A).obj S ≃* (A ⊗[R] S)ˣ :=
  (eqToIso (functor_obj R A S)).groupIsoToMulEquiv

/-- The identification of points intertwines the functorial and tensor maps. -/
@[simp]
theorem functorObjEquiv_map {S T : CommAlgCat.{w} R} (g : S ⟶ T) (x : (functor R A).obj S) :
    functorObjEquiv R A T ((functor R A).map g x) =
      Units.map (Algebra.TensorProduct.map (AlgHom.id R A) g.hom :
        A ⊗[R] S →* A ⊗[R] T) (functorObjEquiv R A S x) := by
  -- Both identifications come from eqToIso of reflexive object equalities, hence
  -- their underlying maps and the two eqToHom maps act as identities on elements.
  rw [functor_map, functorObjEquiv, functorObjEquiv]
  rfl

end TauCeti.UnitGroup
