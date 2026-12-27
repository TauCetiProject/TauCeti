/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import TauCeti.AlgebraicGeometry.RationalPoint.Over

/-!
# Schemes with finitely many rational points over an algebraically closed field

Let `K` be an algebraically closed field. The closed points of a scheme locally of finite type over
`K` are its rational points, and they are dense in every closed subset. Hence such a scheme is
finite over `K` as soon as it has finitely many rational points
(`AlgebraicGeometry.Scheme.Hom.isFinite_of_finite_points`). The converse holds over every field, by
`AlgebraicGeometry.Scheme.Hom.finite_points_of_isFinite`.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

universe u

/-- A scheme locally of finite type over an algebraically closed field with finitely many rational
points is finite over the field. -/
theorem AlgebraicGeometry.Scheme.Hom.isFinite_of_finite_points {K : Type u} [Field K]
    [IsAlgClosed K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    [Finite (𝟙_ (Over (Spec (.of K))) ⟶ Over.mk f)] : IsFinite f := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have : LocallyOfFiniteType (Over.mk f).hom := ‹LocallyOfFiniteType f›
  have hfin : (closedPoints X).Finite :=
    (Set.finite_range fun p : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk f ↦ Over.pointValue p).subset
      fun x hx ↦ ⟨TauCeti.RationalPoint.pointOfClosedPoint (A := Over.mk f) x hx,
        TauCeti.RationalPoint.pointOfClosedPoint_apply (A := Over.mk f) x hx _⟩
  -- A Jacobson space with finitely many closed points is finite.
  have hcl : IsClosed (closedPoints X) := by
    rw [← Set.biUnion_of_singleton (closedPoints X)]
    exact hfin.isClosed_biUnion fun x hx ↦ mem_closedPoints_iff.mp hx
  have huniv : (Set.univ : Set X).Finite := by
    rwa [← closure_closedPoints, hcl.closure_eq]
  have : LocallyQuasiFinite f :=
    .of_finite_preimage_singleton _ fun x ↦ huniv.subset (Set.subset_univ _)
  have : Finite X := Set.finite_univ_iff.mp huniv
  have : QuasiCompact f := (quasiCompact_iff_compactSpace f).mpr inferInstance
  exact .of_locallyQuasiFinite f
