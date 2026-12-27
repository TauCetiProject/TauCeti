/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.AlgebraicGeometry.RationalPoint.Over
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Proper schemes with finitely many rational points

Let `K` be an algebraically closed field. The closed points of a scheme locally of finite type over
`K` are its rational points, and they are dense in every closed subset. Hence a proper scheme over
`K` with finitely many rational points is finite over `K`
(`AlgebraicGeometry.Scheme.Hom.isFinite_of_finite_points`).
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

universe u

variable {K : Type u} [Field K] [IsAlgClosed K]

/-- A proper scheme over an algebraically closed field with finitely many rational points is
finite over the field. -/
theorem AlgebraicGeometry.Scheme.Hom.isFinite_of_finite_points {X : Over (Spec (.of K))}
    [IsProper X.hom] [Finite (𝟙_ (Over (Spec (.of K))) ⟶ X)] : IsFinite X.hom := by
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  have hfin : (closedPoints X.left).Finite :=
    (Set.finite_range fun p : 𝟙_ (Over (Spec (.of K))) ⟶ X ↦ Over.pointValue p).subset
      fun x hx ↦ ⟨TauCeti.RationalPoint.pointOfClosedPoint x hx,
        TauCeti.RationalPoint.pointOfClosedPoint_apply x hx _⟩
  -- A Jacobson space with finitely many closed points is finite.
  have hcl : IsClosed (closedPoints X.left) := by
    rw [← Set.biUnion_of_singleton (closedPoints X.left)]
    exact hfin.isClosed_biUnion fun x hx ↦ mem_closedPoints_iff.mp hx
  have huniv : (Set.univ : Set X.left).Finite := by
    rwa [← closure_closedPoints, hcl.closure_eq]
  have : LocallyQuasiFinite X.hom :=
    .of_finite_preimage_singleton _ fun x ↦ huniv.subset (Set.subset_univ _)
  exact IsFinite.of_isProper_of_locallyQuasiFinite _
