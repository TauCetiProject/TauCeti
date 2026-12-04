/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Basic
public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Basic
public import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint

/-!
# Relative minimality of regular models

A model is relatively minimal when none of the reduced irreducible components of its special fibre
is an exceptional curve of the first kind. The comparison with minimality of the numerical type
of a regular model is in
`TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Minimal.NumericalType`.

See [Stacks Project, Definition 55.8.4](https://stacks.math.columbia.edu/tag/0C2V).
-/

public section

open AlgebraicGeometry IsLocalRing
open TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal)

universe u

namespace TauCeti.Model

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] {C : Scheme.{u}} {toK : C ⟶ Spec (.of K)}
  (M : Model R K C toK)

/-- A regular model is relatively minimal when no reduced component of its special fibre is an
exceptional curve of the first kind. -/
def IsRelativelyMinimal : Prop :=
  ∀ x : CodimensionOnePoint M.total, M.toBase x = closedPoint R →
    ¬ (vanishingIdeal ⟨closure {(x : M.total)}, isClosed_closure⟩).IsExceptionalCurveOfFirstKind

/-- Relative minimality means that the reduced closures of all vertical codimension-one points
fail the exceptional-curve criterion. -/
theorem isRelativelyMinimal_iff :
    M.IsRelativelyMinimal ↔ ∀ x : CodimensionOnePoint M.total, M.toBase x = closedPoint R →
      ¬ (vanishingIdeal
        ⟨closure {(x : M.total)}, isClosed_closure⟩).IsExceptionalCurveOfFirstKind :=
  Iff.rfl

end TauCeti.Model
