/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.NumericalType
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.NumericalType.ExceptionalCurve

/-!
# Relative minimality of regular models

A model is relatively minimal when none of the reduced irreducible components of its special fibre
is an exceptional curve of the first kind. For a regular proper model with a numerical type, this
is equivalent to numerical minimality, which allows the numerical classification and torsion
bounds for minimal types to be applied to the model.

See [Stacks Project, Definition 55.8.4](https://stacks.math.columbia.edu/tag/0C2V).
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing Order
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

attribute [local instance] Model.isNoetherian_total

/-- A proper regular model with a numerical type is relatively minimal exactly when that type
has no `(-1)`-index. -/
theorem isRelativelyMinimal_iff_numericalType_isMinimal [M.IsProper] [IsIntegral M.total]
    [TauCeti.AlgebraicGeometry.IsRegular M.total] [ConnectedSpace (specialFiber R M.toBase).left]
    (hX : ∀ x : M.total, coheight x ≤ 2)
    (hC : M.toBase.HasFiniteDimensionalSpecialFiberComponentTrivialCohomologyOne) :
    M.IsRelativelyMinimal ↔ (M.numericalType hX hC).IsMinimal := by
  have hη := M.toBase.base_genericPoint_ne_closedPoint (IsDiscreteValuationRing.not_a_field R)
  have hπ := TauCeti.IsDiscreteValuationRing.maximalIdeal_eq_span_exists_irreducible_choose (S := R)
  have hconn := M.isPreconnected_preimage_closedPoint
  have h (i : (M.numericalType hX hC).Component) :=
    M.toBase.isMinusOneIndex_specialFiberNumericalType_iff hX hη hC hπ hconn i
  rw [M.isRelativelyMinimal_iff, NumericalType.isMinimal_iff]
  refine ⟨fun hm i hi ↦ hm i.val (M.base_eq_closedPoint_of_numericalType hX hC i) ((h i).mp hi),
    fun hm x hx he ↦ ?_⟩
  obtain ⟨i, rfl⟩ := (M.exists_numericalType_component_iff hX hC x).mpr hx
  exact hm i ((h i).mpr he)

end TauCeti.Model
