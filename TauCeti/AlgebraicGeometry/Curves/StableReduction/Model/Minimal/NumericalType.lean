/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Minimal.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.NumericalType
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.NumericalType.ExceptionalCurve

/-!
# Relative minimality and minimal numerical types

For a regular proper model with a numerical type, relative minimality is equivalent to numerical
minimality: a reduced component of the special fibre is an exceptional curve of the first kind
exactly when its index is a `(-1)`-index. This allows the numerical classification and torsion
bounds for minimal types to be applied to the model.

## References

* [The Stacks Project, Lemma 55.11.5 (Tag 0CA6)](https://stacks.math.columbia.edu/tag/0CA6):
  a regular proper model is minimal exactly when its numerical type is minimal.
-/

public section

open AlgebraicGeometry IsLocalRing Order
open TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.Model

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] {C : Scheme.{u}} {toK : C ⟶ Spec (.of K)}
  (M : Model R K C toK)

attribute [local instance] Model.isNoetherian_total

/-- A proper regular model with a numerical type is relatively minimal exactly when that type
has no `(-1)`-index. This is
[Stacks, Lemma 55.11.5 (Tag 0CA6)](https://stacks.math.columbia.edu/tag/0CA6). -/
theorem isRelativelyMinimal_iff_numericalType_isMinimal [M.IsProper] [IsIntegral M.total]
    [TauCeti.AlgebraicGeometry.IsRegular M.total] [ConnectedSpace (specialFiber R M.toBase).left]
    (hX : ∀ x : M.total, coheight x ≤ 2)
    (hC : M.toBase.HasFiniteDimensionalSpecialFiberComponentTrivialCohomologyOne) :
    M.IsRelativelyMinimal ↔ (M.numericalType hX hC).IsMinimal := by
  have hη := M.toBase.base_genericPoint_ne_closedPoint (IsDiscreteValuationRing.not_a_field R)
  have hπ := TauCeti.IsDiscreteValuationRing.maximalIdeal_eq_span_exists_irreducible_choose (S := R)
  have hconn := M.isPreconnected_preimage_closedPoint
  rw [M.isRelativelyMinimal_iff, M.numericalType_eq_specialFiberNumericalType hX hC hπ,
    NumericalType.isMinimal_iff]
  have h (i : (M.toBase.specialFiberNumericalType hX hη hC hπ hconn).Component) :=
    M.toBase.isMinusOneIndex_specialFiberNumericalType_iff hX hη hC hπ hconn i
  refine ⟨fun hm i hi ↦ hm i.val
      (M.toBase.base_eq_closedPoint_of_specialFiberNumericalType hX hη hC hπ hconn i)
      ((h i).mp hi), fun hm x hx he ↦ ?_⟩
  obtain ⟨i, rfl⟩ :=
    (M.toBase.exists_specialFiberNumericalType_component_iff hX hη hC hπ hconn x).mpr hx
  exact hm i ((h i).mpr he)

end TauCeti.Model
