/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.Geometry.ComplexAnalyticSpace.Proper
public import TauCeti.Geometry.ComplexAnalyticSpace.SchemeAnalytification.FiberProduct

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Normed.Field.ULift
import TauCeti.FieldTheory.IsAlgClosed.ULift
import TauCeti.Geometry.ComplexAnalyticSpace.SchemeAnalytification.ClosedImmersion
import TauCeti.Topology.Algebra.PointTopology.Scheme.Proper
import TauCeti.Topology.MetricSpace.ProperSpace.ULift

/-!
# The analytification of separated, proper and finite morphisms

Let `f : X ⟶ Y` be a morphism of complex schemes locally of finite type. If `f` is separated,
proper or finite, then so is its analytification `f^an : X^an ⟶ Y^an`, in the sense of
`TauCeti.ComplexAnalyticSpace.IsSeparated`, `TauCeti.ComplexAnalyticSpace.IsProper` and
`TauCeti.ComplexAnalyticSpace.IsFinite`. Neither `X` nor `Y` need be separated over `ℂ`, so the
underlying spaces of `X^an` and `Y^an` need not be Hausdorff.

* Analytification preserves fibre products, so the diagonal of `f^an` is the analytification of the
  diagonal of `f`, and analytification preserves closed immersions.
* On points, `f^an` is the map `X(ℂ) → Y(ℂ)` induced by `f`, and proper morphisms induce proper maps
  of complex points (`TauCeti.SchemePointTopology.isProperMap_map_of_isProper`).
* The comparison `X^an ⟶ X` is injective on points, so `f^an` has finite fibres if `f` does.

## Main results

* `TauCeti.complexSchemeAnalytification.isSeparated_map`,
  `TauCeti.complexSchemeAnalytification.isProper_map` and
  `TauCeti.complexSchemeAnalytification.isFinite_map`: the analytification of a separated, proper
  or finite morphism is separated, proper or finite.
* `TauCeti.complexSchemeAnalytification.isProperMap_map_base`: the analytification of a proper
  morphism is a proper map on points.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental (SGA 1)*, Exposé XII,
  Propositions 3.1 and 3.2.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry
open scoped TauCeti.PointTopology TauCeti.SchemePointTopology

namespace TauCeti

variable {X Y : LocallyOfFiniteTypeComplexScheme.{u}}

namespace complexSchemeAnalytification

variable (f : X ⟶ Y)

/-- **The analytification of a separated morphism is separated.** -/
instance isSeparated_map [IsSeparated f.hom.left] :
    ComplexAnalyticSpace.IsSeparated (complexSchemeAnalytification.map f) := by
  refine (ComplexAnalyticSpace.isSeparated_iff_of_isPullback
    (isPullback_map (.of_hasPullback f f))
    (δ := complexSchemeAnalytification.map (pullback.diagonal f)) ?_ ?_).mpr inferInstance <;>
  simp [← Functor.map_comp]

/-- **The analytification of a proper morphism is a proper map on points.** -/
theorem isProperMap_map_base [IsProper f.hom.left] :
    IsProperMap (complexSchemeAnalytification.map f).hom.left.base := by
  have : IsLocallyNoetherian Y.obj.left := LocallyOfFiniteType.isLocallyNoetherian Y.obj.hom
  have h := SchemePointTopology.isProperMap_map_of_isProper (K := ULift.{u} ℂ) f.hom.left
    (Over.w f.hom)
  rw [coe_map_base_eq]
  exact (complexPointHomeomorph Y).symm.isProperMap.comp
    (h.comp (complexPointHomeomorph X).isProperMap)

/-- **The analytification of a proper morphism is proper.** -/
instance isProper_map [IsProper f.hom.left] :
    ComplexAnalyticSpace.IsProper (complexSchemeAnalytification.map f) :=
  ComplexAnalyticSpace.isProper_iff_isProperMap.mpr ⟨inferInstance, isProperMap_map_base f⟩

/-- **The analytification of a finite morphism is finite.** -/
instance isFinite_map [IsFinite f.hom.left] :
    ComplexAnalyticSpace.IsFinite (complexSchemeAnalytification.map f) where
  finite_preimage_singleton y := by
    refine Set.Finite.of_finite_image (f := (comparison X).left.base) ?_
      comparison_base_injective.injOn
    refine (f.hom.left.finite_preimage_singleton ((comparison Y).left.base y)).subset ?_
    rintro _ ⟨x, rfl, rfl⟩
    exact (comparison_base_map_base f x).symm

end complexSchemeAnalytification

end TauCeti
