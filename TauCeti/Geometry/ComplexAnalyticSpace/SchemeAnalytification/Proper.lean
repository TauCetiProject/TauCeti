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
import TauCeti.FieldTheory.IsAlgClosed.ULift
import TauCeti.Geometry.ComplexAnalyticSpace.SchemeAnalytification.ClosedImmersion
import TauCeti.Topology.Algebra.PointTopology.Scheme.Proper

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

/-- The diagonal of a separated morphism, formed in complex schemes locally of finite type, is a
closed immersion. -/
instance LocallyOfFiniteTypeComplexScheme.isClosedImmersion_diagonal (f : X ⟶ Y)
    [IsSeparated f.hom.left] : IsClosedImmersion (pullback.diagonal f).hom.left := by
  let F := ObjectProperty.ι (MorphismProperty.overObj @LocallyOfFiniteType
    (X := Spec (.of (ULift.{u} ℂ)))) ⋙ Over.forget _
  -- The fibre product is that of schemes, so this is the diagonal of the morphism of schemes.
  have h : IsPullback (F.map (pullback.fst f f)) (F.map (pullback.snd f f)) (F.map f) (F.map f) :=
    ((IsPullback.of_hasPullback f f).map (ObjectProperty.ι _)).map (Over.forget _)
  have hδ : F.map (pullback.diagonal f) ≫ h.isoPullback.hom = pullback.diagonal (F.map f) := by
    ext1 <;> simp [← Functor.map_comp]
  have hs : IsClosedImmersion (pullback.diagonal (F.map f)) :=
    IsSeparated.isClosedImmersion_diagonal (f := f.hom.left)
  rw [← hδ, MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion] at hs
  exact hs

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
  have hf : ⇑(complexSchemeAnalytification.map f).hom.left.base =
      (complexPointHomeomorph Y).symm ∘
        SchemePointTopology.map (R := ULift.{u} ℂ) f.hom.left (Over.w f.hom) ∘
          complexPointHomeomorph X :=
    funext fun x ↦
      (complexPointHomeomorph Y).eq_symm_apply.mpr (complexPointHomeomorph_map_base f x)
  rw [hf]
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
    exact congrArg (fun k ↦ k.left.base x) (map_comp_comparison f).symm

end complexSchemeAnalytification

end TauCeti
