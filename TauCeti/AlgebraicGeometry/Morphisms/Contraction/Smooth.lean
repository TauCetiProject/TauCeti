/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Morphisms.Contraction.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Proper.StructureSheaf
import TauCeti.AlgebraicGeometry.Limits.GeometricallyConnected
import TauCeti.AlgebraicGeometry.Limits.MorphismProperty
import TauCeti.AlgebraicGeometry.Limits.Noetherian.Approximation
import TauCeti.AlgebraicGeometry.Limits.Proper
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Cofiltered

/-!
# Proper smooth morphisms with geometrically connected fibres are contractions

A proper smooth geometrically connected morphism `f : X ⟶ S` satisfies `𝒪_S ≅ f_*𝒪_X`, over an
arbitrary base `S`
(`TauCeti.AlgebraicGeometry.IsContraction.of_smooth_of_geometricallyConnected`). The hypotheses are
stable under base change, so `𝒪_S ≅ f_*𝒪_X` holds universally. Examples are smooth proper families
of geometrically connected curves, and abelian schemes.

Over a locally Noetherian base the statement holds more generally for proper flat morphisms with
geometrically reduced and geometrically connected fibres, also after an arbitrary base change
(`AlgebraicGeometry.Scheme.Hom`,
`isIso_app_of_isPullback_of_geometricallyReduced_of_geometricallyConnected`). An affine scheme `S`
is a cofiltered limit of affine Noetherian schemes, and `f` is the base change of a proper smooth
geometrically connected morphism to one of them, so the statement holds over every affine base. The
general case follows because being a contraction is local on the base.

## References

* [The Stacks Project, Tag 01ZA](https://stacks.math.columbia.edu/tag/01ZA) (absolute Noetherian
  approximation).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.IsContraction

variable {X S : Scheme.{u}}

/-- A proper smooth geometrically connected morphism to an affine scheme is a contraction. -/
private theorem of_smooth_of_geometricallyConnected_of_isAffine [IsAffine S] (f : X ⟶ S)
    [IsProper f] [Smooth f] [GeometricallyConnected f] : IsContraction f := by
  -- `S` is a limit of Noetherian schemes `Dᵢ`.
  obtain ⟨I, _, _, D, π, ⟨hc⟩, hD, hN⟩ := S.exists_isLimit_noetherian_of_isAffine
  have (i j : I) (a : i ⟶ j) : IsAffineHom (D.map a) := hD a
  have (i : I) : IsNoetherian (D.obj i) := (hN i).2.1
  obtain ⟨i₀⟩ : Nonempty I := IsCofiltered.nonempty
  -- Descend `f` to a proper smooth morphism `p` to some `Dᵢ`.
  have := MorphismProperty.IsStableUnderBaseChange.respectsIso (P := @Smooth.{u})
  obtain ⟨i, Y, p, _, _, g, _, H⟩ :=
    hc.exists_isPullback_of_isProper_of_exists_pullback_snd i₀ @Smooth
      (fun _ _ q _ _ _ ↦ hc.exists_smooth_pullback_snd q) f ‹_›
  -- The base change of `p` to a later member is also geometrically connected.
  have := MorphismProperty.IsStableUnderBaseChange.respectsIso (P := @GeometricallyConnected.{u})
  have : GeometricallyConnected (pullback.snd p (π.app i)) := by
    rwa [← H.isoPullback_inv_snd,
      MorphismProperty.cancel_left_of_respectsIso @GeometricallyConnected]
  obtain ⟨j, a, _⟩ := hc.exists_geometricallyConnected_pullback_snd p
  obtain ⟨g', H', -⟩ := (Cone.mk S π).exists_isPullback_pullback_snd a H
  exact ⟨Scheme.Hom.isIso_app_of_isPullback_of_geometricallyReduced_of_geometricallyConnected H'⟩

/-- **A proper smooth geometrically connected morphism is a contraction**: it satisfies
`𝒪_S ≅ f_*𝒪_X`. There is no condition on the base `S`. -/
theorem of_smooth_of_geometricallyConnected (f : X ⟶ S) [IsProper f] [Smooth f]
    [GeometricallyConnected f] : IsContraction f :=
  (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsContraction) S.affineCover).mpr fun i ↦
    of_smooth_of_geometricallyConnected_of_isAffine (pullback.snd f (S.affineCover.f i))

end TauCeti.AlgebraicGeometry.IsContraction
