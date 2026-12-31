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
import TauCeti.AlgebraicGeometry.Limits.Descent
import TauCeti.AlgebraicGeometry.Limits.GeometricallyConnected
import TauCeti.AlgebraicGeometry.Limits.MorphismProperty
import TauCeti.AlgebraicGeometry.Limits.Noetherian.Approximation
import TauCeti.AlgebraicGeometry.Limits.Proper
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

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
  -- If `f` is a base change of `p : Y ⟶ Dᵢ`, then its properties hold for the chosen pullback of
  -- `p` to `S`, and `f` is a base change of the pullback of `p` to every later member.
  have transfer (P : MorphismProperty Scheme.{u}) [P.RespectsIso] (h : P f) {i : I}
      {Y : Scheme.{u}} {g : X ⟶ Y} {p : Y ⟶ D.obj i} (H : IsPullback g f p (π.app i)) :
      P (pullback.snd p (π.app i)) := by
    rwa [← P.cancel_left_of_respectsIso H.isoPullback.hom, H.isoPullback_hom_snd]
  have later {i j : I} (a : j ⟶ i) {Y : Scheme.{u}} {g : X ⟶ Y} {p : Y ⟶ D.obj i}
      (H : IsPullback g f p (π.app i)) :
      ∃ g', IsPullback g' f (pullback.snd p (D.map a)) (π.app j) := by
    have w : π.app j ≫ D.map a = π.app i := (Cone.mk S π).w a
    exact ⟨_, .of_right' (w.symm ▸ H) (.of_hasPullback p (D.map a))⟩
  -- Descend `f` to a finitely presented morphism, then make it smooth, proper and geometrically
  -- connected at later members.
  obtain ⟨i₀⟩ : Nonempty I := IsCofiltered.nonempty
  obtain ⟨i, _, Y, p, _, _, _, g, H⟩ := hc.exists_isPullback_of_finitePresentation i₀ f
  have := MorphismProperty.IsStableUnderBaseChange.respectsIso (P := @Smooth.{u})
  have := transfer @Smooth ‹_› H
  obtain ⟨j, a, _⟩ := hc.exists_smooth_pullback_snd p
  obtain ⟨g₁, H₁⟩ := later a H
  have := transfer @IsProper ‹_› H₁
  obtain ⟨k, b, _⟩ := hc.exists_isProper_pullback_snd (pullback.snd p (D.map a))
  obtain ⟨g₂, H₂⟩ := later b H₁
  have := MorphismProperty.IsStableUnderBaseChange.respectsIso (P := @GeometricallyConnected.{u})
  have := transfer @GeometricallyConnected ‹_› H₂
  obtain ⟨l, d, _⟩ := hc.exists_geometricallyConnected_pullback_snd
    (pullback.snd (pullback.snd p (D.map a)) (D.map b))
  obtain ⟨g₃, H₃⟩ := later d H₂
  exact ⟨Scheme.Hom.isIso_app_of_isPullback_of_geometricallyReduced_of_geometricallyConnected H₃⟩

/-- **A proper smooth geometrically connected morphism is a contraction**: it satisfies
`𝒪_S ≅ f_*𝒪_X`. There is no condition on the base `S`. -/
theorem of_smooth_of_geometricallyConnected (f : X ⟶ S) [IsProper f] [Smooth f]
    [GeometricallyConnected f] : IsContraction f :=
  (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsContraction) S.affineCover).mpr fun i ↦
    of_smooth_of_geometricallyConnected_of_isAffine (pullback.snd f (S.affineCover.f i))

end TauCeti.AlgebraicGeometry.IsContraction
