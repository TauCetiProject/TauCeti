/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Limits.ClosedImmersion
public import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.CategoryTheory.MorphismProperty.Limits

/-!
# Separated families at a finite stage

A quasi-compact stage morphism with quasi-compact quasi-separated source that becomes
separated over a cofiltered limit with affine transition maps is separated at a finite stage.
Apply closed-immersion descent to the diagonal, using
`CategoryTheory.Limits.diagonal_pullback_fst`.

References: The Stacks Project, Tag 01ZQ.
-/

public section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace CategoryTheory.Limits.IsLimit

/-- A quasi-compact stage morphism with quasi-compact quasi-separated source that is separated
over a cofiltered limit with affine transition maps is separated at a finite stage. -/
theorem exists_isSeparated_pullback_snd
    {I : Type u} [SmallCategory I] [IsCofiltered I]
    {D : I ⥤ Scheme.{u}} [∀ {i j : I} (a : i ⟶ j), IsAffineHom (D.map a)]
    {c : Cone D} (hc : IsLimit c) {i₀ : I} {X : Scheme.{u}}
    [CompactSpace X] [QuasiSeparatedSpace X] (p : X ⟶ D.obj i₀) [QuasiCompact p]
    [IsSeparated (pullback.snd p (c.π.app i₀))] :
    ∃ (i : I) (a : i ⟶ i₀), IsSeparated (pullback.snd p (D.map a)) := by
  have hlim : MorphismProperty.diagonal (@IsClosedImmersion : MorphismProperty Scheme.{u})
      (pullback.snd p (c.π.app i₀)) :=
    MorphismProperty.diagonal_iff.mpr inferInstance
  let P : MorphismProperty Scheme.{u} := @IsClosedImmersion
  let g : Over.mk p ⟶ Over.mk (pullback.snd p p ≫ p) := Over.homMk (pullback.diagonal p)
  have : CompactSpace (Over.mk p : Over (D.obj i₀)).left := ‹CompactSpace X›
  have : QuasiSeparatedSpace (Over.mk p : Over (D.obj i₀)).left := ‹QuasiSeparatedSpace X›
  have : CompactSpace (Over.mk (pullback.snd p p ≫ p) : Over (D.obj i₀)).left :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd p p)
  have : QuasiSeparatedSpace (Over.mk (pullback.snd p p ≫ p) : Over (D.obj i₀)).left :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd p p)
  have : LocallyOfFiniteType g.left :=
    inferInstanceAs (LocallyOfFiniteType (pullback.diagonal p))
  have hg : IsClosedImmersion ((Over.pullback (c.π.app i₀)).map g).left :=
    (P.diagonal_pullback_snd_iff_overPullback (c.π.app i₀) p).mp hlim
  obtain ⟨i, a, ha⟩ := hc.exists_isClosedImmersion_baseChange g hg
  have hstage := (P.diagonal_pullback_snd_iff_overPullback (D.map a) p).mpr ha
  exact ⟨i, a, (isSeparated_iff _).mpr (MorphismProperty.diagonal_iff.mp hstage)⟩

end CategoryTheory.Limits.IsLimit
