/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple

import TauCeti.AlgebraicGeometry.LineBundle.Limit.RelativelyAmple
import TauCeti.AlgebraicGeometry.Limits.Finite.Presentation
import TauCeti.AlgebraicGeometry.Limits.Proper
import TauCeti.AlgebraicGeometry.Limits.RelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.CategoryTheory.MorphismProperty.Limits.Cofiltered

/-!
# Spreading out polarised relative curves

Let `F` be a cofiltered diagram of schemes with affine transition morphisms and limit `S`, with a
quasi-compact quasi-separated stage. A polarised proper smooth family of relative dimension `n`
over `S`, that is a proper morphism `f : X ⟶ S` smooth of relative dimension `n` with a relatively
ample line-bundle class `a` on `X`, is the base change of a family over some stage `Fᵢ` with the
same properties, carrying a relatively ample class pulling back to `a`
(`IsLimit.exists_isPullback_isRelativelyAmple_of_isProper_of_smoothOfRelativeDimension`).
For `n = 1` these are polarised relative curves. Given a section, the model can be chosen with a
section whose base change is the given one
(`IsLimit.exists_isPullback_isRelativelyAmple_comp_eq_of_isProper_of_smoothOfRelativeDimension`).

The polarised scheme spreads out to a finitely presented model with a relatively ample class
(`CategoryTheory.Limits.IsLimit.exists_isPullback_isRelativelyAmple_of_finitePresentation`).
Properness (`CategoryTheory.Limits.IsLimit.exists_isProper_pullback_snd`, Stacks 081F) and
smoothness of relative dimension `n`
(`CategoryTheory.Limits.IsLimit.exists_smoothOfRelativeDimension_pullback_snd`) hold for the base
change of the model to a later stage, and relative ampleness is stable under base change
(`TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyAmple.of_isPullback`), so a common later
stage carries all three. A section `S ⟶ X` gives a morphism from `S` to the model, which factors
through a stage (Stacks 01ZC); after a further base change it is a section.

All statements are scheme-theoretic: the base may be nonreduced, and no condition is imposed on
geometric fibres.

## Main results

All in the namespace `CategoryTheory.Limits`:

* `IsLimit.exists_isPullback_isRelativelyAmple_of_isProper_of_smoothOfRelativeDimension`:
  **polarised proper smooth families of relative dimension `n` spread out**.
* `IsLimit.exists_isPullback_isRelativelyAmple_comp_eq_of_isProper_of_smoothOfRelativeDimension`:
  the same with a section.

## References

* A. Grothendieck, *Éléments de géométrie algébrique IV*, Troisième partie, §8.
* The Stacks Project, [Tag 01ZC](https://stacks.math.columbia.edu/tag/01ZC) and
  [Tag 081F](https://stacks.math.columbia.edu/tag/081F).
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace CategoryTheory.Limits.IsLimit

open TauCeti.AlgebraicGeometry

variable {I : Type u} [Category.{u} I] {F : I ⥤ Scheme.{u}} {c : Cone F}

variable [IsCofiltered I] [∀ {i j} (f : i ⟶ j), IsAffineHom (F.map f)]

/-- **Polarised proper smooth families spread out to a finite stage of a limit.** Let `F` be a
cofiltered diagram of schemes with affine transition morphisms and limit cone `c`, with a
quasi-compact quasi-separated stage `F i₀`. A proper morphism `f : X ⟶ lim F`, smooth of relative
dimension `n`, with a relatively ample line-bundle class `a` is the base change, along `c.π.app i`
for some `i ⟶ i₀`, of a proper morphism `p : Y ⟶ Fᵢ`, smooth of relative dimension `n`, carrying a
relatively ample class `b` whose pullback to `X` is `a`. For `n = 1` this spreads out polarised
relative curves. -/
theorem exists_isPullback_isRelativelyAmple_of_isProper_of_smoothOfRelativeDimension
    (hc : IsLimit c) (i₀ : I) [CompactSpace (F.obj i₀)] [QuasiSeparatedSpace (F.obj i₀)]
    {X : Scheme.{u}} (f : X ⟶ c.pt) [IsProper f] {n : ℕ} [SmoothOfRelativeDimension n f]
    {a : LineBundleClass X} (ha : a.IsRelativelyAmple f) :
    ∃ (i : I) (_ : i ⟶ i₀) (Y : Scheme.{u}) (p : Y ⟶ F.obj i) (_ : IsProper p)
      (_ : SmoothOfRelativeDimension n p) (g : X ⟶ Y) (b : LineBundleClass Y),
        IsPullback g f p (c.π.app i) ∧ LineBundleClass.pullback g b = a ∧
          b.IsRelativelyAmple p := by
  have := SmoothOfRelativeDimension.smooth n f
  -- A finitely presented model `p : Y ⟶ Fᵢ` of `f` with a relatively ample class `b`.
  obtain ⟨i, ii₀, Y, p, _, _, _, g, b, H, hgb, hb⟩ :=
    hc.exists_isPullback_isRelativelyAmple_of_finitePresentation i₀ f ha
  have : CompactSpace (F.obj i) := QuasiCompact.compactSpace_of_compactSpace (F.map ii₀)
  -- Over the limit, the base change of `p` is `f`, which is proper and smooth of relative
  -- dimension `n`; both properties hold at later stages, and at a common one.
  have hf : pullback.snd p (c.π.app i) = H.isoPullback.inv ≫ f := by simp
  have : IsProper (pullback.snd p (c.π.app i)) := by rw [hf]; infer_instance
  have : SmoothOfRelativeDimension n (pullback.snd p (c.π.app i)) := by
    rw [hf]
    exact (MorphismProperty.cancel_left_of_respectsIso _ _ _).mpr ‹_›
  obtain ⟨j₁, a₁, h₁⟩ := hc.exists_isProper_pullback_snd p
  obtain ⟨j₂, a₂, h₂⟩ := hc.exists_smoothOfRelativeDimension_pullback_snd (n := n) p
  obtain ⟨k, b, hp₁, hp₂⟩ :=
    MorphismProperty.exists_inf_pullback_snd_of_cofiltered (D := F)
      (P := @IsProper) (Q := @SmoothOfRelativeDimension n) p
      (fun _ ↦ ⟨fun h ↦ MorphismProperty.IsStableUnderBaseChange.of_isPullback h⟩)
      (fun _ ↦ ⟨fun h ↦ MorphismProperty.IsStableUnderBaseChange.of_isPullback h⟩)
      ⟨j₁, a₁, h₁⟩ ⟨j₂, a₂, h₂⟩
  -- The base change of the model to `Fₖ` is the required model.
  obtain ⟨g', H', hg'⟩ := c.exists_isPullback_pullback_snd b H
  refine ⟨k, b ≫ ii₀, _, _, hp₁, hp₂, g', _, H', ?_,
    hb.of_isPullback (.of_hasPullback p _)⟩
  rw [LineBundleClass.pullback_comp, hg', hgb]

/-- **Pointed polarised proper smooth families spread out to a finite stage of a limit.** Let `F`
be a cofiltered diagram of schemes with affine transition morphisms and limit cone `c`, with a
quasi-compact quasi-separated stage `F i₀`. A proper morphism `f : X ⟶ lim F`, smooth of relative
dimension `n`, with a relatively ample line-bundle class `a` and a section `σ`, is the base change,
along `c.π.app i` for some `i ⟶ i₀`, of a proper morphism `p : Y ⟶ Fᵢ`, smooth of relative
dimension `n`, with a relatively ample class `b` whose pullback to `X` is `a`, and with a section
`τ` whose base change is `σ`. For `n = 1` this spreads out polarised relative curves with a
section. -/
theorem exists_isPullback_isRelativelyAmple_comp_eq_of_isProper_of_smoothOfRelativeDimension
    (hc : IsLimit c) (i₀ : I) [CompactSpace (F.obj i₀)] [QuasiSeparatedSpace (F.obj i₀)]
    {X : Scheme.{u}} (f : X ⟶ c.pt) [IsProper f] {n : ℕ} [SmoothOfRelativeDimension n f]
    {a : LineBundleClass X} (ha : a.IsRelativelyAmple f) (σ : c.pt ⟶ X) (hσ : σ ≫ f = 𝟙 c.pt) :
    ∃ (i : I) (_ : i ⟶ i₀) (Y : Scheme.{u}) (p : Y ⟶ F.obj i) (_ : IsProper p)
      (_ : SmoothOfRelativeDimension n p) (g : X ⟶ Y) (b : LineBundleClass Y) (τ : F.obj i ⟶ Y),
        IsPullback g f p (c.π.app i) ∧ LineBundleClass.pullback g b = a ∧
          b.IsRelativelyAmple p ∧ τ ≫ p = 𝟙 (F.obj i) ∧ σ ≫ g = c.π.app i ≫ τ := by
  obtain ⟨i, ii₀, Y, p, _, _, g, b, H, hgb, hb⟩ :=
    hc.exists_isPullback_isRelativelyAmple_of_isProper_of_smoothOfRelativeDimension i₀ f (n := n) ha
  have := SmoothOfRelativeDimension.smooth n p
  have : CompactSpace (F.obj i) := QuasiCompact.compactSpace_of_compactSpace (F.map ii₀)
  have : QuasiSeparatedSpace (F.obj i) := quasiSeparatedSpace_of_quasiSeparated (F.map ii₀)
  -- The morphism `σ ≫ g : S ⟶ Y` over `Fᵢ` factors through a stage `Fⱼ` (Stacks 01ZC), and after
  -- base change to `Fⱼ` it is a section of the model.
  obtain ⟨j, t, g', τ, H', hg', hτ, hστ⟩ := hc.exists_section_pullback_snd_of_isPullback H hσ
  refine ⟨j, t ≫ ii₀, _, _, inferInstance, inferInstance, g', _, τ, H', ?_,
    hb.of_isPullback (.of_hasPullback p (F.map t)), hτ, hστ⟩
  rw [LineBundleClass.pullback_comp, hg', hgb]

end CategoryTheory.Limits.IsLimit
