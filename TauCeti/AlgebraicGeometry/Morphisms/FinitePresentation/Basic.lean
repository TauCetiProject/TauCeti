/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Limits
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Equalizer
import Mathlib.RingTheory.RingHom.FinitePresentation

/-!
# Morphisms locally of finite presentation

Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of schemes. If `f ≫ g` is locally of finite
presentation and `g` is locally of finite type, then `f` is locally of finite presentation
(`AlgebraicGeometry.locallyOfFinitePresentation_of_comp`). In particular, every morphism over `Z`
between two schemes locally of finite presentation over `Z` is locally of finite presentation.

This is the scheme version of `RingHom.FinitePresentation.of_comp_finiteType`, to which the proof
reduces on affine opens. It parallels Mathlib's `AlgebraicGeometry.locallyOfFiniteType_of_comp`,
which needs no hypothesis on `g`; for finite presentation the hypothesis on `g` cannot be dropped.

In particular the diagonal of a morphism locally of finite type is locally of finite presentation
(`AlgebraicGeometry.locallyOfFinitePresentation_diagonal`), as it is a section of a projection
locally of finite type. Hence two morphisms `u v : Y ⟶ X` agreeing after a morphism locally of
finite type have an equalizer whose inclusion is locally of finite presentation
(`AlgebraicGeometry.locallyOfFinitePresentation_equalizer_ι`).

A morphism `∐ᵢ Yᵢ ⟶ X` out of a coproduct is locally of finite presentation when each component is
(`AlgebraicGeometry.locallyOfFinitePresentation_sigmaDesc`), the analogue of Mathlib's instance
for flat morphisms.

## Main results

* `AlgebraicGeometry.locallyOfFinitePresentation_of_comp`: if `f ≫ g` is locally of finite
  presentation and `g` is locally of finite type, then `f` is locally of finite presentation.

* `AlgebraicGeometry.locallyOfFinitePresentation_hasOfPostcompProperty`: the same cancellation as an
  instance of `CategoryTheory.MorphismProperty.HasOfPostcompProperty`.

* `AlgebraicGeometry.locallyOfFinitePresentation_diagonal`,
  `AlgebraicGeometry.locallyOfFinitePresentation_equalizer_ι`: the diagonal of a morphism locally
  of finite type, and the inclusion of an equalizer over one, are locally of finite presentation.

* `AlgebraicGeometry.locallyOfFinitePresentation_SpecMap_algebraMap`: `Spec S ⟶ Spec R` is
  locally of finite presentation for a finitely presented `R`-algebra `S`.

* `AlgebraicGeometry.locallyOfFinitePresentation_sigmaDesc`: a morphism out of a coproduct whose
  components are locally of finite presentation is locally of finite presentation.

* `CommRingCat.locallyOfFinitePresentation_terminal_from_Spec_iff`: finite presentation over
  the terminal scheme for an affine scheme is equivalent to finite presentation over `ℤ`.

* `CommRingCat.locallyOfFinitePresentation_terminal_from_Spec_ulift`: the spectrum of a universe
  lift of a finitely presented `ℤ`-algebra is locally of finite presentation over the terminal
  scheme.

## References

* The Stacks Project, [Tag 02FV](https://stacks.math.columbia.edu/tag/02FV).
-/

public section

open CategoryTheory TopologicalSpace

universe v u

namespace AlgebraicGeometry

/-- **Cancellation for morphisms locally of finite presentation** (Stacks, Tag 02FV). If
`f ≫ g` is locally of finite presentation and `g` is locally of finite type, then `f` is locally
of finite presentation. -/
theorem locallyOfFinitePresentation_of_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [hfg : LocallyOfFinitePresentation (f ≫ g)] [hg : LocallyOfFiniteType g] :
    LocallyOfFinitePresentation f := by
  -- check on an affine open `V ∋ x` of `X` mapping into affine opens `U` of `Y` and `W` of `Z`
  rw [HasRingHomProperty.iff_exists_appLE (P := @LocallyOfFinitePresentation)
    (RingHom.StableUnderComposition.stableUnderCompositionWithLocalizationAway
      RingHom.finitePresentation_stableUnderComposition
      RingHom.finitePresentation_holdsForLocalizationAway).left]
  intro x
  obtain ⟨W, hW, hxW, -⟩ :=
    Opens.isBasis_iff_nbhd.mp Z.isBasis_affineOpens (Opens.mem_top (g (f x)))
  obtain ⟨U, hU, hxU, hUW⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens (U := g ⁻¹ᵁ W) hxW
  obtain ⟨V, hV, hxV, hVU⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens (U := f ⁻¹ᵁ U) hxU
  refine ⟨⟨U, hU⟩, ⟨V, hV⟩, hxV, hVU, ?_⟩
  -- there this is `RingHom.FinitePresentation.of_comp_finiteType`
  have H : (g.appLE W U hUW ≫ f.appLE U V hVU).hom.FinitePresentation := by
    rw [Scheme.Hom.appLE_comp_appLE]
    exact HasRingHomProperty.appLE _ _ hfg ⟨W, hW⟩ ⟨V, hV⟩ _
  exact H.of_comp_finiteType _ (HasRingHomProperty.appLE _ g hg ⟨W, hW⟩ ⟨U, hU⟩ hUW)

/-- A morphism `f` of schemes is locally of finite presentation if `f ≫ g` is and `g` is locally of
finite type. -/
instance locallyOfFinitePresentation_hasOfPostcompProperty :
    MorphismProperty.HasOfPostcompProperty @LocallyOfFinitePresentation.{u} @LocallyOfFiniteType :=
  ⟨fun f g (_ : LocallyOfFiniteType g) (_ : LocallyOfFinitePresentation (f ≫ g)) ↦
    locallyOfFinitePresentation_of_comp f g⟩

open Limits in
/-- The diagonal `X ⟶ X ×_S X` of a morphism `f : X ⟶ S` locally of finite type is locally of
finite presentation. -/
@[stacks 0818]
instance locallyOfFinitePresentation_diagonal {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] : LocallyOfFinitePresentation (pullback.diagonal f) := by
  have : LocallyOfFinitePresentation (pullback.diagonal f ≫ pullback.fst f f) := by
    rw [pullback.diagonal_fst]
    infer_instance
  exact locallyOfFinitePresentation_of_comp (pullback.diagonal f) (pullback.fst f f)

open Limits in
/-- The equalizer of two morphisms `u v : Y ⟶ X` that agree after a morphism `f : X ⟶ S` locally
of finite type is cut out of `Y` by a morphism locally of finite presentation: it is the base
change of the diagonal of `f`. -/
theorem locallyOfFinitePresentation_equalizer_ι {X Y S : Scheme.{u}} {u v : Y ⟶ X} (f : X ⟶ S)
    [LocallyOfFiniteType f] (h : u ≫ f = v ≫ f) :
    LocallyOfFinitePresentation (equalizer.ι u v) :=
  MorphismProperty.of_isPullback (isPullback_equalizer_diagonal f h).flip inferInstance

/-- If `S` is a finitely presented `R`-algebra, then `Spec S ⟶ Spec R` is locally of finite
presentation. -/
instance locallyOfFinitePresentation_SpecMap_algebraMap (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.FinitePresentation R S] :
    LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.finitePresentation_algebraMap.mpr inferInstance)

/-- A morphism `∐ᵢ Yᵢ ⟶ X` out of a coproduct is locally of finite presentation if each of its
components `Yᵢ ⟶ X` is. -/
instance locallyOfFinitePresentation_sigmaDesc {X : Scheme.{u}} {ι : Type v} [Small.{u} ι]
    {Y : ι → Scheme.{u}} {f : ∀ i, Y i ⟶ X} [∀ i, LocallyOfFinitePresentation (f i)] :
    LocallyOfFinitePresentation (CategoryTheory.Limits.Sigma.desc f) :=
  -- Instance search cannot apply `HasRingHomProperty.instIsZariskiLocalAtSource` here: under
  -- instance transparency it fails to unify `@LocallyOfFinitePresentation` with the metavariable
  -- `?P : MorphismProperty Scheme`. Mathlib's `Flat (Sigma.desc f)` instance avoids this by
  -- relaxing the transparency option, which is not allowed here, so we supply the instance.
  have : IsZariskiLocalAtSource @LocallyOfFinitePresentation.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  IsZariskiLocalAtSource.sigmaDesc fun _ ↦ inferInstance

end AlgebraicGeometry

open AlgebraicGeometry CategoryTheory.Limits

namespace CommRingCat

/-- The spectrum of a ring `R` is locally of finite presentation over the terminal scheme
`Spec ℤ` if and only if `R` is of finite presentation over `ℤ`. -/
@[simp]
lemma locallyOfFinitePresentation_terminal_from_Spec_iff (R : CommRingCat.{u}) :
    LocallyOfFinitePresentation (terminal.from (Spec R)) ↔ Algebra.FinitePresentation ℤ R := by
  let g : CommRingCat.of (ULift.{u} ℤ) ⟶ R :=
    CommRingCat.ofHom ((algebraMap ℤ R).comp ULift.ringEquiv.toRingHom)
  have : MorphismProperty.RespectsIso @LocallyOfFinitePresentation :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have := isIso_of_isTerminal specULiftZIsTerminal.{u} terminalIsTerminal (terminal.from _)
  rw [← terminal.comp_from (Spec.map g),
    MorphismProperty.cancel_right_of_respectsIso (P := @LocallyOfFinitePresentation),
    LocallyOfFinitePresentation.SpecMap_iff, ← RingHom.finitePresentation_algebraMap]
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp (.of_bijective ULift.ringEquiv.bijective)⟩
  have : algebraMap ℤ R = g.hom.comp ULift.ringEquiv.symm.toRingHom := by
    ext; simp [g]
  rw [this]
  exact h.comp (.of_bijective ULift.ringEquiv.symm.bijective)

instance (R : CommRingCat.{u}) [Algebra.FiniteType ℤ R] :
    LocallyOfFinitePresentation (terminal.from (Spec R)) :=
  (locallyOfFinitePresentation_terminal_from_Spec_iff R).mpr
    (Algebra.FinitePresentation.of_finiteType.mp inferInstance)

/-- If a commutative ring `R` is of finite presentation over `ℤ`, for any `ℤ`-algebra structure,
then `Spec (ULift R)` is locally of finite presentation over the terminal scheme. This is
`locallyOfFinitePresentation_terminal_from_Spec_iff` for `ULift R`, whose hypothesis concerns the
canonical `ℤ`-algebra structure of `ULift R`; instance search finds instead the one lifted from
`R`, which agrees with it, but not by unfolding instances. -/
instance locallyOfFinitePresentation_terminal_from_Spec_ulift {R : Type v} [CommRing R]
    [Algebra ℤ R] [Algebra.FinitePresentation ℤ R] :
    LocallyOfFinitePresentation (terminal.from (Spec (.of (ULift.{u} R)))) := by
  refine (locallyOfFinitePresentation_terminal_from_Spec_iff _).mpr <|
    (@RingHom.finitePresentation_algebraMap ℤ _ _ _ (Ring.toIntAlgebra _)).mp ?_
  have h : (ULift.ringEquiv.symm.toRingHom.comp (algebraMap ℤ R) :
      ℤ →+* ULift.{u} R).FinitePresentation :=
    (RingHom.FinitePresentation.of_bijective ULift.ringEquiv.symm.bijective).comp
      (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  -- The homomorphism `ℤ →+* ULift R` lifted from `R` is the canonical one.
  rwa [RingHom.ext_int (ULift.ringEquiv.symm.toRingHom.comp (algebraMap ℤ R))
    (Int.castRingHom (ULift.{u} R))] at h

end CommRingCat
