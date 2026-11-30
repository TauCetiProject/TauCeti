/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.RingTheory.RingHom.Injective

/-!
# Schematic density and separated targets

Morphisms over a base into a separated scheme are determined by their restriction along a
scheme-theoretically dominant morphism. Unlike the corresponding statement for topologically
dominant morphisms, this requires no reducedness hypothesis on the source. In particular, it
applies to flat models with a possibly nonreduced generic fibre.

The equalizer argument extends Mathlib's
`AlgebraicGeometry.ext_of_isDominant_of_isSeparated`, by Christian Merten and Andrew Yang:
schematic density makes the closed equalizer the entire source as a scheme, not just as a space.

The file also gives criteria for scheme-theoretic dominance. A morphism to an affine scheme is
scheme-theoretically dominant exactly when it is injective on global sections
(`AlgebraicGeometry.isSchemeTheoreticallyDominant_iff_appTop_injective`); in particular, `Spec` of
a ring homomorphism is scheme-theoretically dominant exactly when the homomorphism is injective
(`AlgebraicGeometry.isSchemeTheoreticallyDominant_SpecMap_iff`). A morphism is scheme-theoretically
dominant if its base change to each member of an open cover of the target is
(`AlgebraicGeometry.IsSchemeTheoreticallyDominant.of_openCover`), and a quasi-compact
scheme-theoretically dominant morphism stays so after corestriction along an open immersion
containing its image
(`AlgebraicGeometry.IsOpenImmersion.isSchemeTheoreticallyDominant_lift`). The scheme-theoretic
image of a scheme-theoretically dominant morphism is its whole target
(`AlgebraicGeometry.IsSchemeTheoreticallyDominant.isIso_imageι`). Two opens, one
scheme-theoretically dense in the other, have the same scheme-theoretic closure
(`AlgebraicGeometry.Scheme.Opens.ker_ι_eq_of_isSchemeTheoreticallyDominant`). The inclusion of a
dense open `V` of a reduced open `U` is scheme-theoretically dominant
(`AlgebraicGeometry.Opens.isSchemeTheoreticallyDominant_homOfLE`). If `a : U ⟶ T` precomposed with
a scheme-theoretically dominant morphism factors through `b : A ⟶ T`, then the kernel of `b` lies
in that of `a` (`AlgebraicGeometry.Scheme.Hom.ker_le_ker_of_comp_eq`).
Taking the fibre product with a flat scheme preserves schematic dominance for quasi-compact
morphisms. The fibre product of two such morphisms is schematically dominant if the target of the
first and the source of the second are flat over the base
(`CategoryTheory.Over.Hom.isSchemeTheoreticallyDominant_tensorHom`).
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti

universe u

variable {W X Y S : Scheme.{u}}

/-- If a composite is scheme-theoretically dominant, so is its second factor. -/
theorem _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.of_comp
    (f : W ⟶ X) (g : X ⟶ Y) [IsSchemeTheoreticallyDominant (f ≫ g)] :
    IsSchemeTheoreticallyDominant g := by
  constructor
  exact eq_bot_iff.mpr ((Scheme.Hom.le_ker_comp f g).trans (f ≫ g).ker_eq_bot.le)

/-- Precomposition with a scheme-theoretically dominant morphism does not change the kernel. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.ker_comp_of_isSchemeTheoreticallyDominant
    (f : W ⟶ X) [IsSchemeTheoreticallyDominant f] (g : X ⟶ Y) : (f ≫ g).ker = g.ker := by
  rw [Scheme.Hom.ker_comp, f.ker_eq_bot, Scheme.IdealSheafData.map_bot]

/-- Opens `V ≤ V'` of a scheme with `V` scheme-theoretically dense in `V'` have the same
scheme-theoretic closure. -/
theorem _root_.AlgebraicGeometry.Scheme.Opens.ker_ι_eq_of_isSchemeTheoreticallyDominant
    {V V' : X.Opens} (h : V ≤ V') [IsSchemeTheoreticallyDominant (X.homOfLE h)] :
    V.ι.ker = V'.ι.ker := by
  rw [← Scheme.Hom.ker_comp_of_isSchemeTheoreticallyDominant (X.homOfLE h) V'.ι, Scheme.homOfLE_ι]

/-- For a reduced open `U` and an open `V ⊆ U` dense in `U`, the inclusion of `V` into `U` is
scheme-theoretically dominant. -/
theorem _root_.AlgebraicGeometry.Opens.isSchemeTheoreticallyDominant_homOfLE {U V : X.Opens}
    [IsReduced U] (hV : (U : Set X) ⊆ closure V) (hVU : V ≤ U) :
    IsSchemeTheoreticallyDominant (X.homOfLE hVU) :=
  have := (Opens.isDominant_homOfLE_iff hVU).mpr hV
  IsSchemeTheoreticallyDominant.of_isDominant _

/-- If `a : X ⟶ T` precomposed with a scheme-theoretically dominant `i : W ⟶ X` factors as
`m ≫ b`, then `ker b ≤ ker a`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.ker_le_ker_of_comp_eq {T A : Scheme.{u}}
    (i : W ⟶ X) [IsSchemeTheoreticallyDominant i] (a : X ⟶ T) (m : W ⟶ A) (b : A ⟶ T)
    (h : i ≫ a = m ≫ b) : b.ker ≤ a.ker := by
  rw [← Scheme.Hom.ker_comp_of_isSchemeTheoreticallyDominant i a, h]
  exact Scheme.Hom.le_ker_comp m b

/-- The scheme-theoretic image of a scheme-theoretically dominant morphism is the whole target. -/
instance _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.isIso_imageι (f : X ⟶ Y)
    [IsSchemeTheoreticallyDominant f] : IsIso f.imageι :=
  IsClosedImmersion.isIso_iff_ker_eq_bot.mpr
    ((Scheme.IdealSheafData.ker_subschemeι _).trans f.ker_eq_bot)

/-- Two morphisms into a separated scheme over a base agree if they agree after precomposition
with a scheme-theoretically dominant morphism. The source need not be reduced. -/
theorem ext_of_isSchemeTheoreticallyDominant
    (ι : W ⟶ X) [IsSchemeTheoreticallyDominant ι] {f g : X ⟶ Y}
    (s : Y ⟶ S) [IsSeparated s] (h : f ≫ s = g ≫ s)
    (hι : ι ≫ f = ι ≫ g) : f = g := by
  let X' : Over S := Over.mk (f ≫ s)
  let Y' : Over S := Over.mk s
  let W' : Over S := Over.mk (ι ≫ f ≫ s)
  let f' : X' ⟶ Y' := Over.homMk f
  let g' : X' ⟶ Y' := Over.homMk g h.symm
  let ι' : W' ⟶ X' := Over.homMk ι
  have : IsSeparated Y'.hom := inferInstanceAs (IsSeparated s)
  have hι' : ι' ≫ f' = ι' ≫ g' := by
    ext1
    simpa only [Over.comp_left, ι', f', g', Over.homMk_left] using hι
  -- `ι` factors through the closed equalizer, so the equalizer is scheme-theoretically dominant
  have : IsSchemeTheoreticallyDominant
      ((equalizer.lift ι' hι').left ≫ (equalizer.ι f' g').left) := by
    rw [← Over.comp_left, equalizer.lift_ι]
    simpa only [ι', Over.homMk_left]
  have := IsSchemeTheoreticallyDominant.of_comp (equalizer.lift ι' hι').left
    (equalizer.ι f' g').left
  have : IsIso (equalizer.ι f' g').left :=
    IsClosedImmersion.isIso_iff_ker_eq_bot.mpr (equalizer.ι f' g').left.ker_eq_bot
  rw [← cancel_epi (equalizer.ι f' g').left]
  simpa only [Over.comp_left, f', g', Over.homMk_left] using
    congrArg Over.Hom.left (equalizer.condition f' g')

end TauCeti

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}}

/-- A morphism `f : X ⟶ Y` to an affine scheme is scheme-theoretically dominant exactly when it
is injective on global sections. -/
theorem isSchemeTheoreticallyDominant_iff_appTop_injective (f : X ⟶ Y) [IsAffine Y] :
    IsSchemeTheoreticallyDominant f ↔ Function.Injective f.appTop := by
  -- an ideal sheaf on an affine scheme is trivial exactly when its ideal of global sections is
  rw [isSchemeTheoreticallyDominant_iff, Scheme.ker_of_isAffine,
    ← Scheme.IdealSheafData.equivOfIsAffine_symm_apply, map_eq_bot_iff,
    RingHom.injective_iff_ker_eq_bot]

/-- `Spec` of a ring homomorphism `φ` is scheme-theoretically dominant exactly when `φ` is
injective. -/
@[simp]
theorem isSchemeTheoreticallyDominant_SpecMap_iff {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    IsSchemeTheoreticallyDominant (Spec.map φ) ↔ Function.Injective φ.hom := by
  -- on global sections, `Spec.map φ` is `φ`, up to the isomorphisms `Scheme.ΓSpecIso`
  rw [isSchemeTheoreticallyDominant_iff_appTop_injective,
    RingHom.injective_respectsIso.arrow_mk_iso_iff (arrowIsoΓSpecOfIsAffine φ)]

/-- A morphism `f : X ⟶ Y` is scheme-theoretically dominant if its base change to each member of
an open cover of `Y` is scheme-theoretically dominant. -/
theorem IsSchemeTheoreticallyDominant.of_openCover {f : X ⟶ Y} (𝒰 : Y.OpenCover)
    (h : ∀ i, IsSchemeTheoreticallyDominant (𝒰.pullbackHom f i)) :
    IsSchemeTheoreticallyDominant f := by
  -- the kernels of the members of an open cover of `Y` have trivial intersection, so it suffices
  -- that each of them contains the kernel of `f`
  rw [isSchemeTheoreticallyDominant_iff, eq_bot_iff, ← Scheme.Hom.ker_eq_bot_of_isIso (𝟙 Y)]
  refine (Scheme.Hom.le_ker_iff_of_openCover (𝟙 Y) _ 𝒰).2 fun i ↦ ?_
  -- the base change of `f` to a member of the cover has trivial kernel, so following it by the
  -- member gives a morphism with the kernel of the member, and this morphism factors through `f`
  rw [Category.comp_id, ← Scheme.IdealSheafData.map_bot (𝒰.f i), ← (h i).ker_eq_bot,
    Scheme.IdealSheafData.map_ker, 𝒰.pullbackHom_map]
  exact Scheme.Hom.le_ker_comp _ _

/-- A quasi-compact scheme-theoretically dominant morphism stays scheme-theoretically dominant
after corestriction along an open immersion containing its image. -/
instance IsOpenImmersion.isSchemeTheoreticallyDominant_lift {W V Z : Scheme.{u}} (v : V ⟶ Z)
    [IsOpenImmersion v] (u : W ⟶ Z) [IsSchemeTheoreticallyDominant u] [QuasiCompact u]
    (H : Set.range u ⊆ Set.range v) :
    IsSchemeTheoreticallyDominant (IsOpenImmersion.lift v u H) :=
  IsSchemeTheoreticallyDominant.of_isPullback (IsOpenImmersion.isPullback_lift_id u v H).flip

end AlgebraicGeometry

namespace CategoryTheory.Over.Hom

open MonoidalCategory

universe u

/-- Taking the fibre product on the right with a flat scheme preserves schematic dominance of a
quasi-compact morphism over the base. -/
theorem isSchemeTheoreticallyDominant_whiskerRight {S : Scheme.{u}} {X Y : Over S}
    (f : X ⟶ Y) (Z : Over S) [IsSchemeTheoreticallyDominant f.left] [QuasiCompact f.left]
    [Flat Z.hom] : IsSchemeTheoreticallyDominant (f ▷ Z).left := by
  have h : IsPullback (pullback.fst X.hom Z.hom) (f ▷ Z).left f.left
      (pullback.fst Y.hom Z.hom) := by
    refine IsPullback.of_bot ?_ (Over.whiskerRight_left_fst f).symm (.of_hasPullback _ _)
    simpa only [Over.whiskerRight_left_snd, Over.w] using IsPullback.of_hasPullback X.hom Z.hom
  exact IsSchemeTheoreticallyDominant.of_isPullback h

/-- Taking the fibre product on the left with a flat scheme preserves schematic dominance of a
quasi-compact morphism over the base. -/
theorem isSchemeTheoreticallyDominant_whiskerLeft {S : Scheme.{u}} {X Y : Over S}
    (f : X ⟶ Y) (Z : Over S) [IsSchemeTheoreticallyDominant f.left] [QuasiCompact f.left]
    [Flat Z.hom] : IsSchemeTheoreticallyDominant (Z ◁ f).left := by
  have h : IsPullback (pullback.snd Z.hom X.hom) (Z ◁ f).left f.left
      (pullback.snd Z.hom Y.hom) := by
    refine IsPullback.of_bot ?_ (Over.whiskerLeft_left_snd f).symm
      (IsPullback.of_hasPullback Z.hom Y.hom).flip
    simpa only [Over.whiskerLeft_left_fst, Over.w] using
      (IsPullback.of_hasPullback Z.hom X.hom).flip
  exact IsSchemeTheoreticallyDominant.of_isPullback h

/-- The fibre product of two quasi-compact scheme-theoretically dominant morphisms is
scheme-theoretically dominant if the target of the first and the source of the second are flat
over the base. -/
theorem isSchemeTheoreticallyDominant_tensorHom {S : Scheme.{u}} {X Y X' Y' : Over S}
    (f : X ⟶ Y) (g : X' ⟶ Y') [IsSchemeTheoreticallyDominant f.left] [QuasiCompact f.left]
    [IsSchemeTheoreticallyDominant g.left] [QuasiCompact g.left] [Flat X'.hom] [Flat Y.hom] :
    IsSchemeTheoreticallyDominant (f ⊗ₘ g).left := by
  have := f.isSchemeTheoreticallyDominant_whiskerRight X'
  have := g.isSchemeTheoreticallyDominant_whiskerLeft Y
  rw [tensorHom_def, Over.comp_left]
  infer_instance

end CategoryTheory.Over.Hom
