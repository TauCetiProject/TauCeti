/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Normalization
public import TauCeti.AlgebraicGeometry.Normalization.Basic
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Normalization.Integral
import TauCeti.AlgebraicGeometry.Normalization.IsIso
import TauCeti.RingTheory.IntegralClosure.ReducedArtinian
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map
import TauCeti.RingTheory.Localization.Reduced
import TauCeti.RingTheory.SerreCondition.Normal

/-!
# Normality of relative normalization in a normal scheme

For an affine morphism `f : X ⟶ Y` with `X` normal and locally Noetherian, the relative
normalization of `Y` in `X` is normal. Neither finiteness of the normalization nor integrality
of `X` or `Y` is required. In particular the source may be disconnected.

On an affine open of `Y`, write `A → B` for the map on sections. The ring `B` is normal and
Noetherian, so it is integrally closed in its total quotient ring, a reduced Artinian ring.
The integral closure of `A` in `B` is therefore also integrally closed in that reduced Artinian
ring, which makes its localizations at primes integrally closed domains.

This ensures that normalizing a model in its smooth generic fibre produces a normal total
space, as required when iterating normalized blowups.

Conversely, a normal integral scheme is its own normalization in its function field
(`AlgebraicGeometry.Scheme.isIso_fromNormalization_fromSpecStalk_genericPoint`), since the
normalization is an isomorphism over each affine open with integrally closed ring of sections.

A dominant generic section of a morphism with reduced source identifies its normalization
with the normal integral target (`Hom.isIso_fromNormalization_of_isDominant_section`).
A normal scheme is its own normalization along a dominant quasi-compact open immersion
(`Hom.isIso_fromNormalization_of_isOpenImmersion`). The same conclusion holds after flat base
change to a normal scheme (`Hom.isIso_pullbackSnd_fromNormalization`). More generally, if `W`
maps to a normal scheme `T` by a dominant quasi-compact open immersion and `T` is integral over `Y`,
then `T` is the relative normalization of `Y` in `W`
(`Hom.isIso_normalizationDesc_of_isOpenImmersion`).

## References

* The Stacks Project, Definition 29.54.3 (035H), relative normalization.
* The Stacks Project, Lemma 10.37.16 (030C), normal rings and total quotient rings.
* The Stacks Project, Lemma 10.157.4 (031S), Serre's criterion for normality.
* `AlgebraicGeometry.Scheme.isIso_fromNormalization_fromSpecStalk_genericPoint` adapts
  `QPainleve/AlgebraicGeometry/Normalization/Lift.lean` of
  [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0).
* `AlgebraicGeometry.Scheme.Hom.isIso_fromNormalization_of_isDominant_section` adapts
  `QPainleve/AlgebraicGeometry/Morphisms/Modification/IsoLocus.lean` (Apache-2.0).
-/

public section

open CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- The relative normalization in a locally Noetherian normal scheme along an affine morphism
is normal. No finiteness hypothesis on the normalization or irreducibility hypothesis is needed.
-/
instance isNormalScheme_normalization {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f]
    [IsLocallyNoetherian X] [IsNormalScheme X] : IsNormalScheme f.normalization := by
  refine isNormalScheme_iff_forall_exists_affineOpens.mpr fun x ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f.fromNormalization x))
      isOpen_univ
  refine ⟨⟨_, hU.preimage f.fromNormalization⟩, hxU, ?_⟩
  let := (f.app U).hom.toAlgebra
  let B := Γ(X, f ⁻¹ᵁ U)
  have : IsNoetherianRing B := IsLocallyNoetherian.component_noetherian
    ⟨_, hU.preimage f⟩
  have hB := (isNormalScheme_Spec_iff_forall_localization B).mp
    (isNormalScheme_iff_forall_affineOpens.mp ‹IsNormalScheme X› ⟨_, hU.preimage f⟩)
  obtain ⟨hR, hS⟩ :=
    forall_isDomain_and_isIntegrallyClosed_iff_satisfiesSerreR_one_and_satisfiesSerreS_two.mp hB
  have : IsIntegrallyClosed B :=
    isIntegrallyClosed_of_satisfiesSerreR_one_of_satisfiesSerreS_two hR hS
  let E := FractionRing B
  let A := Γ(Y, U)
  let C := integralClosure A B
  have : IsIntegralClosure C A E :=
    IsIntegralClosure.of_isIntegralClosure_of_isIntegrallyClosedIn A C B E
  have : IsIntegrallyClosedIn C E := IsIntegrallyClosedIn.of_isIntegralClosure (R := A)
  have : IsArtinianRing E := IsFractionRing.isArtinianRing_of_isReduced B E
  have : _root_.IsReduced E := IsLocalization.isReduced (nonZeroDivisors B) E
  have hC : IsNormalScheme (Spec (.of C)) :=
    (isNormalScheme_Spec_iff_forall_localization _).mpr fun p _ ↦
      ⟨IsIntegrallyClosedIn.isDomain_localization_atPrime E p,
        IsIntegrallyClosedIn.isIntegrallyClosed_localization_atPrime E p⟩
  exact IsNormalScheme.of_isOpenImmersion
    (Spec.map (f.normalizationObjIso hU).inv)


end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme

universe u

/-- **A normal integral scheme is its own normalization** in its function field: the
normalization of `Y` along `Spec k(Y) ⟶ Y` is an isomorphism. -/
instance isIso_fromNormalization_fromSpecStalk_genericPoint
    (Y : Scheme.{u}) [IsIntegral Y] [IsNormalScheme Y] :
    IsIso (Y.fromSpecStalk (genericPoint Y)).fromNormalization := by
  let f := Y.fromSpecStalk (genericPoint Y)
  -- The normalization and its map depend on the quasi-compact and quasi-separated morphism.
  have iso (g : Spec Y.functionField ⟶ Y) [QuasiCompact g] [QuasiSeparated g]
      (hg : g = f ≫ 𝟙 Y) : IsIso g.fromNormalization := by
    subst g
    rw [← (f ≫ 𝟙 Y).normalizationDesc_comp f (𝟙 Y) rfl, isIso_comp_right_iff]
    exact isIso_normalizationDesc_fromSpecStalk_genericPoint
      IsNormalScheme.isIntegrallyClosed_stalk (𝟙 Y)
  exact iso f (Category.comp_id f).symm

/-- A dominant generic section over a normal integral scheme identifies the relative
normalization with the target when the source is reduced. -/
theorem Hom.isIso_fromNormalization_of_isDominant_section {X Y : Scheme.{u}}
    [IsReduced X] [IsIntegral Y] [IsNormalScheme Y] (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] (s : Spec Y.functionField ⟶ X)
    (hs : s ≫ f = Y.fromSpecStalk (genericPoint Y)) [IsDominant s] :
    IsIso f.fromNormalization := by
  let g := Y.fromSpecStalk (genericPoint Y)
  -- The generic section `s` induces `m` from the normalization of `Y` in its function field,
  -- which is `Y` itself, to the normalization of `Y` in `X`; it is a section with dense range.
  let m := g.normalizationMap f s hs
  have : IsDominant (g.toNormalization ≫ m) :=
    (g.toNormalization_normalizationMap f s hs).symm ▸
      inferInstanceAs (IsDominant (s ≫ f.toNormalization))
  have : IsDominant m := IsDominant.of_comp g.toNormalization m
  have : IsDominant (inv g.fromNormalization ≫ m) := inferInstance
  exact isIso_of_isDominant_of_comp_eq_id (s := inv g.fromNormalization ≫ m)
    (by rw [Category.assoc, g.normalizationMap_fromNormalization, IsIso.inv_hom_id])

/-- A nonempty quasi-compact open immersion into a normal integral scheme has trivial
relative normalization. -/
private theorem Hom.isIso_fromNormalization_of_nonempty {W Z : Scheme.{u}} [IsIntegral Z]
    [IsNormalScheme Z] (f : W ⟶ Z) [IsOpenImmersion f] [QuasiCompact f]
    (hW : Nonempty W) : IsIso f.fromNormalization := by
  have : IsIntegral W := isIntegral_of_isOpenImmersion f
  have : IsDominant f.fromBaseFunctionField := by
    rw [f.fromBaseFunctionField_def, fromSpecFunctionField_def]
    infer_instance
  exact f.isIso_fromNormalization_of_isDominant_section f.fromBaseFunctionField
    (by rw [f.fromBaseFunctionField_comp, fromSpecFunctionField_def])

/-- If the relative normalization after a flat base change is trivial, then the pullback of
the original normalization is trivial as well. -/
theorem Hom.isIso_pullbackSnd_fromNormalization_of_isIso {X Y S : Scheme.{u}}
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    (g : S ⟶ Y) [Flat g]
    [IsIso (pullback.snd f g).fromNormalization] :
    IsIso (pullback.snd f.fromNormalization g) := by
  let m := (pullback.snd f g).toNormalization ≫ f.normalizationPullback g
  have hm : m = pullback.map f g f.fromNormalization g f.toNormalization
      (𝟙 S) (𝟙 Y) (by simp) (by simp) := by
    apply pullback.hom_ext
    · simp only [m, Category.assoc, Hom.toNormalization_normalizationPullback_fst,
        pullback.map, pullback.lift_fst]
    · simp only [m, Category.assoc, Hom.normalizationPullback_snd,
        Hom.toNormalization_fromNormalization, pullback.map, pullback.lift_snd, Category.comp_id]
  have sq : IsPullback (pullback.fst f g) m f.toNormalization
      (pullback.fst f.fromNormalization g) := by
    rw [hm]
    exact (IsPullback.pullback_map_fst (pX := f.fromNormalization) (pX' := f)
      (iX := f.toNormalization) (by simp) (IsPullback.id_vert g)).flip
  have : IsSchemeTheoreticallyDominant m := IsSchemeTheoreticallyDominant.of_isPullback sq
  have := IsSchemeTheoreticallyDominant.of_comp (pullback.snd f g).toNormalization
    (f.normalizationPullback g)
  have : IsIso (f.normalizationPullback g ≫ pullback.snd f.fromNormalization g) := by
    rw [Hom.normalizationPullback_snd]
    infer_instance
  have := IsClosedImmersion.of_comp (f.normalizationPullback g) (pullback.snd f.fromNormalization g)
  have : IsIso (f.normalizationPullback g) :=
    IsClosedImmersion.isIso_iff_ker_eq_bot.mpr (f.normalizationPullback g).ker_eq_bot
  exact IsIso.of_isIso_comp_left (f.normalizationPullback g) _

/-- A normal scheme agrees with its normalization along any dominant quasi-compact
open immersion. -/
theorem Hom.isIso_fromNormalization_of_isOpenImmersion {X Y : Scheme.{u}} [IsNormalScheme Y]
    (f : X ⟶ Y) [IsOpenImmersion f] [QuasiCompact f] [IsDominant f] :
    IsIso f.fromNormalization := by
  have : IsSchemeTheoreticallyDominant f := .of_isDominant _
  apply Hom.isIso_of_isIso_pullback_fromSpecStalk _ f.fromNormalization.isClosedMap
  intro y
  have := IsNormalScheme.isDomain_stalk y
  have : IsNormalScheme (Spec (Y.presheaf.stalk y)) :=
    (isNormalScheme_Spec_iff _).mpr (IsNormalScheme.isIntegrallyClosed_stalk y)
  let g := Y.fromSpecStalk y
  have hn : Nonempty (Limits.pullback f g : Scheme.{u}) := (pullback.snd f g).denseRange.nonempty
  have := (pullback.snd f g).isIso_fromNormalization_of_nonempty hn
  exact f.isIso_pullbackSnd_fromNormalization_of_isIso g

/-- Relative normalization becomes trivial after flat base change to a normal scheme
when the base-changed morphism is a dominant open immersion. -/
theorem Hom.isIso_pullbackSnd_fromNormalization {X Y S : Scheme.{u}}
    [IsNormalScheme S]
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f] (g : S ⟶ Y) [Flat g]
    [IsOpenImmersion (pullback.snd f g)] [IsDominant (pullback.snd f g)] :
    IsIso (pullback.snd f.fromNormalization g) := by
  have := (pullback.snd f g).isIso_fromNormalization_of_isOpenImmersion
  exact f.isIso_pullbackSnd_fromNormalization_of_isIso g

/-- If `a : W ⟶ T` is a dominant quasi-compact open immersion, `T` is normal and `h : T ⟶ Y`
is integral, then `T` realizes the relative normalization of `Y` in `W`. -/
theorem Hom.isIso_normalizationDesc_of_isOpenImmersion {W T Y : Scheme.{u}}
    (a : W ⟶ T) [IsOpenImmersion a] [QuasiCompact a] [IsDominant a] [IsNormalScheme T]
    (h : T ⟶ Y) [IsIntegralHom h] (b : W ⟶ Y) [QuasiCompact b] [QuasiSeparated b]
    (hb : b = a ≫ h) : IsIso (b.normalizationDesc a h hb) := by
  subst b
  have := a.isIso_fromNormalization_of_isOpenImmersion
  rw [← Hom.normalizationCompIntegralInv_fromNormalization,
    ← Hom.normalizationCompIntegralIso_inv]
  infer_instance

end AlgebraicGeometry.Scheme
