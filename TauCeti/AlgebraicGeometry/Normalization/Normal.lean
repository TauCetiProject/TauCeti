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
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Normalization.Integral
import TauCeti.AlgebraicGeometry.Normalization.IsIso
import TauCeti.RingTheory.IntegralClosure.ReducedArtinian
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
A scheme is its own normalization along a dominant quasi-compact open immersion as soon as it is
normal at the points outside the open subscheme
(`Hom.isIso_fromNormalization_of_isOpenImmersion`). More generally, if `W` maps to a scheme `T` by a
dominant open immersion, `T` is normal at the points outside `W`, and `T` is integral over `Y`, then
`T` is the relative normalization of `Y` in `W` when the composite is quasi-compact
(`Hom.isIso_normalizationDesc_of_isOpenImmersion`).
A lift through an integral morphism extends uniquely along any quasi-compact, quasi-separated
morphism with trivial relative normalization
(`Hom.existsUnique_extension_of_isIso_fromNormalization`).
The open-immersion case is `Hom.existsUnique_extension_of_isOpenImmersion`.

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

/-- **Normalization along a dominant open immersion.** If `f : X ⟶ Y` is a dominant quasi-compact
open immersion and the local rings of `Y` at the points outside `X` are integrally closed domains,
then `Y` is its own normalization in `X`. No condition is imposed at the points of `X`. -/
theorem Hom.isIso_fromNormalization_of_isOpenImmersion {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsOpenImmersion f] [QuasiCompact f] [IsDominant f]
    (hY : ∀ y ∉ Set.range f, IsDomain (Y.presheaf.stalk y) ∧
      IsIntegrallyClosed (Y.presheaf.stalk y)) :
    IsIso f.fromNormalization := by
  apply Hom.isIso_of_isIso_pullback_fromSpecStalk _ f.fromNormalization.isClosedMap
  intro y
  let g := Y.fromSpecStalk y
  by_cases hy : y ∈ Set.range f
  · -- Near a point of `X`, the base change of `f` to the local scheme is an isomorphism.
    have : Surjective (pullback.snd f g) := ⟨by
      rw [← Set.range_eq_univ, Pullback.range_snd, Set.eq_univ_iff_forall]
      intro p
      have hp : g p ⤳ y := by
        have : g p ∈ Set.range g := ⟨p, rfl⟩
        rwa [range_fromSpecStalk] at this
      exact hp.mem_open f.isOpenEmbedding.isOpen_range hy⟩
    have : IsIso (pullback.snd f g) := Flat.isIso_of_surjective_of_mono _
    exact f.isIso_pullbackSnd_fromNormalization_of_isIso g
  · obtain ⟨_, _⟩ := hY y hy
    have : IsNormalScheme (Spec (Y.presheaf.stalk y)) := (isNormalScheme_Spec_iff _).mpr ‹_›
    -- As `f` is dominant, some generization of `y` lies in `X`.
    obtain ⟨x, hx⟩ := f.exists_specializes_of_isDominant y
    obtain ⟨p, hp⟩ : f x ∈ Set.range g := by rwa [range_fromSpecStalk]
    have hn : Nonempty (Limits.pullback f g : Scheme.{u}) :=
      ⟨(Pullback.exists_preimage_pullback x p hp.symm).choose⟩
    have := (pullback.snd f g).isIso_fromNormalization_of_nonempty hn
    exact f.isIso_pullbackSnd_fromNormalization_of_isIso g

/-- If `a : W ⟶ T` is a dominant open immersion, the local rings of `T` at the points outside `W`
are integrally closed domains, `h : T ⟶ Y` is integral, and `a ≫ h` is quasi-compact, then `T`
realizes the relative normalization of `Y` in `W`. -/
theorem Hom.isIso_normalizationDesc_of_isOpenImmersion {W T Y : Scheme.{u}}
    (a : W ⟶ T) [IsOpenImmersion a] [IsDominant a]
    (hT : ∀ t ∉ Set.range a, IsDomain (T.presheaf.stalk t) ∧
      IsIntegrallyClosed (T.presheaf.stalk t))
    (h : T ⟶ Y) [IsIntegralHom h] (b : W ⟶ Y) [QuasiCompact b] (hb : b = a ≫ h) :
    haveI : QuasiSeparated b := by rw [hb]; infer_instance
    IsIso (b.normalizationDesc a h hb) := by
  subst b
  have : QuasiCompact a := QuasiCompact.of_comp a h
  have := a.isIso_fromNormalization_of_isOpenImmersion hT
  rw [← Hom.normalizationCompIntegralInv_fromNormalization,
    ← Hom.normalizationCompIntegralIso_inv]
  infer_instance

/-- If the relative normalization of `j` is trivial, a lift through an integral
morphism after precomposition with `j` extends uniquely to the whole base. -/
theorem Hom.existsUnique_extension_of_isIso_fromNormalization {U X Y S : Scheme.{u}}
    (j : U ⟶ X) [QuasiCompact j] [QuasiSeparated j] [IsIso j.fromNormalization]
    (f : X ⟶ S) (q : Y ⟶ S) [IsIntegralHom q] (g : U ⟶ Y) (hg : g ≫ q = j ≫ f) :
    ∃! a : X ⟶ Y, a ≫ q = f ∧ j ≫ a = g := by
  -- The graph of the given lift factors through the relative normalization.
  let b := pullback.lift j g hg.symm
  have hb : j = b ≫ pullback.fst f q := (pullback.lift_fst ..).symm
  let c := j.normalizationDesc b (pullback.fst f q) hb
  have hc : c ≫ pullback.fst f q = j.fromNormalization := j.normalizationDesc_comp ..
  have : IsSchemeTheoreticallyDominant j := by
    rw [← j.toNormalization_fromNormalization]
    infer_instance
  let a := inv j.fromNormalization ≫ c ≫ pullback.snd f q
  have ha : a ≫ q = f := by
    unfold a
    rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc c,
      hc, IsIso.inv_hom_id_assoc]
  have hja : j ≫ a = g := by
    unfold a
    have hj : j ≫ inv j.fromNormalization = j.toNormalization := by
      rw [IsIso.comp_inv_eq, Hom.toNormalization_fromNormalization]
    rw [← Category.assoc, hj, ← Category.assoc, show j.toNormalization ≫ c = b from
      j.toNormalization_normalizationDesc .., pullback.lift_snd]
  exact ⟨a, ⟨ha, hja⟩, fun _ h ↦
    TauCeti.ext_of_isSchemeTheoreticallyDominant j q (h.1.trans ha.symm) (h.2.trans hja.symm)⟩

/-- Let `j : U ⟶ X` be a dominant quasi-compact open immersion with integrally closed
local domains outside its image. A lift of `j ≫ f` through an integral morphism `q` extends
uniquely to a lift of `f`. -/
theorem Hom.existsUnique_extension_of_isOpenImmersion {U X Y S : Scheme.{u}}
    (j : U ⟶ X) [IsOpenImmersion j] [IsDominant j] [QuasiCompact j]
    (hX : ∀ x ∉ Set.range j, IsDomain (X.presheaf.stalk x) ∧
      IsIntegrallyClosed (X.presheaf.stalk x))
    (f : X ⟶ S) (q : Y ⟶ S) [IsIntegralHom q] (g : U ⟶ Y) (hg : g ≫ q = j ≫ f) :
    ∃! a : X ⟶ Y, a ≫ q = f ∧ j ≫ a = g := by
  have := j.isIso_fromNormalization_of_isOpenImmersion hX
  exact j.existsUnique_extension_of_isIso_fromNormalization f q g hg

end AlgebraicGeometry.Scheme
