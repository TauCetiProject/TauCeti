/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.PullbackCarrier
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Local rings on the spectrum of a stalk

The canonical map `Spec 𝒪_{X,x} ⟶ X` identifies local rings at corresponding points.
Consequently the height of a prime of `𝒪_{X,x}` is the local dimension at its image in `X`.
Together with `Scheme.range_fromSpecStalk`, this identifies height-one primes of a stalk
with codimension-one generizations of its point, as needed to pass between local algebra
and pointwise ramification conditions. Since its stalk maps are isomorphisms, the canonical map
is flat (`Scheme.flat_fromSpecStalk`).

The local-ring comparison uses Mathlib's
`isIso_specMap_stalkMap_localization` on an affine neighbourhood.

Pulling sections back along `Spec 𝒪_{Y,y} ⟶ Y` takes germs at `y`
(`Scheme.Hom.fromSpecStalk_comp_appLE`). Hence if a morphism `f` is constant on the generizations
of `y`, the germ at `y` of the pullback of a section vanishing at `f y` is nilpotent
(`Scheme.Hom.isNilpotent_germ_app`).

Base change to the spectrum of a stalk leaves any scheme mapping into the generizations of
that point isomorphic to the original scheme. This uses the localization comparison in
`QPainleve/AlgebraicGeometry/Scheme/Stalk.lean` of
[QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0).
A universally closed morphism is an isomorphism if its base change to the spectrum of every
stalk of its target is an isomorphism.

When `X` is irreducible, the spectrum `Spec 𝒪_{X,x}` of every stalk is irreducible
(`AlgebraicGeometry.Scheme.irreducibleSpace_spec_stalk`), and `Spec 𝒪_{X,x} ⟶ X` is dominant
(`AlgebraicGeometry.Scheme.isDominant_fromSpecStalk`) and induces an isomorphism on generic
stalks (`AlgebraicGeometry.Scheme.isIso_functionFieldMap_fromSpecStalk`).
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme

/-- The spectrum of a stalk has the same local rings as the ambient scheme at corresponding
points. No Noetherianity hypothesis is needed. -/
instance isIso_stalkMap_fromSpecStalk (X : Scheme.{u}) (x : X)
    (q : Spec (X.presheaf.stalk x)) : IsIso ((X.fromSpecStalk x).stalkMap q) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  replace hU : IsAffineOpen U := hU
  let := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  have := hU.isLocalization_stalk ⟨x, hxU⟩
  let p := (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
  let e := IsLocalization.algEquiv p.primeCompl (Localization p.primeCompl)
    (X.presheaf.stalk x)
  have hg : X.presheaf.germ U x hxU =
      CommRingCat.ofHom (algebraMap Γ(X, U) (Localization p.primeCompl)) ≫
        e.toRingEquiv.toCommRingCatIso.hom := by
    ext r
    exact (e.commutes r).symm
  have heq : X.fromSpecStalk x = Spec.map (X.presheaf.germ U x hxU) ≫ hU.fromSpec :=
    (hU.fromSpecStalk_eq_fromSpecStalk hxU).symm
  rw [heq, hg, Spec.map_comp, Scheme.Hom.stalkMap_comp]
  have hloc : IsIso ((Spec.map (CommRingCat.ofHom
      (algebraMap Γ(X, U) (Localization p.primeCompl)))).stalkMap
        (Spec.map e.toRingEquiv.toCommRingCatIso.hom q)) :=
    isIso_specMap_stalkMap_localization _ _ _
  rw [Scheme.Hom.stalkMap_comp]
  apply IsIso.comp_isIso'
  · -- The composition step unfolds stalk-map wrappers; instance search needs the
    -- scheme-level form to recognize the open immersion `hU.fromSpec`.
    exact inferInstanceAs (IsIso (hU.fromSpec.stalkMap _))
  · exact IsIso.comp_isIso' hloc inferInstance

/-- The height of a prime in a stalk equals the local dimension of its image in the scheme. -/
theorem height_eq_ringKrullDim_fromSpecStalk (X : Scheme.{u}) (x : X)
    (q : Spec (X.presheaf.stalk x)) :
    (q.asIdeal.height : WithBot ℕ∞) =
      ringKrullDim (X.presheaf.stalk (X.fromSpecStalk x q)) := by
  rw [idealHeight_eq_coheight, ← ringKrullDim_stalk_eq_coheight]
  exact (ringKrullDim_eq_of_ringEquiv
    (asIso ((X.fromSpecStalk x).stalkMap q)).commRingCatIsoToRingEquiv).symm

/-- The canonical morphism from the spectrum of a stalk is flat. -/
instance flat_fromSpecStalk (X : Scheme.{u}) (x : X) : Flat (X.fromSpecStalk x) :=
  Flat.of_stalkMap _ fun q ↦
    RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso ((X.fromSpecStalk x).stalkMap q))

/-- If the image of `f` consists of generizations of `y`, its base change to `Spec 𝒪_{Y,y}`
projects isomorphically to the source of `f`. The condition only concerns the image of `f`,
so it applies to nonreduced schemes supported over `y` as well. -/
theorem _root_.CategoryTheory.IsPullback.isIso_fst_of_fromSpecStalk
    {P X Y : Scheme.{u}} {y : Y} {f : X ⟶ Y} {a : P ⟶ X}
    {b : P ⟶ Spec (Y.presheaf.stalk y)} (h : IsPullback a b f (Y.fromSpecStalk y))
    (hf : ∀ x : X, f x ⤳ y) : IsIso a := by
  have : IsPreimmersion a := MorphismProperty.of_isPullback h.flip inferInstance
  have : Flat a := MorphismProperty.of_isPullback h.flip inferInstance
  have hsurj : Function.Surjective (Limits.pullback.fst f (Y.fromSpecStalk y)) := by
    rw [← Set.range_eq_univ, Pullback.range_fst, range_fromSpecStalk]
    exact Set.eq_univ_of_forall hf
  have : Surjective a := ⟨by
    rw [← h.isoPullback_hom_fst]
    exact hsurj.comp h.isoPullback.hom.surjective⟩
  have ha : IsHomeomorph a.base :=
    isHomeomorph_iff_isEmbedding_surjective.mpr ⟨a.isEmbedding, a.surjective⟩
  have : QuasiCompact a := ⟨fun U _ hU ↦ ha.homeomorph.isCompact_preimage.mpr hU⟩
  exact Flat.isIso_of_surjective_of_mono a

/-- A universally closed morphism is an isomorphism if its base change to the spectrum of
each stalk of its target is an isomorphism. -/
theorem Hom.isIso_of_isIso_pullback_stalk {X Y : Scheme.{u}} (p : X ⟶ Y)
    [UniversallyClosed p]
    (h : ∀ y : Y, IsIso (pullback.snd p (Y.fromSpecStalk y))) : IsIso p := by
  have lift (x : X) (y : Y) (he : p x = y) :
      ∃ z, pullback.fst p (Y.fromSpecStalk y) z = x := by
    rw [← Set.mem_range, Pullback.range_fst]
    exact ⟨_, fromSpecStalk_closedPoint.trans he.symm⟩
  have comm (y : Y) (z : (Limits.pullback p (Y.fromSpecStalk y) : Scheme.{u})) :
      Y.fromSpecStalk y (pullback.snd p (Y.fromSpecStalk y) z) =
        p (pullback.fst p (Y.fromSpecStalk y) z) :=
    by rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]
  have hsurj : Function.Surjective p := by
    intro y
    have := h y
    obtain ⟨z, hz⟩ := (pullback.snd p (Y.fromSpecStalk y)).surjective (IsLocalRing.closedPoint _)
    refine ⟨pullback.fst p (Y.fromSpecStalk y) z, (comm y z).symm.trans ?_⟩
    rw [hz, fromSpecStalk_closedPoint]
  refine (isIso_iff_isIso_stalkMap p).mpr ⟨(TopCat.isIso_iff_isHomeomorph _).mpr
    (isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
      ⟨p.continuous, p.isClosedMap, ?_, hsurj⟩), fun x ↦ ?_⟩
  · intro x x' he
    obtain ⟨z, hz⟩ := lift x (p x') he
    obtain ⟨w, hw⟩ := lift x' (p x') rfl
    have := h (p x')
    have hzw := (pullback.snd p (Y.fromSpecStalk (p x'))).injective
      ((Y.fromSpecStalk (p x')).injective ((comm _ z).trans (by rw [hz, he, comm, hw])))
    exact hz.symm.trans ((congrArg _ hzw).trans hw)
  · obtain ⟨z, hz⟩ := lift x (p x) rfl
    let a := pullback.fst p (Y.fromSpecStalk (p x))
    let b := pullback.snd p (Y.fromSpecStalk (p x))
    have : IsIso b := h _
    have : IsIso (a.stalkMap z) := (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨(a.faithfullyFlat_stalkMap z (Flat.stalkMap a z)).injective, a.stalkMap_surjective z⟩
    have hc : IsIso ((a ≫ p).stalkMap z) := by
      rw [show a ≫ p = b ≫ Y.fromSpecStalk (p x) from pullback.condition, Hom.stalkMap_comp]
      have hb : IsIso (b.stalkMap z) := (isIso_iff_isIso_stalkMap b).mp inferInstance |>.2 z
      have hg := isIso_stalkMap_fromSpecStalk Y (p x) (b z)
      exact IsIso.comp_isIso' hg hb
    rw [Hom.stalkMap_comp] at hc
    -- The point `a z` is the action of the underlying map `a.base` on `z`.
    have : IsIso (p.stalkMap (a z) ≫ a.stalkMap z) := hc
    have hi := IsIso.of_isIso_comp_right (p.stalkMap (a z)) (a.stalkMap z)
    exact hz ▸ hi

/-- On an irreducible scheme, the spectrum of every stalk is irreducible: every nonempty open of
`Spec 𝒪_{X,x}` is pulled back from an open of `X`, which contains the generic point of `X`, and
the generic point lies in the image of `Spec 𝒪_{X,x}`. -/
instance irreducibleSpace_spec_stalk (X : Scheme.{u}) [IrreducibleSpace X] (x : X) :
    IrreducibleSpace (Spec (X.presheaf.stalk x)) := by
  refine @IrreducibleSpace.mk _ _ ⟨fun u v hu hv ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩ ⟨IsLocalRing.closedPoint _⟩
  let f := X.fromSpecStalk x
  obtain ⟨U, hU, rfl⟩ := f.isEmbedding.isInducing.isOpen_iff.mp hu
  obtain ⟨V, hV, rfl⟩ := f.isEmbedding.isInducing.isOpen_iff.mp hv
  have hηU : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff hU).mpr ⟨f a, ha⟩
  have hηV : genericPoint X ∈ V :=
    ((genericPoint_spec X).mem_open_set_iff hV).mpr ⟨f b, hb⟩
  obtain ⟨z, hz⟩ : genericPoint X ∈ Set.range f := by
    rw [range_fromSpecStalk]
    exact genericPoint_specializes x
  exact ⟨z, by simp [hz, hηU, hηV]⟩

/-- On an irreducible scheme, the canonical morphism `Spec 𝒪_{X,x} ⟶ X` from the spectrum of any
stalk is dominant, as its image contains the generic point. -/
instance isDominant_fromSpecStalk (X : Scheme.{u}) [IrreducibleSpace X] (x : X) :
    IsDominant (X.fromSpecStalk x) :=
  ⟨(dense_iff_closure_eq.mpr (genericPoint_closure X)).mono
    (Set.singleton_subset_iff.mpr (by rw [range_fromSpecStalk]; exact genericPoint_specializes x))⟩

/-- On an irreducible scheme, the canonical morphism `Spec 𝒪_{X,x} ⟶ X` induces an isomorphism
on generic stalks (function fields when `X` is integral). -/
instance isIso_functionFieldMap_fromSpecStalk (X : Scheme.{u}) [IrreducibleSpace X] (x : X) :
    IsIso (X.fromSpecStalk x).functionFieldMap :=
  Hom.isIso_functionFieldMap (X.fromSpecStalk x)

namespace Hom

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- The pullback of a section `s` along `Spec 𝒪_{Y,y} ⟶ Y ⟶ X` is the image of the germ at `y`
of the pullback of `s` under `Γ(Spec 𝒪_{Y,y}, ⊤) ≅ 𝒪_{Y,y}`. -/
theorem fromSpecStalk_comp_appLE {y : Y} {U : X.Opens} (hy : y ∈ f ⁻¹ᵁ U)
    (e : ⊤ ≤ (Y.fromSpecStalk y ≫ f) ⁻¹ᵁ U) :
    (Y.fromSpecStalk y ≫ f).appLE U ⊤ e =
      f.app U ≫ Y.presheaf.germ (f ⁻¹ᵁ U) y hy ≫ (Scheme.ΓSpecIso _).inv := by
  rw [comp_appLE]
  simp only [Hom.appLE, fromSpecStalk_app hy, Category.assoc, ← Functor.map_comp]
  -- The two restrictions compose to an endomorphism of an open of `Spec 𝒪_{Y,y}`; as the opens
  -- form a poset, it is the identity.
  rw [Subsingleton.elim (_ ≫ _) (𝟙 _), CategoryTheory.Functor.map_id, Category.comp_id]

/-- If `f` maps every generization of `y` to `f y`, then for a section `s` near `f y` whose basic
open misses `f y`, the germ at `y` of the pullback of `s` is nilpotent. -/
theorem isNilpotent_germ_app {y : Y} (hgen : ∀ y', y' ⤳ y → f y' = f y) {U : X.Opens}
    (hy : y ∈ f ⁻¹ᵁ U) {s : Γ(X, U)} (hs : f y ∉ X.basicOpen s) :
    IsNilpotent (Y.presheaf.germ (f ⁻¹ᵁ U) y hy (f.app U s)) := by
  -- The composite `Spec 𝒪_{Y,y} ⟶ Y ⟶ X` maps every point to `f y`.
  have hg (z : Spec (Y.presheaf.stalk y)) : (Y.fromSpecStalk y ≫ f) z = f y := by
    rw [Scheme.Hom.comp_apply]
    refine hgen _ ?_
    have := Set.mem_range_self (f := Y.fromSpecStalk y) z
    rwa [range_fromSpecStalk] at this
  have e := top_le_preimage _ hg (f.mem_preimage.mp hy)
  -- Hence the pullback of `s` to `Spec 𝒪_{Y,y}` has empty basic open.
  have h0 := basicOpen_appLE_eq_bot _ hg e hs
  rw [fromSpecStalk_comp_appLE f hy, CommRingCat.comp_apply, CommRingCat.comp_apply,
    basicOpen_eq_of_affine] at h0
  exact (PrimeSpectrum.basicOpen_eq_bot_iff _).mp h0

end Hom

end AlgebraicGeometry.Scheme
