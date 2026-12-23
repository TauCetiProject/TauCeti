/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.RingHom.Smooth
public import TauCeti.AlgebraicGeometry.Morphisms.Thickening
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced

/-!
# Formally smooth and formally étale morphisms of schemes

A morphism of schemes `f : X ⟶ S` is *formally smooth* if it has the infinitesimal lifting
property: for every first-order thickening `i : T ⟶ T'` with `T'` affine, every morphism `T ⟶ X`
compatible with a morphism `T' ⟶ S` extends along `i` to at least one morphism `T' ⟶ X` over `S`.
It is *formally étale* if such an extension always exists and is unique (Stacks,
Definitions 37.11.1 (02H0) and 37.8.1 (02HG)). The test thickenings are Tau Ceti's
`IsFirstOrderThickening`: closed immersions whose ideal sheaf squares to zero.

## Main definitions

* `TauCeti.AlgebraicGeometry.FormallySmooth f`: lifts exist along affine first-order
  thickenings.
* `TauCeti.AlgebraicGeometry.FormallyEtale f`: lifts exist and are unique along affine
  first-order thickenings.

## Main results

* Isomorphisms are formally smooth and formally étale, and both classes are stable under
  composition and base change.
* `TauCeti.AlgebraicGeometry.FormallySmooth.hasLiftingProperty`: a formally smooth morphism has
  the right lifting property, in the sense of `CategoryTheory.HasLiftingProperty`, against affine
  first-order thickenings; conversely `TauCeti.AlgebraicGeometry.formallySmooth_eq_rlp` identifies
  formal smoothness with `CategoryTheory.MorphismProperty.rlp` of the affine first-order
  thickenings.
* `TauCeti.AlgebraicGeometry.FormallySmooth.of_representableBy`: a representative of a presheaf
  that lifts sections along affine first-order thickenings is formally smooth.
* `TauCeti.AlgebraicGeometry.FormallyEtale.formallySmooth`: a formally étale morphism is formally
  smooth.
* `TauCeti.AlgebraicGeometry.formallyEtale_iff`: formally étale means formally smooth and formally
  unramified in the sense of Mathlib's `AlgebraicGeometry.FormallyUnramified`;
  `TauCeti.AlgebraicGeometry.formallyEtale_eq_inf` is the same statement for morphism properties.
* `TauCeti.AlgebraicGeometry.FormallySmooth.of_comp_of_formallyUnramified` and
  `TauCeti.AlgebraicGeometry.FormallyEtale.of_comp_of_formallyUnramified`: if `g ≫ j` is formally
  smooth (formally étale) and `j` is formally unramified, then `g` is formally smooth (formally
  étale).
* `TauCeti.AlgebraicGeometry.formallySmooth_iff_exists_lift_quotient` and
  `TauCeti.AlgebraicGeometry.formallyEtale_iff_existsUnique_lift_quotient`: it suffices to test
  the lifting property on `Spec (B ⧸ I) ⟶ Spec B` for rings `B` and ideals `I` with `I ^ 2 = ⊥`.
* `TauCeti.AlgebraicGeometry.formallySmooth_Spec_algebraMap_iff` and
  `TauCeti.AlgebraicGeometry.formallyEtale_Spec_algebraMap_iff`, with the ring-map forms
  `formallySmooth_SpecMap_iff` and `formallyEtale_SpecMap_iff`: `Spec A ⟶ Spec R` is formally
  smooth (formally étale) exactly when `A` is, in the sense of Mathlib's `Algebra.FormallySmooth`
  (`Algebra.FormallyEtale`).
* `TauCeti.AlgebraicGeometry.FormallySmooth.of_smooth_of_isAffine`: a smooth morphism between
  affine schemes is formally smooth.
* `TauCeti.AlgebraicGeometry.FormallyEtale.of_isOpenImmersion`: open immersions are formally
  étale, hence formally smooth. The general statement for étale morphisms,
  `FormallyEtale.of_etale`, needs the étale lifting theory and lives downstream.
* `AlgebraicGeometry.Scheme.Hom.formallySmooth_appLE` and
  `AlgebraicGeometry.Scheme.Hom.formallyEtale_appLE`: the ring maps of a formally smooth
  (formally étale) morphism on affine opens are formally smooth (formally étale), and
  `formallySmooth_iff_of_isAffine`, `formallyEtale_iff_of_isAffine` characterise morphisms of
  affine schemes by their ring maps on global sections.
* `TauCeti.AlgebraicGeometry.exists_lift_of_formallySmooth_appTop`: formal smoothness on global
  sections gives lifts along nilpotent closed immersions of affine schemes;
  `TauCeti.AlgebraicGeometry.exists_lift_of_formallySmooth_appLE` lifts morphisms into an affine
  open `V ⊆ X` when `Γ(S, U) ⟶ Γ(X, V)` is formally smooth, for `U ⊆ S` an affine open.

The comparison with smooth and étale morphisms is in
`TauCeti.AlgebraicGeometry.Morphisms.Smooth.FormallySmooth` and
`TauCeti.AlgebraicGeometry.Morphisms.Etale.FormallyEtale`.

## References

* [Stacks Project, Definition 37.11.1](https://stacks.math.columbia.edu/tag/02H0).
* [Stacks Project, Definition 37.8.1](https://stacks.math.columbia.edu/tag/02HG).
* [Stacks Project, Lemmas 37.11.4 and 37.11.5](https://stacks.math.columbia.edu/tag/02HH), for
  composition and base change.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u v

namespace TauCeti.AlgebraicGeometry

variable {X Y S : Scheme.{u}}

/-- A morphism of schemes `f : X ⟶ S` is *formally smooth* if for every first-order thickening
`i : T ⟶ T'` with `T'` affine, every morphism `g : T ⟶ X` with `g ≫ f = i ≫ h` for some
`h : T' ⟶ S` extends along `i` to a morphism `l : T' ⟶ X` over `S`. Stacks, Definition 37.11.1
(02H0). -/
@[stacks 02H0]
class FormallySmooth (f : X ⟶ S) : Prop where
  exists_lift : ∀ {T T' : Scheme.{u}} [IsAffine T'] (i : T ⟶ T') [IsFirstOrderThickening i]
    (g : T ⟶ X) (h : T' ⟶ S), g ≫ f = i ≫ h → ∃ l : T' ⟶ X, i ≫ l = g ∧ l ≫ f = h

/-- A morphism of schemes `f : X ⟶ S` is *formally étale* if lifts as in `FormallySmooth` exist
and are unique. Stacks, Definition 37.8.1 (02HG). -/
@[stacks 02HG]
class FormallyEtale (f : X ⟶ S) : Prop where
  existsUnique_lift : ∀ {T T' : Scheme.{u}} [IsAffine T'] (i : T ⟶ T')
    [IsFirstOrderThickening i] (g : T ⟶ X) (h : T' ⟶ S), g ≫ f = i ≫ h →
      ∃! l : T' ⟶ X, i ≫ l = g ∧ l ≫ f = h

namespace FormallySmooth

/-- A scheme representing a presheaf over `S` is formally smooth over `S` if sections of the
presheaf lift along all first-order thickenings with affine target. -/
theorem of_representableBy {P : Over S}
    {F : (Over S)ᵒᵖ ⥤ Type v} (r : F.RepresentableBy P)
    (hF : ∀ {T T' : Over S} [IsAffine T'.left] (i : T ⟶ T') [IsFirstOrderThickening i.left],
      Function.Surjective (F.map i.op)) :
    FormallySmooth P.hom := by
  refine ⟨fun {T T'} hAffine i _ g h w ↦ ?_⟩
  let T₀ := Over.mk (i ≫ h)
  let T₁ := Over.mk h
  let i' : T₀ ⟶ T₁ := Over.homMk i
  let g' : T₀ ⟶ P := Over.homMk g w
  have : IsAffine T₁.left := hAffine
  have : IsFirstOrderThickening i'.left := inferInstanceAs (IsFirstOrderThickening i)
  obtain ⟨a, ha⟩ := hF i' (r.homEquiv g')
  let l : T₁ ⟶ P := r.homEquiv.symm a
  have hl : i' ≫ l = g' := by
    rw [r.comp_homEquiv_symm, ha, Equiv.symm_apply_apply]
  exact ⟨l.left, congrArg CommaMorphism.left hl, Over.w l⟩

/-- A formally smooth morphism has the right lifting property against every first-order
thickening with affine target. -/
instance hasLiftingProperty {T T' : Scheme.{u}} [IsAffine T'] (i : T ⟶ T')
    [IsFirstOrderThickening i] (f : X ⟶ S) [FormallySmooth f] : HasLiftingProperty i f where
  sq_hasLift {a h} sq :=
    let ⟨l, hl, hl'⟩ := exists_lift i a h sq.w
    ⟨⟨⟨l, hl, hl'⟩⟩⟩

end FormallySmooth

/-- Formal smoothness is the right lifting property, in the sense of
`CategoryTheory.MorphismProperty.rlp`, against first-order thickenings with affine target. -/
theorem formallySmooth_eq_rlp :
    @FormallySmooth.{u} = MorphismProperty.rlp fun (_ T' : Scheme.{u}) i ↦
      IsAffine T' ∧ IsFirstOrderThickening i := by
  ext X S f
  refine ⟨fun _ _ _ i ⟨_, _⟩ ↦ inferInstance, fun H ↦ ⟨fun i _ g h w ↦ ?_⟩⟩
  have := H i ⟨‹_›, ‹_›⟩
  let sq : CommSq g i f h := ⟨w⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

namespace FormallySmooth

-- The closure properties of `MorphismProperty.rlp`, transported along `formallySmooth_eq_rlp`.
instance isMultiplicative : MorphismProperty.IsMultiplicative @FormallySmooth.{u} :=
  formallySmooth_eq_rlp ▸ MorphismProperty.rlp_isMultiplicative _

instance isStableUnderComposition : MorphismProperty.IsStableUnderComposition @FormallySmooth.{u} :=
  isMultiplicative.toIsStableUnderComposition

instance isStableUnderBaseChange : MorphismProperty.IsStableUnderBaseChange @FormallySmooth.{u} :=
  formallySmooth_eq_rlp ▸ MorphismProperty.rlp_isStableUnderBaseChange _

instance respectsIso : MorphismProperty.RespectsIso @FormallySmooth.{u} :=
  MorphismProperty.IsStableUnderBaseChange.respectsIso (P := @FormallySmooth.{u})

/-- An isomorphism is formally smooth. -/
instance (priority := 100) of_isIso (f : X ⟶ S) [IsIso f] : FormallySmooth f :=
  formallySmooth_eq_rlp ▸ MorphismProperty.rlp_of_isIso _ f

/-- A composite of formally smooth morphisms is formally smooth. -/
instance comp (f : X ⟶ Y) (g : Y ⟶ S) [FormallySmooth f] [FormallySmooth g] :
    FormallySmooth (f ≫ g) :=
  MorphismProperty.comp_mem _ f g ‹_› ‹_›

/-- Formal smoothness is stable under base change. -/
instance pullback_snd (f : X ⟶ S) (g : Y ⟶ S) [FormallySmooth f] :
    FormallySmooth (pullback.snd f g) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback f g) ‹_›

/-- Formal smoothness is stable under base change, on the other side. -/
instance pullback_fst (f : X ⟶ S) (g : Y ⟶ S) [FormallySmooth g] :
    FormallySmooth (pullback.fst f g) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback f g).flip ‹_›

end FormallySmooth

namespace FormallyEtale

/-- A formally étale morphism is formally smooth. -/
instance (priority := 100) formallySmooth (f : X ⟶ S) [FormallyEtale f] : FormallySmooth f where
  exists_lift i _ g h w := (existsUnique_lift i g h w).exists

end FormallyEtale

/-- A morphism is formally étale exactly when it is formally smooth and lifts along affine
first-order thickenings are unique. -/
private theorem formallyEtale_iff_formallySmooth_and_lift_unique (f : X ⟶ S) :
    FormallyEtale f ↔ FormallySmooth f ∧
      ∀ {T T' : Scheme.{u}} [IsAffine T'] (i : T ⟶ T') [IsFirstOrderThickening i]
        (l₁ l₂ : T' ⟶ X), i ≫ l₁ = i ≫ l₂ → l₁ ≫ f = l₂ ≫ f → l₁ = l₂ := by
  refine ⟨fun _ ↦ ⟨inferInstance, fun i _ l₁ _ h₁ h₂ ↦
      (FormallyEtale.existsUnique_lift (f := f) i (i ≫ l₁) (l₁ ≫ f) (Category.assoc _ _ _)).unique
        ⟨rfl, rfl⟩ ⟨h₁.symm, h₂.symm⟩⟩,
    fun ⟨hs, hu⟩ ↦ ⟨fun i _ g h w ↦ ?_⟩⟩
  obtain ⟨l, hl, hl'⟩ := hs.exists_lift i g h w
  exact ⟨l, ⟨hl, hl'⟩, fun l' ⟨hl₁, hl₂⟩ ↦ hu i l' l (hl₁.trans hl.symm) (hl₂.trans hl'.symm)⟩

/-- A morphism is formally étale exactly when it is formally smooth and formally unramified in the
sense of Mathlib's `AlgebraicGeometry.FormallyUnramified`. -/
theorem formallyEtale_iff (f : X ⟶ S) :
    FormallyEtale f ↔ FormallySmooth f ∧ FormallyUnramified f := by
  rw [formallyEtale_iff_formallySmooth_and_lift_unique]
  refine and_congr_right fun _ ↦ ⟨fun H ↦ ?_, fun _ {_ _} _ i _ _ _ h₁ h₂ ↦ ?_⟩
  · refine FormallyUnramified.of_hom_ext f fun R _ φ hφ hker g₁ g₂ h₁ h₂ ↦ ?_
    have := IsFirstOrderThickening.SpecMap_of_ker_sq_eq_bot hφ hker
    exact H (Spec.map φ) g₁ g₂ h₁ h₂
  · exact FormallyUnramified.hom_ext i (IsFirstOrderThickening.isNilpotent_ker i) f h₁ h₂

/-- Formal étaleness is the intersection of formal smoothness with Mathlib's formal
unramifiedness. -/
theorem formallyEtale_eq_inf :
    @FormallyEtale.{u} = (@FormallySmooth ⊓ @FormallyUnramified : MorphismProperty Scheme.{u}) := by
  ext X S f
  exact formallyEtale_iff f

namespace FormallyEtale

/-- A formally étale morphism is formally unramified. -/
instance (priority := 100) formallyUnramified (f : X ⟶ S) [FormallyEtale f] :
    FormallyUnramified f :=
  ((formallyEtale_iff f).1 ‹_›).2

-- The instances for `⊓` are not found by instance search through `formallyEtale_eq_inf`, so they
-- are named explicitly.
instance isMultiplicative : MorphismProperty.IsMultiplicative @FormallyEtale.{u} :=
  formallyEtale_eq_inf ▸ MorphismProperty.IsMultiplicative.inf

instance isStableUnderComposition : MorphismProperty.IsStableUnderComposition @FormallyEtale.{u} :=
  isMultiplicative.toIsStableUnderComposition

instance isStableUnderBaseChange : MorphismProperty.IsStableUnderBaseChange @FormallyEtale.{u} :=
  formallyEtale_eq_inf ▸ MorphismProperty.IsStableUnderBaseChange.inf

instance respectsIso : MorphismProperty.RespectsIso @FormallyEtale.{u} :=
  MorphismProperty.IsStableUnderBaseChange.respectsIso (P := @FormallyEtale.{u})

/-- An isomorphism is formally étale. -/
instance (priority := 100) of_isIso (f : X ⟶ S) [IsIso f] : FormallyEtale f :=
  (formallyEtale_iff f).2 ⟨inferInstance, inferInstance⟩

/-- A composite of formally étale morphisms is formally étale. -/
instance comp (f : X ⟶ Y) (g : Y ⟶ S) [FormallyEtale f] [FormallyEtale g] :
    FormallyEtale (f ≫ g) :=
  MorphismProperty.comp_mem _ f g ‹_› ‹_›

/-- Formal étaleness is stable under base change. -/
instance pullback_snd (f : X ⟶ S) (g : Y ⟶ S) [FormallyEtale f] :
    FormallyEtale (pullback.snd f g) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback f g) ‹_›

/-- Formal étaleness is stable under base change, on the other side. -/
instance pullback_fst (f : X ⟶ S) (g : Y ⟶ S) [FormallyEtale g] :
    FormallyEtale (pullback.fst f g) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback f g).flip ‹_›

end FormallyEtale

/-- If `g ≫ j` is formally smooth and `j` is formally unramified, then `g` is formally smooth.
This applies for instance when `j` is a monomorphism or an open immersion. -/
theorem FormallySmooth.of_comp_of_formallyUnramified (g : X ⟶ Y) (j : Y ⟶ S)
    [FormallyUnramified j] [FormallySmooth (g ≫ j)] : FormallySmooth g where
  exists_lift i _ a h w := by
    -- A lift `l` for `g ≫ j` satisfies `l ≫ g = h`: both agree after `j` and along `i`.
    obtain ⟨l, hl, hl'⟩ := exists_lift (f := g ≫ j) i a (h ≫ j) (by simp [reassoc_of% w])
    refine ⟨l, hl, FormallyUnramified.hom_ext i (IsFirstOrderThickening.isNilpotent_ker i) j ?_
      (by simpa using hl')⟩
    rw [reassoc_of% hl, w]

/-- If `g ≫ j` is formally étale and `j` is formally unramified, then `g` is formally étale.
This applies for instance when `j` is a monomorphism or an open immersion. -/
theorem FormallyEtale.of_comp_of_formallyUnramified (g : X ⟶ Y) (j : Y ⟶ S)
    [FormallyUnramified j] [FormallyEtale (g ≫ j)] : FormallyEtale g :=
  have := FormallyUnramified.of_comp g j
  (formallyEtale_iff g).2 ⟨FormallySmooth.of_comp_of_formallyUnramified g j, inferInstance⟩

/-- Formal smoothness can be tested on the first-order thickenings `Spec (B ⧸ I) ⟶ Spec B` with
`I ^ 2 = ⊥`. -/
theorem formallySmooth_iff_exists_lift_quotient (f : X ⟶ S) :
    FormallySmooth f ↔ ∀ (B : CommRingCat.{u}) (I : Ideal B), I ^ 2 = ⊥ →
      ∀ (g : Spec (.of (B ⧸ I)) ⟶ X) (h : Spec B ⟶ S),
        g ≫ f = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ h →
        ∃ l : Spec B ⟶ X, Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ l = g ∧
          l ≫ f = h := by
  refine ⟨fun hf B I hI g h w ↦ ?_, fun H ↦ ⟨fun {T T'} _ i _ g h w ↦ ?_⟩⟩
  · have := IsFirstOrderThickening.SpecMap_quotient_mk hI
    exact hf.exists_lift _ g h w
  · obtain ⟨I, e, hI, he⟩ := IsFirstOrderThickening.exists_iso_quotient i
    have he' := (Iso.inv_comp_eq _).2 he
    obtain ⟨l, hl, hl'⟩ := H _ I hI (e.inv ≫ g) (T'.isoSpec.inv ≫ h) (by simp [← he', w])
    refine ⟨T'.isoSpec.hom ≫ l, ?_, by simp [hl']⟩
    rw [reassoc_of% he, hl, Iso.hom_inv_id_assoc]

/-- Formal étaleness can be tested on the first-order thickenings `Spec (B ⧸ I) ⟶ Spec B` with
`I ^ 2 = ⊥`. -/
theorem formallyEtale_iff_existsUnique_lift_quotient (f : X ⟶ S) :
    FormallyEtale f ↔ ∀ (B : CommRingCat.{u}) (I : Ideal B), I ^ 2 = ⊥ →
      ∀ (g : Spec (.of (B ⧸ I)) ⟶ X) (h : Spec B ⟶ S),
        g ≫ f = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ h →
        ∃! l : Spec B ⟶ X, Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ l = g ∧
          l ≫ f = h := by
  refine ⟨fun hf B I hI g h w ↦ ?_, fun H ↦ ⟨fun {T T'} _ i _ g h w ↦ ?_⟩⟩
  · have := IsFirstOrderThickening.SpecMap_quotient_mk hI
    exact hf.existsUnique_lift _ g h w
  · obtain ⟨I, e, hI, he⟩ := IsFirstOrderThickening.exists_iso_quotient i
    have he' := (Iso.inv_comp_eq _).2 he
    obtain ⟨l, ⟨hl, hl'⟩, hu⟩ := H _ I hI (e.inv ≫ g) (T'.isoSpec.inv ≫ h) (by simp [← he', w])
    refine ⟨T'.isoSpec.hom ≫ l, ⟨?_, by simp [hl']⟩, fun l₁ ⟨h₁, h₂⟩ ↦ ?_⟩
    · rw [reassoc_of% he, hl, Iso.hom_inv_id_assoc]
    · rw [← hu (T'.isoSpec.inv ≫ l₁) ⟨by simp [← he', h₁], by simp [h₂]⟩, Iso.hom_inv_id_assoc]

section Algebra

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

/-- For an `R`-algebra `A`, the morphism `Spec A ⟶ Spec R` is formally smooth if and only if `A` is
formally smooth over `R` (Stacks, 00TI, for the ring-theoretic notion). -/
theorem formallySmooth_Spec_algebraMap_iff :
    FormallySmooth (Spec.algebraMap R A) ↔ Algebra.FormallySmooth R A := by
  rw [formallySmooth_iff_exists_lift_quotient, Algebra.FormallySmooth.iff_comp_surjective]
  refine ⟨fun H B _ _ I hI f ↦ ?_, fun H B I hI g h w ↦ ?_⟩
  · obtain ⟨l, hl, hl'⟩ := H (.of B) I hI _ _ (SpecMap_algHom_comp_quotient I f)
    obtain ⟨f', rfl⟩ := exists_algHom_SpecMap_eq l hl'
    rw [SpecMap_quotient_mk_comp_SpecMap_algHom] at hl
    exact ⟨f', AlgHom.ext fun a ↦ congr($(Spec.map_injective hl) a)⟩
  · let := (Spec.preimage h).hom.toAlgebra
    obtain ⟨f, rfl⟩ := exists_algHom_SpecMap_eq (R := R) (B := B ⧸ I) g (by
      rw [w, ← Spec.map_preimage h, ← Spec.map_comp]
      rfl)
    obtain ⟨f', rfl⟩ := H (B := B) I hI f
    refine ⟨_, SpecMap_quotient_mk_comp_SpecMap_algHom I f', ?_⟩
    exact (Spec.homEquivAlgHom.symm f').property.trans (Spec.map_preimage h)

/-- For an `R`-algebra `A`, the morphism `Spec A ⟶ Spec R` is formally étale if and only if `A` is
formally étale over `R` (Stacks, 00UQ, for the ring-theoretic notion). -/
theorem formallyEtale_Spec_algebraMap_iff :
    FormallyEtale (Spec.algebraMap R A) ↔ Algebra.FormallyEtale R A := by
  rw [Algebra.FormallyEtale.iff_comp_bijective]
  refine ⟨fun hE B _ _ I hI ↦ ⟨fun f₁ f₂ hf ↦ ?_, ?_⟩, fun H ↦ ?_⟩
  · have := (formallyEtale_iff_existsUnique_lift_quotient _).1 hE (.of B) I hI _ _
      (SpecMap_algHom_comp_quotient I ((Ideal.Quotient.mkₐ R I).comp f₁))
    have := this.unique
      ⟨SpecMap_quotient_mk_comp_SpecMap_algHom I f₁, (Spec.homEquivAlgHom.symm f₁).property⟩
      ⟨(SpecMap_quotient_mk_comp_SpecMap_algHom I f₂).trans (by rw [hf]),
        (Spec.homEquivAlgHom.symm f₂).property⟩
    exact AlgHom.ext fun a ↦ congr($(Spec.map_injective this) a)
  · have : Algebra.FormallySmooth R A := formallySmooth_Spec_algebraMap_iff.1 inferInstance
    exact Algebra.FormallySmooth.comp_surjective R A I hI
  rw [formallyEtale_iff_existsUnique_lift_quotient]
  intro B I hI g h w
  let := (Spec.preimage h).hom.toAlgebra
  have hh : Spec.algebraMap R B = h := Spec.map_preimage h
  obtain ⟨f, rfl⟩ := exists_algHom_SpecMap_eq (R := R) (B := B ⧸ I) g (by
    rw [w, ← hh, ← Spec.map_comp]
    rfl)
  obtain ⟨f', rfl⟩ := (H (B := B) I hI).2 f
  refine ⟨_, ⟨SpecMap_quotient_mk_comp_SpecMap_algHom I f',
    (Spec.homEquivAlgHom.symm f').property.trans hh⟩, fun l ⟨hl, hl'⟩ ↦ ?_⟩
  obtain ⟨f'', rfl⟩ := exists_algHom_SpecMap_eq (R := R) (B := B) l (hl'.trans hh.symm)
  rw [SpecMap_quotient_mk_comp_SpecMap_algHom] at hl
  rw [(H (B := B) I hI).1 (AlgHom.ext fun a ↦ congr($(Spec.map_injective hl) a))]

end Algebra

/-- The morphism `Spec A ⟶ Spec R` induced by a ring map `φ : R ⟶ A` is formally smooth if and only
if `φ` is formally smooth. -/
theorem formallySmooth_SpecMap_iff {R A : CommRingCat.{u}} (φ : R ⟶ A) :
    FormallySmooth (Spec.map φ) ↔ φ.hom.FormallySmooth :=
  let := φ.hom.toAlgebra
  formallySmooth_Spec_algebraMap_iff (R := R) (A := A)

/-- A smooth morphism between affine schemes is formally smooth. -/
instance (priority := 100) FormallySmooth.of_smooth_of_isAffine [IsAffine X] [IsAffine S]
    (f : X ⟶ S) [Smooth f] : FormallySmooth f := by
  have hf : RingHom.Smooth f.appTop.hom := (HasRingHomProperty.iff_of_isAffine (P := @Smooth)).1
    inferInstance
  have : FormallySmooth (Spec.map f.appTop) := (formallySmooth_SpecMap_iff _).2 hf.formallySmooth
  have e : f = X.isoSpec.hom ≫ Spec.map f.appTop ≫ S.isoSpec.inv := by
    rw [Scheme.isoSpec_hom_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [e]
  infer_instance

/-- The morphism `Spec A ⟶ Spec R` induced by a ring map `φ : R ⟶ A` is formally étale if and only
if `φ` is formally étale. -/
theorem formallyEtale_SpecMap_iff {R A : CommRingCat.{u}} (φ : R ⟶ A) :
    FormallyEtale (Spec.map φ) ↔ φ.hom.FormallyEtale :=
  let := φ.hom.toAlgebra
  formallyEtale_Spec_algebraMap_iff (R := R) (A := A)

/-- An open immersion `j : X ⟶ S` is formally étale. A thickening `i : T ⟶ T'` is surjective, so a
morphism `h : T' ⟶ S` with `i ≫ h` factoring through `j` lands in the image of `j`, and then
factors uniquely through `j`. -/
instance (priority := 100) FormallyEtale.of_isOpenImmersion (j : X ⟶ S) [IsOpenImmersion j] :
    FormallyEtale j where
  existsUnique_lift {T T'} _ i _ g h w := by
    have hr : Set.range h ⊆ Set.range j := by
      rintro _ ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := i.surjective y
      exact ⟨g x, by rw [← Scheme.Hom.comp_apply, w, Scheme.Hom.comp_apply]⟩
    refine ⟨IsOpenImmersion.lift j h hr, ⟨?_, IsOpenImmersion.lift_fac _ _ _⟩,
      fun l ⟨_, hl⟩ ↦ IsOpenImmersion.lift_uniq _ _ _ l hl⟩
    rw [← cancel_mono j, Category.assoc, IsOpenImmersion.lift_fac, w]

end TauCeti.AlgebraicGeometry

/-! ### Ring maps on affine opens -/

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- For affine opens `U ⊆ S` and `V ⊆ X` with `f(V) ⊆ U`, the ring map `Γ(S, U) ⟶ Γ(X, V)` induced
by a formally smooth morphism `f : X ⟶ S` is formally smooth. -/
theorem formallySmooth_appLE (f : X ⟶ S) [FormallySmooth f] {U : S.Opens}
    (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V) (e : V ≤ f ⁻¹ᵁ U) :
    (f.appLE U V e).hom.FormallySmooth := by
  have : FormallySmooth (Spec.map (f.appLE U V e) ≫ hU.fromSpec) := by
    rw [hU.SpecMap_appLE_fromSpec f hV e]
    infer_instance
  have := FormallySmooth.of_comp_of_formallyUnramified (Spec.map (f.appLE U V e)) hU.fromSpec
  exact (formallySmooth_SpecMap_iff _).1 this

/-- For affine opens `U ⊆ S` and `V ⊆ X` with `f(V) ⊆ U`, the ring map `Γ(S, U) ⟶ Γ(X, V)` induced
by a formally étale morphism `f : X ⟶ S` is formally étale. -/
theorem formallyEtale_appLE (f : X ⟶ S) [FormallyEtale f] {U : S.Opens}
    (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V) (e : V ≤ f ⁻¹ᵁ U) :
    (f.appLE U V e).hom.FormallyEtale := by
  have : FormallyEtale (Spec.map (f.appLE U V e) ≫ hU.fromSpec) := by
    rw [hU.SpecMap_appLE_fromSpec f hV e]
    infer_instance
  have := FormallyEtale.of_comp_of_formallyUnramified (Spec.map (f.appLE U V e)) hU.fromSpec
  exact (formallyEtale_SpecMap_iff _).1 this

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- A morphism `f : X ⟶ S` of affine schemes is formally smooth if and only if the ring map
`Γ(S, ⊤) ⟶ Γ(X, ⊤)` is formally smooth. -/
theorem formallySmooth_iff_of_isAffine [IsAffine X] [IsAffine S] (f : X ⟶ S) :
    FormallySmooth f ↔ f.appTop.hom.FormallySmooth :=
  (MorphismProperty.arrow_mk_iso_iff @FormallySmooth (arrowIsoSpecΓOfIsAffine f)).trans
    (formallySmooth_SpecMap_iff _)

/-- If `X`, `S` and `T'` are affine and `f : X ⟶ S` is formally smooth on global sections,
then every `a : T ⟶ X` over `S` lifts along a nilpotent closed immersion `i : T ⟶ T'`. -/
theorem exists_lift_of_formallySmooth_appTop {T T' : Scheme.{u}} (i : T ⟶ T') (a : T ⟶ X)
    (f : X ⟶ S) [IsAffine T'] [IsAffine X] [IsAffine S]
    [IsClosedImmersion i] (hi : IsNilpotent (RingHom.ker i.appTop.hom))
    (hf : f.appTop.hom.FormallySmooth) (h : T' ⟶ S) (w : a ≫ f = i ≫ h) :
    ∃ l : T' ⟶ X, i ≫ l = a ∧ l ≫ f = h := by
  obtain ⟨hT, hs⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine i
  let := f.appTop.hom.toAlgebra
  let := h.appTop.hom.toAlgebra
  let := (h.appTop ≫ i.appTop).hom.toAlgebra
  let := hf.toAlgebra
  have wΓ : f.appTop ≫ a.appTop = h.appTop ≫ i.appTop := by
    simpa only [Scheme.Hom.comp_appTop] using congrArg Scheme.Hom.appTop w
  let aΓ : Γ(X, ⊤) →ₐ[Γ(S, ⊤)] Γ(T, ⊤) :=
    { __ := a.appTop.hom
      commutes' := fun x ↦ congr($wΓ x) }
  let iΓ : Γ(T', ⊤) →ₐ[Γ(S, ⊤)] Γ(T, ⊤) :=
    { __ := i.appTop.hom
      commutes' := fun _ ↦ rfl }
  let lΓ := Algebra.FormallySmooth.liftOfSurjective aΓ iΓ hs hi
  have h₁ : CommRingCat.ofHom lΓ.toRingHom ≫ i.appTop = a.appTop :=
    CommRingCat.hom_ext (congrArg AlgHom.toRingHom
      (Algebra.FormallySmooth.comp_liftOfSurjective aΓ iΓ hs hi))
  have h₂ : f.appTop ≫ CommRingCat.ofHom lΓ.toRingHom = h.appTop :=
    CommRingCat.hom_ext (RingHom.ext lΓ.commutes)
  refine ⟨T'.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom lΓ.toRingHom) ≫ X.isoSpec.inv, ?_, ?_⟩
  · rw [← Scheme.isoSpec_hom_naturality_assoc, ← Spec.map_comp_assoc, h₁,
      Scheme.isoSpec_hom_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
  · rw [Category.assoc, Category.assoc, ← Scheme.isoSpec_inv_naturality,
      ← Spec.map_comp_assoc, h₂, Scheme.isoSpec_hom_naturality_assoc,
      Iso.hom_inv_id, Category.comp_id]

/-- Let `U ⊆ S` and `V ⊆ X` be affine opens with `f(V) ⊆ U`, such that the ring map
`Γ(S, U) ⟶ Γ(X, V)` is formally smooth, and `i : T ⟶ T'` a nilpotent closed immersion with `T'`
affine. Then every `a : T ⟶ X` over `S` with image in `V` lifts along `i`. -/
theorem exists_lift_of_formallySmooth_appLE {T T' : Scheme.{u}} (i : T ⟶ T') (a : T ⟶ X)
    (f : X ⟶ S) [IsAffine T'] [IsClosedImmersion i] (hi : IsNilpotent (RingHom.ker i.appTop.hom))
    {U : S.Opens} (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V) (e : V ≤ f ⁻¹ᵁ U)
    (hf : (f.appLE U V e).hom.FormallySmooth) (h : T' ⟶ S) (w : a ≫ f = i ≫ h)
    (ha : Set.range a ⊆ V) : ∃ l : T' ⟶ X, i ≫ l = a ∧ l ≫ f = h := by
  -- `h` has image in `U`, since `i` is surjective.
  have : IsThickening i := (isThickening_iff_ker_le_nilradical i).2 <|
    Scheme.IdealSheafData.le_of_isAffine <| by
      rw [← i.ker_appTop_eq_ideal_ker, Scheme.nilradical_ideal]
      obtain ⟨n, hn⟩ := hi
      exact fun x hx ↦ ⟨n, by simpa [hn] using Ideal.pow_mem_pow hx n⟩
  have hh : Set.range h ⊆ U := by
    rintro _ ⟨p, rfl⟩
    obtain ⟨q, rfl⟩ := i.surjective p
    rw [← Scheme.Hom.comp_apply, ← w, Scheme.Hom.comp_apply]
    exact e (ha ⟨q, rfl⟩)
  -- Factor `a` and `h` through `V` and `U`, and lift for the restriction `V ⟶ U` of `f`.
  have : IsAffine V := hV
  have : IsAffine U := hU
  have hf' : (f.resLE U V e).appTop.hom.FormallySmooth :=
    (RingHom.FormallySmooth.respectsIso.arrow_mk_iso_iff (arrowResLEAppIso f U V e)).mpr hf
  obtain ⟨l, hl, hlf⟩ := exists_lift_of_formallySmooth_appTop i
    (IsOpenImmersion.lift V.ι a (by rwa [V.range_ι])) (f.resLE U V e) hi hf'
    (IsOpenImmersion.lift U.ι h (by rwa [U.range_ι])) (by
      rw [← cancel_mono U.ι, Category.assoc, Scheme.Hom.resLE_comp_ι,
        IsOpenImmersion.lift_fac_assoc, Category.assoc, IsOpenImmersion.lift_fac, w])
  refine ⟨l ≫ V.ι, by rw [← Category.assoc, hl, IsOpenImmersion.lift_fac], ?_⟩
  rw [Category.assoc, ← f.resLE_comp_ι e, ← Category.assoc, hlf, IsOpenImmersion.lift_fac]

/-- A morphism `f : X ⟶ S` of affine schemes is formally étale if and only if the ring map
`Γ(S, ⊤) ⟶ Γ(X, ⊤)` is formally étale. -/
theorem formallyEtale_iff_of_isAffine [IsAffine X] [IsAffine S] (f : X ⟶ S) :
    FormallyEtale f ↔ f.appTop.hom.FormallyEtale :=
  (MorphismProperty.arrow_mk_iso_iff @FormallyEtale (arrowIsoSpecΓOfIsAffine f)).trans
    (formallyEtale_SpecMap_iff _)

end TauCeti.AlgebraicGeometry
