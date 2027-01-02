/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.CoherentIso
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.CategoryTheory.Adhesive.PushoutProduct
import Mathlib.CategoryTheory.LiftingProperties.PushoutProduct
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction

/-!
# Categorical anodyne extensions

We use the nerve of the walking isomorphism as interval. Testing its endpoint inclusions
against boundaries amounts to testing the corresponding relative evaluation maps against
all monomorphisms. This is the nerve version of Cisinski, *Higher Categories and Homotopical
Algebra*, Remark 3.3.4 and Remark 3.3.8.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial

namespace SSet

open coherentIso

/-- Both endpoints of the walking isomorphism are anodyne. -/
lemma coherentIso.anodyneExtensions_endpoint (ε : coherentIso.{u} _⦋0⦌) :
    anodyneExtensions (yonedaEquiv.symm ε) := by
  obtain h | h : ε = x₀ ∨ ε = x₁ := by
    cases h : (ε.obj 0).as.down
    · left
      exact ComposableArrows.ext₀ (Codiscrete.ext (ULift.ext h))
    · right
      exact ComposableArrows.ext₀ (Codiscrete.ext (ULift.ext h))
  · subst ε
    have he : stdSimplex.δ 1 ≫ edgeInclusion.{u} = yonedaEquiv.symm x₀ := by
      rw [← yonedaEquiv.symm_apply_apply edgeInclusion, yonedaEquiv_edgeInclusion]
      exact hom.δ_one_yonedaEquiv_symm
    rw [← he]
    exact anodyneExtensions.comp_mem _ _ (anodyneExtensions_δ _) anodyneExtensions_edgeInclusion
  · subst ε
    have he : stdSimplex.δ 0 ≫ edgeInclusion.{u} = yonedaEquiv.symm x₁ := by
      rw [← yonedaEquiv.symm_apply_apply edgeInclusion, yonedaEquiv_edgeInclusion]
      exact hom.δ_zero_yonedaEquiv_symm
    rw [← he]
    exact anodyneExtensions.comp_mem _ _ (anodyneExtensions_δ _) anodyneExtensions_edgeInclusion

/-- Inner horns and pushout-products of interval endpoints with simplex boundaries. -/
@[expose] def categoricalAnodyneGenerators : MorphismProperty SSet.{u} :=
  innerHornInclusions ⊔ MorphismProperty.ofHoms fun x : ℕ × coherentIso.{u} _⦋0⦌ ↦
    (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet)
      (yonedaEquiv.symm x.2) ∂Δ[x.1].ι).ι

/-- The weak saturation of the categorical anodyne generators. -/
@[expose] def categoricalAnodyneExtensions : MorphismProperty SSet.{u} :=
  categoricalAnodyneGenerators.rlp.llp

@[simp]
lemma categoricalAnodyneExtensions_rlp :
    categoricalAnodyneExtensions.{u}.rlp = categoricalAnodyneGenerators.rlp :=
  categoricalAnodyneGenerators.rlp_llp_rlp

lemma innerAnodyneExtensions_le_categoricalAnodyneExtensions :
    innerAnodyneExtensions.{u} ≤ categoricalAnodyneExtensions :=
  MorphismProperty.antitone_llp (MorphismProperty.antitone_rlp le_sup_left)

lemma categoricalAnodyneExtensions_le_anodyneExtensions :
    categoricalAnodyneExtensions.{u} ≤ anodyneExtensions := by
  intro X Y i hi E B p hp
  apply hi
  rintro A D f (hf | hf)
  · exact innerAnodyneExtensions_le _ (innerHornInclusions.le_llp_rlp _ hf) _ hp
  · obtain ⟨x⟩ := hf
    exact anodyneExtensions_pushoutObjObjι'
      (Functor.PushoutObjObj.ofHasPushout _ _ _) (anodyneExtensions_endpoint x.2) _ hp

/-- A J-fibration is an inner fibration for which both relative endpoint evaluations
are trivial Kan fibrations. We use the internal hom out of the point for the vertex term. -/
theorem rlp_categoricalAnodyneExtensions_iff {X Y : SSet.{u}} (p : X ⟶ Y) :
    categoricalAnodyneExtensions.rlp p ↔ InnerFibration p ∧
      ∀ (ε : coherentIso.{u} _⦋0⦌)
        (sq : internalHom.PullbackObjObj (yonedaEquiv.symm ε) p),
        (MorphismProperty.monomorphisms SSet).rlp sq.π := by
  rw [categoricalAnodyneExtensions, MorphismProperty.rlp_llp_rlp]
  constructor
  · intro hp
    refine ⟨⟨fun _ _ i hi ↦ hp i (Or.inl hi)⟩, ?_⟩
    intro ε sq
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    let t := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet)
      (yonedaEquiv.symm ε) ∂Δ[n].ι
    rw [← internalHomAdjunction₂.hasLiftingProperty_iff t sq]
    exact hp _ (Or.inr ⟨(n, ε)⟩)
  · rintro ⟨hp, h⟩ A B i (hi | hi)
    · exact hp.mem _ hi
    · obtain ⟨x⟩ := hi
      let sq := Functor.PullbackObjObj.ofHasPullback internalHom (yonedaEquiv.symm x.2) p
      rw [internalHomAdjunction₂.hasLiftingProperty_iff
        (Functor.PushoutObjObj.ofHasPushout _ _ _) sq]
      exact h x.2 sq _ inferInstance

/-- The categorical anodyne class allows arbitrary monomorphisms in the endpoint generators. -/
lemma categoricalAnodyneExtensions_endpoint {A B : SSet.{u}} {i : A ⟶ B} [Mono i]
    (ε : coherentIso.{u} _⦋0⦌)
    (t : (curriedTensor SSet).PushoutObjObj (yonedaEquiv.symm ε) i) :
    categoricalAnodyneExtensions t.ι := by
  intro X Y p hp
  let sq := Functor.PullbackObjObj.ofHasPullback internalHom (yonedaEquiv.symm ε) p
  rw [internalHomAdjunction₂.hasLiftingProperty_iff t sq]
  have h : categoricalAnodyneExtensions.rlp p := by
    rwa [categoricalAnodyneExtensions, MorphismProperty.rlp_llp_rlp]
  exact ((rlp_categoricalAnodyneExtensions_iff p).mp h).2 ε sq i inferInstance

open MonoidalCategory.Arrow.PushoutProduct

private lemma lift_reassociate (i j k : Arrow SSet.{u}) {X Y : SSet.{u}} (p : X ⟶ Y)
    (h : HasLiftingProperty (j □ k □ i).hom p) :
    HasLiftingProperty (i □ (j □ k)).hom p :=
  (HasLiftingProperty.iff_of_arrow_iso_left
    ((braiding i (j □ k)) ≪≫ associator j k i) p).mpr h

private lemma lift_product_iff {A B X Y : SSet.{u}} {i : A ⟶ B} {p : X ⟶ Y}
    (sq : internalHom.PullbackObjObj i p) (j : Arrow SSet.{u}) :
    HasLiftingProperty (Arrow.mk i □ j).hom p ↔ HasLiftingProperty j.hom sq.π :=
  internalHomAdjunction₂.hasLiftingProperty_iff
    (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i j.hom) sq

private lemma lift_of_reassociated_product {A B C D E F X Y : SSet.{u}}
    {i : A ⟶ B} {j : C ⟶ D} {k : E ⟶ F} {p : X ⟶ Y}
    (sq : internalHom.PullbackObjObj i p) (t : (curriedTensor SSet).PushoutObjObj j k)
    (h : HasLiftingProperty (Arrow.mk j □ Arrow.mk k □ Arrow.mk i).hom p) :
    HasLiftingProperty t.ι sq.π := by
  let ev := Functor.PullbackObjObj.ofHasPullback internalHom j sq.π
  apply (internalHomAdjunction₂.hasLiftingProperty_iff t ev).mpr
  apply (internalHomAdjunction₂.hasLiftingProperty_iff
    (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) j k) ev).mp
  have hprod := lift_reassociate (Arrow.mk i) (Arrow.mk j) (Arrow.mk k) p h
  have hlift := (lift_product_iff sq (Arrow.mk j □ Arrow.mk k)).mp hprod
  exact hlift

private lemma endpoint_boundary_lift {A B X Y : SSet.{u}} {i : A ⟶ B} [Mono i]
    {p : X ⟶ Y} (hp : categoricalAnodyneGenerators.rlp p)
    (ε : coherentIso.{u} _⦋0⦌) (n : ℕ)
    (sq : internalHom.PullbackObjObj i p)
    (t : (curriedTensor SSet).PushoutObjObj (yonedaEquiv.symm ε) ∂Δ[n].ι) :
    HasLiftingProperty t.ι sq.π := by
  let endpoint := yonedaEquiv.symm ε
  let boundary := (∂Δ[n] : Subcomplex (Δ[n] : SSet.{u})).ι
  apply lift_of_reassociated_product sq t
  have : Mono (Arrow.mk i).hom := ‹Mono i›
  have : Mono (Arrow.mk boundary).hom := inferInstanceAs (Mono boundary)
  exact categoricalAnodyneExtensions_endpoint ε
    (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) endpoint
      (Arrow.mk boundary □ Arrow.mk i).hom) p hp

/-- Relative function complexes preserve J-fibrations along monomorphisms. -/
lemma rlp_categoricalAnodyneExtensions_pullbackObjObjπ
    {A B X Y : SSet.{u}} {i : A ⟶ B} {p : X ⟶ Y} [Mono i]
    (sq : internalHom.PullbackObjObj i p) (hp : categoricalAnodyneExtensions.rlp p) :
    categoricalAnodyneExtensions.rlp sq.π := by
  have := ((rlp_categoricalAnodyneExtensions_iff p).mp hp).1
  rw [categoricalAnodyneExtensions, MorphismProperty.rlp_llp_rlp] at hp ⊢
  rintro _ _ j (hj | hj)
  · exact (innerFibration_pullbackObjObjπ sq).mem _ hj
  · obtain ⟨x⟩ := hj
    exact endpoint_boundary_lift hp x.2 x.1 sq (Functor.PushoutObjObj.ofHasPushout _ _ _)

/-- Categorical anodyne extensions are stable under pushout-product with monomorphisms. -/
lemma categoricalAnodyneExtensions_pushoutObjObjι {A B K L : SSet.{u}}
    {i : A ⟶ B} {j : K ⟶ L} (t : (curriedTensor SSet).PushoutObjObj i j)
    [Mono i] (hj : categoricalAnodyneExtensions j) : categoricalAnodyneExtensions t.ι := by
  intro X Y p hp
  let sq := Functor.PullbackObjObj.ofHasPullback internalHom i p
  rw [internalHomAdjunction₂.hasLiftingProperty_iff t sq]
  apply hj
  rw [← MorphismProperty.rlp_llp_rlp] at hp ⊢
  exact rlp_categoricalAnodyneExtensions_pullbackObjObjπ sq hp

/-- Each endpoint alone is categorical anodyne, by taking the boundary of the point. -/
lemma coherentIso.categoricalAnodyneExtensions_endpoint (ε : coherentIso.{u} _⦋0⦌) :
    categoricalAnodyneExtensions (yonedaEquiv.symm ε) := by
  intro X Y p hp
  rw [← HasLiftingProperty.iff_of_arrow_iso_left
    (isInitialIsTerminalIso (Arrow.mk (yonedaEquiv.symm ε)) Limits.initialIsInitial
      stdSimplex.isTerminalObj₀)]
  exact SSet.categoricalAnodyneExtensions_endpoint ε
    (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) (yonedaEquiv.symm ε)
      (Limits.initial.to (Δ[0] : SSet.{u}))) p hp

/-- The pushout-product property with the categorical anodyne map on the left. -/
lemma categoricalAnodyneExtensions_pushoutObjObjι' {A B K L : SSet.{u}}
    {i : A ⟶ B} {j : K ⟶ L} (t : (curriedTensor SSet).PushoutObjObj i j)
    [Mono j] (hi : categoricalAnodyneExtensions i) : categoricalAnodyneExtensions t.ι := by
  intro X Y p hp
  rw [HasLiftingProperty.iff_of_arrow_iso_left
    (show Arrow.mk t.ι ≅ Arrow.mk t.flipTensor.ι from Arrow.isoMk (Iso.refl _) (β_ _ _))]
  exact categoricalAnodyneExtensions_pushoutObjObjι t.flipTensor hi _ hp

/-- Minimality among saturated classes. It suffices to contain inner horns and
pushout-products of endpoints with monomorphisms. Stability under products with
the whole boundary of the interval then follows for the least class. -/
theorem categoricalAnodyneExtensions_le_iff (W : MorphismProperty SSet.{u})
    (hW : W.rlp.llp = W) :
    categoricalAnodyneExtensions ≤ W ↔ innerHornInclusions ≤ W ∧
      ∀ ⦃A B : SSet.{u}⦄ (i : A ⟶ B) [Mono i] (ε : coherentIso.{u} _⦋0⦌)
        (t : (curriedTensor SSet).PushoutObjObj (yonedaEquiv.symm ε) i), W t.ι := by
  constructor
  · intro h
    exact ⟨le_trans innerHornInclusions.le_llp_rlp
      (le_trans innerAnodyneExtensions_le_categoricalAnodyneExtensions h),
      fun _ _ _ _ ε t ↦ h _ (categoricalAnodyneExtensions_endpoint ε t)⟩
  · rintro ⟨hh, he⟩
    rw [← hW]
    apply MorphismProperty.antitone_llp
    apply MorphismProperty.antitone_rlp
    rintro A B i (hi | hi)
    · exact hh _ hi
    · obtain ⟨x⟩ := hi
      exact he ∂Δ[x.1].ι x.2 (Functor.PushoutObjObj.ofHasPushout _ _ _)

end SSet
