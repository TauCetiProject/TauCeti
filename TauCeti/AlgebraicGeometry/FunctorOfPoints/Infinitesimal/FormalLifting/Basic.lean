/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.RingTheory.Etale.Basic
public import TauCeti.Algebra.Category.CommAlgCat.Quotient
public import TauCeti.Algebra.Category.CommAlgCat.Under

/-!
# Formal lifting properties of presheaves on the affine site

Let `R` be a commutative ring. For a morphism `α : F ⟶ G` of presheaves on the affine site
`(CommAlgCat R)ᵒᵖ`, a test algebra `A` and an ideal `I` of `A`, the lifting map
`F(A) → F(A ⧸ I) ×_{G(A ⧸ I)} G(A)` sends a point to its reduction and its image. The morphism
`α` is formally smooth, formally unramified or formally étale when these lifting maps are
surjective, injective or bijective for every square-zero ideal. These are the affine forms of
[Stacks 02H0] (formally smooth), [Stacks 02H8] (formally unramified) and [Stacks 02HG] (formally
étale), stated directly on presheaves without reference to
locally ringed spaces.

## Main definitions

* `TauCeti.FunctorOfPoints.liftingMapAlong α π`: the lifting map along any arrow `π : A ⟶ A'`.
* `TauCeti.FunctorOfPoints.liftingMap α A I`: the lifting map along the quotient arrow
  `CommAlgCat.quotientMk I : A ⟶ A ⧸ I`.
* `TauCeti.FunctorOfPoints.FormallySmooth`, `FormallyUnramified`, `FormallyEtale`.
* `TauCeti.FunctorOfPoints.formallySmooth R`, `formallyUnramified R`, `formallyEtale R`: the same
  predicates as `MorphismProperty`s, stable under composition and base change, containing
  identities and respecting isomorphisms.

## Main statements

* `formallyEtale_iff`: formally étale is formally smooth and formally unramified.
* `FormallySmooth.comp`, `FormallyUnramified.comp`, `FormallyEtale.comp`: stability under
  composition; `FormallySmooth.of_isPullback` and its companions: stability under base change
  along pullback squares of presheaves.
* `formallySmooth_iff_isNilpotent` and its companions: square-zero ideals may be replaced by
  nilpotent ideals, by Mathlib's `Ideal.IsNilpotent.induction_on`.
* `formallySmooth_yoneda_map_iff` and its companions: for an `A`-algebra `B`, the morphism
  `h_B ⟶ h_A` of representable presheaves has a formal property exactly when Mathlib's
  `Algebra.FormallySmooth A B` (respectively `FormallyUnramified`, `FormallyEtale`) holds.
* `AlgHom.formallyEtale_iff_existsUnique_lift_quotient`: a homomorphism of `R`-algebras is
  formally étale exactly when it has unique infinitesimal lifts among `R`-algebra homomorphisms.
* `formallyUnramified_of_mono`: monomorphisms of presheaves are formally unramified, so
  `formallyUnramified_yoneda_map_of_epi`: for an epimorphism `A ⟶ B` of algebras, `h_B ⟶ h_A` is
  formally unramified.

## Checks

* `formallySmooth_yoneda_map_mvPolynomial`: affine space over `R` is formally smooth.
* `formallyUnramified_yoneda_map_quotientMk`: the closed embedding `h_{A ⧸ I} ⟶ h_A` is formally
  unramified.
* `not_formallyUnramified_yoneda_map_dualNumber`: `h_{R[ε]} ⟶ h_R` is not formally unramified,
  since the identity and `ε ↦ 0` agree modulo `ε`.
-/

public section

open CategoryTheory Opposite Limits

universe u v

namespace TauCeti.FunctorOfPoints

open CommAlgCat

section Relative

variable {R : Type v} [CommRing R]

section LiftingMap

variable {F G : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}

/-- The lifting map `F(A) → F(A') ×_{G(A')} G(A)` of `α : F ⟶ G` along an arrow `π : A ⟶ A'` of
test algebras. -/
def liftingMapAlong (α : F ⟶ G) {A A' : CommAlgCat.{u} R} (π : A ⟶ A') :
    F.obj (op (op A)) →
      {p : F.obj (op (op A')) × G.obj (op (op A)) // α.app _ p.1 = G.map π.op.op p.2} :=
  fun x ↦ ⟨(F.map π.op.op x, α.app _ x), NatTrans.naturality_apply α π.op.op x⟩

/-- The lifting map `F(A) → F(A ⧸ I) ×_{G(A ⧸ I)} G(A)` of `α : F ⟶ G` along the quotient arrow
`A ⟶ A ⧸ I`. It is an abbreviation, so lemmas about `liftingMapAlong` apply to it directly. -/
abbrev liftingMap (α : F ⟶ G) (A : CommAlgCat.{u} R) (I : Ideal A) :
    F.obj (op (op A)) →
      {p : F.obj (op (op (CommAlgCat.of R (A ⧸ I)))) × G.obj (op (op A)) //
        α.app _ p.1 = G.map (quotientMk I).op.op p.2} :=
  liftingMapAlong α (quotientMk I)

variable (α : F ⟶ G) {A A' A'' : CommAlgCat.{u} R}

@[simp]
lemma liftingMapAlong_val_fst (π : A ⟶ A') (x : F.obj (op (op A))) :
    (liftingMapAlong α π x).val.1 = F.map π.op.op x := by
  rfl

@[simp]
lemma liftingMapAlong_val_snd (π : A ⟶ A') (x : F.obj (op (op A))) :
    (liftingMapAlong α π x).val.2 = α.app _ x := by
  rfl

lemma liftingMap_eq_liftingMapAlong (I : Ideal A) :
    liftingMap α A I = liftingMapAlong α (quotientMk I) := by
  rfl

/-- Surjectivity of a lifting map: every compatible pair has a lift. -/
lemma liftingMapAlong_surjective_iff (π : A ⟶ A') :
    Function.Surjective (liftingMapAlong α π) ↔
      ∀ y z, α.app _ y = G.map π.op.op z → ∃ x, F.map π.op.op x = y ∧ α.app _ x = z := by
  refine ⟨fun h y z hyz ↦ ?_, fun h ⟨⟨y, z⟩, hyz⟩ ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h ⟨(y, z), hyz⟩
    exact ⟨x, congr_arg (·.val.1) hx, congr_arg (·.val.2) hx⟩
  · obtain ⟨x, rfl, rfl⟩ := h y z hyz
    exact ⟨x, rfl⟩

/-- Injectivity of a lifting map: a point is determined by its reduction and its image. -/
lemma liftingMapAlong_injective_iff (π : A ⟶ A') :
    Function.Injective (liftingMapAlong α π) ↔
      ∀ x₁ x₂, F.map π.op.op x₁ = F.map π.op.op x₂ → α.app _ x₁ = α.app _ x₂ → x₁ = x₂ := by
  refine ⟨fun h x₁ x₂ h₁ h₂ ↦ h (Subtype.ext (Prod.ext h₁ h₂)), fun h x₁ x₂ hx ↦ ?_⟩
  exact h x₁ x₂ (congr_arg (·.val.1) hx) (congr_arg (·.val.2) hx)

variable {α}

/-- Lifting along `π₁ ≫ π₂` reduces to lifting along `π₂` and then along `π₁`. -/
lemma liftingMapAlong_comp_surjective {π₁ : A ⟶ A'} {π₂ : A' ⟶ A''}
    (h₁ : Function.Surjective (liftingMapAlong α π₁))
    (h₂ : Function.Surjective (liftingMapAlong α π₂)) :
    Function.Surjective (liftingMapAlong α (π₁ ≫ π₂)) := by
  rw [liftingMapAlong_surjective_iff] at h₁ h₂ ⊢
  intro y z hyz
  obtain ⟨w, rfl, hw⟩ := h₂ y (G.map π₁.op.op z) (by simpa [Functor.map_comp_apply] using hyz)
  obtain ⟨x, rfl, rfl⟩ := h₁ w z hw
  exact ⟨x, by simp, rfl⟩

/-- Uniqueness of lifts along `π₁ ≫ π₂` follows from uniqueness along `π₁` and along `π₂`. -/
lemma liftingMapAlong_comp_injective {π₁ : A ⟶ A'} {π₂ : A' ⟶ A''}
    (h₁ : Function.Injective (liftingMapAlong α π₁))
    (h₂ : Function.Injective (liftingMapAlong α π₂)) :
    Function.Injective (liftingMapAlong α (π₁ ≫ π₂)) := by
  rw [liftingMapAlong_injective_iff] at h₁ h₂ ⊢
  intro x₁ x₂ hF hα
  refine h₁ x₁ x₂ (h₂ _ _ ?_ ?_) hα
  · simpa [Functor.map_comp_apply] using hF
  · rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hα]

/-- Along an isomorphism of test algebras, the lifting map is bijective. -/
lemma liftingMapAlong_bijective_of_isIso (π : A ⟶ A') [IsIso π] :
    Function.Bijective (liftingMapAlong α π) := by
  refine ⟨(liftingMapAlong_injective_iff α π).2 fun x₁ x₂ hF _ ↦ ?_,
    (liftingMapAlong_surjective_iff α π).2 fun y z hyz ↦
      ⟨F.map (inv π.op.op) y, IsIso.inv_hom_id_map_apply π.op.op F y, ?_⟩⟩
  · rw [← IsIso.hom_inv_id_map_apply π.op.op F x₁, hF, IsIso.hom_inv_id_map_apply]
  · rw [NatTrans.naturality_apply, hyz, IsIso.hom_inv_id_map_apply]

end LiftingMap

section Definitions

variable {F G : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}

/-- A morphism of presheaves is formally smooth if its square-zero lifting maps are surjective. -/
def FormallySmooth (α : F ⟶ G) : Prop :=
  ∀ (A : CommAlgCat.{u} R) (I : Ideal A), I ^ 2 = ⊥ → Function.Surjective (liftingMap α A I)

/-- A morphism of presheaves is formally unramified if its square-zero lifting maps are
injective. -/
def FormallyUnramified (α : F ⟶ G) : Prop :=
  ∀ (A : CommAlgCat.{u} R) (I : Ideal A), I ^ 2 = ⊥ → Function.Injective (liftingMap α A I)

/-- A morphism of presheaves is formally étale if its square-zero lifting maps are bijective. -/
def FormallyEtale (α : F ⟶ G) : Prop :=
  ∀ (A : CommAlgCat.{u} R) (I : Ideal A), I ^ 2 = ⊥ → Function.Bijective (liftingMap α A I)

theorem formallySmooth_def (α : F ⟶ G) :
    FormallySmooth α ↔
      ∀ (A : CommAlgCat.{u} R) (I : Ideal A), I ^ 2 = ⊥ → Function.Surjective (liftingMap α A I) :=
  Iff.rfl

theorem formallyUnramified_def (α : F ⟶ G) :
    FormallyUnramified α ↔
      ∀ (A : CommAlgCat.{u} R) (I : Ideal A), I ^ 2 = ⊥ → Function.Injective (liftingMap α A I) :=
  Iff.rfl

theorem formallyEtale_def (α : F ⟶ G) :
    FormallyEtale α ↔
      ∀ (A : CommAlgCat.{u} R) (I : Ideal A), I ^ 2 = ⊥ → Function.Bijective (liftingMap α A I) :=
  Iff.rfl

/-- A formally smooth morphism has surjective lifting maps for square-zero ideals. -/
theorem FormallySmooth.liftingMap_surjective {α : F ⟶ G} (h : FormallySmooth α)
    (A : CommAlgCat.{u} R) (I : Ideal A) (hI : I ^ 2 = ⊥) :
    Function.Surjective (liftingMap α A I) :=
  h A I hI

/-- A formally unramified morphism has injective lifting maps for square-zero ideals. -/
theorem FormallyUnramified.liftingMap_injective {α : F ⟶ G} (h : FormallyUnramified α)
    (A : CommAlgCat.{u} R) (I : Ideal A) (hI : I ^ 2 = ⊥) :
    Function.Injective (liftingMap α A I) :=
  h A I hI

/-- A formally étale morphism has bijective lifting maps for square-zero ideals. -/
theorem FormallyEtale.liftingMap_bijective {α : F ⟶ G} (h : FormallyEtale α)
    (A : CommAlgCat.{u} R) (I : Ideal A) (hI : I ^ 2 = ⊥) :
    Function.Bijective (liftingMap α A I) :=
  h A I hI

/-- Formal smoothness, element-wise: every point of `G(A)` together with a compatible point of
`F(A ⧸ I)` lifts to `F(A)`, for every square-zero ideal `I`. -/
theorem formallySmooth_iff (α : F ⟶ G) :
    FormallySmooth α ↔ ∀ (A : CommAlgCat.{u} R) (I : Ideal A), I ^ 2 = ⊥ →
      ∀ y z, α.app _ y = G.map (quotientMk I).op.op z →
        ∃ x, F.map (quotientMk I).op.op x = y ∧ α.app _ x = z :=
  forall₃_congr fun _ _ _ ↦ liftingMapAlong_surjective_iff α _

/-- Formal unramifiedness, element-wise: a point of `F(A)` is determined by its image in `G(A)`
and its reduction in `F(A ⧸ I)`, for every square-zero ideal `I`. -/
theorem formallyUnramified_iff (α : F ⟶ G) :
    FormallyUnramified α ↔ ∀ (A : CommAlgCat.{u} R) (I : Ideal A), I ^ 2 = ⊥ →
      ∀ x₁ x₂, F.map (quotientMk I).op.op x₁ = F.map (quotientMk I).op.op x₂ →
        α.app _ x₁ = α.app _ x₂ → x₁ = x₂ :=
  forall₃_congr fun _ _ _ ↦ liftingMapAlong_injective_iff α _

/-- A morphism is formally étale iff it is formally smooth and formally unramified. -/
theorem formallyEtale_iff (α : F ⟶ G) :
    FormallyEtale α ↔ FormallySmooth α ∧ FormallyUnramified α :=
  ⟨fun h ↦ ⟨fun A I hI ↦ (h A I hI).2, fun A I hI ↦ (h A I hI).1⟩,
    fun h A I hI ↦ ⟨h.2 A I hI, h.1 A I hI⟩⟩

end Definitions

section Composition

variable {F G H : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} {α : F ⟶ G} {β : G ⟶ H}

/-- Formally smooth morphisms are stable under composition. -/
theorem FormallySmooth.comp (hα : FormallySmooth α) (hβ : FormallySmooth β) :
    FormallySmooth (α ≫ β) := by
  intro A I hI
  have hα := (liftingMapAlong_surjective_iff _ _).1 (hα A I hI)
  have hβ := (liftingMapAlong_surjective_iff _ _).1 (hβ A I hI)
  refine (liftingMapAlong_surjective_iff _ _).2 fun y z hyz ↦ ?_
  obtain ⟨w, hw, rfl⟩ := hβ (α.app _ y) z hyz
  obtain ⟨x, rfl, rfl⟩ := hα y w hw.symm
  exact ⟨x, rfl, rfl⟩

/-- Formally unramified morphisms are stable under composition. -/
theorem FormallyUnramified.comp (hα : FormallyUnramified α) (hβ : FormallyUnramified β) :
    FormallyUnramified (α ≫ β) := by
  intro A I hI
  have hα := (liftingMapAlong_injective_iff _ _).1 (hα A I hI)
  have hβ := (liftingMapAlong_injective_iff _ _).1 (hβ A I hI)
  refine (liftingMapAlong_injective_iff _ _).2 fun x₁ x₂ hF hαβ ↦ hα x₁ x₂ hF (hβ _ _ ?_ hαβ)
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, hF]

/-- Formally étale morphisms are stable under composition. -/
theorem FormallyEtale.comp (hα : FormallyEtale α) (hβ : FormallyEtale β) :
    FormallyEtale (α ≫ β) := by
  rw [formallyEtale_iff] at hα hβ ⊢
  exact ⟨hα.1.comp hβ.1, hα.2.comp hβ.2⟩

end Composition

section BaseChange

variable {P F G G' : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} {fst : P ⟶ F} {snd : P ⟶ G'} {α : F ⟶ G}
  {β : G' ⟶ G}

/-- Formal smoothness is stable under base change along pullback squares of presheaves. -/
theorem FormallySmooth.of_isPullback (h : IsPullback fst snd α β) (hα : FormallySmooth α) :
    FormallySmooth snd := by
  intro A I hI
  have hα := (liftingMapAlong_surjective_iff _ _).1 (hα A I hI)
  refine (liftingMapAlong_surjective_iff _ _).2 fun y w hyw ↦ ?_
  have hA := h.map ((evaluation _ _).obj (op (op A)))
  have hAI := h.map ((evaluation _ _).obj (op (op (CommAlgCat.of R (A ⧸ I)))))
  obtain ⟨x, hx, hxw⟩ := hα (fst.app _ y) (β.app _ w) (by
    rw [← NatTrans.naturality_apply, ← hyw]
    simpa using ConcreteCategory.congr_hom (NatTrans.congr_app h.w _) y)
  obtain ⟨p, rfl, rfl⟩ := Types.exists_of_isPullback hA x w hxw
  refine ⟨p, Types.ext_of_isPullback hAI ?_ ?_, rfl⟩
  · simpa [NatTrans.naturality_apply] using hx
  · simp [NatTrans.naturality_apply, hyw]

/-- Formal unramifiedness is stable under base change along pullback squares of presheaves. -/
theorem FormallyUnramified.of_isPullback (h : IsPullback fst snd α β)
    (hα : FormallyUnramified α) : FormallyUnramified snd := by
  intro A I hI
  have hα := (liftingMapAlong_injective_iff _ _).1 (hα A I hI)
  refine (liftingMapAlong_injective_iff _ _).2 fun p₁ p₂ hP hsnd ↦ ?_
  have hA := h.map ((evaluation _ _).obj (op (op A)))
  simp only [evaluation_obj_map] at hA
  refine Types.ext_of_isPullback hA (hα _ _ ?_ ?_) hsnd
  · simp [← NatTrans.naturality_apply, hP]
  · have hw (p) := ConcreteCategory.congr_hom (NatTrans.congr_app h.w (op (op A))) p
    simp only [NatTrans.comp_app_apply] at hw
    rw [hw, hw, hsnd]

/-- Formal étaleness is stable under base change along pullback squares of presheaves. -/
theorem FormallyEtale.of_isPullback (h : IsPullback fst snd α β) (hα : FormallyEtale α) :
    FormallyEtale snd := by
  rw [formallyEtale_iff] at hα ⊢
  exact ⟨hα.1.of_isPullback h, hα.2.of_isPullback h⟩

end BaseChange

section MorphismProperty

variable {F G : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}

/-- Isomorphisms of presheaves are formally étale. -/
theorem FormallyEtale.of_isIso (α : F ⟶ G) [IsIso α] : FormallyEtale α := by
  intro A I _
  have hinj (X) : Function.Injective (α.app X) :=
    (mono_iff_injective (α.app X)).1 inferInstance
  refine ⟨(liftingMapAlong_injective_iff _ _).2 fun x₁ x₂ _ h ↦ hinj _ h,
    (liftingMapAlong_surjective_iff _ _).2 fun y z hyz ↦ ⟨inv α |>.app _ z, hinj _ ?_, ?_⟩⟩
  · rw [hyz, NatTrans.naturality_apply]
    simp
  · simp

/-- Isomorphisms of presheaves are formally smooth. -/
theorem FormallySmooth.of_isIso (α : F ⟶ G) [IsIso α] : FormallySmooth α :=
  ((formallyEtale_iff α).1 (.of_isIso α)).1

/-- Isomorphisms of presheaves are formally unramified. -/
theorem FormallyUnramified.of_isIso (α : F ⟶ G) [IsIso α] : FormallyUnramified α :=
  ((formallyEtale_iff α).1 (.of_isIso α)).2

variable (R) in
/-- Formal smoothness as a property of morphisms of presheaves on the affine site. -/
def formallySmooth : MorphismProperty ((CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) :=
  fun _ _ α ↦ FormallySmooth α

variable (R) in
/-- Formal unramifiedness as a property of morphisms of presheaves on the affine site. -/
def formallyUnramified : MorphismProperty ((CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) :=
  fun _ _ α ↦ FormallyUnramified α

variable (R) in
/-- Formal étaleness as a property of morphisms of presheaves on the affine site. -/
def formallyEtale : MorphismProperty ((CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) :=
  fun _ _ α ↦ FormallyEtale α

@[simp]
lemma formallySmooth.iff {α : F ⟶ G} : formallySmooth R α ↔ FormallySmooth α :=
  Iff.rfl

@[simp]
lemma formallyUnramified.iff {α : F ⟶ G} : formallyUnramified R α ↔ FormallyUnramified α :=
  Iff.rfl

@[simp]
lemma formallyEtale.iff {α : F ⟶ G} : formallyEtale R α ↔ FormallyEtale α :=
  Iff.rfl

instance : (formallySmooth R).IsStableUnderComposition :=
  ⟨fun _ _ hf hg ↦ FormallySmooth.comp hf hg⟩

instance : (formallyUnramified R).IsStableUnderComposition :=
  ⟨fun _ _ hf hg ↦ FormallyUnramified.comp hf hg⟩

instance : (formallyEtale R).IsStableUnderComposition :=
  ⟨fun _ _ hf hg ↦ FormallyEtale.comp hf hg⟩

instance : (formallySmooth R).ContainsIdentities :=
  ⟨fun _ ↦ FormallySmooth.of_isIso _⟩

instance : (formallyUnramified R).ContainsIdentities :=
  ⟨fun _ ↦ FormallyUnramified.of_isIso _⟩

instance : (formallyEtale R).ContainsIdentities :=
  ⟨fun _ ↦ FormallyEtale.of_isIso _⟩

instance : (formallySmooth R).RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ α (_ : IsIso α) ↦
    FormallySmooth.of_isIso α

instance : (formallyUnramified R).RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ α (_ : IsIso α) ↦
    FormallyUnramified.of_isIso α

instance : (formallyEtale R).RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ α (_ : IsIso α) ↦
    FormallyEtale.of_isIso α

instance : (formallySmooth R).IsStableUnderBaseChange :=
  ⟨fun sq hg ↦ FormallySmooth.of_isPullback sq hg⟩

instance : (formallyUnramified R).IsStableUnderBaseChange :=
  ⟨fun sq hg ↦ FormallyUnramified.of_isPullback sq hg⟩

instance : (formallyEtale R).IsStableUnderBaseChange :=
  ⟨fun sq hg ↦ FormallyEtale.of_isPullback sq hg⟩

end MorphismProperty

section Nilpotent

variable {F G : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} {α : F ⟶ G}

/-- A property of lifting maps that is stable under composition of arrows, holds along
isomorphisms and holds for square-zero ideals holds for nilpotent ideals, by Mathlib's
`Ideal.IsNilpotent.induction_on`. -/
private lemma liftingMap_of_isNilpotent (P : ∀ {X Y : Type u}, (X → Y) → Prop)
    (hcomp : ∀ {A A' A'' : CommAlgCat.{u} R} (π₁ : A ⟶ A') (π₂ : A' ⟶ A''),
      P (liftingMapAlong α π₁) → P (liftingMapAlong α π₂) → P (liftingMapAlong α (π₁ ≫ π₂)))
    (hiso : ∀ {A A' : CommAlgCat.{u} R} (π : A ⟶ A') [IsIso π], P (liftingMapAlong α π))
    (h : ∀ (A : CommAlgCat.{u} R) (I : Ideal A), I ^ 2 = ⊥ → P (liftingMap α A I))
    (A : CommAlgCat.{u} R) (I : Ideal A) (hI : IsNilpotent I) : P (liftingMap α A I) := by
  let Q : ∀ ⦃S : Type u⦄ [CommRing S], Ideal S → Prop :=
    fun S _ J ↦ ∀ [Algebra R S], P (liftingMap α (CommAlgCat.of R S) J)
  have h₁ : ∀ ⦃S : Type u⦄ [CommRing S] (J : Ideal S), J ^ 2 = ⊥ → Q J := by
    intro S _ J hJ _
    exact h (CommAlgCat.of R S) J hJ
  have h₂ : ∀ ⦃S : Type u⦄ [CommRing S] (I J : Ideal S), I ≤ J → Q I →
      Q (J.map (Ideal.Quotient.mk I)) → Q J := by
    intro S _ I J hIJ hI hJ _
    -- `hI : Q I` unfolds to the statement for the instance in context.
    have hI : P (liftingMap α (CommAlgCat.of R S) I) := hI
    -- `J.map (Ideal.Quotient.mkₐ R I)` is definitionally `J.map (Ideal.Quotient.mk I)`.
    have hJ : P (liftingMap α (CommAlgCat.of R (S ⧸ I)) (J.map (Ideal.Quotient.mkₐ R I))) := hJ
    rw [liftingMap_eq_liftingMapAlong, ← quotientMk_comp_quotientMk_comp_hom hIJ]
    exact hcomp _ _ hI (hcomp _ _ hJ (hiso _))
  have key : Q I := Ideal.IsNilpotent.induction_on I hI h₁ h₂
  -- `Q I` is the goal: `CommAlgCat.of R A` is `A` by structure eta.
  exact key

/-- Formal smoothness may be tested on all nilpotent ideals. -/
theorem formallySmooth_iff_isNilpotent (α : F ⟶ G) :
    FormallySmooth α ↔ ∀ (A : CommAlgCat.{u} R) (I : Ideal A), IsNilpotent I →
      Function.Surjective (liftingMap α A I) :=
  ⟨fun h ↦ liftingMap_of_isNilpotent (fun f ↦ Function.Surjective f)
    (fun _ _ ↦ liftingMapAlong_comp_surjective)
    (fun π _ ↦ (liftingMapAlong_bijective_of_isIso π).2) h,
    fun h A I hI ↦ h A I ⟨2, hI⟩⟩

/-- Formal unramifiedness may be tested on all nilpotent ideals. -/
theorem formallyUnramified_iff_isNilpotent (α : F ⟶ G) :
    FormallyUnramified α ↔ ∀ (A : CommAlgCat.{u} R) (I : Ideal A), IsNilpotent I →
      Function.Injective (liftingMap α A I) :=
  ⟨fun h ↦ liftingMap_of_isNilpotent (fun f ↦ Function.Injective f)
    (fun _ _ ↦ liftingMapAlong_comp_injective)
    (fun π _ ↦ (liftingMapAlong_bijective_of_isIso π).1) h,
    fun h A I hI ↦ h A I ⟨2, hI⟩⟩

/-- Formal étaleness may be tested on all nilpotent ideals. -/
theorem formallyEtale_iff_isNilpotent (α : F ⟶ G) :
    FormallyEtale α ↔ ∀ (A : CommAlgCat.{u} R) (I : Ideal A), IsNilpotent I →
      Function.Bijective (liftingMap α A I) := by
  rw [formallyEtale_iff, formallySmooth_iff_isNilpotent, formallyUnramified_iff_isNilpotent]
  exact ⟨fun h A I hI ↦ ⟨h.2 A I hI, h.1 A I hI⟩,
    fun h ↦ ⟨fun A I hI ↦ (h A I hI).2, fun A I hI ↦ (h A I hI).1⟩⟩

end Nilpotent

/-- Monomorphisms of presheaves are formally unramified. -/
theorem formallyUnramified_of_mono {F G : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} (α : F ⟶ G)
    [Mono α] : FormallyUnramified α := by
  intro A I _
  refine (liftingMapAlong_injective_iff _ _).2 fun x₁ x₂ _ h ↦ ?_
  exact (mono_iff_injective (α.app (op (op A)))).1 inferInstance h

/-- For an epimorphism `φ : A ⟶ B` of algebras, `h_B ⟶ h_A` is formally unramified. -/
theorem formallyUnramified_yoneda_map_of_epi {A B : CommAlgCat.{u} R} (φ : A ⟶ B) [Epi φ] :
    FormallyUnramified (yoneda.map φ.op) :=
  formallyUnramified_of_mono _

section Affine

variable {A B : CommAlgCat.{u} R}

/-- For `φ : A ⟶ B`, the lifting maps of `h_B ⟶ h_A` are surjective exactly when every
commutative square of algebra maps from `A → B` to `C → C ⧸ I` has a diagonal filler. -/
lemma liftingMap_yoneda_map_surjective_iff (φ : A ⟶ B) (C : CommAlgCat.{u} R) (I : Ideal C) :
    Function.Surjective (liftingMap (yoneda.map φ.op) C I) ↔
      ∀ (f : A ⟶ C) (g : B ⟶ CommAlgCat.of R (C ⧸ I)), f ≫ quotientMk I = φ ≫ g →
        ∃ h : B ⟶ C, φ ≫ h = f ∧ h ≫ quotientMk I = g := by
  refine (liftingMapAlong_surjective_iff _ _).trans ⟨fun H f g hfg ↦ ?_, fun H y z hyz ↦ ?_⟩
  · obtain ⟨x, hx₁, hx₂⟩ := H g.op f.op (Quiver.Hom.unop_inj hfg.symm)
    exact ⟨x.unop, congr_arg Quiver.Hom.unop hx₂, congr_arg Quiver.Hom.unop hx₁⟩
  · obtain ⟨h, h₁, h₂⟩ := H z.unop y.unop (congr_arg Quiver.Hom.unop hyz).symm
    exact ⟨h.op, congr_arg Quiver.Hom.op h₂, congr_arg Quiver.Hom.op h₁⟩

/-- For `φ : A ⟶ B`, the lifting maps of `h_B ⟶ h_A` are injective exactly when two algebra
maps out of `B` agreeing on `A` and modulo `I` are equal. -/
lemma liftingMap_yoneda_map_injective_iff (φ : A ⟶ B) (C : CommAlgCat.{u} R) (I : Ideal C) :
    Function.Injective (liftingMap (yoneda.map φ.op) C I) ↔
      ∀ h₁ h₂ : B ⟶ C, φ ≫ h₁ = φ ≫ h₂ →
        h₁ ≫ quotientMk I = h₂ ≫ quotientMk I → h₁ = h₂ := by
  refine (liftingMapAlong_injective_iff _ _).trans ⟨fun H h₁ h₂ hφ hI ↦ ?_, fun H x₁ x₂ hI hφ ↦ ?_⟩
  · exact Quiver.Hom.op_inj (H h₁.op h₂.op (congr_arg Quiver.Hom.op hI)
      (congr_arg Quiver.Hom.op hφ))
  · exact Quiver.Hom.unop_inj (H x₁.unop x₂.unop (congr_arg Quiver.Hom.unop hφ)
      (congr_arg Quiver.Hom.unop hI))

/-- For `φ : A ⟶ B`, the lifting maps of `h_B ⟶ h_A` are bijective exactly when every
commutative square of algebra maps from `A → B` to `C → C ⧸ I` has a unique diagonal filler. -/
lemma liftingMap_yoneda_map_bijective_iff (φ : A ⟶ B) (C : CommAlgCat.{u} R) (I : Ideal C) :
    Function.Bijective (liftingMap (yoneda.map φ.op) C I) ↔
      ∀ (f : A ⟶ C) (g : B ⟶ CommAlgCat.of R (C ⧸ I)), f ≫ quotientMk I = φ ≫ g →
        ∃! h : B ⟶ C, φ ≫ h = f ∧ h ≫ quotientMk I = g := by
  rw [Function.Bijective, liftingMap_yoneda_map_injective_iff,
    liftingMap_yoneda_map_surjective_iff]
  refine ⟨fun ⟨hinj, hsurj⟩ f g hfg ↦ ?_, fun H ↦ ⟨fun h₁ h₂ hφ hI ↦ ?_, fun f g hfg ↦
    (H f g hfg).exists⟩⟩
  · obtain ⟨h, hf, hg⟩ := hsurj f g hfg
    exact ⟨h, ⟨hf, hg⟩, fun h' hh' ↦ hinj h' h (hh'.1.trans hf.symm) (hh'.2.trans hg.symm)⟩
  · exact (H (φ ≫ h₂) (h₂ ≫ quotientMk I) (Category.assoc _ _ _)).unique ⟨hφ, hI⟩ ⟨rfl, rfl⟩

variable [Algebra A B] [IsScalarTower R A B]

section Tower

variable {C : Type u} [CommRing C] [Algebra R C] [Algebra A C] [IsScalarTower R A C]
  (I : Ideal C) (hI : I ^ 2 = ⊥)

include hI in
/-- If `h_B ⟶ h_A` is formally smooth, then `A`-algebra maps `B → C ⧸ I` lift to `C`, for every
`A`-algebra `C` (over `R`) and square-zero ideal `I`. -/
private lemma comp_surjective_of_formallySmooth
    (H : FormallySmooth (yoneda.map (ofHom (IsScalarTower.toAlgHom R A B)).op)) :
    Function.Surjective ((Ideal.Quotient.mkₐ A I).comp : (B →ₐ[A] C) → B →ₐ[A] C ⧸ I) := by
  intro g
  obtain ⟨h, h₁, h₂⟩ := (liftingMap_yoneda_map_surjective_iff _ (CommAlgCat.of R C) I).1
    (H (CommAlgCat.of R C) I hI) (ofHom (IsScalarTower.toAlgHom R A C))
    (ofHom (g.restrictScalars R)) (by ext a; simp)
  refine ⟨algHomOfComp h h₁, ?_⟩
  ext b
  simpa using congr_arg (fun k ↦ k.hom b) h₂

include hI in
/-- If `h_B ⟶ h_A` is formally unramified, then `A`-algebra maps `B → C` agreeing modulo `I` are
equal, for every `A`-algebra `C` (over `R`) and square-zero ideal `I`. -/
private lemma comp_injective_of_formallyUnramified
    (H : FormallyUnramified (yoneda.map (ofHom (IsScalarTower.toAlgHom R A B)).op)) :
    Function.Injective ((Ideal.Quotient.mkₐ A I).comp : (B →ₐ[A] C) → B →ₐ[A] C ⧸ I) := by
  intro g₁ g₂ e
  have H := (liftingMap_yoneda_map_injective_iff _ (CommAlgCat.of R C) I).1
    (H (CommAlgCat.of R C) I hI) (ofHom (g₁.restrictScalars R)) (ofHom (g₂.restrictScalars R))
    ((ofHom_comp_ofHom_restrictScalars g₁).trans (ofHom_comp_ofHom_restrictScalars g₂).symm)
    (by ext b; simpa using AlgHom.congr_fun e b)
  ext b
  exact congr_arg (fun k ↦ k.hom b) H

end Tower

/-- For an `A`-algebra `B`, the morphism `h_B ⟶ h_A` is formally smooth exactly when `B` is
formally smooth over `A`. -/
theorem formallySmooth_yoneda_map_iff :
    FormallySmooth (yoneda.map (ofHom (IsScalarTower.toAlgHom R A B)).op) ↔
      Algebra.FormallySmooth A B := by
  refine ⟨fun H ↦ Algebra.FormallySmooth.of_comp_surjective fun C _ _ I hI ↦ ?_,
    fun _ C I hI ↦ (liftingMap_yoneda_map_surjective_iff _ C I).2 fun f g hfg ↦ ?_⟩
  · -- Make the `A`-algebra `C` an `R`-algebra through `A`.
    let _ : Algebra R C := ((algebraMap A C).comp (algebraMap R A)).toAlgebra
    have : IsScalarTower R A C := .of_algebraMap_eq fun _ ↦ rfl
    exact comp_surjective_of_formallySmooth I hI H
  · -- Make `C` an `A`-algebra through `f`, and lift as `A`-algebras.
    let _ : Algebra A C := f.hom.toAlgebra
    have : IsScalarTower R A C := .of_algebraMap_eq fun r ↦ (f.hom.commutes r).symm
    have hg : ofHom (IsScalarTower.toAlgHom R A B) ≫ g =
        ofHom (IsScalarTower.toAlgHom R A (C ⧸ I)) := by
      refine hfg.symm.trans ?_
      ext a
      rw [CommAlgCat.hom_comp, hom_quotientMk]
      -- Both sides are the class of `f a`, since `algebraMap A C` was defined to be `f`.
      rfl
    obtain ⟨h, hh⟩ := Algebra.FormallySmooth.comp_surjective A B I hI (algHomOfComp g hg)
    refine ⟨ofHom (h.restrictScalars R), ofHom_comp_ofHom_restrictScalars h, ?_⟩
    ext b
    simpa using (AlgHom.congr_fun hh b).trans (algHomOfComp_apply _ _ b)

/-- For an `A`-algebra `B`, the morphism `h_B ⟶ h_A` is formally unramified exactly when `B`
is formally unramified over `A`. -/
theorem formallyUnramified_yoneda_map_iff :
    FormallyUnramified (yoneda.map (ofHom (IsScalarTower.toAlgHom R A B)).op) ↔
      Algebra.FormallyUnramified A B := by
  refine ⟨fun H ↦ Algebra.FormallyUnramified.iff_comp_injective.2 fun C _ _ I hI ↦ ?_,
    fun _ C I hI ↦ (liftingMap_yoneda_map_injective_iff _ C I).2 fun h₁ h₂ hφ hI' ↦ ?_⟩
  · -- Make the `A`-algebra `C` an `R`-algebra through `A`.
    let _ : Algebra R C := ((algebraMap A C).comp (algebraMap R A)).toAlgebra
    have : IsScalarTower R A C := .of_algebraMap_eq fun _ ↦ rfl
    exact comp_injective_of_formallyUnramified I hI H
  · -- Make `C` an `A`-algebra through `h₁`, and compare as `A`-algebra maps.
    let _ : Algebra A C := (ofHom (IsScalarTower.toAlgHom R A B) ≫ h₁).hom.toAlgebra
    have : IsScalarTower R A C := .of_algebraMap_eq fun r ↦
      ((ofHom (IsScalarTower.toAlgHom R A B) ≫ h₁).hom.commutes r).symm
    -- `algebraMap A C` was defined as the composite `A ⟶ B ⟶ C` through `h₁`.
    have h₁A : ofHom (IsScalarTower.toAlgHom R A B) ≫ h₁ = ofHom (IsScalarTower.toAlgHom R A C) :=
      rfl
    have e : (Ideal.Quotient.mkₐ A I).comp (algHomOfComp h₁ h₁A) =
        (Ideal.Quotient.mkₐ A I).comp (algHomOfComp h₂ (hφ.symm.trans h₁A)) := by
      ext b
      simpa using congr_arg (fun k ↦ k.hom b) hI'
    ext b
    simpa using AlgHom.congr_fun (Algebra.FormallyUnramified.comp_injective I hI e) b

/-- For an `A`-algebra `B`, the morphism `h_B ⟶ h_A` is formally étale exactly when `B` is
formally étale over `A`. -/
theorem formallyEtale_yoneda_map_iff :
    FormallyEtale (yoneda.map (CommAlgCat.ofHom (IsScalarTower.toAlgHom R A B)).op) ↔
      Algebra.FormallyEtale A B := by
  rw [formallyEtale_iff, formallySmooth_yoneda_map_iff, formallyUnramified_yoneda_map_iff,
    Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth, and_comm]

/-- A homomorphism `μ : S → T` of `R`-algebras is formally étale if and only if it has unique
infinitesimal lifts, tested on homomorphisms of `R`-algebras: for every `R`-algebra `C` with a
square-zero ideal `I`, every `g : S → C` and every `f₀ : T → C ⧸ I` that agrees with `g` on `S`
modulo `I`, there is a unique `f : T → C` that restricts to `g` and reduces to `f₀`. -/
theorem _root_.AlgHom.formallyEtale_iff_existsUnique_lift_quotient {S T : Type u} [CommRing S]
    [CommRing T] [Algebra R S] [Algebra R T] (μ : S →ₐ[R] T) :
    μ.toRingHom.FormallyEtale ↔
      ∀ (C : Type u) [CommRing C] [Algebra R C] (I : Ideal C), I ^ 2 = ⊥ →
        ∀ (g : S →ₐ[R] C) (f₀ : T →ₐ[R] C ⧸ I), f₀.comp μ = (Ideal.Quotient.mkₐ R I).comp g →
          ∃! f : T →ₐ[R] C, f.comp μ = g ∧ (Ideal.Quotient.mkₐ R I).comp f = f₀ := by
  algebraize [μ.toRingHom]
  have : IsScalarTower R S T := .of_algebraMap_eq' μ.comp_algebraMap.symm
  -- `μ` is the structure map of the `S`-algebra `T`, by the definition of that algebra.
  refine RingHom.formallyEtale_algebraMap.trans ?_
  refine (formallyEtale_yoneda_map_iff (A := .of R S) (B := .of R T)).symm.trans ?_
  have hφ : ofHom (IsScalarTower.toAlgHom R S T) = ofHom μ := rfl
  rw [hφ, formallyEtale_def]
  simp only [liftingMap_yoneda_map_bijective_iff, CommAlgCat.hom_ext_iff, CommAlgCat.hom_comp,
    hom_quotientMk, CommAlgCat.hom_ofHom]
  -- Both sides now speak of the same algebra maps, on the left through `CommAlgCat.Hom.hom`.
  refine ⟨fun H C _ _ I hI g f₀ h ↦ ?_, fun H C I hI g f₀ h ↦ ?_⟩
  · obtain ⟨f, hf, huniq⟩ := H (.of R C) I hI (ofHom g) (ofHom f₀) h.symm
    exact ⟨f.hom, hf, fun f' hf' ↦ congrArg CommAlgCat.Hom.hom (huniq (ofHom f') hf')⟩
  · obtain ⟨f, hf, huniq⟩ := H C I hI g.hom f₀.hom h.symm
    exact ⟨ofHom f, hf, fun f' hf' ↦ CommAlgCat.hom_ext (huniq f'.hom hf')⟩

end Affine

end Relative

-- From here on `R` itself is a test algebra, so it is in the universe of the test algebras.
variable {R : Type u} [CommRing R]

section Absolute

/-! The absolute forms specialize the relative ones to `A := CommAlgCat.of R R`. This is
definitional: `Algebra.ofId R B` is `IsScalarTower.toAlgHom R R B`, and the `R`-algebra `B` over
`CommAlgCat.of R R` is the `R`-algebra `B`. -/

variable (B : CommAlgCat.{u} R)

/-- The structure morphism `h_B ⟶ h_R` is formally smooth exactly when `B` is formally smooth
over `R`. -/
theorem formallySmooth_yoneda_map_ofId_iff :
    FormallySmooth (yoneda.map (CommAlgCat.ofHom (Algebra.ofId R B)).op) ↔
      Algebra.FormallySmooth R B :=
  formallySmooth_yoneda_map_iff (A := CommAlgCat.of R R)

/-- The structure morphism `h_B ⟶ h_R` is formally unramified exactly when `B` is formally
unramified over `R`. -/
theorem formallyUnramified_yoneda_map_ofId_iff :
    FormallyUnramified (yoneda.map (CommAlgCat.ofHom (Algebra.ofId R B)).op) ↔
      Algebra.FormallyUnramified R B :=
  formallyUnramified_yoneda_map_iff (A := CommAlgCat.of R R)

/-- The structure morphism `h_B ⟶ h_R` is formally étale exactly when `B` is formally étale
over `R`. -/
theorem formallyEtale_yoneda_map_ofId_iff :
    FormallyEtale (yoneda.map (CommAlgCat.ofHom (Algebra.ofId R B)).op) ↔
      Algebra.FormallyEtale R B :=
  formallyEtale_yoneda_map_iff (A := CommAlgCat.of R R)

end Absolute

section Checks

/-- Affine space over `R` is formally smooth: coordinates lift through `A → A ⧸ I`. -/
theorem formallySmooth_yoneda_map_mvPolynomial (σ : Type u) :
    FormallySmooth (yoneda.map (ofHom (Algebra.ofId R (MvPolynomial σ R))).op) :=
  (formallySmooth_yoneda_map_ofId_iff (CommAlgCat.of R (MvPolynomial σ R))).2 inferInstance

/-- The closed embedding `h_{A ⧸ I} ⟶ h_A` is formally unramified. -/
theorem formallyUnramified_yoneda_map_quotientMk {A : CommAlgCat.{u} R} (I : Ideal A) :
    FormallyUnramified (yoneda.map (quotientMk I).op) :=
  formallyUnramified_yoneda_map_of_epi _

/-- `h_{R[ε]} ⟶ h_R` is not formally unramified: the identity of `R[ε]` and the map `ε ↦ 0`
agree modulo the square-zero ideal `(ε)` but differ. -/
theorem not_formallyUnramified_yoneda_map_dualNumber [Nontrivial R] :
    ¬ FormallyUnramified (yoneda.map (CommAlgCat.ofHom (Algebra.ofId R (DualNumber R))).op) := by
  intro H
  have := (liftingMap_yoneda_map_injective_iff _ _ _).1
    (H (CommAlgCat.of R (DualNumber R)) _ (TrivSqZeroExt.kerIdeal_sq R R)) (𝟙 _)
    (CommAlgCat.ofHom ((TrivSqZeroExt.inlAlgHom R R R).comp (TrivSqZeroExt.fstHom R R R)))
    (CommAlgCat.hom_ext (Subsingleton.elim _ _)) (by
      ext
      simp [Ideal.Quotient.eq_zero_iff_mem, TrivSqZeroExt.mem_kerIdeal_iff_inr])
  simpa using congr_arg (fun k ↦ TrivSqZeroExt.snd (k.hom DualNumber.eps)) this

end Checks

end TauCeti.FunctorOfPoints
