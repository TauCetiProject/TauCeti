/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.PicardGroupoid
public import TauCeti.CategoryTheory.Sites.Descent.TwoTermComplex.Cocycle

/-!
# The Picard groupoids of sections of `h¹/h⁰`

Let `K` be a presheaf of two-term complexes `E⁰ ⟶ E¹` of abelian groups whose quotient groupoids
form a prestack. The groupoid of sections over `U` of the stack `h¹/h⁰(K)` is
`Stackification.Obj J (Pseudofunctor.quotientGroupoid K) U`. This file adds its objects and
morphisms: the sum of two objects given by sections of `E¹` over two covering families is given by
the sums of these sections over the common refinement, and the label of a sum of morphisms is the
sum of the labels.

Unlike addition on the quotient groupoid `[E¹(U)/E⁰(U)]`, this addition is not strictly associative
or unital, since `(A + B) + D` and `A + (B + D)` are given on different covering families. The
coherence isomorphisms are labelled by the transition sections between local sections of these
families.

## Main declarations

* `TauCeti.Stack.quotientGroupoidStack.monoidalCategory`,
  `TauCeti.Stack.quotientGroupoidStack.symmetricCategory`: addition makes the sections of `h¹/h⁰(K)`
  over `U` a symmetric monoidal category.
* `TauCeti.Stack.quotientGroupoidStack.braiding_self_hom`: the braiding of an object with itself
  is the identity.
* `TauCeti.Stack.quotientGroupoidStack.picardGroupoid`: every object has a negative, so that the
  sections of `h¹/h⁰(K)` over `U` are a strictly commutative Picard groupoid.

## References

* P. Deligne, *La formule de dualité globale*, SGA 4, Exposé XVIII, §1.4.
* K. Behrend and B. Fantechi, *The intrinsic normal cone*, Invent. Math. 128 (1997), §2.
-/

public noncomputable section

universe w v u

open CategoryTheory Limits Opposite Bicategory Pseudofunctor MonoidalCategory

namespace TauCeti.Stack.quotientGroupoidStack

open Stackification

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {K : Cᵒᵖ ⥤ Arrow AddCommGrpCat.{w}} {U V : C} [HasPullbacks C]

section Pair

omit [HasPullbacks C] in
/-- Local sections of two common refinements over the same morphism to `U` have first components
over the same morphism to `U`. -/
lemma comp_fst_comp_eq_of_comp_eq {X Y X' Y' T : C} {f : X ⟶ U} {g : Y ⟶ U}
    {f' : X' ⟶ U} {g' : Y' ⟶ U} [HasPullback f g] [HasPullback f' g']
    {a : T ⟶ pullback f g} {b : T ⟶ pullback f' g'}
    (h : a ≫ pullback.fst f g ≫ f = b ≫ pullback.fst f' g' ≫ f') :
    (a ≫ pullback.fst f g) ≫ f = (b ≫ pullback.fst f' g') ≫ f' := by
  simpa only [Category.assoc] using h

omit [HasPullbacks C] in
/-- Local sections of two common refinements over the same morphism to `U` have second components
over the same morphism to `U`. -/
lemma comp_snd_comp_eq_of_comp_eq {X Y X' Y' T : C} {f : X ⟶ U} {g : Y ⟶ U}
    {f' : X' ⟶ U} {g' : Y' ⟶ U} [HasPullback f g] [HasPullback f' g']
    {a : T ⟶ pullback f g} {b : T ⟶ pullback f' g'}
    (h : a ≫ pullback.fst f g ≫ f = b ≫ pullback.fst f' g' ≫ f') :
    (a ≫ pullback.snd f g) ≫ g = (b ≫ pullback.snd f' g') ≫ g' := by
  simpa only [Category.assoc, ← pullback.condition] using h

variable (A B : Obj.{v} J (quotientGroupoid K) U)

/-- The common refinement of the covering families of two objects of `h¹/h⁰(K)`. -/
abbrev tensorCover (p : A.ι × B.ι) : pullback (A.f p.1) (B.f p.2) ⟶ U :=
  pullback.fst (A.f p.1) (B.f p.2) ≫ A.f p.1

/-- The common refinement of two covering families is a covering family. -/
lemma ofArrows_tensorCover_mem : Sieve.ofArrows _ (tensorCover A B) ∈ J U := by
  refine J.superset_covering ?_ (J.intersection_covering A.mem B.mem)
  rintro T q ⟨hA, hB⟩
  obtain ⟨i, a, ha⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hA
  obtain ⟨j, b, hb⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hB
  exact (Sieve.mem_ofArrows_iff _ _ _).2
    ⟨(i, j), pullback.lift a b (ha.symm.trans hb), by simp [ha]⟩

end Pair

variable (A B D E : Obj.{v} J (quotientGroupoid K) U)

/-- The sum of two objects of `h¹/h⁰(K)`: on the common refinement of their covering families, its
sections are the sums of the sections of `A` and `B`. -/
abbrev tensorObj : Obj.{v} J (quotientGroupoid K) U :=
  ofCocycle (tensorCover A B) (ofArrows_tensorCover_mem A B)
    (fun p ↦ (K.map (pullback.fst (A.f p.1) (B.f p.2)).op).right.hom (sec A p.1) +
      (K.map (pullback.snd (A.f p.1) (B.f p.2)).op).right.hom (sec B p.2))
    (fun _ _ _ a b h ↦ transition A (a ≫ pullback.fst _ _) (b ≫ pullback.fst _ _)
        (comp_fst_comp_eq_of_comp_eq h) +
      transition B (a ≫ pullback.snd _ _) (b ≫ pullback.snd _ _) (comp_snd_comp_eq_of_comp_eq h))
    (fun T p p' a b h ↦ by
      have h₁ := d_transition_add A _ _ (comp_fst_comp_eq_of_comp_eq h)
      have h₂ := d_transition_add B _ _ (comp_snd_comp_eq_of_comp_eq h)
      simp only [map_add, TwoTermComplex.map_right_map_right, ← op_comp, ← h₁, ← h₂]
      abel)
    (fun T p p' a b h T' g ↦ by simp only [map_add, map_transition, Category.assoc])
    (fun T p a ↦ by simp only [transition_self, add_zero])
    (fun T p p' p'' a b b' h h' ↦ by
      rw [add_add_add_comm, transition_add_transition, transition_add_transition])

variable (J K U) in
/-- The zero object of `h¹/h⁰(K)` over `U`: the zero section of `E¹` over `U`. -/
abbrev tensorUnit : Obj.{v} J (quotientGroupoid K) U :=
  ofCocycle (ι := PUnit.{v + 1}) (X := fun _ ↦ U) (fun _ ↦ 𝟙 U)
    (J.superset_covering (S := ⊤) (fun T q _ ↦ (Sieve.mem_ofArrows_iff _ _ _).2
      ⟨PUnit.unit, q, (Category.comp_id q).symm⟩) (J.top_mem U)) (fun _ ↦ 0)
    (fun _ _ _ _ _ _ ↦ 0) (fun _ _ _ _ _ _ ↦ by simp only [map_zero, add_zero])
    (fun _ _ _ _ _ _ _ _ ↦ map_zero _) (fun _ _ _ ↦ rfl) (fun _ _ _ _ _ _ _ _ _ ↦ add_zero _)

/-- The negative of an object of `h¹/h⁰(K)`: its sections are the negatives of those of `A` on the
same covering family. -/
abbrev negObj : Obj.{v} J (quotientGroupoid K) U :=
  ofCocycle A.f A.mem (fun i ↦ -sec A i) (fun _ _ _ a b h ↦ -transition A a b h)
    (fun T i j a b h ↦ by
      rw [map_neg, map_neg, map_neg, ← d_transition_add A a b h]
      abel)
    (fun T i j a b h T' g ↦ by rw [map_neg, map_transition])
    (fun T i a ↦ by rw [transition_self, neg_zero])
    (fun T i j k a b b' h h' ↦ by rw [← neg_add, transition_add_transition])

variable [(quotientGroupoid K).IsPrestack J] {A B D E}

/-- The sum of two morphisms of `h¹/h⁰(K)`, whose labels are the sums of their labels. -/
def tensorHom {A' B' : Obj.{v} J (quotientGroupoid K) U} (φ : A ⟶ A') (ψ : B ⟶ B') :
    tensorObj A B ⟶ tensorObj A' B' :=
  homOfLabel (fun _ _ _ a b h ↦ localLabel φ (a ≫ pullback.fst _ _) (b ≫ pullback.fst _ _)
        (comp_fst_comp_eq_of_comp_eq h) +
      localLabel ψ (a ≫ pullback.snd _ _) (b ≫ pullback.snd _ _) (comp_snd_comp_eq_of_comp_eq h))
    (fun T p p' a b h ↦ by
      have h₁ := d_localLabel_add φ _ _ (comp_fst_comp_eq_of_comp_eq h)
      have h₂ := d_localLabel_add ψ _ _ (comp_snd_comp_eq_of_comp_eq h)
      simp only [sec_ofCocycle, map_add, TwoTermComplex.map_right_map_right, ← op_comp, ← h₁, ← h₂]
      abel)
    (fun T p p' a b h T' g ↦ by simp only [map_add, map_localLabel, Category.assoc])
    (fun T p p' q q' a a' b b' h h' ha hb ↦ by
      simp only [transition_ofCocycle]
      rw [add_add_add_comm, transition_add_localLabel, transition_add_localLabel,
        add_add_add_comm, localLabel_add_transition, localLabel_add_transition])

variable (A B D)

/-- The associativity morphism `(A + B) + D ⟶ A + (B + D)`, labelled by transition sections. -/
def associatorHom : tensorObj (tensorObj A B) D ⟶ tensorObj A (tensorObj B D) :=
  homOfLabel (fun T p p' (a : T ⟶ pullback (tensorCover A B p.1) (D.f p.2))
      (b : T ⟶ pullback (A.f p'.1) (tensorCover B D p'.2)) h ↦
        transition A (a ≫ pullback.fst _ _ ≫ pullback.fst _ _) (b ≫ pullback.fst _ _)
          (by simpa only [Category.assoc, ← pullback.condition] using h) +
        transition B (a ≫ pullback.fst _ _ ≫ pullback.snd _ _)
          (b ≫ pullback.snd _ _ ≫ pullback.fst _ _) (by
            simpa only [Category.assoc, ← pullback.condition] using h) +
        transition D (a ≫ pullback.snd _ _) (b ≫ pullback.snd _ _ ≫ pullback.snd _ _) (by
            simpa only [Category.assoc, ← pullback.condition] using h))
    (fun T p p' a b h ↦ by
      simp only [sec_ofCocycle, map_add, TwoTermComplex.map_right_map_right, ← op_comp]
      rw [← d_transition_add A (a ≫ pullback.fst _ _ ≫ pullback.fst _ _) (b ≫ pullback.fst _ _)
        (by simpa only [Category.assoc, ← pullback.condition] using h),
        ← d_transition_add B (a ≫ pullback.fst _ _ ≫ pullback.snd _ _)
          (b ≫ pullback.snd _ _ ≫ pullback.fst _ _)
          (by simpa only [Category.assoc, ← pullback.condition] using h),
        ← d_transition_add D (a ≫ pullback.snd _ _) (b ≫ pullback.snd _ _ ≫ pullback.snd _ _)
          (by simpa only [Category.assoc, ← pullback.condition] using h)]
      abel)
    (fun T p p' a b h T' g ↦ by simp only [map_add, map_transition, Category.assoc])
    (fun T p p' q q' a a' b b' h h' ha hb ↦ by
      obtain ⟨s₁, h₁⟩ := exists_transition_eq_sub A T
      obtain ⟨s₂, h₂⟩ := exists_transition_eq_sub B T
      obtain ⟨s₃, h₃⟩ := exists_transition_eq_sub D T
      simp only [transition_ofCocycle, Category.assoc, *]
      abel)

/-- The morphism `0 + A ⟶ A` labelled by transition sections of `A`. -/
def leftUnitorHom : tensorObj (tensorUnit J K U) A ⟶ A :=
  homOfLabel (fun T p i (a : T ⟶ pullback (𝟙 U) (A.f p.2)) (b : T ⟶ A.X i) h ↦
      transition A (a ≫ pullback.snd _ _) b
        (by simpa only [Category.assoc, ← pullback.condition] using h))
    (fun T p i a b h ↦ by
      simp only [sec_ofCocycle, map_zero, zero_add, TwoTermComplex.map_right_map_right, ← op_comp]
      exact d_transition_add A _ _ _)
    (fun T p p' a b h T' g ↦ by simp only [map_transition, Category.assoc])
    (fun T p p' q q' a a' b b' h h' ha hb ↦ by
      simp only [transition_ofCocycle, zero_add, transition_add_transition])

/-- The morphism `A + 0 ⟶ A` labelled by transition sections of `A`. -/
def rightUnitorHom : tensorObj A (tensorUnit J K U) ⟶ A :=
  homOfLabel (fun T p i (a : T ⟶ pullback (A.f p.1) (𝟙 U)) (b : T ⟶ A.X i) h ↦
      transition A (a ≫ pullback.fst _ _) b (by simpa only [Category.assoc] using h))
    (fun T p i a b h ↦ by
      simp only [sec_ofCocycle, map_zero, add_zero, TwoTermComplex.map_right_map_right, ← op_comp]
      exact d_transition_add A _ _ _)
    (fun T p p' a b h T' g ↦ by simp only [map_transition, Category.assoc])
    (fun T p p' q q' a a' b b' h h' ha hb ↦ by
      simp only [transition_ofCocycle, add_zero, transition_add_transition])

/-- The commutativity morphism `A + B ⟶ B + A`, labelled by transition sections. -/
private def braidingHom : tensorObj A B ⟶ tensorObj B A :=
  homOfLabel (fun T p p' (a : T ⟶ pullback (A.f p.1) (B.f p.2))
      (b : T ⟶ pullback (B.f p'.1) (A.f p'.2)) h ↦
        transition A (a ≫ pullback.fst _ _) (b ≫ pullback.snd _ _)
          (by simpa only [Category.assoc, ← pullback.condition] using h) +
        transition B (a ≫ pullback.snd _ _) (b ≫ pullback.fst _ _)
          (by simpa only [Category.assoc, ← pullback.condition] using h))
    (fun T p p' a b h ↦ by
      simp only [sec_ofCocycle, map_add, TwoTermComplex.map_right_map_right, ← op_comp]
      rw [← d_transition_add A (a ≫ pullback.fst _ _) (b ≫ pullback.snd _ _)
          (by simpa only [Category.assoc, ← pullback.condition] using h),
        ← d_transition_add B (a ≫ pullback.snd _ _) (b ≫ pullback.fst _ _)
          (by simpa only [Category.assoc, ← pullback.condition] using h)]
      abel)
    (fun T p p' a b h T' g ↦ by simp only [map_add, map_transition, Category.assoc])
    (fun T p p' q q' a a' b b' h h' ha hb ↦ by
      simp only [transition_ofCocycle]
      rw [add_add_add_comm, transition_add_transition, transition_add_transition,
        add_comm (transition B (b ≫ _) _ _), add_add_add_comm, transition_add_transition,
        transition_add_transition])

/-- The morphism `A + (-A) ⟶ 0`, labelled by the transition sections between the two components of a
local section. -/
def tensorNegHom : tensorObj A (negObj A) ⟶ tensorUnit J K U :=
  homOfLabel (fun T p _ (a : T ⟶ pullback (A.f p.1) (A.f p.2)) (_ : T ⟶ U) _ ↦
      transition A (a ≫ pullback.fst _ _) (a ≫ pullback.snd _ _)
        (by simp only [Category.assoc, pullback.condition]))
    (fun T p _ a b _ ↦ by
      simp only [sec_ofCocycle, map_add, map_zero, map_neg, TwoTermComplex.map_right_map_right,
        ← op_comp]
      rw [← d_transition_add A (a ≫ pullback.fst _ _) (a ≫ pullback.snd _ _)
        (by simp only [Category.assoc, pullback.condition])]
      abel)
    (fun T p p' a b _ T' g ↦ by simp only [map_transition, Category.assoc])
    (fun T p p' q q' a a' b b' _ _ ha hb ↦ by
      simp only [transition_ofCocycle, add_zero]
      rw [add_right_comm, transition_add_transition, ← sub_eq_add_neg, sub_eq_iff_eq_add,
        transition_add_transition])

/-- The labels of `A + (-A) ⟶ 0` are the transition sections of `A` between the two components of a
local section. -/
@[simp]
lemma localLabel_tensorNegHom ⦃T : C⦄ ⦃p : A.ι × A.ι⦄ ⦃i : PUnit⦄
    (a : T ⟶ pullback (A.f p.1) (A.f p.2)) (b : T ⟶ U) (h : a ≫ tensorCover A A p = b ≫ 𝟙 U) :
    localLabel (tensorNegHom A) (i := p) (j := i) a b h =
      transition A (a ≫ pullback.fst _ _) (a ≫ pullback.snd _ _)
        (by simp only [Category.assoc, pullback.condition]) :=
  localLabel_homOfLabel (A := tensorObj A (negObj A)) (B := tensorUnit J K U) _ _ _ _ a b h

/-- Addition of objects and morphisms of `h¹/h⁰(K)` over `U`, with the coherence isomorphisms
labelled by transition sections. -/
instance monoidalCategoryStruct : MonoidalCategoryStruct (Obj.{v} J (quotientGroupoid K) U) where
  tensorObj := tensorObj
  tensorHom := tensorHom
  whiskerLeft A _ _ φ := tensorHom (𝟙 A) φ
  whiskerRight φ B := tensorHom φ (𝟙 B)
  tensorUnit := tensorUnit J K U
  associator A B D := asIso (associatorHom A B D)
  leftUnitor A := asIso (leftUnitorHom A)
  rightUnitor A := asIso (rightUnitorHom A)

/-- The covering family of a sum is the common refinement of the covering families. -/
@[simp]
lemma tensorObj_f (p : A.ι × B.ι) :
    (A ⊗ B).f p = pullback.fst (A.f p.1) (B.f p.2) ≫ A.f p.1 := rfl

variable (J K U) in
/-- The covering family of the zero object is the identity. -/
@[simp]
lemma tensorUnit_f (p : PUnit) : (𝟙_ (Obj.{v} J (quotientGroupoid K) U)).f p = 𝟙 U := rfl

/-- The transition sections of a sum are the sums of the transition sections. -/
@[simp]
lemma transition_tensorObj ⦃T : C⦄ ⦃p p' : A.ι × B.ι⦄
    (a : T ⟶ pullback (A.f p.1) (B.f p.2)) (b : T ⟶ pullback (A.f p'.1) (B.f p'.2))
    (h : a ≫ tensorCover A B p = b ≫ tensorCover A B p') :
    transition (A ⊗ B) a b h =
      transition A (a ≫ pullback.fst _ _) (b ≫ pullback.fst _ _) (comp_fst_comp_eq_of_comp_eq h) +
      transition B (a ≫ pullback.snd _ _) (b ≫ pullback.snd _ _)
        (comp_snd_comp_eq_of_comp_eq h) := by
  refine .trans (b := transition (tensorObj A B) a b h) rfl ?_
  simp only [transition_ofCocycle]

/-- The transition sections of the zero object are zero. -/
@[simp]
lemma transition_tensorUnit ⦃T : C⦄ ⦃p p' : PUnit⦄ (a b : T ⟶ U)
    (h : a ≫ 𝟙 U = b ≫ 𝟙 U) :
    transition (𝟙_ (Obj.{v} J (quotientGroupoid K) U)) (i := p) (j := p') a b h = 0 := by
  refine .trans (b := transition (tensorUnit J K U) (i := p) (j := p') a b h) rfl ?_
  simp only [transition_ofCocycle]

/-- The section of `E¹` of a sum over a common refinement is the sum of the sections. -/
@[simp]
lemma sec_tensorObj (p : A.ι × B.ι) :
    sec (A ⊗ B) p = (K.map (pullback.fst (A.f p.1) (B.f p.2)).op).right.hom (sec A p.1) +
      (K.map (pullback.snd (A.f p.1) (B.f p.2)).op).right.hom (sec B p.2) :=
  sec_ofCocycle ..

/-- The section of `E¹` of the zero object is zero. -/
@[simp]
lemma sec_tensorUnit (p : PUnit) : sec (𝟙_ (Obj.{v} J (quotientGroupoid K) U)) p = 0 :=
  sec_ofCocycle ..

section Labels

variable {A B D} {A' B' : Obj.{v} J (quotientGroupoid K) U} ⦃T : C⦄

/-- The labels of a sum of morphisms are the sums of their labels. -/
@[simp]
lemma localLabel_tensorHom (φ : A ⟶ A') (ψ : B ⟶ B') ⦃p : A.ι × B.ι⦄ ⦃p' : A'.ι × B'.ι⦄
    (a : T ⟶ pullback (A.f p.1) (B.f p.2)) (b : T ⟶ pullback (A'.f p'.1) (B'.f p'.2))
    (h : a ≫ tensorCover A B p = b ≫ tensorCover A' B' p') :
    localLabel (φ ⊗ₘ ψ) a b h =
      localLabel φ (a ≫ pullback.fst _ _) (b ≫ pullback.fst _ _) (comp_fst_comp_eq_of_comp_eq h) +
      localLabel ψ (a ≫ pullback.snd _ _) (b ≫ pullback.snd _ _) (comp_snd_comp_eq_of_comp_eq h) :=
  localLabel_homOfLabel (A := tensorObj A B) (B := tensorObj A' B') _ _ _ _ a b h

/-- The labels of `A ◁ ψ` are the sums of transition sections of `A` and labels of `ψ`. -/
@[simp]
lemma localLabel_whiskerLeft (ψ : B ⟶ B') ⦃p : A.ι × B.ι⦄ ⦃p' : A.ι × B'.ι⦄
    (a : T ⟶ pullback (A.f p.1) (B.f p.2)) (b : T ⟶ pullback (A.f p'.1) (B'.f p'.2))
    (h : a ≫ tensorCover A B p = b ≫ tensorCover A B' p') :
    localLabel (A ◁ ψ) a b h =
      transition A (a ≫ pullback.fst _ _) (b ≫ pullback.fst _ _) (comp_fst_comp_eq_of_comp_eq h) +
      localLabel ψ (a ≫ pullback.snd _ _) (b ≫ pullback.snd _ _) (comp_snd_comp_eq_of_comp_eq h) :=
  (localLabel_tensorHom (𝟙 A) ψ a b h).trans (by rw [localLabel_id])

/-- The labels of `φ ▷ B` are the sums of labels of `φ` and transition sections of `B`. -/
@[simp]
lemma localLabel_whiskerRight (φ : A ⟶ A') ⦃p : A.ι × B.ι⦄ ⦃p' : A'.ι × B.ι⦄
    (a : T ⟶ pullback (A.f p.1) (B.f p.2)) (b : T ⟶ pullback (A'.f p'.1) (B.f p'.2))
    (h : a ≫ tensorCover A B p = b ≫ tensorCover A' B p') :
    localLabel (φ ▷ B) a b h =
      localLabel φ (a ≫ pullback.fst _ _) (b ≫ pullback.fst _ _) (comp_fst_comp_eq_of_comp_eq h) +
      transition B (a ≫ pullback.snd _ _) (b ≫ pullback.snd _ _) (comp_snd_comp_eq_of_comp_eq h) :=
  (localLabel_tensorHom φ (𝟙 B) a b h).trans (by rw [localLabel_id])

/-- The labels of the associator are sums of transition sections. -/
@[simp]
lemma localLabel_associator_hom ⦃p : (A.ι × B.ι) × D.ι⦄ ⦃p' : A.ι × B.ι × D.ι⦄
    (a : T ⟶ pullback (tensorCover A B p.1) (D.f p.2))
    (b : T ⟶ pullback (A.f p'.1) (tensorCover B D p'.2))
    (h : a ≫ tensorCover (tensorObj A B) D p = b ≫ tensorCover A (tensorObj B D) p') :
    localLabel (α_ A B D).hom a b h =
      transition A (a ≫ pullback.fst _ _ ≫ pullback.fst _ _) (b ≫ pullback.fst _ _)
          (by simpa only [Category.assoc, ← pullback.condition] using h) +
        transition B (a ≫ pullback.fst _ _ ≫ pullback.snd _ _)
          (b ≫ pullback.snd _ _ ≫ pullback.fst _ _) (by
            simpa only [Category.assoc, ← pullback.condition] using h) +
        transition D (a ≫ pullback.snd _ _) (b ≫ pullback.snd _ _ ≫ pullback.snd _ _) (by
            simpa only [Category.assoc, ← pullback.condition] using h) :=
  localLabel_homOfLabel (A := tensorObj (tensorObj A B) D) (B := tensorObj A (tensorObj B D))
    _ _ _ _ a b h

/-- The labels of the left unitor are transition sections. -/
@[simp]
lemma localLabel_leftUnitor_hom ⦃p : PUnit × A.ι⦄ ⦃i : A.ι⦄
    (a : T ⟶ pullback (𝟙 U) (A.f p.2)) (b : T ⟶ A.X i)
    (h : a ≫ tensorCover (tensorUnit J K U) A p = b ≫ A.f i) :
    localLabel (λ_ A).hom a b h = transition A (a ≫ pullback.snd _ _) b
        (by simpa only [Category.assoc, ← pullback.condition] using h) :=
  localLabel_homOfLabel (A := tensorObj (tensorUnit J K U) A) (B := A) _ _ _ _ a b h

/-- The labels of the right unitor are transition sections. -/
@[simp]
lemma localLabel_rightUnitor_hom ⦃p : A.ι × PUnit⦄ ⦃i : A.ι⦄
    (a : T ⟶ pullback (A.f p.1) (𝟙 U)) (b : T ⟶ A.X i)
    (h : a ≫ tensorCover A (tensorUnit J K U) p = b ≫ A.f i) :
    localLabel (ρ_ A).hom a b h = transition A (a ≫ pullback.fst _ _) b
        (by simpa only [Category.assoc] using h) :=
  localLabel_homOfLabel (A := tensorObj A (tensorUnit J K U)) (B := A) _ _ _ _ a b h

end Labels

/-- The sum of two objects of `h¹/h⁰(K)` and the zero object make the sections of `h¹/h⁰(K)` over
`U` a monoidal category. -/
instance monoidalCategory : MonoidalCategory (Obj.{v} J (quotientGroupoid K) U) :=
  .ofTensorHom
    (id_tensorHom_id := fun A B ↦ hom_ext fun T p p' a b h ↦ by
      rw [localLabel_id, localLabel_tensorHom, localLabel_id, localLabel_id]
      exact (transition_tensorObj _ _ a b h).symm)
    (id_tensorHom := fun _ _ _ _ ↦ rfl)
    (tensorHom_id := fun _ _ ↦ rfl)
    (tensorHom_comp_tensorHom := fun φ φ' ψ ψ' ↦ .symm <| eq_comp_of_localLabel
      fun T p p' p'' a b d h h' ↦ by
        simp only [localLabel_tensorHom]
        rw [localLabel_comp φ ψ _ _ _ (comp_fst_comp_eq_of_comp_eq h)
            (comp_fst_comp_eq_of_comp_eq h'),
          localLabel_comp φ' ψ' _ _ _ (comp_snd_comp_eq_of_comp_eq h)
            (comp_snd_comp_eq_of_comp_eq h'),
          add_add_add_comm])
    (associator_naturality := fun {A B D A' B' D'} φ ψ χ ↦
      hom_ext_of_sieve (J.intersection_covering ((A' ⊗ B') ⊗ D').mem (A ⊗ B ⊗ D).mem)
        fun T _ _ a d h ⟨mb, mc⟩ ↦ by
          obtain ⟨_, b, hb⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mb
          obtain ⟨_, c, hc⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mc
          obtain ⟨s₁, t₁, hs₁, ht₁, h₁⟩ := exists_localLabel_eq_sub φ T
          obtain ⟨s₂, t₂, hs₂, ht₂, h₂⟩ := exists_localLabel_eq_sub ψ T
          obtain ⟨s₃, t₃, hs₃, ht₃, h₃⟩ := exists_localLabel_eq_sub χ T
          rw [localLabel_comp _ _ a b d hb (hb.symm.trans h),
            localLabel_comp _ _ a c d hc (hc.symm.trans h)]
          simp only [localLabel_tensorHom, localLabel_associator_hom, tensorObj_f, tensorCover,
            Category.assoc, *]
          abel)
    (leftUnitor_naturality := fun {A B} φ ↦ hom_ext_of_sieve
      (J.intersection_covering (𝟙_ _ ⊗ B).mem A.mem)
      fun T _ _ a d h ⟨mb, mc⟩ ↦ by
        obtain ⟨_, b, hb⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mb
        obtain ⟨_, c, hc⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mc
        obtain ⟨s, t, hs, ht, hφ⟩ := exists_localLabel_eq_sub φ T
        rw [localLabel_comp _ _ a b d hb (hb.symm.trans h),
          localLabel_comp _ _ a c d hc (hc.symm.trans h)]
        simp only [localLabel_tensorHom, localLabel_id, transition_tensorUnit,
          localLabel_leftUnitor_hom, tensorUnit_f, *]
        abel)
    (rightUnitor_naturality := fun {A B} φ ↦ hom_ext_of_sieve
      (J.intersection_covering (B ⊗ 𝟙_ _).mem A.mem)
      fun T _ _ a d h ⟨mb, mc⟩ ↦ by
        obtain ⟨_, b, hb⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mb
        obtain ⟨_, c, hc⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mc
        obtain ⟨s, t, hs, ht, hφ⟩ := exists_localLabel_eq_sub φ T
        rw [localLabel_comp _ _ a b d hb (hb.symm.trans h),
          localLabel_comp _ _ a c d hc (hc.symm.trans h)]
        simp only [localLabel_tensorHom, localLabel_id, transition_tensorUnit,
          localLabel_rightUnitor_hom, tensorUnit_f, *]
        abel)
    (pentagon := fun A B D E ↦ hom_ext_of_sieve
      (J.intersection_covering
        (J.intersection_covering ((A ⊗ B ⊗ D) ⊗ E).mem (A ⊗ (B ⊗ D) ⊗ E).mem)
        ((A ⊗ B) ⊗ D ⊗ E).mem)
      fun T _ _ a d h ⟨⟨mb, mc⟩, me⟩ ↦ by
        obtain ⟨_, b, hb⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mb
        obtain ⟨_, c, hc⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mc
        obtain ⟨_, e, he⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 me
        obtain ⟨s₁, h₁⟩ := exists_transition_eq_sub A T
        obtain ⟨s₂, h₂⟩ := exists_transition_eq_sub B T
        obtain ⟨s₃, h₃⟩ := exists_transition_eq_sub D T
        obtain ⟨s₄, h₄⟩ := exists_transition_eq_sub E T
        rw [localLabel_comp _ _ a b d hb (hb.symm.trans h),
          localLabel_comp _ _ b c d (hb.symm.trans hc) (hc.symm.trans h),
          localLabel_comp _ _ a e d he (he.symm.trans h)]
        simp only [localLabel_tensorHom, localLabel_associator_hom, localLabel_id,
          transition_tensorObj, tensorObj_f, tensorCover,
          Category.assoc, *]
        abel)
    (triangle := fun A B ↦ hom_ext_of_sieve (A ⊗ 𝟙_ _ ⊗ B).mem
      fun T _ _ a d h mb ↦ by
        obtain ⟨_, b, hb⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mb
        obtain ⟨s₁, h₁⟩ := exists_transition_eq_sub A T
        obtain ⟨s₂, h₂⟩ := exists_transition_eq_sub B T
        rw [localLabel_comp _ _ a b d hb (hb.symm.trans h)]
        simp only [localLabel_tensorHom, localLabel_associator_hom, localLabel_id,
          transition_tensorUnit, localLabel_leftUnitor_hom, localLabel_rightUnitor_hom, tensorObj_f,
          tensorUnit_f, tensorCover, Category.assoc, *]
        abel)

/-- The labels of the inverse associator are sums of transition sections. -/
@[simp]
lemma localLabel_associator_inv {A B D : Obj.{v} J (quotientGroupoid K) U} ⦃T : C⦄
    ⦃p : A.ι × B.ι × D.ι⦄ ⦃p' : (A.ι × B.ι) × D.ι⦄
    (a : T ⟶ pullback (A.f p.1) (tensorCover B D p.2))
    (b : T ⟶ pullback (tensorCover A B p'.1) (D.f p'.2))
    (h : a ≫ tensorCover A (tensorObj B D) p = b ≫ tensorCover (tensorObj A B) D p') :
    localLabel (α_ A B D).inv a b h =
      transition A (a ≫ pullback.fst _ _) (b ≫ pullback.fst _ _ ≫ pullback.fst _ _)
          (by simpa only [Category.assoc, ← pullback.condition] using h) +
        transition B (a ≫ pullback.snd _ _ ≫ pullback.fst _ _)
          (b ≫ pullback.fst _ _ ≫ pullback.snd _ _) (by
            simpa only [Category.assoc, ← pullback.condition] using h) +
        transition D (a ≫ pullback.snd _ _ ≫ pullback.snd _ _) (b ≫ pullback.snd _ _) (by
            simpa only [Category.assoc, ← pullback.condition] using h) := by
  rw [← IsIso.Iso.inv_hom]
  refine (localLabel_inv (α_ A B D).hom a b h).trans ?_
  simp only [localLabel_associator_hom, neg_add, neg_transition]

/-- The labels of the inverse left unitor are transition sections. -/
@[simp]
lemma localLabel_leftUnitor_inv {A : Obj.{v} J (quotientGroupoid K) U} ⦃T : C⦄ ⦃i : A.ι⦄
    ⦃p : PUnit × A.ι⦄ (b : T ⟶ A.X i) (a : T ⟶ pullback (𝟙 U) (A.f p.2))
    (h : b ≫ A.f i = a ≫ tensorCover (tensorUnit J K U) A p) :
    localLabel (λ_ A).inv b a h = transition A b (a ≫ pullback.snd _ _)
        (by simpa only [Category.assoc, ← pullback.condition] using h) := by
  rw [← IsIso.Iso.inv_hom]
  refine (localLabel_inv (λ_ A).hom b a h).trans ?_
  simp only [localLabel_leftUnitor_hom, neg_transition]

/-- The labels of the inverse right unitor are transition sections. -/
@[simp]
lemma localLabel_rightUnitor_inv {A : Obj.{v} J (quotientGroupoid K) U} ⦃T : C⦄ ⦃i : A.ι⦄
    ⦃p : A.ι × PUnit⦄ (b : T ⟶ A.X i) (a : T ⟶ pullback (A.f p.1) (𝟙 U))
    (h : b ≫ A.f i = a ≫ tensorCover A (tensorUnit J K U) p) :
    localLabel (ρ_ A).inv b a h = transition A b (a ≫ pullback.fst _ _)
        (by simpa only [Category.assoc] using h) := by
  rw [← IsIso.Iso.inv_hom]
  refine (localLabel_inv (ρ_ A).hom b a h).trans ?_
  simp only [localLabel_rightUnitor_hom, neg_transition]

private lemma localLabel_braidingHom {A B : Obj.{v} J (quotientGroupoid K) U} ⦃T : C⦄
    ⦃p : A.ι × B.ι⦄ ⦃p' : B.ι × A.ι⦄ (a : T ⟶ pullback (A.f p.1) (B.f p.2))
    (b : T ⟶ pullback (B.f p'.1) (A.f p'.2))
    (h : a ≫ tensorCover A B p = b ≫ tensorCover B A p') :
    localLabel (A := A ⊗ B) (B := B ⊗ A) (braidingHom A B) a b h =
      transition A (a ≫ pullback.fst _ _) (b ≫ pullback.snd _ _)
          (by simpa only [Category.assoc, ← pullback.condition] using h) +
        transition B (a ≫ pullback.snd _ _) (b ≫ pullback.fst _ _)
          (by simpa only [Category.assoc, ← pullback.condition] using h) :=
  localLabel_homOfLabel (A := tensorObj A B) (B := tensorObj B A) _ _ _ _ a b h

/-- The braiding of `h¹/h⁰(K)` over `U` is the commutativity morphism of addition. -/
@[no_expose] instance braidedCategory : BraidedCategory (Obj.{v} J (quotientGroupoid K) U) where
  braiding A B := asIso (X := A ⊗ B) (Y := B ⊗ A) (braidingHom A B)
  braiding_naturality_right A B B' ψ := hom_ext_of_sieve
    (J.intersection_covering (A ⊗ B').mem (B ⊗ A).mem)
    fun T _ _ a d h ⟨mb, mc⟩ ↦ by
      obtain ⟨_, b, hb⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mb
      obtain ⟨_, c, hc⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mc
      obtain ⟨s₁, h₁⟩ := exists_transition_eq_sub A T
      obtain ⟨s₂, t₂, hs₂, ht₂, h₂⟩ := exists_localLabel_eq_sub ψ T
      rw [localLabel_comp _ _ a b d hb (hb.symm.trans h),
        localLabel_comp _ _ a c d hc (hc.symm.trans h)]
      simp only [localLabel_whiskerLeft, localLabel_whiskerRight, asIso_hom,
        localLabel_braidingHom, *]
      abel
  braiding_naturality_left {A A'} φ B := hom_ext_of_sieve
    (J.intersection_covering (A' ⊗ B).mem (B ⊗ A).mem)
    fun T _ _ a d h ⟨mb, mc⟩ ↦ by
      obtain ⟨_, b, hb⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mb
      obtain ⟨_, c, hc⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mc
      obtain ⟨s₁, t₁, hs₁, ht₁, h₁⟩ := exists_localLabel_eq_sub φ T
      obtain ⟨s₂, h₂⟩ := exists_transition_eq_sub B T
      rw [localLabel_comp _ _ a b d hb (hb.symm.trans h),
        localLabel_comp _ _ a c d hc (hc.symm.trans h)]
      simp only [localLabel_whiskerLeft, localLabel_whiskerRight, asIso_hom,
        localLabel_braidingHom, *]
      abel
  hexagon_forward A B D := hom_ext_of_sieve
    (J.intersection_covering (J.intersection_covering (A ⊗ B ⊗ D).mem ((B ⊗ D) ⊗ A).mem)
      (J.intersection_covering ((B ⊗ A) ⊗ D).mem (B ⊗ A ⊗ D).mem))
    fun T _ _ a d h ⟨⟨mb, mc⟩, mb', mc'⟩ ↦ by
      obtain ⟨_, b, hb⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mb
      obtain ⟨_, c, hc⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mc
      obtain ⟨_, b', hb'⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mb'
      obtain ⟨_, c', hc'⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mc'
      obtain ⟨s₁, h₁⟩ := exists_transition_eq_sub A T
      obtain ⟨s₂, h₂⟩ := exists_transition_eq_sub B T
      obtain ⟨s₃, h₃⟩ := exists_transition_eq_sub D T
      rw [localLabel_comp _ _ a b d hb (hb.symm.trans h),
        localLabel_comp _ _ b c d (hb.symm.trans hc) (hc.symm.trans h),
        localLabel_comp _ _ a b' d hb' (hb'.symm.trans h),
        localLabel_comp _ _ b' c' d (hb'.symm.trans hc') (hc'.symm.trans h)]
      simp only [localLabel_whiskerLeft, localLabel_whiskerRight, localLabel_associator_hom,
        asIso_hom, localLabel_braidingHom, transition_tensorObj, tensorObj_f, tensorCover,
        Category.assoc, *]
      abel
  hexagon_reverse A B D := hom_ext_of_sieve
    (J.intersection_covering (J.intersection_covering ((A ⊗ B) ⊗ D).mem (D ⊗ A ⊗ B).mem)
      (J.intersection_covering (A ⊗ D ⊗ B).mem ((A ⊗ D) ⊗ B).mem))
    fun T _ _ a d h ⟨⟨mb, mc⟩, mb', mc'⟩ ↦ by
      obtain ⟨_, b, hb⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mb
      obtain ⟨_, c, hc⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mc
      obtain ⟨_, b', hb'⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mb'
      obtain ⟨_, c', hc'⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mc'
      obtain ⟨s₁, h₁⟩ := exists_transition_eq_sub A T
      obtain ⟨s₂, h₂⟩ := exists_transition_eq_sub B T
      obtain ⟨s₃, h₃⟩ := exists_transition_eq_sub D T
      rw [localLabel_comp _ _ a b d hb (hb.symm.trans h),
        localLabel_comp _ _ b c d (hb.symm.trans hc) (hc.symm.trans h),
        localLabel_comp _ _ a b' d hb' (hb'.symm.trans h),
        localLabel_comp _ _ b' c' d (hb'.symm.trans hc') (hc'.symm.trans h)]
      simp only [localLabel_whiskerLeft, localLabel_whiskerRight, localLabel_associator_inv,
        asIso_hom, localLabel_braidingHom, transition_tensorObj, tensorObj_f, tensorCover,
        Category.assoc, *]
      abel

/-- The labels of the braiding are sums of transition sections. -/
@[simp]
lemma localLabel_braiding_hom {A B : Obj.{v} J (quotientGroupoid K) U} ⦃T : C⦄
    ⦃p : A.ι × B.ι⦄ ⦃p' : B.ι × A.ι⦄ (a : T ⟶ pullback (A.f p.1) (B.f p.2))
    (b : T ⟶ pullback (B.f p'.1) (A.f p'.2))
    (h : a ≫ tensorCover A B p = b ≫ tensorCover B A p') :
    localLabel (β_ A B).hom a b h =
      transition A (a ≫ pullback.fst _ _) (b ≫ pullback.snd _ _)
          (by simpa only [Category.assoc, ← pullback.condition] using h) +
        transition B (a ≫ pullback.snd _ _) (b ≫ pullback.fst _ _)
          (by simpa only [Category.assoc, ← pullback.condition] using h) :=
  localLabel_braidingHom a b h

/-- Addition on the sections of `h¹/h⁰(K)` over `U` is symmetric. -/
instance symmetricCategory : SymmetricCategory (Obj.{v} J (quotientGroupoid K) U) where
  symmetry A B := hom_ext_of_sieve (B ⊗ A).mem
    fun T _ _ a d h mb ↦ by
    obtain ⟨_, b, hb⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mb
    obtain ⟨s₁, h₁⟩ := exists_transition_eq_sub A T
    obtain ⟨s₂, h₂⟩ := exists_transition_eq_sub B T
    rw [localLabel_comp _ _ a b d hb (hb.symm.trans h)]
    simp only [localLabel_braiding_hom, localLabel_id, transition_tensorObj, *]
    abel

/-- The braiding of an object with itself is the identity: addition on the sections of `h¹/h⁰(K)`
over `U` is strictly commutative. -/
@[simp]
lemma braiding_self_hom (A : Obj.{v} J (quotientGroupoid K) U) : (β_ A A).hom = 𝟙 (A ⊗ A) :=
  hom_ext fun T _ _ a b h ↦ by
    obtain ⟨s, hs⟩ := exists_transition_eq_sub A T
    simp only [localLabel_braiding_hom, localLabel_id, transition_tensorObj, hs]
    abel

/-- The sections of `h¹/h⁰(K)` over `U` form a Picard groupoid: `A` is inverted by `negObj A`. -/
instance picardGroupoid : PicardGroupoid (Obj.{v} J (quotientGroupoid K) U) where
  exists_tensor_iso_unit A := ⟨negObj A, ⟨asIso (tensorNegHom A)⟩⟩

end TauCeti.Stack.quotientGroupoidStack

end
