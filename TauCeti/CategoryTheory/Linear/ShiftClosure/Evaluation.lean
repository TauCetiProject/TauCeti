/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.ShiftClosure.Basic
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Evaluating formal internal shifts

In an internally graded linear category, a representation of `X{a}` is an object equipped
with an isomorphism to `X` of degree `-a`, whose inverse has degree `a`. These isomorphisms
live in the category of all morphisms, rather than its degree-zero subcategory.

Chosen representations evaluate the formal shift closure in the degree-zero category.
Conjugating a morphism of degree `a-b` by the two representing isomorphisms makes it have
degree zero. This gives a linear equivalence on hom spaces and a category equivalence
with the degree-zero category, whose inverse is the inclusion at shift zero.
Changing the chosen representations gives a canonical natural isomorphism, satisfying the
identity and cocycle laws. A degree-preserving functor into a category with represented
shifts therefore extends to the formal shift closure.

The construction restricts Mathlib’s `CategoryTheory.Linear.homCongr` using
`LinearEquiv.ofSubmodules`. Comparisons of choices use
`CategoryTheory.Adjunction.leftAdjointUniq`.

The sign convention is `(M{a})_d = M_(d-a)`, with unsigned composition throughout.
-/

public section

namespace TauCeti.HomGrading

open CategoryTheory

universe v u w

variable {k : Type w} [CommRing k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  (G : HomGrading k C)

/-- A representation of an internal shift. The comparison lowers degree by `a`, and its
inverse raises degree by `a`; neither map is required to have degree zero. -/
structure ShiftRepresentation (X : C) (a : ℤ) where
  /-- The object representing `X{a}`. -/
  obj : C
  /-- The comparison in the category of all morphisms. -/
  iso : obj ≅ X
  /-- The comparison removes the shift. -/
  hom_mem : iso.hom ∈ (G.hom obj X).piece (-a)

namespace ShiftRepresentation

variable {G}

/-- The inverse comparison inserts the shift and has degree equal to that shift. -/
theorem inv_mem {X : C} {a : ℤ} (s : G.ShiftRepresentation X a) :
    s.iso.inv ∈ (G.hom X s.obj).piece a :=
  G.inv_mem_of_hom_mem s.iso s.hom_mem

variable (S : ∀ X a, G.ShiftRepresentation X a)

/-- Conjugation by shift comparisons identifies the prescribed homogeneous piece with
degree-zero maps between the representing objects. -/
def homEquiv (X Y : GradedShiftClosure G) :
    (X ⟶ Y) ≃ₗ[k]
      ((⟨(S X.obj X.shift).obj⟩ : G.DegreeZero) ⟶ ⟨(S Y.obj Y.shift).obj⟩) :=
  (CategoryTheory.Linear.homCongr k (S X.obj X.shift).iso.symm
    (S Y.obj Y.shift).iso.symm).ofSubmodules
      ((G.hom X.obj Y.obj).piece (X.shift - Y.shift))
      ((G.hom (S X.obj X.shift).obj (S Y.obj Y.shift).obj).piece 0) (by
      apply le_antisymm
      · rintro _ ⟨f, hf, rfl⟩
        simp only [LinearEquiv.coe_toLinearMap, CategoryTheory.Linear.homCongr_apply,
          Iso.symm_inv, Iso.symm_hom, Category.assoc]
        exact G.comp_mem_of_eq (S X.obj X.shift).hom_mem
          (G.comp_mem hf (S Y.obj Y.shift).inv_mem) (by omega)
      · intro f hf
        refine ⟨(S X.obj X.shift).iso.inv ≫ f ≫ (S Y.obj Y.shift).iso.hom, ?_, ?_⟩
        · exact G.comp_mem_of_eq (S X.obj X.shift).inv_mem
            (G.comp_mem hf (S Y.obj Y.shift).hom_mem) (by omega)
        · simp [CategoryTheory.Linear.homCongr_apply, Category.assoc])

/-- Evaluation of a homogeneous morphism is conjugation by the representing isomorphisms. -/
@[simp] theorem homEquiv_apply_val (X Y : GradedShiftClosure G) (f : X ⟶ Y) :
    (homEquiv S X Y f).val =
      (S X.obj X.shift).iso.hom ≫ f.val ≫ (S Y.obj Y.shift).iso.inv := by
  rw [homEquiv, LinearEquiv.ofSubmodules_apply, CategoryTheory.Linear.homCongr_apply]
  simp only [Iso.symm_inv, Iso.symm_hom, Category.assoc]

/-- The inverse conjugation recovers the original homogeneous morphism. -/
@[simp] theorem homEquiv_symm_apply_val (X Y : GradedShiftClosure G)
    (f : (⟨(S X.obj X.shift).obj⟩ : G.DegreeZero) ⟶ ⟨(S Y.obj Y.shift).obj⟩) :
    ((homEquiv S X Y).symm f).val =
      (S X.obj X.shift).iso.inv ≫ f.val ≫ (S Y.obj Y.shift).iso.hom := by
  rw [homEquiv, LinearEquiv.ofSubmodules_symm_apply,
    CategoryTheory.Linear.homCongr_symm_apply]
  simp only [Iso.symm_hom, Iso.symm_inv]

/-- Evaluate each formal shift at its chosen representation. The object map computes so
that morphism types expose their representing objects. -/
@[expose, implicit_reducible]
def evaluation : GradedShiftClosure G ⥤ G.DegreeZero where
  obj X := ⟨(S X.obj X.shift).obj⟩
  map {X Y} := homEquiv S X Y
  map_id X := Subtype.ext (by simp)
  map_comp f g := Subtype.ext (by simp [Category.assoc])

@[simp] theorem evaluation_obj (X : GradedShiftClosure G) :
    (evaluation S).obj X = ⟨(S X.obj X.shift).obj⟩ := (rfl)

@[simp] theorem evaluation_map_val {X Y : GradedShiftClosure G} (f : X ⟶ Y) :
    ((evaluation S).map f).val =
      (S X.obj X.shift).iso.hom ≫ f.val ≫ (S Y.obj Y.shift).iso.inv := by
  exact homEquiv_apply_val S X Y f

instance : (evaluation S).Additive where
  map_add := by intros; exact (homEquiv S _ _).map_add _ _

instance : (evaluation S).Linear k where
  map_smul f c := (homEquiv S _ _).map_smul c f

instance : (evaluation S).Faithful where
  map_injective h := (homEquiv S _ _).injective h

instance : (evaluation S).Full where
  map_surjective := (homEquiv S _ _).surjective

/-- Evaluation on the original degree-zero category recovers the identity, including when
the chosen representation of shift zero is not literally the original object. -/
def inclusionEvaluationIso : GradedShiftClosure.inclusion G ⋙ evaluation S ≅ 𝟭 G.DegreeZero :=
  NatIso.ofComponents (fun X ↦
    ({ hom := ⟨(S X.obj 0).iso.hom, by simpa using (S X.obj 0).hom_mem⟩
       inv := ⟨(S X.obj 0).iso.inv, (S X.obj 0).inv_mem⟩
       hom_inv_id := Subtype.ext (S X.obj 0).iso.hom_inv_id
       inv_hom_id := Subtype.ext (S X.obj 0).iso.inv_hom_id } :
      (⟨(S X.obj 0).obj⟩ : G.DegreeZero) ≅ X))
    (fun f ↦ Subtype.ext (by simp [Category.assoc, GradedShiftClosure.inclusion]))

@[simp] theorem inclusionEvaluationIso_hom_app_val (X : G.DegreeZero) :
    ((inclusionEvaluationIso S).hom.app X).val = (S X.obj 0).iso.hom := (rfl)

@[simp] theorem inclusionEvaluationIso_inv_app_val (X : G.DegreeZero) :
    ((inclusionEvaluationIso S).inv.app X).val = (S X.obj 0).iso.inv := (rfl)

/-- Each formal shift is isomorphic to the zero shift of its representing object. -/
def evaluationInclusionIso :
    𝟭 (GradedShiftClosure G) ≅ evaluation S ⋙ GradedShiftClosure.inclusion G :=
  NatIso.ofComponents (fun X ↦
    (GradedShiftClosure.isoMk G (S X.obj X.shift).iso.symm
      (by simpa using (S X.obj X.shift).inv_mem)
      (by simpa using (S X.obj X.shift).hom_mem) :
        X ≅ (⟨(S X.obj X.shift).obj, 0⟩ : GradedShiftClosure G)))
    (fun f ↦ Subtype.ext (by simp [GradedShiftClosure.inclusion]))

@[simp] theorem evaluationInclusionIso_hom_app_val (X : GradedShiftClosure G) :
    ((evaluationInclusionIso S).hom.app X).val = (S X.obj X.shift).iso.inv := by
  simp [evaluationInclusionIso]

@[simp] theorem evaluationInclusionIso_inv_app_val (X : GradedShiftClosure G) :
    ((evaluationInclusionIso S).inv.app X).val = (S X.obj X.shift).iso.hom := by
  simp [evaluationInclusionIso]

/-- Represented shifts identify the formal shift closure with the degree-zero category.
The inverse is the original inclusion at shift zero. -/
def equivalence : GradedShiftClosure G ≌ G.DegreeZero where
  functor := evaluation S
  inverse := GradedShiftClosure.inclusion G
  unitIso := evaluationInclusionIso S
  counitIso := inclusionEvaluationIso S
  functor_unitIso_comp X := Subtype.ext (by simp [GradedShiftClosure.inclusion])

/-- The forward functor of the represented-shift equivalence is evaluation. -/
@[simp] theorem equivalence_functor : (equivalence S).functor = evaluation S := (rfl)

/-- The inverse of the represented-shift equivalence includes objects at shift zero. -/
@[simp] theorem equivalence_inverse :
    (equivalence S).inverse = GradedShiftClosure.inclusion G := (rfl)

variable (T U : ∀ X a, G.ShiftRepresentation X a)

/-- Evaluation is independent of its chosen representing objects up to the canonical
comparison through the underlying object. -/
def evaluationIso : evaluation S ≅ evaluation T :=
  Adjunction.leftAdjointUniq (equivalence S).toAdjunction (equivalence T).toAdjunction

@[simp] theorem evaluationIso_hom_app_val (X : GradedShiftClosure G) :
    ((evaluationIso S T).hom.app X).val =
      (S X.obj X.shift).iso.hom ≫ (T X.obj X.shift).iso.inv := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app
    (equivalence S).toAdjunction (equivalence T).toAdjunction X
  have hv := congrArg Subtype.val h
  simpa [evaluationIso, equivalence, GradedShiftClosure.inclusion, Category.assoc] using
    congrArg (fun f ↦ (S X.obj X.shift).iso.hom ≫ f) hv

@[simp] theorem evaluationIso_inv_app_val (X : GradedShiftClosure G) :
    ((evaluationIso S T).inv.app X).val =
      (T X.obj X.shift).iso.hom ≫ (S X.obj X.shift).iso.inv := by
  exact evaluationIso_hom_app_val T S X

/-- Comparing a choice with itself is the identity. -/
@[simp] theorem evaluationIso_refl : evaluationIso S S = Iso.refl (evaluation S) := by
  apply Iso.ext
  exact Adjunction.leftAdjointUniq_refl _

/-- Comparisons between three choices satisfy the cocycle law. -/
@[simp] theorem evaluationIso_trans :
    evaluationIso S T ≪≫ evaluationIso T U = evaluationIso S U := by
  apply Iso.ext
  exact Adjunction.leftAdjointUniq_trans _ _ _

end ShiftRepresentation
end TauCeti.HomGrading
