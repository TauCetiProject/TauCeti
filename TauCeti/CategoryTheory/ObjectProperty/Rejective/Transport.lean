/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.ObjectProperty.Rejective
import Mathlib.CategoryTheory.Functor.EpiMono
import TauCeti.CategoryTheory.ObjectProperty.Approximation.FullSubcategory

/-!
# Transport and restriction of rejective subcategories

Rejectivity is invariant under equivalences. For nested full subcategories `P ≤ Q`, ambient
rejectivity of `P` implies rejectivity inside `Q`. Conversely, if `Q` is right rejective, it
suffices to find right approximations by `P` inside `Q` whose underlying maps are monic in the
ambient category. This extra condition on the maps matters when the inclusion of `Q` need
not preserve monomorphisms. The left-handed statements use epimorphisms.

We use the approximation criterion of M. Tsukamoto, *Strongly quasi-hereditary algebras and
rejective subcategories*, Proposition 3.12.
-/

public section

namespace CategoryTheory.ObjectProperty

variable {C D : Type*} [Category* C] [Category* D] {P Q : ObjectProperty C}

section Equivalence

variable {R : ObjectProperty D}

/-- An equivalence carrying the two properties into each other transports right rejectivity. -/
theorem IsRightRejective.of_equivalence (hP : P.IsRightRejective) (e : C ≌ D)
    (hPR : ∀ X, P X → R (e.functor.obj X)) (hRP : ∀ Y, R Y → P (e.inverse.obj Y)) :
    R.IsRightRejective := by
  rw [isRightRejective_iff_forall_exists_isRightApproximation_and_mono] at hP ⊢
  intro M
  obtain ⟨X, f, hf, hm⟩ := hP (e.inverse.obj M)
  refine ⟨_, e.functor.map f ≫ e.counit.app M, IsRightApproximation.mk (hPR X hf.prop) ?_,
    inferInstance⟩
  intro Y hY g
  obtain ⟨k, hk⟩ := hf.factors (hRP Y hY) (e.inverse.map g)
  refine ⟨e.counitInv.app Y ≫ e.functor.map k, ?_⟩
  rw [Category.assoc, ← Functor.map_comp_assoc, hk]
  simp

/-- Right rejectivity is invariant under equivalences respecting the properties. -/
theorem isRightRejective_iff_of_equivalence (e : C ≌ D)
    (hPR : ∀ X, P X → R (e.functor.obj X)) (hRP : ∀ Y, R Y → P (e.inverse.obj Y)) :
    P.IsRightRejective ↔ R.IsRightRejective :=
  ⟨fun h ↦ h.of_equivalence e hPR hRP, fun h ↦ h.of_equivalence e.symm hRP hPR⟩

/-- Left rejectivity is invariant under equivalences respecting the properties. -/
theorem isLeftRejective_iff_of_equivalence (e : C ≌ D)
    (hPR : ∀ X, P X → R (e.functor.obj X)) (hRP : ∀ Y, R Y → P (e.inverse.obj Y)) :
    P.IsLeftRejective ↔ R.IsLeftRejective := by
  rw [← isRightRejective_op_iff, ← isRightRejective_op_iff R]
  exact isRightRejective_iff_of_equivalence e.op (fun X ↦ hPR X.unop) (fun Y ↦ hRP Y.unop)

end Equivalence

/-- The whole category is right rejective. -/
@[simp]
theorem isRightRejective_top : (⊤ : ObjectProperty C).IsRightRejective :=
  (isRightRejective_iff_forall_exists_isRightApproximation_and_mono _).2 fun M ↦
    ⟨M, 𝟙 M, isRightApproximation_id (by simp), inferInstance⟩

/-- The whole category is left rejective. -/
@[simp]
theorem isLeftRejective_top : (⊤ : ObjectProperty C).IsLeftRejective :=
  (isLeftRejective_iff_forall_exists_isLeftApproximation_and_epi _).2 fun M ↦
    ⟨M, 𝟙 M, isLeftApproximation_id (by simp), inferInstance⟩

/-- In any larger full subcategory, a right rejective subcategory supplies right
approximations that are monic even in the original category. -/
theorem IsRightRejective.exists_rightApproximation_of_le (hP : P.IsRightRejective) (h : P ≤ Q)
    (M : Q.FullSubcategory) :
    ∃ (X : Q.FullSubcategory) (f : X ⟶ M), (P.inverseImage Q.ι).IsRightApproximation f ∧
      Mono f.hom := by
  obtain ⟨X, f, hf, hm⟩ :=
    (isRightRejective_iff_forall_exists_isRightApproximation_and_mono P).1 hP M.obj
  exact ⟨⟨X, h X hf.prop⟩, homMk f, (isRightApproximation_inverseImage_ι_iff h _).2 hf, hm⟩

/-- In any larger full subcategory, a left rejective subcategory supplies left
approximations that are epic even in the original category. -/
theorem IsLeftRejective.exists_leftApproximation_of_le (hP : P.IsLeftRejective) (h : P ≤ Q)
    (M : Q.FullSubcategory) :
    ∃ (X : Q.FullSubcategory) (f : M ⟶ X), (P.inverseImage Q.ι).IsLeftApproximation f ∧
      Epi f.hom := by
  obtain ⟨X, f, hf, he⟩ :=
    (isLeftRejective_iff_forall_exists_isLeftApproximation_and_epi P).1 hP M.obj
  exact ⟨⟨X, h X hf.prop⟩, homMk f, (isLeftApproximation_inverseImage_ι_iff h _).2 hf, he⟩

/-- Right rejectivity restricts to every intermediate full subcategory. -/
theorem IsRightRejective.inverseImage_ι (hP : P.IsRightRejective) (h : P ≤ Q) :
    (P.inverseImage Q.ι).IsRightRejective := by
  refine (isRightRejective_iff_forall_exists_isRightApproximation_and_mono _).2 fun M ↦ ?_
  obtain ⟨X, f, hf, hm⟩ := hP.exists_rightApproximation_of_le h M
  exact ⟨X, f, hf, Q.ι.mono_of_mono_map hm⟩

/-- Left rejectivity restricts to every intermediate full subcategory. -/
theorem IsLeftRejective.inverseImage_ι (hP : P.IsLeftRejective) (h : P ≤ Q) :
    (P.inverseImage Q.ι).IsLeftRejective := by
  refine (isLeftRejective_iff_forall_exists_isLeftApproximation_and_epi _).2 fun M ↦ ?_
  obtain ⟨X, f, hf, he⟩ := hP.exists_leftApproximation_of_le h M
  exact ⟨X, f, hf, Q.ι.epi_of_epi_map he⟩

/-- Inside a right rejective subcategory it suffices to test for right approximations
whose underlying maps are monic. -/
theorem IsRightRejective.iff_of_le (hQ : Q.IsRightRejective) (h : P ≤ Q) :
    P.IsRightRejective ↔ ∀ M : Q.FullSubcategory, ∃ (X : Q.FullSubcategory) (f : X ⟶ M),
      (P.inverseImage Q.ι).IsRightApproximation f ∧ Mono f.hom := by
  refine ⟨fun hP ↦ hP.exists_rightApproximation_of_le h, fun ha ↦ ?_⟩
  rw [isRightRejective_iff_forall_exists_isRightApproximation_and_mono] at hQ ⊢
  intro M
  obtain ⟨Y, g, hg, hm⟩ := hQ M
  obtain ⟨X, f, hf, hn⟩ := ha ⟨Y, hg.prop⟩
  have hf' := (isRightApproximation_inverseImage_ι_iff h f).1 hf
  exact ⟨_, f.hom ≫ g, hf'.comp hg h, inferInstance⟩

/-- Inside a left rejective subcategory it suffices to test for left approximations
whose underlying maps are epic. -/
theorem IsLeftRejective.iff_of_le (hQ : Q.IsLeftRejective) (h : P ≤ Q) :
    P.IsLeftRejective ↔ ∀ M : Q.FullSubcategory, ∃ (X : Q.FullSubcategory) (f : M ⟶ X),
      (P.inverseImage Q.ι).IsLeftApproximation f ∧ Epi f.hom := by
  refine ⟨fun hP ↦ hP.exists_leftApproximation_of_le h, fun ha ↦ ?_⟩
  rw [isLeftRejective_iff_forall_exists_isLeftApproximation_and_epi] at hQ ⊢
  intro M
  obtain ⟨Y, g, hg, he⟩ := hQ M
  obtain ⟨X, f, hf, hd⟩ := ha ⟨Y, hg.prop⟩
  have hf' := (isLeftApproximation_inverseImage_ι_iff h f).1 hf
  exact ⟨_, g ≫ f.hom, hf'.comp hg h, inferInstance⟩

end CategoryTheory.ObjectProperty
