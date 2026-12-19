/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.ObjectProperty.Rejective
import TauCeti.CategoryTheory.ObjectProperty.Approximation.FullSubcategory
import TauCeti.CategoryTheory.ObjectProperty.Equivalence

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
@[to_dual
  /-- An equivalence carrying the two properties into each other transports left rejectivity. -/]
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
@[to_dual isLeftRejective_iff_of_equivalence
  /-- Left rejectivity is invariant under equivalences respecting the properties. -/]
theorem isRightRejective_iff_of_equivalence (P : ObjectProperty C) {R : ObjectProperty D}
    (e : C ≌ D)
    (hPR : ∀ X, P X → R (e.functor.obj X)) (hRP : ∀ Y, R Y → P (e.inverse.obj Y)) :
    P.IsRightRejective ↔ R.IsRightRejective :=
  ⟨fun h ↦ h.of_equivalence e hPR hRP, fun h ↦ h.of_equivalence e.symm hRP hPR⟩

/-- Pullback along an equivalence preserves and reflects right rejectivity of a replete
subcategory. -/
@[to_dual isLeftRejective_inverseImage_iff
  /-- Pullback along an equivalence preserves and reflects left rejectivity of a replete
  subcategory. -/]
theorem isRightRejective_inverseImage_iff (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    (e : D ≌ C) : (P.inverseImage e.functor).IsRightRejective ↔ P.IsRightRejective :=
  (P.inverseImage e.functor).isRightRejective_iff_of_equivalence e (fun _ hX ↦ hX)
    (fun Y ↦ (P.prop_inverseImage_inverse_obj_iff e Y).2)

end Equivalence

/-- In any larger full subcategory, a right rejective subcategory supplies right
approximations that are monic even in the original category. -/
@[to_dual IsLeftRejective.exists_isLeftApproximation_and_epi_of_le
  /-- In any larger full subcategory, a left rejective subcategory supplies left
  approximations that are epic even in the original category. -/]
theorem IsRightRejective.exists_isRightApproximation_and_mono_of_le
    (hP : P.IsRightRejective) (h : P ≤ Q) (M : Q.FullSubcategory) :
    ∃ (X : Q.FullSubcategory) (f : X ⟶ M), (P.inverseImage Q.ι).IsRightApproximation f ∧
      Mono f.hom := by
  obtain ⟨X, f, hf, hm⟩ :=
    (isRightRejective_iff_forall_exists_isRightApproximation_and_mono P).1 hP M.obj
  exact ⟨⟨X, h X hf.prop⟩, homMk f, (isRightApproximation_inverseImage_ι_iff h _).2 hf, hm⟩

/-- Right rejectivity restricts to every intermediate full subcategory. -/
@[to_dual
  /-- Left rejectivity restricts to every intermediate full subcategory. -/]
theorem IsRightRejective.inverseImage_ι (hP : P.IsRightRejective) (h : P ≤ Q) :
    (P.inverseImage Q.ι).IsRightRejective := by
  refine (isRightRejective_iff_forall_exists_isRightApproximation_and_mono _).2 fun M ↦ ?_
  obtain ⟨X, f, hf, hm⟩ := hP.exists_isRightApproximation_and_mono_of_le h M
  exact ⟨X, f, hf, Q.ι.mono_of_mono_map hm⟩

/-- Inside a right rejective subcategory it suffices to test for right approximations
whose underlying maps are monic. -/
@[to_dual IsLeftRejective.isLeftRejective_iff_of_le
  /-- Inside a left rejective subcategory it suffices to test for left approximations
  whose underlying maps are epic. -/]
theorem IsRightRejective.isRightRejective_iff_of_le (hQ : Q.IsRightRejective) (h : P ≤ Q) :
    P.IsRightRejective ↔ ∀ M : Q.FullSubcategory, ∃ (X : Q.FullSubcategory) (f : X ⟶ M),
      (P.inverseImage Q.ι).IsRightApproximation f ∧ Mono f.hom := by
  refine ⟨fun hP ↦ hP.exists_isRightApproximation_and_mono_of_le h, fun ha ↦ ?_⟩
  rw [isRightRejective_iff_forall_exists_isRightApproximation_and_mono] at hQ ⊢
  intro M
  obtain ⟨Y, g, hg, hm⟩ := hQ M
  obtain ⟨X, f, hf, hn⟩ := ha ⟨Y, hg.prop⟩
  have hf' := (isRightApproximation_inverseImage_ι_iff h f).1 hf
  exact ⟨_, f.hom ≫ g, hf'.comp hg h, inferInstance⟩

end CategoryTheory.ObjectProperty
