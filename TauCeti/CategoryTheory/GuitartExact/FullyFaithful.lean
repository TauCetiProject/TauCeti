/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.GuitartExact.Basic

/-!
# Full faithfulness of the right functor of a Guitart exact square

In a Guitart exact square whose top functor is essentially surjective, the right functor inherits
properties of the left functor. If the left functor is full and the 2-cell is a monomorphism, then
the right functor is full (`CategoryTheory.TwoSquare.GuitartExact.full_right`). If the left functor
is fully faithful, then the right functor is faithful
(`CategoryTheory.TwoSquare.GuitartExact.faithful_right`).

## References

* Bruno Kahn and Georges Maltsiniotis, *Structures de dérivabilité*, Adv. Math. 218 (2008),
  1286–1318.
-/

public section

namespace CategoryTheory

open Category

namespace TwoSquare.GuitartExact

variable {C₁ C₂ C₃ C₄ : Type*} [Category* C₁] [Category* C₂] [Category* C₃] [Category* C₄]
  {T : C₁ ⥤ C₂} {L : C₁ ⥤ C₃} {R : C₂ ⥤ C₄} {B : C₃ ⥤ C₄} (w : TwoSquare T L R B)
  [w.GuitartExact] [T.EssSurj] [L.Full]

include w

/-- In a Guitart exact square whose 2-cell is a monomorphism, the right functor is full if the left
functor is full and the top functor is essentially surjective. -/
theorem full_right [∀ X, Mono (w.app X)] : R.Full where
  map_surjective {X Y} g := by
    let e := T.objObjPreimageIso Y
    obtain ⟨A⟩ : Nonempty (w.StructuredArrowRightwards
      (g ≫ R.map e.inv ≫ w.app (T.objPreimage Y))) := inferInstance
    obtain ⟨Z, a, b, comm, -⟩ := StructuredArrowRightwards.mk_surjective A
    obtain ⟨b, rfl⟩ := L.map_surjective b
    refine ⟨a ≫ T.map b ≫ e.hom, ?_⟩
    have h : R.map (a ≫ T.map b) = g ≫ R.map e.inv := by
      rw [← cancel_mono (w.app _), Category.assoc, ← comm, R.map_comp, Category.assoc]
      simpa only [Functor.comp_map] using congr(R.map a ≫ $(w.naturality b))
    rw [← Category.assoc, R.map_comp, h, Category.assoc, ← R.map_comp, e.inv_hom_id, R.map_id,
      comp_id]

/-- In a Guitart exact square, the right functor is faithful if the left functor is fully faithful
and the top functor is essentially surjective. -/
theorem faithful_right [L.Faithful] : R.Faithful where
  map_injective {X Y} f f' hf := by
    let e := T.objObjPreimageIso Y
    let Y₁ := T.objPreimage Y
    rw [← cancel_mono e.inv]
    let g : R.obj X ⟶ B.obj (L.obj Y₁) := R.map (f ≫ e.inv) ≫ w.app Y₁
    -- A factorization `(Z, a, b)` of `g` determines the morphism `a ≫ T b` from `X` to `T Y₁`,
    -- which is invariant under morphisms of factorizations.
    let F (A : w.StructuredArrowRightwards g) : X ⟶ T.obj Y₁ :=
      A.hom.left ≫ T.map (L.preimage A.right.hom)
    let A := StructuredArrowRightwards.mk w g Y₁ (f ≫ e.inv) (𝟙 _) (by simp [g])
    let A' := StructuredArrowRightwards.mk w g Y₁ (f' ≫ e.inv) (𝟙 _) (by simp [g, hf])
    have h : F A = F A' := constant_of_preserves_morphisms F (fun A₁ A₂ φ ↦ by
      have h₁ : A₁.hom.left ≫ T.map φ.right.left = A₂.hom.left :=
        congr(CommaMorphism.left $(StructuredArrow.w φ))
      have h₂ : φ.right.left ≫ L.preimage A₂.right.hom = L.preimage A₁.right.hom :=
        L.map_injective (by simp)
      simp only [F, ← h₁, ← h₂, Category.assoc, T.map_comp]) A A'
    simpa [F, A, A'] using h

end TwoSquare.GuitartExact

end CategoryTheory
