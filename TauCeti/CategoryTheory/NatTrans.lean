/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.Category

/-!
# Extending natural transformations along object presentations
-/

public noncomputable section

namespace CategoryTheory

variable {I C A : Type*} [Category* C] [Category* A]
variable {D : I → Type*} [∀ i, Category (D i)]

/-- Extend transformations on an essentially covering family of functors. The mixed
naturality equations for all arrows between presented objects ensure that the extension
has the prescribed components, recorded by its subtype. -/
def NatTrans.extendOfObjectPresentations {P Q : C ⥤ A} (u : ∀ i, D i ⥤ C)
    (σ : ∀ i, u i ⋙ P ⟶ u i ⋙ Q)
    (hObj : ∀ X : C, ∃ i, ∃ V : D i, Nonempty ((u i).obj V ≅ X))
    (mixed : ∀ ⦃i j : I⦄ (V : D i) (W : D j)
      (f : (u i).obj V ⟶ (u j).obj W),
      P.map f ≫ (σ j).app W = (σ i).app V ≫ Q.map f) :
    {μ : P ⟶ Q // ∀ (i : I) (V : D i), μ.app ((u i).obj V) = (σ i).app V} := by
  classical
  choose stage U hU using hObj
  let iso (X : C) := (hU X).some
  let desc : P ⟶ Q :=
    { app X := P.map (iso X).inv ≫ (σ (stage X)).app (U X) ≫ Q.map (iso X).hom
      naturality X Y f := by
        apply (cancel_epi (P.map (iso X).hom)).mp
        apply (cancel_mono (Q.map (iso Y).inv)).mp
        have hx : P.map (iso X).hom ≫ P.map (iso X).inv = 𝟙 _ := by
          rw [← Functor.map_comp, Iso.hom_inv_id, Functor.map_id]
        have hy : Q.map (iso Y).hom ≫ Q.map (iso Y).inv = 𝟙 _ := by
          rw [← Functor.map_comp, Iso.hom_inv_id, Functor.map_id]
        have h := mixed (U X) (U Y) ((iso X).hom ≫ f ≫ (iso Y).inv)
        simp only [Category.assoc, hy]
        conv_rhs => rw [← Category.assoc, hx]
        have hleft : (σ (stage Y)).app (U Y) ≫ 𝟙 (Q.obj ((u (stage Y)).obj (U Y))) =
            (σ (stage Y)).app (U Y) := Category.comp_id _
        rw [hleft]
        have hright := Category.id_comp ((σ (stage X)).app (U X) ≫
          Q.map (iso X).hom ≫ Q.map f ≫ Q.map (iso Y).inv)
        simp only [Functor.map_comp, Category.assoc] at h
        exact h.trans hright.symm }
  refine ⟨desc, fun i V ↦ ?_⟩
  -- Unfold the component of the locally constructed transformation; it has no named equation.
  change P.map (iso ((u i).obj V)).inv ≫ _ ≫ Q.map (iso ((u i).obj V)).hom = _
  rw [← Category.assoc, mixed V _]
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, Functor.map_id]
  exact Category.comp_id _

end CategoryTheory
