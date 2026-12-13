/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Adj
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Changing the adjunction boundaries of a mate

A conjugate pair between specified adjunctions changes the left-adjoint boundary of a
square and the corresponding right-adjoint boundary of its mate. The equation between two
left-adjoint squares holds exactly when the conjugate equation holds between their mates.
For isomorphisms of specified adjunctions this gives an explicit change-of-boundary formula
in both directions of the mate correspondence. It applies, in particular, to the unitors,
associators and path comparisons in the bicategory of adjunctions, including their specified
units and counits.

The proofs reuse Yuma Mizuno and Joël Riou's mixed square/conjugate pasting theorems in
`Mathlib.CategoryTheory.Bicategory.Adjunction.Mate`, and Riou's conjugate pairs and their
component isomorphisms in `Mathlib.CategoryTheory.Bicategory.Adjunction.Adj`.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Example 3.10.
-/

public section

universe w v u

namespace CategoryTheory.Bicategory.Adj

variable {B : Type u} [Bicategory.{w, v} B] {a b c d : Adj B}
  {F F' : a ⟶ b} {G G' : c ⟶ d} {S : a.obj ⟶ c.obj} {T : b.obj ⟶ d.obj}

/-- A square commutes with changes of its two specified adjunctions exactly when its mate
commutes with the conjugate changes. No invertibility of the changes is required. -/
theorem Hom₂.mateEquiv_eq_iff (φ : Hom₂ F F') (ψ : Hom₂ G G')
    (α : S ≫ G.l ⟶ F.l ≫ T) (β : S ≫ G'.l ⟶ F'.l ≫ T) :
    α ≫ φ.τl ▷ T = S ◁ ψ.τl ≫ β ↔
      φ.τr ▷ S ≫ mateEquiv F.adj G.adj α =
        mateEquiv F'.adj G'.adj β ≫ T ◁ ψ.τr := by
  have hφ := conjugateEquiv_mateEquiv_vcomp F'.adj F.adj G.adj φ.τl α
  have hψ := mateEquiv_conjugateEquiv_vcomp F'.adj G'.adj G.adj β ψ.τl
  simp only [leftAdjointConjugateSquare.vcomp, rightAdjointConjugateSquare.vcomp,
    leftAdjointSquareConjugate.vcomp, rightAdjointSquareConjugate.vcomp,
    Hom₂.conjugateEquiv_τl] at hφ hψ
  rw [← hφ, ← hψ, Equiv.apply_eq_iff_eq]

end CategoryTheory.Bicategory.Adj

namespace CategoryTheory.Iso

open Bicategory Bicategory.Adj

variable {B : Type u} [Bicategory.{w, v} B] {a b c d : Adj B}
  {F F' : a ⟶ b} {G G' : c ⟶ d} {S : a.obj ⟶ c.obj} {T : b.obj ⟶ d.obj}

/-- Changing both specified adjunctions through isomorphisms commutes with taking mates.
The right-adjoint components reverse the boundary directions. -/
theorem mateEquiv_lIso (e : F ≅ F') (f : G ≅ G') (α : S ≫ G.l ⟶ F.l ≫ T) :
    mateEquiv F'.adj G'.adj
        (S ◁ (lIso f).inv ≫ α ≫ (lIso e).hom ▷ T) =
      (rIso e).inv ▷ S ≫ mateEquiv F.adj G.adj α ≫ T ◁ (rIso f).hom := by
  have hl : f.hom.τl ≫ f.inv.τl = 𝟙 G.l := (lIso f).hom_inv_id
  have hr : f.inv.τr ≫ f.hom.τr = 𝟙 G.r := (rIso f).hom_inv_id
  have h := (e.hom.mateEquiv_eq_iff f.hom α
    (S ◁ (lIso f).inv ≫ α ≫ (lIso e).hom ▷ T)).mp (by
      simp only [lIso_inv, lIso_hom, ← Category.assoc, ← whiskerLeft_comp, hl,
        whiskerLeft_id, Category.id_comp])
  apply (cancel_mono (T ◁ (rIso f).inv)).mp
  simpa only [lIso_inv, lIso_hom, rIso_inv, rIso_hom, Category.assoc,
    ← whiskerLeft_comp, hr, whiskerLeft_id, Category.comp_id] using h.symm

/-- The inverse mate correspondence obeys the same change-of-adjunction formula. -/
theorem mateEquiv_symm_rIso (e : F ≅ F') (f : G ≅ G') (β : F.r ≫ S ⟶ T ≫ G.r) :
    (mateEquiv F'.adj G'.adj).symm
        ((rIso e).inv ▷ S ≫ β ≫ T ◁ (rIso f).hom) =
      S ◁ (lIso f).inv ≫ (mateEquiv F.adj G.adj).symm β ≫ (lIso e).hom ▷ T := by
  apply (mateEquiv F'.adj G'.adj).injective
  rw [Equiv.apply_symm_apply, mateEquiv_lIso, Equiv.apply_symm_apply]

end CategoryTheory.Iso
