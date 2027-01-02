/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import TauCeti.CategoryTheory.Limits.WeakLimits.WeakPushouts

/-!
# Joint weak coequalizers

A joint weak coequalizer of a family of parallel pairs `f j, g j : A j ⟶ B` is a morphism
`q : B ⟶ Q` with `f j ≫ q = g j ≫ q` for all `j` through which every morphism with this property
factors, not necessarily uniquely. This file compares them with weak pushouts: if the `A j` have a
coproduct, and so do two copies of them, a joint weak coequalizer is the corner of a weak pushout
along the codiagonal `∐ A ⨿ ∐ A ⟶ ∐ A`. The coproduct of two copies of `A` is written as one
coproduct over `J × Bool`.

## Main results

* `TauCeti.exists_weakCoequalizer`: if the opposite category has weak pullbacks, every family of
  parallel pairs whose sources have these coproducts has a joint weak coequalizer.
* `TauCeti.isWeakPushout_of_weakCoequalizer`: a joint weak coequalizer is the corner of a weak
  pushout along the codiagonal.
-/

public section

open CategoryTheory Limits

namespace TauCeti

variable {C : Type*} [Category* C] {J : Type*} {A : J → C} {B : C}
  [HasCoproduct fun p : J × Bool ↦ A p.1]

/-- The morphism from two copies of each `A j` to `B` given by a family of parallel pairs
`f j, g j : A j ⟶ B`. -/
private noncomputable abbrev pairsDesc (f g : ∀ j, A j ⟶ B) : (∐ fun p : J × Bool ↦ A p.1) ⟶ B :=
  Sigma.desc fun p ↦ cond p.2 (f p.1) (g p.1)

variable [HasCoproduct A]

/-- Commutative squares on `pairsDesc f g` and the codiagonal of `∐ A`, in terms of `f` and `g`. -/
private lemma pairsDesc_comp_eq_iff (f g : ∀ j, A j ⟶ B) {Z : C} (h : B ⟶ Z) (h' : ∐ A ⟶ Z) :
    pairsDesc f g ≫ h = pairsDesc (Sigma.ι A) (Sigma.ι A) ≫ h' ↔
      ∀ j, f j ≫ h = Sigma.ι A j ≫ h' ∧ g j ≫ h = Sigma.ι A j ≫ h' := by
  refine ⟨fun w j ↦ ⟨?_, ?_⟩, fun w ↦ Sigma.hom_ext _ _ fun
    | (j, true) => by simpa using (w j).1
    | (j, false) => by simpa using (w j).2⟩
  · simpa using Sigma.ι (fun p : J × Bool ↦ A p.1) (j, true) ≫= w
  · simpa using Sigma.ι (fun p : J × Bool ↦ A p.1) (j, false) ≫= w

/-- **Joint weak coequalizers exist.** If `C` has weak pushouts and the coproducts of the `A j` and
of two copies of the `A j`, every family of parallel pairs `f j, g j : A j ⟶ B` has a joint weak
coequalizer `q : B ⟶ Q`: it equalizes all pairs, and every morphism out of `B` which equalizes all
pairs factors through `q`, not necessarily uniquely. It is the weak pushout of the morphism from two
copies of the `A j` to `B` along the codiagonal of `∐ A`. -/
theorem exists_weakCoequalizer [HasWeakPullbacks Cᵒᵖ] (f g : ∀ j, A j ⟶ B) :
    ∃ (Q : C) (q : B ⟶ Q), (∀ j, f j ≫ q = g j ≫ q) ∧
      ∀ ⦃Z : C⦄ (h : B ⟶ Z), (∀ j, f j ≫ h = g j ≫ h) → ∃ d : Q ⟶ Z, q ≫ d = h := by
  obtain ⟨Q, q, r, hQ⟩ := exists_isWeakPushout (pairsDesc f g) (pairsDesc (Sigma.ι A) (Sigma.ι A))
  have hq := (pairsDesc_comp_eq_iff f g q r).1 hQ.w
  refine ⟨Q, q, fun j ↦ (hq j).1.trans (hq j).2.symm, fun Z h hh ↦ ?_⟩
  obtain ⟨d, hd, -⟩ := hQ.exists_desc h (Sigma.desc fun j ↦ f j ≫ h)
    ((pairsDesc_comp_eq_iff f g _ _).2 (by simp [hh]))
  exact ⟨d, hd⟩

/-- **A joint weak coequalizer is the corner of a weak pushout.** If `q : B ⟶ Q` is a joint weak
coequalizer of the family of parallel pairs `f j, g j : A j ⟶ B`, then `Q` is the corner of a weak
pushout of the morphism from two copies of the `A j` to `B`, given by the `f j` and the `g j`, along
the codiagonal of `∐ A`. -/
theorem isWeakPushout_of_weakCoequalizer {Q : C} {f g : ∀ j, A j ⟶ B} {q : B ⟶ Q}
    (hq : ∀ j, f j ≫ q = g j ≫ q)
    (hd : ∀ ⦃Z : C⦄ (h : B ⟶ Z), (∀ j, f j ≫ h = g j ≫ h) → ∃ d : Q ⟶ Z, q ≫ d = h) :
    IsWeakPushout (Sigma.desc fun p : J × Bool ↦ cond p.2 (f p.1) (g p.1))
      (Sigma.desc fun p : J × Bool ↦ cond p.2 (Sigma.ι A p.1) (Sigma.ι A p.1)) q
      (Sigma.desc fun j ↦ f j ≫ q) := by
  refine isWeakPushout_iff.2 ⟨(pairsDesc_comp_eq_iff f g _ _).2 (by simp [hq]), fun Z h h' w ↦ ?_⟩
  have hh := (pairsDesc_comp_eq_iff f g h h').1 w
  obtain ⟨d, rfl⟩ := hd h fun j ↦ (hh j).1.trans (hh j).2.symm
  exact ⟨d, rfl, Sigma.hom_ext _ _ fun j ↦ by simpa using (hh j).1⟩

end TauCeti
