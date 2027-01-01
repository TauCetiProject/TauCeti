/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ExactSequence
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.CategoryTheory.Abelian.Refinements

/-!
# Exactness of composable arrows built term by term, and under exact functors

Mathlib's `CategoryTheory.ComposableArrows.mkOfObjOfMapSucc obj mapSucc` is the sequence of
composable arrows with objects `obj i` and arrows `mapSucc i`. It is exact as soon as consecutive
arrows compose to zero and the short complexes they form are exact
(`CategoryTheory.ComposableArrows.exact_mkOfObjOfMapSucc`). This is the form in which sequences
built term by term, for instance by splicing, are shown to be exact.

Exact sequences are also carried to exact sequences by functors preserving homology
(`CategoryTheory.ComposableArrows.Exact.map`), the composable-arrows form of Mathlib's
`CategoryTheory.ShortComplex.Exact.map`.

A composable pair whose middle object is zero is exact
(`CategoryTheory.ComposableArrows.exact_mk₂_of_isZero`). A composable pair is exact exactly when the
opposite pair is (`CategoryTheory.ComposableArrows.exact_mk₂_op_iff`). In an abelian category
exactness of a pair can be checked on generalized elements of the middle object, which are lifted
after passing to an epimorphism onto their source
(`CategoryTheory.ComposableArrows.exact_mk₂_iff_exact_up_to_refinements`).

## Main results

* `CategoryTheory.ComposableArrows.exact_mkOfObjOfMapSucc`: exactness of `mkOfObjOfMapSucc` from
  that of its consecutive short complexes.
* `CategoryTheory.ComposableArrows.Exact.map`: a functor preserving zero morphisms and homology
  carries exact sequences to exact sequences.
* `CategoryTheory.ComposableArrows.exact_mk₂_of_isZero`: a composable pair with zero middle object
  is exact.
* `CategoryTheory.ComposableArrows.exact_mk₂_op_iff`,
  `CategoryTheory.ComposableArrows.exact_mk₂_unop_iff`: exactness of a composable pair and of its
  opposite.
* `CategoryTheory.ComposableArrows.exact_mk₂_iff_exact_up_to_refinements`: exactness of a composable
  pair in an abelian category by generalized elements.
-/

public section

namespace CategoryTheory.ComposableArrows

open Limits

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {m : ℕ} (obj : Fin (m + 1) → C)
  (mapSucc : ∀ i : Fin m, obj i.castSucc ⟶ obj i.succ)

/-- The composable arrows `mkOfObjOfMapSucc obj mapSucc` are exact as soon as consecutive
`mapSucc` compose to zero and form exact short complexes. -/
theorem exact_mkOfObjOfMapSucc
    (w : ∀ (i : ℕ) (hi : i + 2 ≤ m), mapSucc ⟨i, by omega⟩ ≫ mapSucc ⟨i + 1, by omega⟩ = 0)
    (h : ∀ (i : ℕ) (hi : i + 2 ≤ m), (ShortComplex.mk _ _ (w i hi)).Exact) :
    (mkOfObjOfMapSucc obj mapSucc).Exact where
  zero i hi := by
    rw [mkOfObjOfMapSucc_map_succ obj mapSucc i (by omega),
      mkOfObjOfMapSucc_map_succ obj mapSucc (i + 1) (by omega)]
    exact w i hi
  exact i hi := by
    refine ShortComplex.exact_of_iso ?_ (h i hi)
    exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [mkOfObjOfMapSucc_map_succ obj mapSucc i (by omega)])
      (by simp [mkOfObjOfMapSucc_map_succ obj mapSucc (i + 1) (by omega)])

/-- **Exact functors preserve exact sequences.** A functor preserving zero morphisms and homology
carries an exact sequence of composable arrows to an exact sequence. -/
theorem Exact.map {D : Type*} [Category* D] [HasZeroMorphisms D] {n : ℕ}
    {S : ComposableArrows C n} (hS : S.Exact) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [F.PreservesHomology] : ((F.mapComposableArrows n).obj S).Exact where
  zero i hi := by
    simpa only [Functor.mapComposableArrows_obj_map, Functor.map_comp, F.map_zero] using
      congrArg F.map (hS.zero i hi)
  exact i hi := (hS.exact i hi).map F

/-- A composable pair whose middle object is zero is exact. -/
lemma exact_mk₂_of_isZero {X₀ X₁ X₂ : C} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) (h : IsZero X₁) :
    (mk₂ f g).Exact :=
  exact₂_mk _ (by simp [h.eq_of_src g 0]) (ShortComplex.exact_of_isZero_X₂ _ h)

/-- The opposite of a composable pair is exact exactly when the pair is. -/
@[simp]
lemma exact_mk₂_op_iff {X₀ X₁ X₂ : C} {f : X₀ ⟶ X₁} {g : X₁ ⟶ X₂} :
    (mk₂ g.op f.op).Exact ↔ (mk₂ f g).Exact :=
  ⟨fun h ↦ (h.exact 0).unop.exact_toComposableArrows,
    fun h ↦ (h.exact 0).op.exact_toComposableArrows⟩

/-- A composable pair in the opposite category is exact exactly when the pair it comes from is. -/
@[simp]
lemma exact_mk₂_unop_iff {X₀ X₁ X₂ : Cᵒᵖ} {f : X₀ ⟶ X₁} {g : X₁ ⟶ X₂} :
    (mk₂ g.unop f.unop).Exact ↔ (mk₂ f g).Exact :=
  (exact_mk₂_op_iff (f := g.unop) (g := f.unop)).symm

/-- In an abelian category a composable pair `X₀ ⟶ X₁ ⟶ X₂` is exact exactly when its composite is
zero and every `t : W ⟶ X₁` with `t ≫ g = 0` lifts to `X₀` after composition with an epimorphism
onto `W`. This is `CategoryTheory.ShortComplex.exact_iff_exact_up_to_refinements` for composable
arrows. -/
lemma exact_mk₂_iff_exact_up_to_refinements {A : Type*} [Category* A] [Abelian A] {X₀ X₁ X₂ : A}
    {f : X₀ ⟶ X₁} {g : X₁ ⟶ X₂} :
    (mk₂ f g).Exact ↔ f ≫ g = 0 ∧ ∀ ⦃W : A⦄ (t : W ⟶ X₁), t ≫ g = 0 →
      ∃ (W' : A) (π : W' ⟶ W) (_ : Epi π) (s : W' ⟶ X₀), π ≫ t = s ≫ f := by
  refine ⟨fun h ↦ ⟨h.toIsComplex.zero 0, fun W t ht ↦ ?_⟩, fun ⟨w, h⟩ ↦ exact₂_mk _ w ?_⟩
  · exact (h.exact 0).exact_up_to_refinements t ht
  · exact (ShortComplex.exact_iff_exact_up_to_refinements _).2 h

end CategoryTheory.ComposableArrows
