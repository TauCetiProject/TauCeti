/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# Factorizations of maps between finite chains

A factorization of every morphism in `C` into an `E₂`-map followed by an `E₁`-map
extends to natural transformations between finite chains in `C`, with both conditions
imposed objectwise. The choices of factorizations in `C` need not be functorial.

Having factored the transformation on the tail through a chain `H`, we factor the
induced morphism from `F₀` to the pullback of `H₁ ⟶ G₁` along `G₀ ⟶ G₁`. The two
projections give the missing arrows `H₀ ⟶ H₁` and `H₀ ⟶ G₀`.
-/

public section

universe u v

namespace CategoryTheory.MorphismProperty

open Limits ComposableArrows

variable {C : Type u} [Category.{v} C] [HasPullbacks C]
  {E₁ E₂ : MorphismProperty C} [E₁.IsStableUnderBaseChange]

/-- A factorization into two classes of morphisms lifts to finite chains when
the second class is admissible. -/
theorem exists_factorization_composableArrows
    (h₁ : ∀ ⦃X Y Z : C⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₁ p → (E₁ (q ≫ p) ↔ E₁ q))
    (hfac : ∀ ⦃U V : C⦄ (g : U ⟶ V),
      ∃ (Z : C) (q : U ⟶ Z) (p : Z ⟶ V), E₂ q ∧ E₁ p ∧ q ≫ p = g)
    {n : ℕ} {F G : ComposableArrows C n} (η : F ⟶ G) :
    ∃ (H : ComposableArrows C n) (q : F ⟶ H) (p : H ⟶ G),
      E₂.functorCategory (Fin (n + 1)) q ∧ E₁.functorCategory (Fin (n + 1)) p ∧ q ≫ p = η := by
  induction n with
  | zero =>
    obtain ⟨M, a, b, ha, hb, w⟩ := hfac (η.app 0)
    refine ⟨mk₀ M, homMk₀ a, homMk₀ b, ?_, ?_, hom_ext₀ w⟩
    · intro i
      fin_cases i
      exact ha
    · intro i
      fin_cases i
      exact hb
  | succ n ih =>
    obtain ⟨H, q, p, hq, hp, eq⟩ := ih (δ₀Functor.map η)
    let f : F.obj 0 ⟶ (δ₀Functor.obj F).obj 0 := F.map' 0 1
    let g : G.obj 0 ⟶ (δ₀Functor.obj G).obj 0 := G.map' 0 1
    have w : η.app 0 ≫ g = (f ≫ q.app 0) ≫ p.app 0 := by
      rw [Category.assoc, ← NatTrans.comp_app, eq]
      exact (naturality' η 0 1).symm
    obtain ⟨M, a, b, ha, hb, e⟩ := hfac (pullback.lift _ _ w)
    let t := b ≫ pullback.snd g (p.app 0)
    let p₀ := b ≫ pullback.fst g (p.app 0)
    have wa : a ≫ t = f ≫ q.app 0 := by
      rw [← Category.assoc, e, pullback.lift_snd]
    have wb : t ≫ p.app 0 = p₀ ≫ g := by
      simp only [t, p₀, Category.assoc, pullback.condition]
    refine ⟨H.precomp t, homMkSucc a q wa.symm, homMkSucc p₀ p wb, ?_, ?_, ?_⟩
    · rintro ⟨_ | i, hi⟩
      · exact ha
      · exact hq ⟨i, Nat.lt_of_succ_lt_succ hi⟩
    · rintro ⟨_ | i, hi⟩
      · exact (h₁ _ _ (pullback_fst g (p.app 0) (hp 0))).mpr hb
      · exact hp ⟨i, Nat.lt_of_succ_lt_succ hi⟩
    · apply hom_ext_succ
      · change a ≫ b ≫ pullback.fst g (p.app 0) = η.app 0
        rw [← Category.assoc, e, pullback.lift_fst]
      · exact eq

end CategoryTheory.MorphismProperty
