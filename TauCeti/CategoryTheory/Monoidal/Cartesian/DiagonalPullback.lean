/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Pullbacks of the diagonal against doubled coordinates

In a cartesian monoidal category, the triples `(a, a, b)` and `(c, d, d)` in `X ⊗ (X ⊗ X)`
have a common point exactly when `a = b = c = d`. We express this as a pullback square whose
apex is `X` and whose two maps out of the apex are the diagonal. These squares compute the
composites of the two zigzag spans built from the diagonal span `1 ← X → X ⊗ X` and its
reverse.

## Main results

* `CategoryTheory.CartesianMonoidalCategory.isPullback_diag_diag_snake_left`: the diagonal
  square for `(a, b) ↦ (a, (a, b))` against `(c, d) ↦ (c, (d, d))` is a pullback.
* `CategoryTheory.CartesianMonoidalCategory.isPullback_diag_diag_snake_right`: the same
  square with the two sides exchanged is a pullback.

## References

* C. Heyer and L. Mann, *6-functor formalisms and smooth representations*,
  arXiv:2410.13038 (2024), Proposition 2.4.1.
-/

public section

namespace CategoryTheory.CartesianMonoidalCategory

open MonoidalCategory

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C] (X : C)

/-- The square with apex `X`, both maps out of `X` equal to the diagonal, and bottom maps
`(a, b) ↦ (a, (a, b))` and `(c, d) ↦ (c, (d, d))` is a pullback: a pair of points of `X ⊗ X`
with `(a, a, b) = (c, d, d)` is a diagonal point. -/
theorem isPullback_diag_diag_snake_left :
    IsPullback (lift (𝟙 X) (𝟙 X)) (lift (𝟙 X) (𝟙 X))
      (lift (fst X X) (lift (fst X X) (snd X X)))
      (lift (fst X X) (lift (snd X X) (snd X X))) := by
  refine IsPullback.mk' (by ext <;> simp) ?_ ?_
  · intro T φ φ' h₁ _
    simpa using congrArg (· ≫ fst X X) h₁
  · intro T a b h
    -- compare the three coordinates of the two sides of `h`
    have h1 := congrArg (· ≫ fst X (X ⊗ X)) h
    have h2 := congrArg (· ≫ snd X (X ⊗ X) ≫ fst X X) h
    have h3 := congrArg (· ≫ snd X (X ⊗ X) ≫ snd X X) h
    simp only [Category.assoc, lift_snd_assoc, lift_fst, lift_snd] at h1 h2 h3
    have ha : (a ≫ fst X X) ≫ lift (𝟙 X) (𝟙 X) = a := by
      ext
      · simp
      · simpa using h2.trans h3.symm
    have hb : (a ≫ fst X X) ≫ lift (𝟙 X) (𝟙 X) = b := by
      ext
      · simpa using h1
      · simpa using h2
    exact ⟨a ≫ fst X X, ha, hb⟩

/-- The square of `isPullback_diag_diag_snake_left` with the two sides exchanged, that is
the pullback of `(c, d) ↦ (c, (d, d))` against `(a, b) ↦ (a, (a, b))`. -/
theorem isPullback_diag_diag_snake_right :
    IsPullback (lift (𝟙 X) (𝟙 X)) (lift (𝟙 X) (𝟙 X))
      (lift (fst X X) (lift (snd X X) (snd X X)))
      (lift (fst X X) (lift (fst X X) (snd X X))) :=
  (isPullback_diag_diag_snake_left X).flip

end CategoryTheory.CartesianMonoidalCategory
