/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.CategoryTheory.Preadditive.Basic
public import TauCeti.CategoryTheory.Endomorphism.Power.Basic

/-!
# Powers of an endomorphism with a diagonal and a superdiagonal part

Let `T` be an endomorphism of an object `Y` of a preadditive category, and let `i a : X a ⟶ Y` be
morphisms indexed by integers. Suppose that `T` restricts on `X a` to a diagonal part
`L a : X a ⟶ X a` and a part `H a : X a ⟶ X (a + 1)` of degree one. The powers of `T` then have a
diagonal part `(L a)ⁿ` and a part of degree one equal to `∑ (L a)ᵏ ≫ H a ≫ (L (a + 1))ˡ`, summed
over `k + l + 1 = n`. All other parts have degree at least two.

An example is the total complex of a double complex, with an endomorphism that preserves the total
degree and raises the first degree by at most one.

## Main results

* `CategoryTheory.End.comp_pow_asHom_comp_of_forall_lt`: the diagonal part of a power.
* `CategoryTheory.End.comp_pow_asHom_comp_of_forall_add_one_lt`: the diagonal part and the part of
  degree one of a power.

## References

* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), Lemma 3.4.2.
-/

public section

open Finset

namespace CategoryTheory.End

variable {C : Type*} [Category* C] [Preadditive C] {X : ℤ → C} {Y Z : C} {i : ∀ a, X a ⟶ Y}
  {T : End Y} {L : ∀ a, End (X a)} {H : ∀ a, X a ⟶ X (a + 1)}

/-- Let `T` have diagonal part `L` and superdiagonal part `H`. If `q` vanishes on `X b` for `a < b`,
then `T ^ n` followed by `q` is given on `X a` by `L a ^ n`. -/
theorem comp_pow_asHom_comp_of_forall_lt
    (hT : ∀ a, i a ≫ T.asHom = (L a).asHom ≫ i a + H a ≫ i (a + 1)) {a : ℤ} {q : Y ⟶ Z}
    (hq : ∀ b, a < b → i b ≫ q = 0) (n : ℕ) :
    i a ≫ (T ^ n).asHom ≫ q = (L a ^ n).asHom ≫ i a ≫ q := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have h : i (a + 1) ≫ (T ^ n).asHom ≫ q = 0 := by
      rw [ih fun b hb ↦ hq b (by lia), hq _ (by lia), Limits.comp_zero]
    rw [pow_succ_asHom, pow_succ_asHom, Category.assoc, reassoc_of% hT a, Preadditive.add_comp,
      Category.assoc, Category.assoc, Category.assoc, ih hq, h, Limits.comp_zero, add_zero]

/-- Let `T` have diagonal part `L` and superdiagonal part `H`. If `q` vanishes on `X b` for
`a + 1 < b`, then `T ^ n` followed by `q` is given on `X a` by `L a ^ n` and by the sum over
`k < n` of the composites of `L a ^ k`, `H a` and `L (a + 1) ^ (n - 1 - k)`. -/
theorem comp_pow_asHom_comp_of_forall_add_one_lt
    (hT : ∀ a, i a ≫ T.asHom = (L a).asHom ≫ i a + H a ≫ i (a + 1)) {a : ℤ} {q : Y ⟶ Z}
    (hq : ∀ b, a + 1 < b → i b ≫ q = 0) (n : ℕ) :
    i a ≫ (T ^ n).asHom ≫ q = (L a ^ n).asHom ≫ i a ≫ q +
      (∑ k ∈ range n, (L a ^ k).asHom ≫ H a ≫ (L (a + 1) ^ (n - 1 - k)).asHom) ≫ i (a + 1) ≫ q := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsum : ∑ k ∈ range (n + 1), (L a ^ k).asHom ≫ H a ≫ (L (a + 1) ^ (n + 1 - 1 - k)).asHom =
        (L a).asHom ≫ (∑ k ∈ range n, (L a ^ k).asHom ≫ H a ≫ (L (a + 1) ^ (n - 1 - k)).asHom) +
          H a ≫ (L (a + 1) ^ n).asHom := by
      rw [sum_range_succ', Preadditive.comp_sum]
      congr 1
      · refine sum_congr rfl fun k _ ↦ ?_
        rw [pow_succ_asHom, Category.assoc, show n + 1 - 1 - (k + 1) = n - 1 - k by lia]
      · simp
    rw [pow_succ_asHom, pow_succ_asHom, Category.assoc, reassoc_of% hT a, Preadditive.add_comp,
      Category.assoc, Category.assoc, Category.assoc, ih, comp_pow_asHom_comp_of_forall_lt hT hq,
      hsum]
    simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, add_assoc]

end CategoryTheory.End
