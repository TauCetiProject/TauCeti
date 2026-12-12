/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Data.Fintype.BigOperators

/-!
# Glynn's formulas for the permanent

Expand the product of the signed row sums by choosing a column in each row. A choice
missing column `j` cancels in pairs upon flipping sign `j`. When the sign at `j` is fixed,
flip every *other* sign instead. Both operations negate just one of the paired factors
`ε(δ i) ε(δ (f i))`, namely the one indexed by `j`. This works even in characteristic two.

Thus only permutations survive, each contributing once per sign vector. The formulas
`Matrix.two_pow_mul_permanent_eq_sum` and
`Matrix.two_pow_mul_permanent_eq_sum_filter` use all sign vectors and those with one
specified positive sign, respectively.

## References

* U. Chabaud, A. Deshpande and S. Mehraban, *Quantum-inspired permanent identities*,
  §5.1, equations (33)–(34).
-/

public section

namespace Matrix

open Finset

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- Flip one bit, or its complement set of bits when `b` is true. -/
private def flipSigns (j : n) (b : Bool) (δ : n → Bool) (i : n) : Bool :=
  if i = j then (if b then δ i else !δ i) else (if b then !δ i else δ i)

/-- A function missing `j` has zero total coefficient on a collection of signs preserved by
flipping either `j` alone or all the other coordinates. -/
private theorem sum_signs_eq_zero (s : Finset (n → Bool)) (f : n → n) (j : n)
    (hj : ∀ i, f i ≠ j) (b : Bool) (hs : ∀ δ ∈ s, flipSigns j b δ ∈ s) :
    ∑ δ ∈ s, ∏ i, (if δ i then 1 else -1 : R) * (if δ (f i) then 1 else -1) = 0 := by
  let w (δ : n → Bool) (i : n) :=
    (if δ i then 1 else -1 : R) * (if δ (f i) then 1 else -1)
  refine sum_involution (fun δ _ => flipSigns j b δ) ?_ ?_ hs ?_
  · intro δ _
    change (∏ i, w δ i) + (∏ i, w (flipSigns j b δ) i) = 0
    have he : ∀ i ∈ univ.erase j, w (flipSigns j b δ) i = w δ i := by
      intro i hi
      cases b <;> cases hx : δ i <;> cases hy : δ (f i) <;>
        simp [w, flipSigns, (mem_erase.mp hi).1, hj, hx, hy]
    have hneg : w (flipSigns j b δ) j = -w δ j := by
      cases b <;> cases hx : δ j <;> cases hy : δ (f j) <;> simp [w, flipSigns, hj, hx, hy]
    rw [← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase _ (w (flipSigns j b δ)) (mem_univ j),
      prod_congr rfl he, hneg, neg_mul, add_neg_cancel]
  · intro δ _ _ h
    cases b
    · simpa [flipSigns] using congrFun h j
    · simpa [flipSigns, hj] using congrFun h (f j)
  · intro δ _
    funext i
    cases b <;> by_cases h : i = j <;> simp [flipSigns, h]

/-- If for every index one of the two flips preserves the set of signs, exactly the
permutations contribute to the sum. -/
private theorem card_mul_permanent_eq_sum (A : Matrix n n R) (s : Finset (n → Bool))
    (hs : ∀ j, ∃ b, ∀ δ ∈ s, flipSigns j b δ ∈ s) :
    (#s : R) * A.permanent = ∑ δ ∈ s,
      (∏ i, (if δ i then 1 else -1 : R)) * ∏ i, ∑ j, (if δ j then 1 else -1 : R) * A i j := by
  classical
  let w (δ : n → Bool) (f : n → n) :=
    ∏ i, (if δ i then 1 else -1 : R) * (if δ (f i) then 1 else -1)
  have expand (δ : n → Bool) :
      (∏ i, (if δ i then 1 else -1 : R)) * (∏ i, ∑ j, (if δ j then 1 else -1 : R) * A i j) =
        ∑ f : n → n, w δ f * ∏ i, A i (f i) := by
    rw [Fintype.prod_sum, mul_sum]
    exact sum_congr rfl fun f _ => by simp only [w, prod_mul_distrib, mul_assoc]
  rw [sum_congr rfl fun δ _ => expand δ, sum_comm, ← permanent_transpose, permanent, mul_sum]
  refine Fintype.sum_of_injective (fun σ : Equiv.Perm n => (σ : n → n))
    Equiv.coe_fn_injective _ _ ?_ ?_
  · intro f hf
    have h : ¬ Function.Surjective f := fun h =>
      hf ⟨Equiv.ofBijective f (Finite.surjective_iff_bijective.mp h), rfl⟩
    obtain ⟨j, hj⟩ := not_forall.mp h
    obtain ⟨b, hb⟩ := hs j
    rw [← sum_mul, show ∑ δ ∈ s, w δ f = 0 from
      sum_signs_eq_zero s f j (fun i hi => hj ⟨i, hi⟩) b hb, zero_mul]
  · intro σ
    have hw (δ : n → Bool) : w δ σ = 1 := by
      unfold w
      rw [prod_mul_distrib, Equiv.prod_comp σ (fun i => if δ i then (1 : R) else -1),
        ← prod_mul_distrib]
      exact prod_eq_one fun i _ => by split <;> simp
    simp [hw, nsmul_eq_mul]

/-- **Glynn's formula** over all sign vectors. This includes the empty matrix. -/
theorem two_pow_mul_permanent_eq_sum (A : Matrix n n R) :
    2 ^ Fintype.card n * A.permanent = ∑ δ : n → Bool,
      (∏ i, (if δ i then 1 else -1 : R)) * ∏ i, ∑ j, (if δ j then 1 else -1 : R) * A i j := by
  simpa using card_mul_permanent_eq_sum A univ (fun _ => ⟨false, fun _ _ => mem_univ _⟩)

/-- **Glynn's formula** with one sign fixed to be positive. No cancellation of `2` is required. -/
theorem two_pow_mul_permanent_eq_sum_filter (A : Matrix n n R) (k : n) :
    2 ^ (Fintype.card n - 1) * A.permanent = ∑ δ : n → Bool with δ k = true,
      (∏ i, (if δ i then 1 else -1 : R)) * ∏ i, ∑ j, (if δ j then 1 else -1 : R) * A i j := by
  have hc : #{δ : n → Bool | δ k = true} = 2 ^ (Fintype.card n - 1) := by
    simpa only [Fintype.piFinset_univ, card_univ, Fintype.card_bool] using
      Fintype.card_filter_piFinset_const_eq_of_mem univ k (mem_univ true)
  rw [← show (#{δ : n → Bool | δ k = true} : R) = 2 ^ (Fintype.card n - 1) by simp [hc]]
  refine card_mul_permanent_eq_sum A _ fun j => ⟨decide (k = j), fun δ hδ => ?_⟩
  by_cases h : k = j
  · subst j
    simpa [flipSigns] using hδ
  · simpa [flipSigns, h] using hδ

end Matrix
