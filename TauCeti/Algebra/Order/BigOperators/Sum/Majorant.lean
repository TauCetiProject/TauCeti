/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Finite sums bounded through majorants

`Finset.sum_le_mul_sum_of_forall_exists_le_mul` bounds a finite sum in an ordered ring, each
term of which is dominated by a product `m x * b a`, using a uniform bound on the partial sums of
the majorant `m`. `Fintype.sum_ite_le_of_injective` bounds a sum along an injective family of
points satisfying a predicate by a bound on its sums over finite sets of such points.
`Fintype.le_ite_mul_sum_of_exists_le_mul` bounds a value dominated by `m * X a` for some index
`a` by `m * ∑ a, X a`, or by `0` when `m < 0`.
`Finset.sum_sum_mul_add_le_of_sum_le` is a Schur-type bound: if every row sum and every column sum
of `K` is at most `δ`, then `∑ t u, K t u * (g t + h u) ≤ δ * (∑ t, g t + ∑ u, h u)` for
nonnegative `g` and `h`. These are the counting steps of the large-sieve tower estimates.
-/

public section

/-- If every term `g x`, `x ∈ S`, is at most `m x * b a` for some index `a`, and every
partial sum of `m` over a subset of `S` is at most `δ`, then `∑ x ∈ S, g x ≤ δ * ∑ a, b a`.
The terms `g x` may have any sign: those with `m x < 0` are nonpositive and are dropped. -/
theorem Finset.sum_le_mul_sum_of_forall_exists_le_mul {A B R : Type*} [Fintype B]
    [Semiring R] [LinearOrder R] [IsOrderedRing R] (S : Finset A)
    (g m : A → R) (b : B → R) (δ : R) (hb : ∀ a, 0 ≤ b a)
    (h : ∀ x ∈ S, ∃ a, g x ≤ m x * b a)
    (hδ : ∀ T ⊆ S, ∑ x ∈ T, m x ≤ δ) :
    ∑ x ∈ S, g x ≤ δ * ∑ a, b a := by
  classical
  let T := S.filter (fun x => 0 ≤ m x)
  have ht : T ⊆ S := Finset.filter_subset _ _
  calc
    _ ≤ ∑ x ∈ T, g x := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun x => 0 ≤ m x)]
      refine add_le_of_nonpos_right (Finset.sum_nonpos fun x hx => ?_)
      obtain ⟨hxS, hm⟩ := Finset.mem_filter.mp hx
      obtain ⟨a, ha⟩ := h x hxS
      exact ha.trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hm) (hb a))
    _ ≤ ∑ x ∈ T, m x * ∑ a, b a := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨a, ha⟩ := h x (ht hx)
      exact ha.trans (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun a _ => hb a) (Finset.mem_univ a))
        (Finset.mem_filter.mp hx).2)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hδ T ht) (Finset.sum_nonneg fun a _ => hb a)

/-- If `x ≤ m * X a` for some index `a`, with `X ≥ 0`, then `x` is at most `m * ∑ a, X a` when
`0 ≤ m`, and at most `0` otherwise. -/
theorem Fintype.le_ite_mul_sum_of_exists_le_mul {ι R : Type*} [Fintype ι] [Semiring R]
    [LinearOrder R] [IsOrderedRing R] {x m : R} {X : ι → R} (hX : ∀ a, 0 ≤ X a)
    (h : ∃ a, x ≤ m * X a) :
    x ≤ (if 0 ≤ m then m else 0) * ∑ a, X a := by
  obtain ⟨a, ha⟩ := h
  refine ha.trans ?_
  split_ifs with hm
  · exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun b _ => hX b) (Finset.mem_univ a)) hm
  · rw [zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hm) (hX a)

/-- The values of `m` at the points `d a` satisfying `p`, for injective `d`, sum to at most any
bound on the sums of `m` over finite sets of points satisfying `p`. -/
theorem Fintype.sum_ite_le_of_injective {A X M : Type*} [Fintype A]
    [AddCommMonoid M] [LE M] (d : A → X) (hd : Function.Injective d)
    (p : X → Prop) [DecidablePred p] (m : X → M) (B : M)
    (hB : ∀ S : Finset X, (∀ x ∈ S, p x) → ∑ x ∈ S, m x ≤ B) :
    (∑ a, if p (d a) then m (d a) else 0) ≤ B := by
  classical
  let T := Finset.univ.filter (fun a => p (d a))
  have hT : ∀ x ∈ T.image d, p x := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp ha).2
  rw [← Finset.sum_filter, ← Finset.sum_image hd.injOn]
  exact hB (T.image d) hT

/-- **Schur-type bound.** If every row sum and every column sum of `K` is at most `δ`, then for
nonnegative `g` and `h`, `∑ t ∈ s, ∑ u ∈ s', K t u * (g t + h u)` is at most
`δ * (∑ t ∈ s, g t + ∑ u ∈ s', h u)`. -/
theorem Finset.sum_sum_mul_add_le_of_sum_le {A B R : Type*} [Semiring R] [PartialOrder R]
    [IsOrderedRing R] (s : Finset A) (s' : Finset B) (K : A → B → R) (g : A → R) (h : B → R)
    (δ : R) (hg : ∀ t ∈ s, 0 ≤ g t) (hh : ∀ u ∈ s', 0 ≤ h u)
    (hrow : ∀ t ∈ s, ∑ u ∈ s', K t u ≤ δ) (hcol : ∀ u ∈ s', ∑ t ∈ s, K t u ≤ δ) :
    ∑ t ∈ s, ∑ u ∈ s', K t u * (g t + h u) ≤ δ * (∑ t ∈ s, g t + ∑ u ∈ s', h u) := by
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (s := s) (t := s') (f := fun t u => K t u * h u)]
  refine add_le_add (Finset.sum_le_sum fun t ht => ?_) (Finset.sum_le_sum fun u hu => ?_)
  · rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow t ht) (hg t ht)
  · rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hcol u hu) (hh u hu)
