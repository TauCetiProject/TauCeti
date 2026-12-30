/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Order.Preorder.Finite

/-!
# Linear independence from a family of separating linear maps

Let the vectors of a family `v` be ranked by a map `κ` to a preorder, and suppose that for every
rank `a` there is a linear map under which the vectors of rank `a` have linearly independent images,
and which vanishes on all other vectors except those of greater rank. Then `v` is linearly
independent (`LinearIndependent.of_linearIndepOn_of_not_lt`).

In particular, a family `v` is linearly independent when there are linear forms `f i` with
`f i (v i)` right regular and `f i (v j) = 0` for `i ≠ j` whenever `¬ κ j < κ i` for a ranking `κ`
into a preorder
(`LinearIndependent.of_dual_eq_zero_of_not_lt_of_isRightRegular`). Over a ring without zero divisors
it is enough that `f i (v i) ≠ 0` (`LinearIndependent.of_dual_eq_zero_of_not_lt`). Specializing to
a constant ranking gives the diagonal criterion
`LinearIndependent.of_pairwise_dual_eq_zero_ne_zero`, which relaxes the normalization
`f i (v i) = 1` of Mathlib's `LinearIndependent.of_pairwise_dual_eq_zero_one`.

## Main results

* `LinearIndependent.of_linearIndepOn_of_not_lt`: linear independence from linear maps, one for each
  rank, under which the vectors of this rank have linearly independent images.
* `LinearIndependent.of_dual_eq_zero_of_not_lt_of_isRightRegular`: linear independence from linear
  forms right regular on the diagonal and vanishing whenever `i ≠ j` and `¬ κ j < κ i` for a ranking
  `κ` into a preorder.
* `LinearIndependent.of_dual_eq_zero_of_not_lt`: the same for linear forms nonzero on the diagonal,
  over a ring without zero divisors.
* `LinearIndependent.of_pairwise_dual_eq_zero_ne_zero`: the diagonal specialization for pairwise
  vanishing linear forms.
* `LinearIndependent.linearIndepOn_snd`: linear independence of `(a, i) ↦ b i` for fixed `a`.
* `linearIndependent_withBot`: a family indexed by `WithBot ι` is linearly independent exactly when
  its restriction to `ι` is and the vector at `⊥` is not in the span of the others.
-/

public section

open Module

variable {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Let `v : ι → M` be a family of vectors whose indices are ranked by a map `κ` to a preorder, and
let `f a : M → N a` be linear maps such that `f a (v i) = 0` whenever `κ i ≠ a` and `¬ a < κ i`. If,
for every rank `a`, the vectors `f a (v i)` with `κ i = a` are linearly independent, then so is
`v`. -/
theorem LinearIndependent.of_linearIndepOn_of_not_lt {α : Type*} [Preorder α]
    {N : α → Type*} [∀ a, AddCommGroup (N a)] [∀ a, Module R (N a)] {v : ι → M}
    (f : ∀ a, M →ₗ[R] N a) (κ : ι → α)
    (h₀ : ∀ a i, κ i ≠ a → ¬ a < κ i → f a (v i) = 0)
    (h₁ : ∀ a, LinearIndepOn R (fun i ↦ f a (v i)) {i | κ i = a}) : LinearIndependent R v := by
  classical
  refine linearIndependent_iff'.2 fun s g hg ↦ ?_
  by_contra! h
  obtain ⟨i, hi, hmax⟩ := {i ∈ s | g i ≠ 0}.exists_maximalFor κ
    (by simpa [Finset.Nonempty] using h)
  rw [Finset.mem_filter] at hi
  have h₂ : ∑ j ∈ s with κ j = κ i, g j • f (κ i) (v j) = 0 := by
    rw [Finset.sum_filter]
    refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans
      ((map_sum (f (κ i)) _ s).symm.trans (congrArg (f (κ i)) hg |>.trans (map_zero _)))
    rw [map_smul]
    split_ifs with hij
    · rfl
    · by_cases hgj : g j = 0
      · rw [hgj, zero_smul]
      · rw [h₀ _ _ hij fun hlt ↦ hlt.not_ge (hmax (by simp [hj, hgj]) hlt.le), smul_zero]
  exact hi.2 (linearIndepOn_iff'.1 (h₁ (κ i)) _ _ (by simp) h₂ i (by simp [hi.1]))

/-- If `v : ι → M` is a family of vectors, `f : ι → Dual R M` is a family of linear forms, and
`κ : ι → α` ranks the indices in a preorder such that `f i (v i)` is right regular and
`f i (v j) = 0` whenever `i ≠ j` and `¬ κ j < κ i`, then `v` is linearly independent. -/
theorem LinearIndependent.of_dual_eq_zero_of_not_lt_of_isRightRegular {α : Type*} [Preorder α]
    (v : ι → M) (f : ι → Dual R M) (κ : ι → α)
    (h₀ : ∀ i j, i ≠ j → ¬ κ j < κ i → f i (v j) = 0)
    (h₁ : ∀ i, IsRightRegular (f i (v i))) :
    LinearIndependent R v := by
  -- Rank the indices by themselves, in the order opposite to that of their ranks under `κ`:
  -- by definition of this order, `i < j` means `κ j < κ i`.
  let : Preorder ι := .lift (OrderDual.toDual ∘ κ)
  refine .of_linearIndepOn_of_not_lt f id (fun i j hij hlt ↦ h₀ i j (Ne.symm hij) hlt) fun i ↦ ?_
  refine linearIndepOn_iff'.2 fun s g hs hg j hj ↦ ?_
  obtain rfl : j = i := hs hj
  rw [Finset.sum_eq_single_of_mem j hj fun k hk hkj ↦ (hkj (hs hk)).elim] at hg
  exact (h₁ j).mul_right_eq_zero_iff.1 hg

/-- If `v : ι → M` is a family of vectors, `f : ι → Dual R M` is a family of linear forms, and
`κ : ι → α` ranks the indices in a preorder such that `f i (v i) ≠ 0` and `f i (v j) = 0`
whenever `i ≠ j` and `¬ κ j < κ i`, then `v` is linearly independent over a ring without zero
divisors. -/
theorem LinearIndependent.of_dual_eq_zero_of_not_lt [NoZeroDivisors R] {α : Type*} [Preorder α]
    (v : ι → M) (f : ι → Dual R M) (κ : ι → α)
    (h₀ : ∀ i j, i ≠ j → ¬ κ j < κ i → f i (v j) = 0)
    (h₁ : ∀ i, f i (v i) ≠ 0) :
    LinearIndependent R v :=
  of_dual_eq_zero_of_not_lt_of_isRightRegular v f κ h₀ fun i ↦ (IsRegular.of_ne_zero (h₁ i)).right

/-- For a linearly independent family `b`, the family `(a, i) ↦ b i` is linearly independent on the
pairs with a fixed first component. -/
theorem LinearIndependent.linearIndepOn_snd {ι R M α : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {b : ι → M} (hb : LinearIndependent R b) (a : α) :
    LinearIndepOn R (fun q : α × ι ↦ b q.2) {q | q.1 = a} :=
  hb.comp (fun q : {q : α × ι | q.1 = a} ↦ q.val.2) fun q q' h ↦
    Subtype.ext (Prod.ext (q.property.trans q'.property.symm) h)

/-- If `v : ι → M` is a family of vectors and there exists a family of linear forms
`f : ι → Dual R M` such that `f i (v j)` is `0` for `i ≠ j` and nonzero for `i = j`, then `v` is
linearly independent. -/
theorem LinearIndependent.of_pairwise_dual_eq_zero_ne_zero [NoZeroDivisors R] (v : ι → M)
    (f : ι → Dual R M)
    (h₀ : Pairwise fun i j ↦ f i (v j) = 0) (h₁ : ∀ i, f i (v i) ≠ 0) :
    LinearIndependent R v :=
  of_dual_eq_zero_of_not_lt v f (fun _ ↦ (0 : ℕ)) (fun _ _ hij _ ↦ h₀ hij) h₁

/-- Mathlib's `linearIndependent_option` for a family indexed by `WithBot ι`. By definition
`WithBot ι` is `Option ι`, with `⊥` for `none` and the coercion for `some`. -/
theorem linearIndependent_withBot {ι K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {v : WithBot ι → V} : LinearIndependent K v ↔ LinearIndependent K (fun i : ι ↦ v i) ∧
      v ⊥ ∉ Submodule.span K (Set.range fun i : ι ↦ v i) :=
  linearIndependent_option
