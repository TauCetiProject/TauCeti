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
(`LinearIndependent.of_dual_eq_zero_of_not_lt_of_isRightRegular`). Over a ring without zero
divisors it is enough that `f i (v i) ≠ 0` (`LinearIndependent.of_dual_eq_zero_of_not_lt`). For a
constant ranking this is the diagonal criterion
`LinearIndependent.of_pairwise_dual_eq_zero_ne_zero`, which relaxes the normalization
`f i (v i) = 1` of Mathlib's `LinearIndependent.of_pairwise_dual_eq_zero_one`.

The scalars may be a semiring, as long as sums can be cancelled in the targets of the linear maps;
the diagonal criterion does not need this.

## Main results

* `LinearIndependent.of_linearIndepOn_of_not_lt`: linear independence from linear maps, one for each
  rank, under which the vectors of this rank have linearly independent images.
* `LinearIndependent.of_dual_eq_zero_of_not_lt_of_isRightRegular`: linear independence from linear
  forms right regular on the diagonal and vanishing whenever `i ≠ j` and `¬ κ j < κ i` for a ranking
  `κ` into a preorder.
* `LinearIndependent.of_dual_eq_zero_of_not_lt`: the same for linear forms nonzero on the diagonal,
  over a ring without zero divisors, or a cancellative semiring in which multiplication by nonzero
  elements can be cancelled on the right.
* `LinearIndependent.of_pairwise_dual_eq_zero_ne_zero`: the diagonal specialization for pairwise
  vanishing linear forms.
* `LinearIndependent.linearIndepOn_snd`: linear independence of `(a, i) ↦ b i` for fixed `a`.
-/

public section

open Module

variable {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Let `v : ι → M` be a family of vectors whose indices are ranked by a map `κ` to a preorder, and
let `f a : M → N a` be linear maps such that `f a (v i) = 0` whenever `κ i ≠ a` and `¬ a < κ i`. If,
for every rank `a`, the vectors `f a (v i)` with `κ i = a` are linearly independent, then so is
`v`. Addition only has to be cancellative in the modules `N a`. -/
theorem LinearIndependent.of_linearIndepOn_of_not_lt {α : Type*} [Preorder α]
    {N : α → Type*} [∀ a, AddCommMonoid (N a)] [∀ a, IsCancelAdd (N a)] [∀ a, Module R (N a)]
    {v : ι → M} (f : ∀ a, M →ₗ[R] N a) (κ : ι → α)
    (h₀ : ∀ a i, κ i ≠ a → ¬ a < κ i → f a (v i) = 0)
    (h₁ : ∀ a, LinearIndepOn R (fun i ↦ f a (v i)) {i | κ i = a}) : LinearIndependent R v := by
  classical
  refine linearIndependent_iff'ₛ.2 fun s g g' hg ↦ ?_
  by_contra! h
  -- Apply `f (κ i)` for an index `i` of maximal rank among those where `g` and `g'` differ.
  obtain ⟨i, hi, hmax⟩ := {i ∈ s | g i ≠ g' i}.exists_maximalFor κ
    (by simpa [Finset.Nonempty] using h)
  rw [Finset.mem_filter] at hi
  have h₂ : ∑ j ∈ s with κ j ≠ κ i, g j • f (κ i) (v j) =
      ∑ j ∈ s with κ j ≠ κ i, g' j • f (κ i) (v j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    by_cases hgj : g j = g' j
    · rw [hgj]
    · rw [h₀ _ _ hj.2 fun hlt ↦ hlt.not_ge (hmax (by simp [hj.1, hgj]) hlt.le), smul_zero,
        smul_zero]
  have h₃ := congrArg (f (κ i)) hg
  simp only [map_sum, map_smul] at h₃
  rw [← Finset.sum_filter_add_sum_filter_not s (κ · = κ i),
    ← Finset.sum_filter_add_sum_filter_not s (κ · = κ i) fun j ↦ g' j • _, h₂] at h₃
  exact hi.2 (linearIndepOn_finset_iffₛ.1 ((h₁ (κ i)).mono (by simp)) g g' (add_right_cancel h₃) i
    (by simp [hi.1]))

/-- If `v : ι → M` is a family of vectors, `f : ι → Dual R M` is a family of linear forms, and
`κ : ι → α` ranks the indices in a preorder such that `f i (v i)` is right regular and
`f i (v j) = 0` whenever `i ≠ j` and `¬ κ j < κ i`, then `v` is linearly independent. -/
theorem LinearIndependent.of_dual_eq_zero_of_not_lt_of_isRightRegular [IsCancelAdd R]
    {α : Type*} [Preorder α] (v : ι → M) (f : ι → Dual R M) (κ : ι → α)
    (h₀ : ∀ i j, i ≠ j → ¬ κ j < κ i → f i (v j) = 0)
    (h₁ : ∀ i, IsRightRegular (f i (v i))) :
    LinearIndependent R v := by
  -- Rank the indices by themselves, in the order opposite to that of their ranks under `κ`:
  -- by definition of this order, `i < j` means `κ j < κ i`.
  let : Preorder ι := .lift (OrderDual.toDual ∘ κ)
  refine .of_linearIndepOn_of_not_lt f id (fun i j hij hlt ↦ h₀ i j (Ne.symm hij) hlt) fun i ↦ ?_
  rw [show {j | id j = i} = (({i} : Finset ι) : Set ι) by ext; simp, linearIndepOn_finset_iffₛ]
  simpa using fun (g g' : ι → R) ↦ h₁ i (a₁ := g i) (a₂ := g' i)

/-- If `v : ι → M` is a family of vectors, `f : ι → Dual R M` is a family of linear forms, and
`κ : ι → α` ranks the indices in a preorder such that `f i (v i) ≠ 0` and `f i (v j) = 0`
whenever `i ≠ j` and `¬ κ j < κ i`, then `v` is linearly independent over a ring without zero
divisors, and more generally over a semiring with cancellative addition in which multiplication by
nonzero elements can be cancelled on the right. -/
theorem LinearIndependent.of_dual_eq_zero_of_not_lt [IsCancelAdd R] [IsRightCancelMulZero R]
    {α : Type*} [Preorder α] (v : ι → M) (f : ι → Dual R M) (κ : ι → α)
    (h₀ : ∀ i j, i ≠ j → ¬ κ j < κ i → f i (v j) = 0)
    (h₁ : ∀ i, f i (v i) ≠ 0) :
    LinearIndependent R v :=
  of_dual_eq_zero_of_not_lt_of_isRightRegular v f κ h₀ fun i ↦ mul_left_injective₀ (h₁ i)

/-- For a linearly independent family `b`, the family `(a, i) ↦ b i` is linearly independent on the
pairs with a fixed first component. -/
theorem LinearIndependent.linearIndepOn_snd {ι R M α : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {b : ι → M} (hb : LinearIndependent R b) (a : α) :
    LinearIndepOn R (fun q : α × ι ↦ b q.2) {q | q.1 = a} :=
  hb.comp (fun q : {q : α × ι | q.1 = a} ↦ q.val.2) fun q q' h ↦
    Subtype.ext (Prod.ext (q.property.trans q'.property.symm) h)

/-- If `v : ι → M` is a family of vectors and there exists a family of linear forms
`f : ι → Dual R M` such that `f i (v j)` is `0` for `i ≠ j` and nonzero for `i = j`, then `v` is
linearly independent. The assumption on `R` holds for every ring without zero divisors. Unlike for
`LinearIndependent.of_dual_eq_zero_of_not_lt`, addition in `R` need not be cancellative. -/
theorem LinearIndependent.of_pairwise_dual_eq_zero_ne_zero [IsRightCancelMulZero R] (v : ι → M)
    (f : ι → Dual R M)
    (h₀ : Pairwise fun i j ↦ f i (v j) = 0) (h₁ : ∀ i, f i (v i) ≠ 0) :
    LinearIndependent R v := by
  refine linearIndependent_iff'ₛ.2 fun s g g' hg i hi ↦ mul_right_cancel₀ (h₁ i) ?_
  have key (c : ι → R) : f i (∑ j ∈ s, c j • v j) = c i * f i (v i) := by
    rw [map_sum, Finset.sum_eq_single_of_mem i hi fun j _ hji ↦ by simp [h₀ hji.symm], map_smul,
      smul_eq_mul]
  rw [← key, ← key, hg]
