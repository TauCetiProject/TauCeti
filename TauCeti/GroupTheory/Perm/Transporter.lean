/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Signed counts of the permutations carrying one labelling to another

Let `f g : ι → α` be two labellings of a finite type `ι`. A permutation `τ` of `ι` carries `g` to
`f` when `f (τ j) = g j` for every `j`. The signed count `∑_τ sgn τ` of these permutations is the
determinant of the `0`/`1` matrix whose entry at `(i, j)` is `1` exactly when `f i = g j`; more
generally, the signed count of the permutations `τ` with `r (τ j) j` for every `j` is the
determinant of the `0`/`1` matrix of a relation `r`.

Two places with the same label under `g` give two equal columns of that matrix, and two places with
the same label under `f` give two equal rows. So the signed count vanishes unless both labellings
are injective. When `f` is injective, a permutation carrying `g` to `f` is unique if it exists, and
the signed count is its sign.

These are the sign cancellations behind Murphy's pairing of his two bases of the group algebra of
the symmetric group: with `f` and `g` recording the rows of a place in two pairs of tableaux, two
places sharing both rows are interchanged by a transposition, which cancels the terms in pairs.

## Main results

* `TauCeti.sum_sign_filter_forall_eq_det`: the signed count for a relation is a determinant.
* `TauCeti.injective_of_sum_sign_filter_forall_apply_eq_ne_zero`: a nonzero signed count forces
  both labellings to be injective.
* `TauCeti.sum_sign_filter_forall_apply_eq_of_injective`: for injective `f`, the signed count is
  the sign of the unique permutation carrying `g` to `f`.
-/

public section

namespace TauCeti

open Equiv Finset

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] {f g : ι → α}

/-- **A signed count of permutations is a determinant.** For a relation `r` on `ι`, the sum of
the signs of the permutations `τ` with `r (τ j) j` for every `j` is the determinant of the `0`/`1`
matrix whose entry at `(i, j)` records whether `r i j`. -/
theorem sum_sign_filter_forall_eq_det (r : ι → ι → Prop) [DecidableRel r]
    [DecidablePred fun τ : Perm ι => ∀ j, r (τ j) j] :
    ∑ τ : Perm ι with (∀ j, r (τ j) j), (Perm.sign τ : ℤ) =
      (Matrix.of fun i j => if r i j then (1 : ℤ) else 0).det := by
  rw [Matrix.det_apply', Finset.sum_filter]
  exact Finset.sum_congr rfl fun τ _ => by simp [Fintype.prod_boole]

/-- **A nonzero signed count forces injective labellings.** If two places share a label under `g`,
or two places share a label under `f`, then the determinant computing the signed count has two
equal columns, or two equal rows. -/
theorem injective_of_sum_sign_filter_forall_apply_eq_ne_zero
    [DecidablePred fun τ : Perm ι => ∀ j, f (τ j) = g j]
    (h : ∑ τ : Perm ι with (∀ j, f (τ j) = g j), (Perm.sign τ : ℤ) ≠ 0) :
    Function.Injective f ∧ Function.Injective g := by
  classical
  rw [sum_sign_filter_forall_eq_det fun i j => f i = g j] at h
  refine ⟨fun i i' hii' => ?_, fun j j' hjj' => ?_⟩
  · by_contra hne
    exact h (Matrix.det_zero_of_row_eq hne (funext fun j => by simp [hii']))
  · by_contra hne
    exact h (Matrix.det_zero_of_column_eq hne fun i => by simp [hjj'])

/-- **The signed count for an injective target labelling.** If `f` is injective and `τ₀` carries
`g` to `f`, then `τ₀` is the only permutation doing so, and the signed count is its sign. -/
theorem sum_sign_filter_forall_apply_eq_of_injective
    [DecidablePred fun τ : Perm ι => ∀ j, f (τ j) = g j] (hf : Function.Injective f) {τ₀ : Perm ι}
    (hτ₀ : ∀ j, f (τ₀ j) = g j) :
    ∑ τ : Perm ι with (∀ j, f (τ j) = g j), (Perm.sign τ : ℤ) = Perm.sign τ₀ := by
  rw [Finset.sum_eq_single_of_mem τ₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ₀⟩)]
  intro τ hτ hne
  refine absurd (Equiv.ext fun j => hf ?_) hne
  rw [(Finset.mem_filter.mp hτ).2 j, hτ₀ j]

end TauCeti
