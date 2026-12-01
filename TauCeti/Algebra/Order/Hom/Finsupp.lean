/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Data.Finsupp.BigOperators

/-!
# Subadditive and submultiplicative `Finsupp.sum` estimates

Estimates for the coefficient sum `f.sum (fun _ c ↦ μ c)` of a finitely supported function
`f : α →₀ R` under a zero-preserving subadditive or submultiplicative map `μ : R → ℝ`:

* `Finsupp.sum_add_index_le`: subadditivity under `f + g`.
* `Finsupp.sum_finset_sum_index_le`: subadditivity under a finite sum `∑ j ∈ s, f j`.
* `Finsupp.sum_smul_index_le`: submultiplicativity under scalar multiplication `c • f`.
-/

public section

namespace Finsupp

/-- The `μ`-sum of the coefficients of a `Finsupp` is subadditive for any zero-preserving
subadditive function `μ : R → ℝ`. -/
theorem sum_add_index_le {α R F : Type*} [AddCommMonoid R] [FunLike F R ℝ]
    [ZeroHomClass F R ℝ] [SubadditiveHomClass F R ℝ] (μ : F) (f g : α →₀ R) :
    (f + g).sum (fun _ c ↦ μ c) ≤ f.sum (fun _ c ↦ μ c) + g.sum (fun _ c ↦ μ c) := by
  classical
  rw [Finsupp.sum_of_support_subset (f + g) Finsupp.support_add _ fun _ _ ↦ map_zero μ,
    Finsupp.sum_of_support_subset f Finset.subset_union_left _ fun _ _ ↦ map_zero μ,
    Finsupp.sum_of_support_subset g Finset.subset_union_right _ fun _ _ ↦ map_zero μ,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [Finsupp.add_apply]
  exact map_add_le_add μ (f x) (g x)

/-- The `μ`-sum of the coefficients of a finite sum of `Finsupp`s is at most the sum of their
`μ`-sums. -/
theorem sum_finset_sum_index_le {α β R F : Type*} [AddCommMonoid R] [FunLike F R ℝ]
    [ZeroHomClass F R ℝ] [SubadditiveHomClass F R ℝ] (μ : F) (s : Finset β) (f : β → α →₀ R) :
    (∑ j ∈ s, f j).sum (fun _ c ↦ μ c) ≤ ∑ j ∈ s, (f j).sum (fun _ c ↦ μ c) :=
  Finset.le_sum_of_subadditive (fun g : α →₀ R ↦ g.sum fun _ c ↦ μ c) (by simp)
    (Finsupp.sum_add_index_le μ) s f

/-- Scaling the coefficients of a `Finsupp` by `c` scales their `μ`-sum by at most `μ c`. -/
theorem sum_smul_index_le {α R F : Type*} [Semiring R] [FunLike F R ℝ]
    [ZeroHomClass F R ℝ] [SubmultiplicativeHomClass F R ℝ] (μ : F) (c : R) (f : α →₀ R) :
    (c • f).sum (fun _ a ↦ μ a) ≤ μ c * f.sum (fun _ a ↦ μ a) := by
  rw [Finsupp.sum_smul_index' fun _ ↦ map_zero μ]
  simp only [Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ ↦ map_mul_le_mul μ c (f x)

end Finsupp
