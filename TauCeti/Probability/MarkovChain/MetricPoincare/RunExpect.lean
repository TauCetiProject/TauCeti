/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Algebra.BigOperators.Fin

/-!
# Expectation over finitely many independent draws

For weights `μ` on a finite type `ι`, this file defines the expectation of a real function `F` of
`t` independent draws from `μ` as the finite sum `Σ_σ (∏ i, μ (σ i)) * F σ` over `σ : Fin t → ι`.
The weights need not be a probability; the total mass of the draws is `(Σ_i μ i) ^ t`.

## Main definitions

* `TauCeti.runExpect μ t F`: the expectation of `F` over `t` independent draws from `μ`.

## Main results

* `TauCeti.runExpect_succ`, `TauCeti.runExpect_succ'`: splitting off the first or the last draw.
* `TauCeti.runExpect_mono`: monotonicity, for nonnegative weights.
* `TauCeti.runExpect_const`, `TauCeti.runExpect_add`, `TauCeti.runExpect_sub`,
  `TauCeti.runExpect_const_mul`: constants, sums, differences and constant multiples.
-/

public section

noncomputable section

open Finset

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The **expectation over `t` independent draws** from a weight `μ` on a finite type: the sum of
`F σ` over `σ : Fin t → ι` with the weights `∏ i, μ (σ i)`. -/
def runExpect (μ : ι → ℝ) (t : ℕ) (F : (Fin t → ι) → ℝ) : ℝ :=
  ∑ σ : Fin t → ι, (∏ i, μ (σ i)) * F σ

/-- The defining formula of the expectation over independent draws. -/
theorem runExpect_def (μ : ι → ℝ) (t : ℕ) (F : (Fin t → ι) → ℝ) :
    runExpect μ t F = ∑ σ : Fin t → ι, (∏ i, μ (σ i)) * F σ := (rfl)

/-- The expectation over no draw is the value at the empty family. -/
@[simp]
theorem runExpect_zero (μ : ι → ℝ) (F : (Fin 0 → ι) → ℝ) : runExpect μ 0 F = F Fin.elim0 := by
  rw [runExpect_def, Fintype.sum_unique, Fin.prod_univ_zero, one_mul]
  exact congrArg F (Subsingleton.elim _ _)

/-- The expectation over `t + 1` draws, by averaging over the first draw at the end. -/
theorem runExpect_succ (μ : ι → ℝ) (t : ℕ) (F : (Fin (t + 1) → ι) → ℝ) :
    runExpect μ (t + 1) F = ∑ i, μ i * runExpect μ t fun σ => F (Fin.cons i σ) := by
  rw [runExpect_def, Fintype.sum_piFinSucc]
  simp [runExpect_def, Fin.prod_univ_succ, Finset.mul_sum, mul_assoc]

/-- The expectation over `t + 1` draws, by averaging over the last draw first, for given values of
the others. -/
theorem runExpect_succ' (μ : ι → ℝ) (t : ℕ) (F : (Fin (t + 1) → ι) → ℝ) :
    runExpect μ (t + 1) F = runExpect μ t fun σ => ∑ i, μ i * F (Fin.snoc σ i) := by
  rw [runExpect_def, Fintype.sum_piFinSuccAbove (Fin.last t)]
  simp [runExpect_def, Fin.insertNth_last', Fin.prod_univ_castSucc, Finset.mul_sum, mul_assoc]

/-- The expectation over independent draws is monotone, for nonnegative weights. -/
@[gcongr]
theorem runExpect_mono {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) {t : ℕ} {F G : (Fin t → ι) → ℝ}
    (h : ∀ σ, F σ ≤ G σ) : runExpect μ t F ≤ runExpect μ t G :=
  Finset.sum_le_sum fun σ _ =>
    mul_le_mul_of_nonneg_left (h σ) (Finset.prod_nonneg fun i _ => hμ (σ i))

/-- The expectation of a nonnegative function over independent draws is nonnegative, for nonnegative
weights. -/
theorem runExpect_nonneg {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) {t : ℕ} {F : (Fin t → ι) → ℝ}
    (h : ∀ σ, 0 ≤ F σ) : 0 ≤ runExpect μ t F :=
  Finset.sum_nonneg fun σ _ => mul_nonneg (Finset.prod_nonneg fun i _ => hμ (σ i)) (h σ)

/-- The expectation of a constant over `t` independent draws is the constant times the `t`-th power
of the total mass. -/
theorem runExpect_const (μ : ι → ℝ) (t : ℕ) (c : ℝ) :
    runExpect μ t (fun _ => c) = (∑ i, μ i) ^ t * c := by
  rw [runExpect_def, ← Finset.sum_mul, Fintype.sum_pow]

/-- The expectation of a constant over independent draws from a probability is the constant. -/
@[simp]
theorem runExpect_const_of_sum_eq_one {μ : ι → ℝ} (hμ1 : ∑ i, μ i = 1) (t : ℕ) (c : ℝ) :
    runExpect μ t (fun _ => c) = c := by
  rw [runExpect_const, hμ1, one_pow, one_mul]

/-- The expectation over independent draws is additive. -/
theorem runExpect_add (μ : ι → ℝ) (t : ℕ) (F G : (Fin t → ι) → ℝ) :
    runExpect μ t (fun σ => F σ + G σ) = runExpect μ t F + runExpect μ t G := by
  simp only [runExpect_def, mul_add, Finset.sum_add_distrib]

/-- The expectation over independent draws of a difference is the difference of the
expectations. -/
theorem runExpect_sub (μ : ι → ℝ) (t : ℕ) (F G : (Fin t → ι) → ℝ) :
    runExpect μ t (fun σ => F σ - G σ) = runExpect μ t F - runExpect μ t G := by
  simp only [runExpect_def, mul_sub, Finset.sum_sub_distrib]

/-- Constant factors can be taken out of the expectation over independent draws. -/
theorem runExpect_const_mul (μ : ι → ℝ) (t : ℕ) (c : ℝ) (F : (Fin t → ι) → ℝ) :
    runExpect μ t (fun σ => c * F σ) = c * runExpect μ t F := by
  simp only [runExpect_def, Finset.mul_sum, mul_left_comm c]

end TauCeti
