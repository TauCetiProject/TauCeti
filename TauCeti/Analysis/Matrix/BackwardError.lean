/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Matrix.Mul
import TauCeti.Analysis.RCLike.Basic

/-!
# The componentwise backward error of a linear system

Let `A` be an `m × n` matrix over `𝕜 = ℝ` or `ℂ`, `y ∈ 𝕜ⁿ` an approximate solution of `A x = b`,
and let `E ≥ 0` (an `m × n` real matrix) and `f ≥ 0` (a real vector) be entrywise tolerances.
Write `r = b - A y` for the residual and `Dᵢ = ∑ⱼ E i j |y j| + f i`. If every row `i` with
`Dᵢ = 0` has `rᵢ = 0`, then the least `ε ≥ 0` for which some `ΔA`, `Δb` with `|ΔA i j| ≤ ε E i j`
and `|Δb i| ≤ ε f i` give `(A + ΔA) y = b + Δb` is
`maxᵢ |rᵢ| / Dᵢ`. A row with `Dᵢ = 0` contributes `0` (Lean's division gives `0 / 0 = 0`), and
the value is `0` when there are no rows (the supremum over the empty index set is `0`).

With `E = |A|` and `f = |b|` this is the componentwise relative backward error.

## Main statements

* `Matrix.norm_sub_mulVec_apply_le`: row `i` of an admissible perturbation gives
  `|rᵢ| ≤ ε Dᵢ`.
* `Matrix.exists_norm_le_div_mul_and_add_mulVec_eq_add`: the perturbation
  `ΔA i j = dᵢ E i j conj(y j) / |y j|`, `Δb i = -dᵢ f i` with `dᵢ = rᵢ / Dᵢ` attains the bound.
* `Matrix.isLeast_componentwise_backwardError`: the theorem of Oettli and Prager.

## References

* W. Oettli and W. Prager (the componentwise backward error).
-/

public section

noncomputable section

open Matrix

namespace Matrix

/-- Row `i` of a perturbed system `(A + ΔA) y = b + Δb` with `‖ΔA i j‖ ≤ ε E i j` and
`‖Δb i‖ ≤ ε f i` bounds the residual: `‖(b - A y) i‖ ≤ ε (∑ j, E i j ‖y j‖ + f i)`. -/
theorem norm_sub_mulVec_apply_le {R m n : Type*} [NonUnitalSeminormedRing R] [Fintype n]
    {A ΔA : Matrix m n R} {y : n → R} {b Δb : m → R} {E : Matrix m n ℝ} {f : m → ℝ} {ε : ℝ}
    {i : m} (hΔA : ∀ j, ‖ΔA i j‖ ≤ ε * E i j) (hΔb : ‖Δb i‖ ≤ ε * f i)
    (h : ((A + ΔA) *ᵥ y) i = (b + Δb) i) :
    ‖(b - A *ᵥ y) i‖ ≤ ε * (∑ j, E i j * ‖y j‖ + f i) := by
  have hr : (b - A *ᵥ y) i = (ΔA *ᵥ y) i - Δb i := by
    rw [add_mulVec, Pi.add_apply, Pi.add_apply] at h
    rw [Pi.sub_apply, sub_eq_sub_iff_add_eq_add, ← h, add_comm]
  -- `(ΔA *ᵥ y) i` unfolds (`mulVec`, `dotProduct`) to the sum `∑ j, ΔA i j * y j`
  have hrow : ‖(ΔA *ᵥ y) i‖ ≤ ∑ j, ε * E i j * ‖y j‖ :=
    (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ =>
      (norm_mul_le _ _).trans <| mul_le_mul_of_nonneg_right (hΔA j) (norm_nonneg _)
  rw [hr, mul_add, Finset.mul_sum]
  refine (norm_sub_le _ _).trans (add_le_add ?_ hΔb)
  simpa only [mul_assoc] using hrow

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n]

/-- The perturbation of Oettli and Prager: if each row `i` with `∑ j, E i j ‖y j‖ + f i = 0` has
zero residual, then some `ΔA`, `Δb` with `‖ΔA i j‖ ≤ δᵢ E i j` and `‖Δb i‖ ≤ δᵢ f i` give
`(A + ΔA) y = b + Δb`, where `δᵢ = ‖(b - A y) i‖ / (∑ j, E i j ‖y j‖ + f i)`. -/
theorem exists_norm_le_div_mul_and_add_mulVec_eq_add
    (A : Matrix m n 𝕜) (y : n → 𝕜) (b : m → 𝕜) (E : Matrix m n ℝ) (f : m → ℝ)
    (hE : ∀ i j, 0 ≤ E i j) (hf : ∀ i, 0 ≤ f i)
    (hzero : ∀ i, ∑ j, E i j * ‖y j‖ + f i = 0 → (b - A *ᵥ y) i = 0) :
    ∃ (ΔA : Matrix m n 𝕜) (Δb : m → 𝕜),
      (∀ i j, ‖ΔA i j‖ ≤ ‖(b - A *ᵥ y) i‖ / (∑ j, E i j * ‖y j‖ + f i) * E i j) ∧
      (∀ i, ‖Δb i‖ ≤ ‖(b - A *ᵥ y) i‖ / (∑ j, E i j * ‖y j‖ + f i) * f i) ∧
      (A + ΔA) *ᵥ y = b + Δb := by
  set D : m → ℝ := fun i => ∑ j, E i j * ‖y j‖ + f i with hD
  have hD0 : ∀ i, 0 ≤ D i := fun i =>
    add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hE i j) (norm_nonneg _)) (hf i)
  -- the phase `star (‖z‖⁻¹ • z) = conj z / ‖z‖` (`0` at `z = 0`) turns `z` into `‖z‖`
  have hu : ∀ z : 𝕜, star (‖z‖⁻¹ • z) * z = ‖z‖ := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · rw [smul_zero, star_zero, zero_mul, norm_zero, RCLike.ofReal_zero]
    · exact RCLike.star_inv_norm_smul_mul hz
  have hu1 : ∀ z : 𝕜, ‖star (‖z‖⁻¹ • z)‖ ≤ 1 := fun z => by
    rw [norm_star, norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one_of_le₀ le_rfl (norm_nonneg _)
  set d : m → 𝕜 := fun i => (b - A *ᵥ y) i / (D i : 𝕜)
  have hd : ∀ i, ‖d i‖ = ‖(b - A *ᵥ y) i‖ / D i := fun i => by
    rw [norm_div, RCLike.norm_ofReal, abs_of_nonneg (hD0 i)]
  have hdD : ∀ i, d i * (D i : 𝕜) = (b - A *ᵥ y) i := fun i => by
    rcases eq_or_ne (D i) 0 with h0 | h0
    · rw [hzero i h0, h0, RCLike.ofReal_zero, mul_zero]
    · exact div_mul_cancel₀ _ (RCLike.ofReal_ne_zero.2 h0)
  refine ⟨of fun i j => d i * (E i j : 𝕜) * star (‖y j‖⁻¹ • y j),
    fun i => -(d i * (f i : 𝕜)), fun i j => ?_, fun i => ?_, ?_⟩
  · rw [of_apply, norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hE i j), ← hd]
    exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (hE i j)) (hu1 (y j))
  · rw [norm_neg, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hf i), hd]
  · ext i
    have hrow : (D i : 𝕜) = ∑ j, (E i j : 𝕜) * (‖y j‖ : 𝕜) + (f i : 𝕜) := by
      simp only [hD, RCLike.ofReal_add, RCLike.ofReal_sum, RCLike.ofReal_mul]
    have hmul : (of (fun i j => d i * (E i j : 𝕜) * star (‖y j‖⁻¹ • y j)) *ᵥ y) i =
        d i * ∑ j, (E i j : 𝕜) * (‖y j‖ : 𝕜) := by
      simp only [mulVec, dotProduct, of_apply, Finset.mul_sum, mul_assoc, hu]
    have := hdD i
    rw [hrow, Pi.sub_apply] at this
    rw [add_mulVec, Pi.add_apply, Pi.add_apply, hmul]
    linear_combination this

/-- **Oettli and Prager.** The least `ε ≥ 0` for which a perturbation `ΔA`, `Δb` with
`‖ΔA i j‖ ≤ ε E i j` and `‖Δb i‖ ≤ ε f i` makes `y` an exact solution of
`(A + ΔA) y = b + Δb` is `⨆ i, ‖(b - A y) i‖ / (∑ j, E i j ‖y j‖ + f i)`, provided that each row
with zero denominator has zero residual. -/
theorem isLeast_componentwise_backwardError [Finite m]
    (A : Matrix m n 𝕜) (y : n → 𝕜) (b : m → 𝕜) (E : Matrix m n ℝ) (f : m → ℝ)
    (hE : ∀ i j, 0 ≤ E i j) (hf : ∀ i, 0 ≤ f i)
    (hzero : ∀ i, ∑ j, E i j * ‖y j‖ + f i = 0 → (b - A *ᵥ y) i = 0) :
    IsLeast {ε : ℝ | 0 ≤ ε ∧ ∃ (ΔA : Matrix m n 𝕜) (Δb : m → 𝕜),
      (∀ i j, ‖ΔA i j‖ ≤ ε * E i j) ∧ (∀ i, ‖Δb i‖ ≤ ε * f i) ∧ (A + ΔA) *ᵥ y = b + Δb}
      (⨆ i, ‖(b - A *ᵥ y) i‖ / (∑ j, E i j * ‖y j‖ + f i)) := by
  have hD0 : ∀ i, 0 ≤ ∑ j, E i j * ‖y j‖ + f i := fun i =>
    add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hE i j) (norm_nonneg _)) (hf i)
  have hle : ∀ i, ‖(b - A *ᵥ y) i‖ / (∑ j, E i j * ‖y j‖ + f i) ≤
      ⨆ i, ‖(b - A *ᵥ y) i‖ / (∑ j, E i j * ‖y j‖ + f i) := fun i =>
    le_ciSup (Set.finite_range fun i => ‖(b - A *ᵥ y) i‖ / (∑ j, E i j * ‖y j‖ + f i)).bddAbove i
  obtain ⟨ΔA, Δb, hΔA, hΔb, h⟩ :=
    exists_norm_le_div_mul_and_add_mulVec_eq_add A y b E f hE hf hzero
  refine ⟨⟨Real.iSup_nonneg fun i => div_nonneg (norm_nonneg _) (hD0 i), ΔA, Δb,
    fun i j => (hΔA i j).trans (mul_le_mul_of_nonneg_right (hle i) (hE i j)),
    fun i => (hΔb i).trans (mul_le_mul_of_nonneg_right (hle i) (hf i)), h⟩, ?_⟩
  rintro ε ⟨hε, ΔA, Δb, hΔA, hΔb, h⟩
  refine Real.iSup_le (fun i => div_le_of_le_mul₀ (hD0 i) hε ?_) hε
  exact norm_sub_mulVec_apply_le (hΔA i) (hΔb i) (congrFun h i)

end Matrix
