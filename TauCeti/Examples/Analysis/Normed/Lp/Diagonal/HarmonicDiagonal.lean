/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Normed.Lp.Diagonal.Positive

/-!
# Examples: the diagonal map `diag(1/(n + 1))` of `ℓ²`

The space `ℓ² = ℓ²(ℕ, 𝕜)` over an `RCLike` field `𝕜`, its coordinate vectors `eₙ = lp.single 2 n 1`
and the diagonal map `j = diag(1/(n + 1))`, `(j u)ₙ = uₙ / (n + 1)`.

* `TauCeti.Examples.HarmonicDiagonal.j_apply`, `TauCeti.Examples.HarmonicDiagonal.j_single`: how
  `j` acts on coordinates and on multiples of `eₙ`.
* `TauCeti.Examples.HarmonicDiagonal.sub_j_apply`: the coordinates `n uₙ / (n + 1)` of `u - j u`.
* `TauCeti.Examples.HarmonicDiagonal.isCompactOperator_j`: `j` is compact, as its coefficients
  tend to `0`.
* `TauCeti.Examples.HarmonicDiagonal.injective_j`, `TauCeti.Examples.HarmonicDiagonal.denseRange_j`:
  `j` is injective and, being self-adjoint, of dense range.
* `TauCeti.Examples.HarmonicDiagonal.norm_j_le`: `‖j u‖ ≤ ‖u‖`.
-/

public section

noncomputable section

open scoped lp ENNReal NNReal

namespace TauCeti.Examples.HarmonicDiagonal

variable {𝕜 : Type*} [RCLike 𝕜]

variable (𝕜) in
/-- The space `ℓ²(ℕ, 𝕜)`. -/
abbrev L2 : Type _ := ℓ^2(ℕ, 𝕜)

variable (𝕜) in
/-- The coordinate vector `eₙ` of `ℓ²`. -/
abbrev e (n : ℕ) : L2 𝕜 := lp.single 2 n 1

/-- The coordinate vectors have norm `1`. -/
theorem norm_e (n : ℕ) : ‖e 𝕜 n‖ = 1 := by simp [e, lp.norm_single]

variable (𝕜) in
/-- The compact diagonal map `j = diag(1/(n + 1))` of `ℓ²`. -/
def j : L2 𝕜 →L[𝕜] L2 𝕜 := lp.diagonalCLM (lp.ofAntitone 𝕜 antitone_one_div_add_one)

/-- `j` divides the `n`-th coordinate by `n + 1`. -/
@[simp]
theorem j_apply (u : L2 𝕜) (n : ℕ) : j 𝕜 u n = u n / (n + 1) := by
  simp [j, lp.ofAntitone_apply, div_eq_inv_mul]

/-- The coordinates of `u - j u` are `uₙ - uₙ / (n + 1) = n (uₙ / (n + 1))`. -/
theorem sub_j_apply (u : L2 𝕜) (n : ℕ) : (u - j 𝕜 u) n = n * (u n / (n + 1)) := by
  have hn : (n : 𝕜) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  rw [FunLike.coe_sub, Pi.sub_apply, j_apply]
  field_simp
  ring

/-- `j` maps `a eₙ` to `(a / (n + 1)) eₙ`. -/
@[simp]
theorem j_single (n : ℕ) (a : 𝕜) : j 𝕜 (lp.single 2 n a) = lp.single 2 n (a / (n + 1)) := by
  simp [j, lp.ofAntitone_apply, div_eq_inv_mul]

/-- `j` is compact, since its coefficients tend to `0`. -/
theorem isCompactOperator_j : IsCompactOperator (j 𝕜) := by
  refine lp.isCompactOperator_diagonalCLM _ ?_
  simp only [lp.norm_ofAntitone_apply, Nat.cofinite_eq_atTop]
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

/-- `j` is injective, since no coefficient vanishes. -/
theorem injective_j : Function.Injective (j 𝕜) :=
  (lp.injective_diagonalCLM_ofAntitone_iff 𝕜 _).2 fun n ↦ by positivity

/-- `j` has dense range, since it is self-adjoint and injective. -/
theorem denseRange_j : DenseRange (j 𝕜) := by
  refine ContinuousLinearMap.adjoint_injective_iff_denseRange.1 ?_
  rw [j, (lp.isPositive_diagonalCLM_ofAntitone (𝕜 := 𝕜) antitone_one_div_add_one).isSelfAdjoint
    |>.adjoint_eq]
  exact injective_j

/-- `‖j u‖ ≤ ‖u‖`. -/
theorem norm_j_le (u : L2 𝕜) : ‖j 𝕜 u‖ ≤ ‖u‖ := by
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  rw [j, lp.norm_diagonalCLM]
  refine lp.norm_le_of_forall_le zero_le_one fun n ↦ ?_
  rw [lp.norm_ofAntitone_apply]
  simp only [one_div, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
  exact inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])

end TauCeti.Examples.HarmonicDiagonal
