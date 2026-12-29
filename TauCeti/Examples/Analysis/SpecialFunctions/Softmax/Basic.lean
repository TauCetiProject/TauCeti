/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Softmax.Lipschitz
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Checks for the softmax map, its Jacobian and its Lipschitz constant

This file evaluates the softmax map `TauCeti.softmax` and its Jacobian
`TauCeti.softmaxJacobian` at small explicit points, and checks the edge cases of the general
theorems about them.

* At `z = 0` on four coordinates the softmax is uniform and its Jacobian has diagonal entries
  `3/16` and off-diagonal entries `-1/16`. On one coordinate the softmax is the constant `1`,
  its Jacobian vanishes, and it is `0`-Lipschitz.
* The softmax of `(log 1, log 2, log 3)` is `(1/6, 1/3, 1/2)`; its Jacobian is written out in
  exact arithmetic, has constant vectors in its kernel, and has rank `2`. On one coordinate the
  kernel is the whole line, the range is `0`, and the rank is `0`.
* On three coordinates at `(log 2, 0, 0)` the softmax is `(1/2, 1/4, 1/4)` and its Jacobian has
  sup-norm operator norm `1/2`, while its Euclidean operator norm is below `1/2`. On two
  coordinates the Euclidean operator norm is `1/2` at `(0, 0)`, where `(1, -1)` is an eigenvector
  of the Jacobian for `1/2`, and below `1/2` at `(0, 1)`. With at least two coordinates, `1/2` is
  the least Lipschitz constant of the softmax for the sup norm and for the Euclidean norm, so the
  Euclidean constant `1` of Gao and Pavel is not sharp.
* *Logistic regression.* On two coordinates the second softmax coordinate is the logistic
  function `Real.sigmoid` of `z₁ - z₀`. As a function of `(z₀, z₁)` with the sup norm it is
  `1/2`-Lipschitz, and `1/2` is its least Lipschitz constant.

## References

* B. Gao and L. Pavel, *On the properties of the softmax function with application in game
  theory and reinforcement learning*, arXiv:1704.00805v4, 2018, Propositions 2 and 4.
* P. Nair, *Softmax is 1/2-Lipschitz: a tight bound across all ℓp norms*, arXiv:2510.23012v1,
  2025, Theorem 1 and Proposition 2.
-/

public section

open Matrix
open scoped NNReal

namespace TauCeti.Examples.Softmax

open TauCeti

/-! ### The Jacobian at the origin and on one coordinate -/

/-- At `z = 0` on four coordinates the softmax is uniform. -/
example : softmax (fun _ : Fin 4 ↦ (0 : ℝ)) = fun _ ↦ 4⁻¹ := by
  rw [softmax_const, Fintype.card_fin]
  norm_num

/-- At `z = 0` on four coordinates, `∂ softmax(z)_i / ∂ z_j` is `3/16` for `i = j` and `-1/16`
otherwise. -/
example (i j : Fin 4) :
    fderiv ℝ (softmax : (Fin 4 → ℝ) → Fin 4 → ℝ) (fun _ ↦ 0) (Pi.single j 1) i =
      if i = j then 3 / 16 else -1 / 16 := by
  rw [fderiv_softmax_apply, softmax_const, Fintype.card_fin, mulVec_single_one, col_apply,
    softmaxJacobian_apply]
  split_ifs <;> norm_num

/-- On one coordinate the softmax is the constant `1`. -/
example (z : Fin 1 → ℝ) : softmax z = 1 := by
  funext i
  rw [softmax_apply, Fin.sum_univ_one, Subsingleton.elim i 0, div_self (Real.exp_pos _).ne',
    Pi.one_apply]

/-- On one coordinate the softmax Jacobian `diagonal p - vecMulVec p p` vanishes, and so does the
derivative of the softmax. -/
example (z : Fin 1 → ℝ) : fderiv ℝ (softmax : (Fin 1 → ℝ) → Fin 1 → ℝ) z = 0 := by
  have h1 : softmax z 0 = 1 := by simpa using sum_softmax z
  ext v i
  rw [fderiv_softmax_apply, softmaxJacobian_mulVec, Subsingleton.elim i 0]
  simp [dotProduct, h1]

/-- On one coordinate the softmax is `0`-Lipschitz; the lower bound `1/2` of
`TauCeti.inv_two_le_of_lipschitzWith_softmax` needs two coordinates. -/
example : LipschitzWith 0 (softmax : (Fin 1 → ℝ) → Fin 1 → ℝ) := by
  have h : (softmax : (Fin 1 → ℝ) → Fin 1 → ℝ) = fun _ ↦ 1 := by
    funext z i
    simpa [Subsingleton.elim i 0] using sum_softmax z
  rw [h]
  exact LipschitzWith.const 1

/-! ### Kernel, range and rank -/

/-- The softmax of `(log 1, log 2, log 3)` is `(1/6, 1/3, 1/2)`. -/
theorem softmax_log_one_two_three :
    softmax (fun i ↦ Real.log (![1, 2, 3] i)) = ![1 / 6, 1 / 3, 1 / 2] := by
  rw [softmax_log fun i ↦ by fin_cases i <;> norm_num]
  funext i
  fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num

/-- The softmax Jacobian at `p = (1/6, 1/3, 1/2)`, in exact arithmetic. -/
theorem softmaxJacobian_one_sixth_one_third_one_half :
    softmaxJacobian ![(1 : ℝ) / 6, 1 / 3, 1 / 2] =
      !![5 / 36, -1 / 18, -1 / 12; -1 / 18, 2 / 9, -1 / 6; -1 / 12, -1 / 6, 1 / 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Each row of the softmax Jacobian at `(log 1, log 2, log 3)` sums to `0`: the constant vector
is in the kernel. -/
example :
    !![(5 : ℝ) / 36, -1 / 18, -1 / 12; -1 / 18, 2 / 9, -1 / 6; -1 / 12, -1 / 6, 1 / 4] *ᵥ
      (fun _ ↦ 1) = 0 := by
  rw [← softmaxJacobian_one_sixth_one_third_one_half, ← softmax_log_one_two_three]
  have h := ker_toLin'_softmaxJacobian_softmax (fun i : Fin 3 ↦ Real.log (![1, 2, 3] i))
  simpa using h.ge (Submodule.mem_span_singleton_self _)

/-- The softmax Jacobian at `(log 1, log 2, log 3)` has rank `2`. -/
example :
    (!![(5 : ℝ) / 36, -1 / 18, -1 / 12; -1 / 18, 2 / 9, -1 / 6; -1 / 12, -1 / 6, 1 / 4]).rank =
      2 := by
  rw [← softmaxJacobian_one_sixth_one_third_one_half, ← softmax_log_one_two_three,
    rank_softmaxJacobian_softmax, Fintype.card_fin]

/-- On one coordinate the kernel of the softmax Jacobian is the whole line. -/
example (z : Fin 1 → ℝ) : LinearMap.ker (toLin' (softmaxJacobian (softmax z))) = ⊤ := by
  rw [ker_toLin'_softmaxJacobian_softmax, eq_top_iff]
  intro v _
  rw [Submodule.mem_span_singleton]
  exact ⟨v 0, funext fun i ↦ by simp [Subsingleton.elim i 0]⟩

/-- On one coordinate the range of the softmax Jacobian is `0`. -/
example (z : Fin 1 → ℝ) : LinearMap.range (toLin' (softmaxJacobian (softmax z))) = ⊥ := by
  ext v
  rw [mem_range_toLin'_softmaxJacobian_softmax_iff, Fin.sum_univ_one, Submodule.mem_bot]
  exact ⟨fun h ↦ funext fun i ↦ by simpa [Subsingleton.elim i 0] using h, fun h ↦ by simp [h]⟩

/-- On one coordinate the softmax Jacobian has rank `0 = 1 - 1`. -/
example (z : Fin 1 → ℝ) : (softmaxJacobian (softmax z)).rank = 0 := by
  rw [rank_softmaxJacobian_softmax, Fintype.card_fin]

/-! ### The Lipschitz constant `1/2` -/

/-- On three coordinates the softmax of `(log 2, 0, 0)` is `(1/2, 1/4, 1/4)`. -/
example : softmax (Pi.single (0 : Fin 3) (Real.log 2)) = ![1 / 2, 1 / 4, 1 / 4] := by
  funext i
  fin_cases i <;> simp [softmax_apply, Fin.sum_univ_three, Real.exp_log] <;> norm_num

/-- On three coordinates the derivative of the softmax at `(log 2, 0, 0)` has sup-norm operator
norm `1/2`. -/
example :
    ‖fderiv ℝ (softmax : (Fin 3 → ℝ) → Fin 3 → ℝ) (Pi.single 0 (Real.log 2))‖ = 2⁻¹ := by
  have h := norm_fderiv_softmax_single_log (ι := Fin 3) (by simp) 0
  norm_num at h
  rwa [one_div] at h

/-- On three coordinates the derivative of the Euclidean softmax at `(log 2, 0, 0)` has operator
norm below `1/2`. -/
example :
    ‖fderiv ℝ softmaxL2 (WithLp.toLp 2 (Pi.single (0 : Fin 3) (Real.log 2)))‖ < 2⁻¹ := by
  refine (norm_fderiv_softmaxL2_le _).lt_of_ne fun h ↦ ?_
  rw [norm_fderiv_softmaxL2_eq_inv_two_iff, Fintype.card_fin] at h
  exact absurd h.1 (by norm_num)

/-- On two coordinates the softmax Jacobian at `(0, 0)` sends `(1, -1)` to `(1/2, -1/2)`. -/
example :
    softmaxJacobian (softmax (fun _ : Fin 2 ↦ (0 : ℝ))) *ᵥ ![1, -1] = ![1 / 2, -1 / 2] := by
  rw [softmax_const, Fintype.card_fin, softmaxJacobian_mulVec]
  funext i
  fin_cases i <;> norm_num [dotProduct, Fin.sum_univ_two]

/-- On two coordinates the derivative of the Euclidean softmax at `(0, 0)` has operator norm
`1/2`. -/
example : ‖fderiv ℝ softmaxL2 (WithLp.toLp 2 (fun _ : Fin 2 ↦ (0 : ℝ)))‖ = 2⁻¹ := by
  rw [norm_fderiv_softmaxL2_eq_inv_two_iff, Fintype.card_fin]
  exact ⟨rfl, 0, 1, by decide, rfl⟩

/-- On two coordinates the derivative of the Euclidean softmax at `(0, 1)` has operator norm
below `1/2`. -/
example : ‖fderiv ℝ softmaxL2 (WithLp.toLp 2 ![(0 : ℝ), 1])‖ < 2⁻¹ := by
  refine (norm_fderiv_softmaxL2_le _).lt_of_ne fun h ↦ ?_
  obtain ⟨-, i, j, hij, h⟩ := (norm_fderiv_softmaxL2_eq_inv_two_iff _).1 h
  fin_cases i <;> fin_cases j <;> simp_all

/-- With at least two coordinates, `1/2` is the least Lipschitz constant of the softmax for the
sup norm. -/
example {ι : Type*} [Fintype ι] (hι : 2 ≤ Fintype.card ι) :
    IsLeast {K : ℝ≥0 | LipschitzWith K (softmax : (ι → ℝ) → ι → ℝ)} 2⁻¹ :=
  ⟨lipschitzWith_softmax, fun _ hK ↦ inv_two_le_of_lipschitzWith_softmax hι hK⟩

/-- With at least two coordinates, `1/2` is the least Lipschitz constant of the softmax for the
Euclidean norm; in particular the constant `1` of Gao and Pavel is not sharp. -/
example {ι : Type*} [Fintype ι] (hι : 2 ≤ Fintype.card ι) :
    IsLeast {K : ℝ≥0 | LipschitzWith K (softmaxL2 (ι := ι))} 2⁻¹ :=
  ⟨lipschitzWith_softmaxL2, fun _ hK ↦ inv_two_le_of_lipschitzWith_softmaxL2 hι hK⟩

/-! ### Logistic regression -/

/-- On two coordinates the second softmax coordinate is the logistic function of `z₁ - z₀`. -/
theorem softmax_apply_one_eq_sigmoid (z : Fin 2 → ℝ) : softmax z 1 = Real.sigmoid (z 1 - z 0) := by
  rw [softmax_apply, Fin.sum_univ_two, Real.sigmoid_def, neg_sub, Real.exp_sub]
  field_simp
  ring

/-- The logistic function of `z₁ - z₀` is `1/2`-Lipschitz in `(z₀, z₁)` for the sup norm. -/
theorem lipschitzWith_sigmoid_sub :
    LipschitzWith 2⁻¹ fun z : Fin 2 → ℝ ↦ Real.sigmoid (z 1 - z 0) := by
  simp_rw [← softmax_apply_one_eq_sigmoid]
  simpa [Function.comp_def] using
    (LipschitzWith.eval (X := fun _ : Fin 2 ↦ ℝ) 1).comp lipschitzWith_softmax

/-- The constant `1/2` is the least Lipschitz constant of `(z₀, z₁) ↦ sigmoid (z₁ - z₀)` for the
sup norm: at `z = 0` its derivative sends `(-1, 1)`, of sup norm `1`, to `1/2`. -/
example : IsLeast {K : ℝ≥0 | LipschitzWith K fun z : Fin 2 → ℝ ↦ Real.sigmoid (z 1 - z 0)} 2⁻¹ := by
  refine ⟨lipschitzWith_sigmoid_sub, fun K hK ↦ ?_⟩
  simp_rw [← softmax_apply_one_eq_sigmoid] at hK
  set L : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 1).comp (fderiv ℝ softmax fun _ : Fin 2 ↦ (0 : ℝ))
  have hd : HasFDerivAt (fun z : Fin 2 → ℝ ↦ softmax z 1) L fun _ ↦ 0 :=
    (hasFDerivAt_apply 1 _).comp _ (differentiable_softmax _).hasFDerivAt
  have hv : L ![-1, 1] = 2⁻¹ := by
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      fderiv_softmax_apply, softmax_const, softmaxJacobian_mulVec]
    simp [dotProduct, Fin.sum_univ_two]
  have hn : ‖(![-1, 1] : Fin 2 → ℝ)‖ = 1 := by
    simp [Pi.norm_def, Fin.univ_succ]
  have h1 : (2⁻¹ : ℝ) ≤ ‖L‖ := by
    have := L.le_opNorm ![-1, 1]
    rwa [hv, hn, mul_one, Real.norm_of_nonneg (by norm_num)] at this
  have h2 : ‖L‖ ≤ K := hd.fderiv ▸ norm_fderiv_le_of_lipschitz ℝ hK
  exact_mod_cast h1.trans h2

end TauCeti.Examples.Softmax
