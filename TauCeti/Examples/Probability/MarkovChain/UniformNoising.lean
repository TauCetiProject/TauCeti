/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.UniformRates
public import Mathlib.Algebra.Group.Translate
public import Mathlib.LinearAlgebra.Matrix.Notation
import TauCeti.LinearAlgebra.Matrix.Diagonal
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Example: reversing uniform noising on three states

Take the uniform rates `Q = J - 3 • 1` on `Fin 3`, with rate `1` between any two distinct states,
the initial law `p(0) = (1/2, 1/3, 1/6)` and the horizon `T = (log 2) / 3`, so that
`exp (-3 T) = 1/2`. By `TauCeti.Probability.vecMul_propagator_smul_uniformRate_apply` the law at
time `t` is `p(t) = 1/3 + exp (-3 t) (p(0) - 1/3)`, positive for all `t ≥ 0`, and
`p(T) = (5/12, 1/3, 1/4)`.

These masses satisfy the hypotheses of
`TauCeti.Probability.isQMatrix_reversedRate_and_hasDerivWithinAt` on `[0, T]`, so the reversed
rates are Q-matrices and `s ↦ p(T - s)` solves their forward equation. Off the diagonal the
reversed rates are the ratios `p_j (T - s) / p_i (T - s)`, the quantities that discrete-state
diffusion models learn. They depend on time although `Q` does not:

* at `s = 0` the rows are `(-7/5, 4/5, 3/5)`, `(5/4, -2, 3/4)` and `(5/3, 4/3, -3)`;
* at `s = T` the rows are `(-1, 2/3, 1/3)`, `(3/2, -2, 1/2)` and `(3, 2, -5)`.

The diagonal of the reversed rates cannot be taken from `Q`: at `s = 0` the conjugated transpose
`D⁻¹ Qᵀ D` by the masses `p(T)` has its first row summing to `-3/5`
(`TauCeti.Examples.UniformNoising.sum_diagonal_inv_mul_transpose_mul_horizon_zero`).

Without positivity of the masses the reversed rates can be unbounded. Started from the point mass
at `0`, the law at time `t` is
`((1 + 2 exp (-3 t)) / 3, (1 - exp (-3 t)) / 3, (1 - exp (-3 t)) / 3)`, which vanishes off `0` at
`t = 0`. The reversed rate from `1` to `0` at reversed time `s` is
`(1 + 2 exp (-3 (T - s))) / (1 - exp (-3 (T - s)))`, and it tends to infinity as `s` increases
to `T` (`TauCeti.Examples.UniformNoising.tendsto_reversedRate_pointMarginal_one_zero`). At
`s = T` itself every reversed rate is `0`: those out of `0` because the other masses vanish, and
those out of `1` and `2` by division by their zero masses. The law read backwards then no longer
solves the forward equation of the reversed rates: its derivative there is
`(2, -1, -1)` (`TauCeti.Examples.UniformNoising.not_hasDerivWithinAt_pointMarginal_horizon`). So
the positivity of the masses on all of `[0, T]` cannot be dropped from
`TauCeti.Probability.isQMatrix_reversedRate_and_hasDerivWithinAt`.

Every mass is positive at positive times. On `[δ, δ + L]` with `δ > 0`, the reversed law and
stochastic transition matrices solve their forward equations in the shifted time coordinate, with
reversed time running from `0` to `L`
(`isQMatrix_reversedRate_and_hasDerivWithinAt_translate_pointMarginal` and
`reversedTransition_translate_pointMarginal_forward_and_mem_rowStochastic`).

## References

* A. Campbell et al., *A continuous time framework for discrete denoising models*,
  NeurIPS 2022, arXiv:2205.14987v2, §4.1, p. 5 (uniform rates).
-/

public section

noncomputable section

open Matrix Set TauCeti.Probability

namespace TauCeti.Examples.UniformNoising

/-- The uniform rates on three states, `J - 3 • 1`, at every time. -/
def rates : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
  fun _ ↦ (1 : ℝ) • uniformRate (Fin 3)

/-- The constant uniform rates form a Q-matrix at every time. -/
theorem isQMatrix_rates (t : ℝ) : (rates t).IsQMatrix := by
  simp [rates, isQMatrix_uniformRate]

/-- The uniform rates are continuous in time. -/
@[fun_prop]
theorem continuous_rates : Continuous rates := by
  unfold rates
  exact continuous_const

/-- The initial law `(1/2, 1/3, 1/6)`. -/
def initial : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]

/-- The law at time `t` of the chain started from `initial` with the uniform rates. -/
def marginal (t : ℝ) : Fin 3 → ℝ := initial ᵥ* propagator rates 0 t

/-- The horizon `(log 2) / 3`, at which `exp (-3 T) = 1/2`. -/
def horizon : ℝ := Real.log 2 / 3

/-- The law at time `t` relaxes to the uniform law: `p(t) = 1/3 + exp (-3 t) (p(0) - 1/3)`. -/
theorem marginal_apply (t : ℝ) (j : Fin 3) :
    marginal t j = 1 / 3 + Real.exp (-3 * t) * (initial j - 1 / 3) := by
  unfold marginal rates
  rw [vecMul_propagator_smul_uniformRate_apply (β := fun _ ↦ 1) continuousOn_const]
  simp [initial, Fin.sum_univ_three]
  norm_num

/-- At time zero the law is the initial law. -/
theorem marginal_zero : marginal 0 = initial := by
  rw [marginal, propagator_self, vecMul_one]

/-- At the horizon the law is `(5/12, 1/3, 1/4)`. -/
theorem marginal_horizon : marginal horizon = ![5 / 12, 1 / 3, 1 / 4] := by
  have h : Real.exp (-3 * horizon) = 1 / 2 := by
    rw [horizon, show -3 * (Real.log 2 / 3) = -Real.log 2 by ring, Real.exp_neg,
      Real.exp_log two_pos, one_div]
  ext j
  rw [marginal_apply, h]
  fin_cases j <;> simp [initial] <;> norm_num

/-- For `t ≥ 0` every mass of the law at time `t` is positive. -/
theorem marginal_pos {t : ℝ} (ht : 0 ≤ t) (j : Fin 3) : 0 < marginal t j := by
  have h1 : Real.exp (-3 * t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h0 : 0 < Real.exp (-3 * t) := Real.exp_pos _
  rw [marginal_apply]
  generalize Real.exp (-3 * t) = e at h0 h1
  fin_cases j <;> simp [initial] <;> nlinarith

/-- The law solves the forward equation `p' = p ᵥ* Q` at every time. -/
theorem hasDerivAt_marginal (t : ℝ) : HasDerivAt marginal (marginal t ᵥ* rates t) t := by
  unfold marginal
  exact hasDerivAt_vecMul_propagator continuous_rates initial 0 t

/-- **The reversed uniform noising chain.** On `[0, T]` the reversed rates are Q-matrices, and
the law read backwards, `s ↦ p(T - s)`, solves their forward equation. -/
theorem isQMatrix_reversedRate_and_hasDerivWithinAt {s : ℝ} (hs : s ∈ Icc 0 horizon) :
    (reversedRate rates marginal horizon s).IsQMatrix ∧
      HasDerivWithinAt (fun t ↦ marginal (horizon - t))
        (marginal (horizon - s) ᵥ* reversedRate rates marginal horizon s) (Icc 0 horizon) s :=
  TauCeti.Probability.isQMatrix_reversedRate_and_hasDerivWithinAt
    (fun _ _ ↦ (isQMatrix_uniformRate _).smul zero_le_one)
    (fun _ ht ↦ marginal_pos ht.1) (fun t _ ↦ (hasDerivAt_marginal t).hasDerivWithinAt) hs

/-- Off the diagonal the reversed rates are ratios of masses, `p_j (T - s) / p_i (T - s)`. -/
theorem reversedRate_apply_of_ne (s : ℝ) {i j : Fin 3} (hij : i ≠ j) :
    reversedRate rates marginal horizon s i j =
      marginal (horizon - s) j / marginal (horizon - s) i := by
  unfold rates
  rw [reversedRate_smul_uniformRate_apply_of_ne (fun _ ↦ 1) marginal horizon s hij, one_mul]

/-- At reversed time `0` the reversed rates are computed from `p(T) = (5/12, 1/3, 1/4)`. -/
theorem reversedRate_zero :
    reversedRate rates marginal horizon 0 =
      !![-7 / 5, 4 / 5, 3 / 5; 5 / 4, -2, 3 / 4; 5 / 3, 4 / 3, -3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [TauCeti.Probability.reversedRate_def, marginal_horizon, rates,
      Finset.sum_erase_eq_sub, Fin.sum_univ_three] <;> norm_num

/-- At reversed time `T` the reversed rates are computed from `p(0) = (1/2, 1/3, 1/6)`. -/
theorem reversedRate_horizon :
    reversedRate rates marginal horizon horizon =
      !![-1, 2 / 3, 1 / 3; 3 / 2, -2, 1 / 2; 3, 2, -5] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [TauCeti.Probability.reversedRate_def, marginal_zero, initial, rates,
      Finset.sum_erase_eq_sub, Fin.sum_univ_three] <;> norm_num

/-- **The diagonal of the reversed rates is not that of `Q`.** At reversed time `0` the
conjugated transpose `D⁻¹ Qᵀ D` of the rates by the masses `p(T) = (5/12, 1/3, 1/4)` has its
first row summing to `-3/5`, the relative velocity `(p(T) ᵥ* Q) 0 / p(T) 0`. So it is not a rate
matrix, unlike the reversed rates `reversedRate rates marginal horizon 0`. -/
theorem sum_diagonal_inv_mul_transpose_mul_horizon_zero :
    ∑ j, (diagonal (marginal horizon)⁻¹ * (rates horizon)ᵀ *
      diagonal (marginal horizon)) 0 j = -3 / 5 := by
  rw [sum_diagonal_inv_mul_transpose_mul_apply, marginal_horizon]
  simp [rates, vecMul, dotProduct, Fin.sum_univ_three, uniformRate_apply_self,
    uniformRate_apply_of_ne]
  norm_num

-- The same row sum, with `D⁻¹` the matrix inverse of the diagonal matrix of the masses.
example :
    ∑ j, ((diagonal (marginal horizon))⁻¹ * (rates horizon)ᵀ *
      diagonal (marginal horizon)) 0 j = -3 / 5 := by
  have ht : 0 ≤ horizon := by
    rw [horizon]
    positivity
  rw [(rates horizon).sum_inv_diagonal_mul_transpose_mul 0
    (fun _ i ↦ (marginal_pos ht i).ne'), marginal_horizon]
  norm_num [rates, vecMul_apply_eq_sum, Fin.sum_univ_three]

/-! ### Started from a point mass -/

/-- The law at time `t` of the chain started at the state `0`. -/
def pointMarginal (t : ℝ) : Fin 3 → ℝ := (Pi.single 0 1 : Fin 3 → ℝ) ᵥ* propagator rates 0 t

/-- Started at `0`, the law at time `t` is `1/3 + exp (-3 t) (δ₀ - 1/3)`, that is
`((1 + 2 exp (-3 t)) / 3, (1 - exp (-3 t)) / 3, (1 - exp (-3 t)) / 3)`. -/
theorem pointMarginal_apply (t : ℝ) (j : Fin 3) :
    pointMarginal t j = 1 / 3 + Real.exp (-3 * t) * ((Pi.single 0 1 : Fin 3 → ℝ) j - 1 / 3) := by
  unfold pointMarginal rates
  rw [vecMul_propagator_smul_uniformRate_apply (β := fun _ ↦ 1) continuousOn_const]
  simp

/-- At time zero all the mass is at state `0`. -/
@[simp]
theorem pointMarginal_zero : pointMarginal 0 = Pi.single 0 1 := by
  simp [pointMarginal]

/-- Starting from state `0`, all three states have positive mass at every positive time. -/
theorem pointMarginal_pos {t : ℝ} (ht : 0 < t) (j : Fin 3) : 0 < pointMarginal t j := by
  rw [pointMarginal_apply]
  rcases eq_or_ne j 0 with rfl | hj
  · rw [Pi.single_eq_same]
    linarith [Real.exp_pos (-3 * t)]
  · rw [Pi.single_eq_of_ne hj]
    have h : Real.exp (-3 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith

/-- The point-mass solution satisfies the forward equation even at time zero. -/
theorem hasDerivAt_pointMarginal (t : ℝ) :
    HasDerivAt pointMarginal (pointMarginal t ᵥ* rates t) t := by
  unfold pointMarginal
  exact hasDerivAt_vecMul_propagator continuous_rates (Pi.single 0 1) 0 t

/-- Started at `0`, the reversed rate from `1` to `0` at reversed time `s` is
`(1 + 2 exp (-3 (T - s))) / (1 - exp (-3 (T - s)))`. -/
theorem reversedRate_pointMarginal_one_zero (s : ℝ) :
    reversedRate rates pointMarginal horizon s 1 0 =
      (1 + 2 * Real.exp (-3 * (horizon - s))) / (1 - Real.exp (-3 * (horizon - s))) := by
  unfold rates
  rw [reversedRate_smul_uniformRate_apply_of_ne (fun _ ↦ 1) pointMarginal horizon s (by decide),
    one_mul, pointMarginal_apply, pointMarginal_apply]
  simp only [Pi.single_eq_same, ne_eq, one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne]
  field_simp
  ring

/-- At reversed time `T`, where the law is the point mass at `0`, every reversed rate vanishes:
the flux into `0` from the empty states is zero, and the rates out of the empty states divide by
their zero masses. -/
theorem reversedRate_pointMarginal_horizon :
    reversedRate rates pointMarginal horizon horizon = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [TauCeti.Probability.reversedRate_def, pointMarginal_zero, Finset.sum_erase_eq_sub,
      Fin.sum_univ_three]

/-- **Positivity of the masses is needed for the reversed forward equation.** Started at `0`, the
rates are Q-matrices and the law solves the forward equation (`hasDerivAt_pointMarginal`), and
its masses are positive at every time in `(0, T]` (`pointMarginal_pos`) but not at time `0`. At
reversed time `T` the law read backwards does not solve the forward equation of the reversed
rates: its derivative is `-(δ₀ ᵥ* Q) = (2, -1, -1)`, while the reversed rates vanish there. -/
theorem not_hasDerivWithinAt_pointMarginal_horizon :
    ¬ HasDerivWithinAt (fun s ↦ pointMarginal (horizon - s))
      (pointMarginal (horizon - horizon) ᵥ* reversedRate rates pointMarginal horizon horizon)
      (Icc 0 horizon) horizon := by
  intro h
  have hT : 0 < horizon := by rw [horizon]; positivity
  have hd := ((hasDerivAt_pointMarginal (horizon - horizon)).comp_const_sub horizon
    horizon).hasDerivWithinAt (s := Icc 0 horizon)
  have heq := (uniqueDiffOn_Icc hT horizon (right_mem_Icc.2 hT.le)).eq_deriv _ h hd
  rw [reversedRate_pointMarginal_horizon, vecMul_zero, sub_self, pointMarginal_zero] at heq
  have h1 := congrFun heq 1
  simp [rates, uniformRate_apply_of_ne] at h1

/-- **Unbounded reversed rates.** Started at `0`, the law at time `0` vanishes off `0`, so the
masses are not positive on all of `[0, T]`, and the reversed rate from `1` to `0` tends to infinity
as the reversed time increases to `T`. -/
theorem tendsto_reversedRate_pointMarginal_one_zero :
    Filter.Tendsto (fun s ↦ reversedRate rates pointMarginal horizon s 1 0)
      (nhdsWithin horizon (Iio horizon)) Filter.atTop := by
  simp only [reversedRate_pointMarginal_one_zero, div_eq_mul_inv]
  have hc : Continuous fun s ↦ Real.exp (-3 * (horizon - s)) := by fun_prop
  have hnum : Filter.Tendsto (fun s ↦ 1 + 2 * Real.exp (-3 * (horizon - s)))
      (nhdsWithin horizon (Iio horizon)) (nhds 3) :=
    ((continuous_const.add (continuous_const.mul hc)).tendsto' horizon 3
      (by norm_num)).mono_left nhdsWithin_le_nhds
  have hden : Filter.Tendsto (fun s ↦ 1 - Real.exp (-3 * (horizon - s)))
      (nhdsWithin horizon (Iio horizon)) (nhdsWithin 0 (Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((continuous_const.sub hc).tendsto' horizon 0
      (by simp)).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [mem_Ioi, sub_pos, Real.exp_lt_one_iff]
    linarith [mem_Iio.1 hs]
  exact hnum.pos_mul_atTop (by norm_num) (tendsto_inv_nhdsGT_zero.comp hden)

-- At the endpoint division by zero wipes out row 1. The reversed equation predicts
-- zero velocity at state 1, whereas the mass there has derivative -1.
example (T : ℝ) :
    reversedRate rates pointMarginal T T 1 = 0 ∧
      (pointMarginal 0 ᵥ* reversedRate rates pointMarginal T T) 1 = 0 ∧
      HasDerivAt (fun s ↦ pointMarginal (T - s) 1) (-1) T := by
  refine ⟨?_, ?_, ?_⟩
  · ext j
    simp [TauCeti.Probability.reversedRate_def, Matrix.reversedRate_def]
  · simp [TauCeti.Probability.reversedRate_def]
  · simpa [rates] using
      hasDerivAt_pi.mp (HasDerivAt.comp_const_sub T T (hasDerivAt_pointMarginal (T - T))) 1

/-! ### Reversal after a positive start time

For an interval `[δ, T]`, take `L = T - δ`. In the new time coordinate the law is
`translate (-δ) pointMarginal`, whose value at `t` is `pointMarginal (t + δ)`.
-/

/-- After a positive shift, all three masses are positive from time zero onwards. -/
theorem translate_pointMarginal_pos {δ : ℝ} (hδ : 0 < δ) :
    ∀ t ≥ 0, ∀ i, 0 < translate (-δ) pointMarginal t i := by
  intro t ht
  rw [translate_apply, sub_neg_eq_add]
  exact pointMarginal_pos (add_pos_of_nonneg_of_pos ht hδ)

/-- Translating the point-mass solution preserves the forward equation since the rates
are constant. -/
theorem hasDerivAt_translate_pointMarginal (a t : ℝ) :
    HasDerivAt (translate a pointMarginal) (translate a pointMarginal t ᵥ* rates t) t := by
  rw [funext (translate_apply a pointMarginal)]
  simpa only [rates] using
    HasDerivAt.comp_sub_const t a (hasDerivAt_pointMarginal (t - a))

/-- After shifting the start to `δ > 0`, the reversed rates are Q-matrices and the law
read backwards solves their forward equation on the entire interval `[0, L]`. -/
theorem isQMatrix_reversedRate_and_hasDerivWithinAt_translate_pointMarginal
    {δ L s : ℝ} (hδ : 0 < δ) (hs : s ∈ Icc 0 L) :
    (reversedRate rates (translate (-δ) pointMarginal) L s).IsQMatrix ∧
      HasDerivWithinAt (fun t ↦ translate (-δ) pointMarginal (L - t))
        (translate (-δ) pointMarginal (L - s) ᵥ*
          reversedRate rates (translate (-δ) pointMarginal) L s) (Icc 0 L) s :=
  TauCeti.Probability.isQMatrix_reversedRate_and_hasDerivWithinAt
    (fun t _ ↦ isQMatrix_rates t)
    (fun t ht ↦ translate_pointMarginal_pos hδ t ht.1)
    (fun t _ ↦ (hasDerivAt_translate_pointMarginal _ t).hasDerivWithinAt) hs

/-- After shifting the start to `δ > 0`, the reversed transitions from any `u ∈ [0, L]`
are stochastic and solve the forward equation from the identity on `[u, L]`. -/
theorem reversedTransition_translate_pointMarginal_forward_and_mem_rowStochastic
    {δ L u : ℝ} (hδ : 0 < δ) (hu : u ∈ Icc 0 L) :
    reversedTransition rates (translate (-δ) pointMarginal) L u u = 1 ∧
      (∀ v ∈ Icc u L, ∀ i j,
        HasDerivWithinAt (fun w ↦ reversedTransition rates (translate (-δ) pointMarginal) L u w i j)
          ((reversedTransition rates (translate (-δ) pointMarginal) L u v *
            reversedRate rates (translate (-δ) pointMarginal) L v) i j) (Icc u L) v) ∧
      ∀ v ∈ Icc u L,
        reversedTransition rates (translate (-δ) pointMarginal) L u v ∈ rowStochastic ℝ (Fin 3) :=
  reversedTransition_forward_and_mem_rowStochastic continuous_rates.continuousOn
    (fun t _ ↦ isQMatrix_rates t)
    (fun t _ ↦ (hasDerivAt_translate_pointMarginal _ t).hasDerivWithinAt)
    (fun t ht ↦ translate_pointMarginal_pos hδ t ht.1) hu

end TauCeti.Examples.UniformNoising
