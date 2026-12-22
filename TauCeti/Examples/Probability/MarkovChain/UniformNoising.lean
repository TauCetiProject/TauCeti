/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.UniformRates
public import Mathlib.LinearAlgebra.Matrix.Notation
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

Without positivity of the masses the reversed rates can be unbounded. Started from the point mass
at `0`, the law at time `t` is
`((1 + 2 exp (-3 t)) / 3, (1 - exp (-3 t)) / 3, (1 - exp (-3 t)) / 3)`, which vanishes off `0` at
`t = 0`. The reversed rate from `1` to `0` at reversed time `s` is
`(1 + 2 exp (-3 (T - s))) / (1 - exp (-3 (T - s)))`, and it tends to infinity as `s` increases
to `T` (`TauCeti.Examples.UniformNoising.tendsto_reversedRate_pointMarginal_one_zero`).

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
  have hfun : marginal = fun t j ↦ 1 / 3 + Real.exp (-3 * t) * (initial j - 1 / 3) :=
    funext fun t ↦ funext (marginal_apply t)
  rw [hasDerivAt_pi]
  intro j
  have he : HasDerivAt (fun t ↦ Real.exp (-3 * t)) (Real.exp (-3 * t) * -3) t := by
    simpa using ((hasDerivAt_id t).const_mul (-3)).exp
  rw [hfun]
  refine ((he.mul_const (initial j - 1 / 3)).const_add (1 / 3)).congr_deriv ?_
  fin_cases j <;> simp [rates, vecMul, dotProduct, Fin.sum_univ_three, initial] <;> ring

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

end TauCeti.Examples.UniformNoising
