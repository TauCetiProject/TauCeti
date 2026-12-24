/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Adaptive.Residual
import TauCeti.Analysis.ODE.Gronwall.Discrete

/-!
# Residual-controlled global error tolerance

Let `y` solve `y' = f (t, y)` on `[a, T]`, with `f t` `K`-Lipschitz, and let a mesh
`a = t_0 ≤ t_1 ≤ ⋯ ≤ t_N = T` carry continuous reconstructions `U n` on `[t_n, t_(n+1)]` that
agree at the common nodes. If *every* reconstruction has residual `‖U' - f (t, U)‖` at most the
same `τ`, the meshwise residual budget of `TauCeti.norm_sub_le_residualBudget` collapses to a
single Grönwall bound over the whole interval:

`‖y t - U n t‖ ≤ gronwallBound δ K τ (T - a) = exp (K (T - a)) δ + τ gronwallBound 0 K 1 (T - a)`,

where `δ` bounds the initial error. The individual steps do not enter, so a step-size controller
that accepts a step only when its certified residual is at most `τ` produces a global bound that is
fixed in advance.

Conversely, to meet a prescribed global error bound `Tol` one chooses the residual threshold

`τ = residualTolerance R K (T - a) = R / gronwallBound 0 K 1 (T - a)`,

where `R = Tol - exp (K (T - a)) δ` is the part of the budget not consumed by the initial error.
For `T > a` the denominator is positive, so a positive remaining budget gives a positive threshold,
and then the trajectory bound is exactly `exp (K (T - a)) δ + R = Tol`. For an exact initial state,
`δ = 0` and `R = Tol`. A nonzero initial error is propagated over the whole interval and cannot be
compensated by small residuals.

## Main definitions

* `TauCeti.residualTolerance R K x`: the residual threshold `R / gronwallBound 0 K 1 x`.

## Main results

* `TauCeti.residualTolerance_pos`: the threshold is positive for a positive remaining budget and a
  positive duration.
* `TauCeti.gronwallBound_residualTolerance`: the threshold consumes the remaining budget exactly,
  `gronwallBound δ K (residualTolerance R K x) x = δ exp (K x) + R`.
* `TauCeti.global_reconstruction_error_le_of_mem`, `TauCeti.global_reconstruction_error_le`: a
  uniform residual bound `τ` gives the uniform error bound `gronwallBound δ K τ (T - a)`, for a
  field that is Lipschitz on sets containing both curves, and on the whole space.
* `TauCeti.global_reconstruction_error_le_tolerance_of_mem`,
  `TauCeti.global_reconstruction_error_le_tolerance`: residuals at most
  `residualTolerance R K (T - a)` give the error bound `exp (K (T - a)) δ + R`.

## References

* H. Ranocha and J. Giesselmann, *Stability of step size control based on a posteriori error
  estimates*, arXiv:2307.12677v3, 2024, Section 2: residual indicators of continuous
  reconstructions and the global error bounds they certify.
-/

public section

open Finset Real
open Set (Icc Ico Ici)
open scoped NNReal

namespace TauCeti

/-! ### The residual threshold of a global error budget -/

/-- The *residual threshold* `R / gronwallBound 0 K 1 x` that spends the error budget `R` over a
time interval of length `x`, for a field with Lipschitz constant `K`: a reconstruction whose
residual is at most this threshold throughout, and which starts with error `δ`, stays within
`δ exp (K x) + R` of the solution (`TauCeti.global_reconstruction_error_le_tolerance`). -/
noncomputable def residualTolerance (R K x : ℝ) : ℝ :=
  R / gronwallBound 0 K 1 x

/-- The definition of `residualTolerance`, as an equation. -/
theorem residualTolerance_def (R K x : ℝ) :
    residualTolerance R K x = R / gronwallBound 0 K 1 x := (rfl)

/-- With Lipschitz constant `0`, the residual threshold spreads the budget uniformly over time. -/
@[simp]
theorem residualTolerance_K0 (R x : ℝ) : residualTolerance R 0 x = R / x := by
  simp [residualTolerance_def, gronwallBound_K0]

/-- Over a zero duration the residual threshold is `0`. -/
@[simp]
theorem residualTolerance_x0 (R K : ℝ) : residualTolerance R K 0 = 0 := by
  simp [residualTolerance_def, gronwallBound_x0]

/-- A positive budget over a positive duration gives a positive residual threshold, whatever the
sign of the rate `K`. -/
theorem residualTolerance_pos {R K x : ℝ} (hR : 0 < R) (hx : 0 < x) :
    0 < residualTolerance R K x :=
  div_pos hR (gronwallBound_pos le_rfl one_pos hx)

/-- Over a positive duration `x`, the residual threshold consumes the budget `R` exactly: the
Grönwall bound with initial value `δ` and forcing rate `residualTolerance R K x` is
`δ exp (K x) + R` at time `x`. -/
theorem gronwallBound_residualTolerance (δ R K : ℝ) {x : ℝ} (hx : 0 < x) :
    gronwallBound δ K (residualTolerance R K x) x = δ * exp (K * x) + R := by
  rw [gronwallBound_eq_mul_exp_add_mul, residualTolerance_def,
    div_mul_cancel₀ _ (gronwallBound_pos le_rfl one_pos hx).ne']

/-- For a nonnegative budget `R` and any duration `x`, the Grönwall bound with forcing rate
`residualTolerance R K x` is at most `δ exp (K x) + R` at time `x`. For `x = 0` the threshold is
`0` (`TauCeti.residualTolerance_x0`) and the bound is the initial value `δ`. -/
theorem gronwallBound_residualTolerance_le (δ K x : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    gronwallBound δ K (residualTolerance R K x) x ≤ δ * exp (K * x) + R := by
  rw [gronwallBound_eq_mul_exp_add_mul, residualTolerance_def]
  rcases eq_or_ne (gronwallBound 0 K 1 x) 0 with hG | hG
  · simpa [hG] using hR
  · rw [div_mul_cancel₀ _ hG]

/-! ### Global error bounds from uniform residual bounds -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E → E} {y : ℝ → E} {U U' : ℕ → ℝ → E} {S : ℝ → Set E}
  {a δ τ R : ℝ} {h : ℕ → ℝ} {K : ℝ≥0} {N : ℕ}

/-- **Global residual certificate**, for a field that is `K`-Lipschitz on sets `S t` containing
both curves. Let `y` solve `y' = f (t, y)` (with right derivatives) on `[a, t_N]`, for the nodes
`t_n = meshNode a h n` of a mesh with nonnegative steps. On each interval `[t_n, t_(n+1)]` let
`U n` be continuous, with right derivative `U' n` and residual `‖U' n t - f t (U n t)‖ ≤ τ` on
`[t_n, t_(n+1))`, and let consecutive curves agree at the common node. If
`‖y a - U 0 a‖ ≤ δ`, then the error is at most `gronwallBound δ K τ (t_N - a)` on every interval
of the mesh. -/
theorem global_reconstruction_error_le_of_mem (hh : ∀ n < N, 0 ≤ h n)
    (hf : ∀ t ∈ Ico a (meshNode a h N), LipschitzOnWith K (f t) (S t))
    (hy : ContinuousOn y (Icc a (meshNode a h N)))
    (hy' : ∀ t ∈ Ico a (meshNode a h N), HasDerivWithinAt y (f t (y t)) (Ici t) t)
    (hyS : ∀ t ∈ Ico a (meshNode a h N), y t ∈ S t)
    (hU : ∀ n < N, ContinuousOn (U n) (Icc (meshNode a h n) (meshNode a h (n + 1))))
    (hU' : ∀ n < N, ∀ t ∈ Ico (meshNode a h n) (meshNode a h (n + 1)),
      HasDerivWithinAt (U n) (U' n t) (Ici t) t)
    (hres : ∀ n < N, ∀ t ∈ Ico (meshNode a h n) (meshNode a h (n + 1)),
      ‖U' n t - f t (U n t)‖ ≤ τ)
    (hUS : ∀ n < N, ∀ t ∈ Ico (meshNode a h n) (meshNode a h (n + 1)), U n t ∈ S t)
    (hjoin : ∀ n, n + 1 < N → U (n + 1) (meshNode a h (n + 1)) = U n (meshNode a h (n + 1)))
    (hinit : ‖y a - U 0 a‖ ≤ δ) :
    ∀ n < N, ∀ t ∈ Icc (meshNode a h n) (meshNode a h (n + 1)),
      ‖y t - U n t‖ ≤ gronwallBound δ K τ (meshNode a h N - a) := by
  have := norm_sub_le_residualBudget_of_mem (ε := fun _ ↦ τ) hh hf hy hy' hyS hU hU' hres hUS
    hjoin hinit
  rwa [residualBudget_const, ← meshNode_sub_self] at this

/-- **Global residual certificate** for a field that is `K`-Lipschitz on the whole space: if every
reconstruction has residual at most `τ` and the initial error is at most `δ`, then the error is at
most `gronwallBound δ K τ (t_N - a)` on every interval of the mesh. See
`TauCeti.global_reconstruction_error_le_of_mem` for the hypotheses. -/
theorem global_reconstruction_error_le (hh : ∀ n < N, 0 ≤ h n)
    (hf : ∀ t ∈ Ico a (meshNode a h N), LipschitzWith K (f t))
    (hy : ContinuousOn y (Icc a (meshNode a h N)))
    (hy' : ∀ t ∈ Ico a (meshNode a h N), HasDerivWithinAt y (f t (y t)) (Ici t) t)
    (hU : ∀ n < N, ContinuousOn (U n) (Icc (meshNode a h n) (meshNode a h (n + 1))))
    (hU' : ∀ n < N, ∀ t ∈ Ico (meshNode a h n) (meshNode a h (n + 1)),
      HasDerivWithinAt (U n) (U' n t) (Ici t) t)
    (hres : ∀ n < N, ∀ t ∈ Ico (meshNode a h n) (meshNode a h (n + 1)),
      ‖U' n t - f t (U n t)‖ ≤ τ)
    (hjoin : ∀ n, n + 1 < N → U (n + 1) (meshNode a h (n + 1)) = U n (meshNode a h (n + 1)))
    (hinit : ‖y a - U 0 a‖ ≤ δ) :
    ∀ n < N, ∀ t ∈ Icc (meshNode a h n) (meshNode a h (n + 1)),
      ‖y t - U n t‖ ≤ gronwallBound δ K τ (meshNode a h N - a) :=
  global_reconstruction_error_le_of_mem (S := fun _ ↦ Set.univ) hh
    (fun t ht ↦ (hf t ht).lipschitzOnWith) hy hy' (fun _ _ ↦ Set.mem_univ _) hU hU' hres
    (fun _ _ _ _ ↦ Set.mem_univ _) hjoin hinit

/-! ### Meeting a prescribed global tolerance -/

/-- **Residual-controlled global tolerance**, for a field that is `K`-Lipschitz on sets `S t`
containing both curves. With the hypotheses of `TauCeti.global_reconstruction_error_le_of_mem`,
if every residual is at most the threshold `residualTolerance R K (t_N - a)` of a budget
`R ≥ 0`, then the error is at most `δ exp (K (t_N - a)) + R` on every interval of the mesh. To
meet a global error bound `Tol` take `R = Tol - δ exp (K (t_N - a))`; for an exact initial state,
`δ = 0` and `R = Tol`. -/
theorem global_reconstruction_error_le_tolerance_of_mem (hh : ∀ n < N, 0 ≤ h n)
    (hf : ∀ t ∈ Ico a (meshNode a h N), LipschitzOnWith K (f t) (S t))
    (hy : ContinuousOn y (Icc a (meshNode a h N)))
    (hy' : ∀ t ∈ Ico a (meshNode a h N), HasDerivWithinAt y (f t (y t)) (Ici t) t)
    (hyS : ∀ t ∈ Ico a (meshNode a h N), y t ∈ S t)
    (hU : ∀ n < N, ContinuousOn (U n) (Icc (meshNode a h n) (meshNode a h (n + 1))))
    (hU' : ∀ n < N, ∀ t ∈ Ico (meshNode a h n) (meshNode a h (n + 1)),
      HasDerivWithinAt (U n) (U' n t) (Ici t) t)
    (hR : 0 ≤ R)
    (hres : ∀ n < N, ∀ t ∈ Ico (meshNode a h n) (meshNode a h (n + 1)),
      ‖U' n t - f t (U n t)‖ ≤ residualTolerance R K (meshNode a h N - a))
    (hUS : ∀ n < N, ∀ t ∈ Ico (meshNode a h n) (meshNode a h (n + 1)), U n t ∈ S t)
    (hjoin : ∀ n, n + 1 < N → U (n + 1) (meshNode a h (n + 1)) = U n (meshNode a h (n + 1)))
    (hinit : ‖y a - U 0 a‖ ≤ δ) :
    ∀ n < N, ∀ t ∈ Icc (meshNode a h n) (meshNode a h (n + 1)),
      ‖y t - U n t‖ ≤ δ * exp (K * (meshNode a h N - a)) + R := fun n hn t ht ↦
  (global_reconstruction_error_le_of_mem hh hf hy hy' hyS hU hU' hres hUS hjoin hinit n hn t
    ht).trans (gronwallBound_residualTolerance_le δ K _ hR)

/-- **Residual-controlled global tolerance** for a field that is `K`-Lipschitz on the whole space:
if every residual is at most `residualTolerance R K (t_N - a)` for a budget `R ≥ 0` and the
initial error is at most `δ`, then the error is at most `δ exp (K (t_N - a)) + R` on every
interval of the mesh. See `TauCeti.global_reconstruction_error_le_of_mem` for the hypotheses. -/
theorem global_reconstruction_error_le_tolerance (hh : ∀ n < N, 0 ≤ h n)
    (hf : ∀ t ∈ Ico a (meshNode a h N), LipschitzWith K (f t))
    (hy : ContinuousOn y (Icc a (meshNode a h N)))
    (hy' : ∀ t ∈ Ico a (meshNode a h N), HasDerivWithinAt y (f t (y t)) (Ici t) t)
    (hU : ∀ n < N, ContinuousOn (U n) (Icc (meshNode a h n) (meshNode a h (n + 1))))
    (hU' : ∀ n < N, ∀ t ∈ Ico (meshNode a h n) (meshNode a h (n + 1)),
      HasDerivWithinAt (U n) (U' n t) (Ici t) t)
    (hR : 0 ≤ R)
    (hres : ∀ n < N, ∀ t ∈ Ico (meshNode a h n) (meshNode a h (n + 1)),
      ‖U' n t - f t (U n t)‖ ≤ residualTolerance R K (meshNode a h N - a))
    (hjoin : ∀ n, n + 1 < N → U (n + 1) (meshNode a h (n + 1)) = U n (meshNode a h (n + 1)))
    (hinit : ‖y a - U 0 a‖ ≤ δ) :
    ∀ n < N, ∀ t ∈ Icc (meshNode a h n) (meshNode a h (n + 1)),
      ‖y t - U n t‖ ≤ δ * exp (K * (meshNode a h N - a)) + R :=
  global_reconstruction_error_le_tolerance_of_mem (S := fun _ ↦ Set.univ) hh
    (fun t ht ↦ (hf t ht).lipschitzOnWith) hy hy' (fun _ _ ↦ Set.mem_univ _) hU hU' hR hres
    (fun _ _ _ _ ↦ Set.mem_univ _) hjoin hinit

end TauCeti
