/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.Implicit.Euler
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Examples.Analysis.ODE.RungeKutta.Basic

/-!
# Checks for the error bounds of the implicit Euler method

The first examples test `TauCeti.implicitEuler_error_le_of_dissipative` on the Prothero–Robinson
equation `y' = κ (y - t²) + 2 t` on `ℝ`, whose solution through `y 0 = 0` is `y = t²` for every
`κ`. The derivative of the solution is `2`-Lipschitz, and the field is dissipative for `κ ≤ 0`.

* For every `κ ≤ 0` and every mesh from `0` with steps at most `hmax`, the implicit Euler iterates
  from `Y 0 = 0` have error at most `hmax t_n` at the node `t_n`. The bound does not depend on
  `κ`, while the Lipschitz constant `|κ|` of the field in the state is arbitrarily large.
* For `κ = 0` and the uniform mesh with step `η ≥ 0`, the iterates are `Y n = η² n (n + 1)` and
  the error at `t_n = n η` is exactly `η t_n`: the bound is attained.

The last example is about `TauCeti.implicitEuler_defect_le`, which bounds the defect for an
`L`-Lipschitz field and `h L < 1` by a multiple of `h ^ 2 / (1 - h L)`. The denominator cannot be
replaced by a constant: for `y' = y` and `y = exp` the defect `exp h - 1 / (1 - h)` is unbounded as
`h → 1`.
-/

public section

namespace TauCeti.Examples.ImplicitEuler

open TauCeti Set
open scoped InnerProductSpace

/-- The Prothero–Robinson field `f r u = κ (u - r²) + 2 r` on `ℝ`. -/
def protheroRobinson (κ : ℝ) (r u : ℝ) : ℝ := κ * (u - r ^ 2) + 2 * r

/-- The curve `t ↦ t²` solves the Prothero–Robinson equation on every interval. -/
theorem isIntegralCurveOn_sq (κ : ℝ) (s : Set ℝ) :
    IsIntegralCurveOn (fun r ↦ r ^ 2) (protheroRobinson κ) s := fun r _ ↦ by
  simpa [protheroRobinson] using (hasDerivAt_pow 2 r).hasDerivWithinAt

/-- Along `t ↦ t²` the Prothero–Robinson field is `r ↦ 2 r`, which is `2`-Lipschitz. -/
theorem lipschitzOnWith_protheroRobinson_sq (κ : ℝ) (s : Set ℝ) :
    LipschitzOnWith 2 (fun r ↦ protheroRobinson κ r (r ^ 2)) s := by
  refine (LipschitzWith.of_dist_le_mul fun x z ↦ ?_).lipschitzOnWith
  simp [protheroRobinson, Real.dist_eq]

/-- For `κ ≤ 0` the Prothero–Robinson field is dissipative:
`⟪f r u - f r v, u - v⟫ = κ (u - v)² ≤ 0`. -/
theorem inner_protheroRobinson_sub_nonpos {κ : ℝ} (hκ : κ ≤ 0) (r u v : ℝ) :
    ⟪protheroRobinson κ r u - protheroRobinson κ r v, u - v⟫_ℝ ≤ 0 := by
  have h : protheroRobinson κ r u - protheroRobinson κ r v = κ * (u - v) := by
    simp only [protheroRobinson]
    ring
  rw [h, Real.inner_apply]
  nlinarith [mul_self_nonneg (u - v)]

/-- **The error is uniform in the stiffness.** For `κ ≤ 0`, steps in `[0, hmax]` and implicit
Euler iterates from `Y 0 = 0` for the Prothero–Robinson equation, the error at the node `t_n` is
at most `hmax t_n`, independently of `κ`. -/
theorem abs_meshNode_sq_sub_le {κ : ℝ} (hκ : κ ≤ 0) {hmax : ℝ} {h : ℕ → ℝ} {Y : ℕ → ℝ}
    {N n : ℕ} (hh : ∀ k < N, 0 ≤ h k ∧ h k ≤ hmax) (hY₀ : Y 0 = 0)
    (hY : ∀ k < N,
      Y (k + 1) = Y k + h k • protheroRobinson κ (meshNode 0 h (k + 1)) (Y (k + 1)))
    (hn : n ≤ N) :
    |meshNode 0 h n ^ 2 - Y n| ≤ hmax * meshNode 0 h n := by
  have herr := implicitEuler_error_le_of_dissipative (M := 2) (isIntegralCurveOn_sq κ _)
    (lipschitzOnWith_protheroRobinson_sq κ _)
    (fun r _ u v ↦ inner_protheroRobinson_sub_nonpos hκ r u v) hh le_rfl hY hn
  rw [hY₀, NNReal.coe_ofNat] at herr
  simp only [Real.norm_eq_abs, sub_zero, zero_pow two_ne_zero, abs_zero, zero_add] at herr
  linarith

/-- **The bound is attained.** For `κ = 0` and the uniform mesh with step `η`, the sequence
`Y n = η² n (n + 1)` satisfies the implicit Euler equations, and its error at `t_n = n η` is
`η t_n`, the bound of `abs_meshNode_sq_sub_le` with `hmax = η`. -/
theorem protheroRobinson_zero_error_eq {η : ℝ} (hη : 0 ≤ η) (n : ℕ) :
    (η ^ 2 * (n + 1) * (n + 2) =
        η ^ 2 * n * (n + 1) +
          η • protheroRobinson 0 (meshNode 0 (fun _ ↦ η) (n + 1)) (η ^ 2 * (n + 1) * (n + 2))) ∧
      |meshNode 0 (fun _ ↦ η) n ^ 2 - η ^ 2 * n * (n + 1)| = η * meshNode 0 (fun _ ↦ η) n := by
  simp only [meshNode_const, zero_add, protheroRobinson, zero_mul, smul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  refine ⟨by ring, ?_⟩
  rw [show (n * η) ^ 2 - η ^ 2 * n * (n + 1) = -(η * (n * η)) by ring, abs_neg,
    abs_of_nonneg (by positivity)]

/-! ### The defect as `h L → 1` -/

open TauCeti.ButcherTableau TauCeti.Examples.ButcherTableau in
/-- **The defect constant of the implicit Euler method has to grow as `h L → 1`.** For `y' = y` and
`y = exp` on `[0, 1]`, where `L = 1` and `y'` is Lipschitz, no constant `C` bounds the defect
`exp h - 1 / (1 - h)` of the step from `0` by `C h ^ 2` for all `h ∈ (0, 1)`. -/
theorem exists_lt_norm_oneStepDefect_implicitEuler_exp (C : ℝ) :
    ∃ h ∈ Ioo (0 : ℝ) 1,
      C * h ^ 2 < ‖oneStepDefect (implicitEuler.increment fun _ u ↦ u) Real.exp 0 h‖ := by
  have hM : 0 < |C| + 4 := by positivity
  have hM1 : (|C| + 4)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [abs_nonneg C])
  refine ⟨1 - (|C| + 4)⁻¹, ⟨by linarith, by linarith [inv_pos.2 hM]⟩, ?_⟩
  set h := 1 - (|C| + 4)⁻¹ with hh
  have hh1 : h < 1 := by linarith [inv_pos.2 hM]
  have hh0 : 0 < h := by linarith
  have hinv : (1 - h)⁻¹ = |C| + 4 := by rw [hh, sub_sub_cancel, inv_inv]
  have hinc : implicitEuler.increment (fun _ u : ℝ ↦ u) 0 1 h = |C| + 4 := by
    have := implicitEuler_stages_linear 1 0 1 h (by simpa using hh1.ne)
    simp only [one_mul, mul_one, one_div, hinv] at this
    simp [increment_def, this]
  have hstep : h * (|C| + 4) = |C| + 3 := by
    rw [hh, sub_mul, inv_mul_cancel₀ hM.ne']
    ring
  have hexp : Real.exp h < 3 :=
    (Real.exp_lt_exp.2 hh1).trans Real.exp_one_lt_three
  rw [oneStepDefect_def, Real.exp_zero, hinc, smul_eq_mul, hstep, zero_add, Real.norm_eq_abs]
  have hC : C * h ^ 2 ≤ |C| := by
    calc C * h ^ 2 ≤ |C| * h ^ 2 := by gcongr; exact le_abs_self C
      _ ≤ |C| * 1 := by gcongr; exact pow_le_one₀ hh0.le hh1.le
      _ = |C| := mul_one _
  refine hC.trans_lt (lt_of_lt_of_le ?_ (neg_le_abs _))
  linarith

end TauCeti.Examples.ImplicitEuler
