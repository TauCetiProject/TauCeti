/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.Implicit.Euler
public import TauCeti.Analysis.ODE.RungeKutta.Implicit.Midpoint
public import TauCeti.Analysis.ODE.RungeKutta.Implicit.Trapezoid
public import TauCeti.Examples.Analysis.ODE.RungeKutta.SecondOrder
import TauCeti.Analysis.Calculus.Taylor.LinearInterpolation
import TauCeti.Analysis.Complex.Circle.Rotation
import TauCeti.Analysis.ODE.Regularity
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The error bounds of the Euler, midpoint and trapezoidal methods on test equations

The explicit Euler, implicit Euler, explicit midpoint, Heun, implicit midpoint and trapezoidal
methods have defect and global error bounds with explicit constants. This file evaluates them on
equations with a known solution.

For a field that does not depend on the state the Lipschitz constant is `L = 0`, and the global
error is the initial error plus the sum of the defects along the mesh. If the defect is
`s ^ (p + 1) • v` at every time and the initial value is exact, the convergence theorem
`TauCeti.norm_sub_oneStepSeq_le` is an equality on uniform meshes with nonnegative steps
(`TauCeti.norm_sub_oneStepSeq_eq_gronwallBound`). Two equations of this kind show that the factors
`1 / 2` of `M₂` and `1 / 12`, `1 / 24` of `M₃` in the six bounds cannot be improved.

* For `y' = t` and `y = t² / 2` the velocity is `1`-Lipschitz, so `M₂ = 1`. The defects of the
  explicit and implicit Euler methods are `h² / 2` and `-h² / 2`, so the global errors from the
  exact initial value on a mesh with steps `h k` are `± ∑ h k ² / 2`, of absolute value
  `η (t_n - t₀) / 2` for constant steps `η ≥ 0`.
* For `y' = t²` and `y = t³ / 3` the acceleration `2 t` is `2`-Lipschitz, so `M₃ = 2`. The defects
  are `-h³ / 6` for Heun's method and the trapezoidal rule, and `h³ / 12` for the two midpoint
  methods.

Two equations with `L = 1` follow.

* On the rotation field `f t u = I u` of `ℂ` a solution and all its derivatives have constant norm,
  so `M₂ = M₃ = ‖u‖`, and for steps `h ≥ 0` (below `1` for the implicit Euler method, below `2` for
  the implicit midpoint method and the trapezoidal rule) the six defect bounds become explicit
  multiples of `‖u‖`.
* For `y' = arctan y` the velocity is `π / 2`-Lipschitz, because `|arctan| ≤ π / 2`, so the error of
  the explicit Euler method is bounded without any knowledge of the solution.

## References

* E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, University of
  Oxford, 2022, Example 2 for the equation `y' = arctan y`.
-/

public section

namespace TauCeti.Examples.ErrorBounds

open Finset (range)
open TauCeti TauCeti.ButcherTableau TauCeti.Examples.SecondOrder Set
open scoped NNReal

/-! ### Global errors for fields that do not depend on the state -/

/-- For a scalar field that does not depend on the state and a defect `d r` that does not depend on
the time, the global error of a Runge–Kutta method from the exact initial value is `∑ d (h k)`. -/
private theorem sub_oneStepSeq_increment_eq_sum {s : ℕ} {T : ButcherTableau s} {f : ℝ → ℝ → ℝ}
    {y d : ℝ → ℝ} (hf : ∀ r u v, f r u = f r v)
    (hdef : ∀ t r, oneStepDefect (T.increment f) y t r = d r) (t₀ : ℝ) (h : ℕ → ℝ) (n : ℕ) :
    y (meshNode t₀ h n) - oneStepSeq (T.increment f) t₀ h (y t₀) n = ∑ k ∈ range n, d (h k) := by
  rw [sub_oneStepSeq_eq_add_sum_oneStepDefect fun _ _ u v ↦
    increment_eq_increment_of_forall_eq hf _ u v _]
  simp only [hdef, sub_self, zero_add]

/-- The equality of `TauCeti.norm_sub_oneStepSeq_eq_gronwallBound` for a Runge–Kutta method and a
scalar field that does not depend on the state, with the rate `K` and the constant `ε` of the bound
in the form in which an error theorem gives them. -/
private theorem norm_sub_increment_eq_gronwallBound {s : ℕ} {T : ButcherTableau s}
    {f : ℝ → ℝ → ℝ} {y : ℝ → ℝ} {p : ℕ} {c K ε η : ℝ} (hf : ∀ r u v, f r u = f r v)
    (hdef : ∀ t r, oneStepDefect (T.increment f) y t r = c * r ^ (p + 1)) (hK : K = 0)
    (hε : ε = |c| * η ^ p) (t₀ : ℝ) (hη : 0 ≤ η) (n : ℕ) :
    ‖y (meshNode t₀ (fun _ ↦ η) n) - oneStepSeq (T.increment f) t₀ (fun _ ↦ η) (y t₀) n‖ =
      gronwallBound ‖y t₀ - y t₀‖ K ε (meshNode t₀ (fun _ ↦ η) n - t₀) := by
  subst hK hε
  rw [sub_self, norm_zero]
  exact norm_sub_oneStepSeq_eq_gronwallBound (v := c) hη
    (fun _ _ u w ↦ increment_eq_increment_of_forall_eq hf _ u w _)
    fun _ _ ↦ by rw [hdef, smul_eq_mul, mul_comm]

/-! ### The equation `y' = t` -/

/-- The field `f r u = r` on `ℝ`, independent of the state. -/
def timeField (r _ : ℝ) : ℝ := r

/-- The value of `timeField` is the time. -/
@[simp]
theorem timeField_apply (r u : ℝ) : timeField r u = r := (rfl)

/-- The curve `t ↦ t² / 2` solves `y' = t` on every set. -/
theorem isIntegralCurveOn_sq_div_two (s : Set ℝ) :
    IsIntegralCurveOn (fun r ↦ r ^ 2 / 2) timeField s := fun r _ ↦ by
  simpa [timeField] using ((hasDerivAt_pow 2 r).div_const 2).hasDerivWithinAt

/-- The field `timeField` is `0`-Lipschitz in the state. -/
theorem lipschitzWith_timeField (r : ℝ) : LipschitzWith 0 (timeField r) :=
  LipschitzWith.const' _

/-- Along `t ↦ t² / 2` the velocity `r ↦ r` is `1`-Lipschitz. -/
theorem lipschitzOnWith_timeField_sq_div_two (s : Set ℝ) :
    LipschitzOnWith 1 (fun r ↦ timeField r (r ^ 2 / 2)) s := by
  simp only [timeField_apply]
  exact LipschitzWith.id.lipschitzOnWith

/-- The defect of the explicit Euler method for `y' = t` is `h² / 2` at every time. -/
theorem explicitEuler_defect_timeField (t h : ℝ) :
    oneStepDefect (explicitEuler.increment timeField) (fun r ↦ r ^ 2 / 2) t h = h ^ 2 / 2 := by
  simp [oneStepDefect_def, timeField]
  ring

/-- The defect of the implicit Euler method for `y' = t` is `-h² / 2` at every time. -/
theorem implicitEuler_defect_timeField (t h : ℝ) :
    oneStepDefect (implicitEuler.increment timeField) (fun r ↦ r ^ 2 / 2) t h = -(h ^ 2 / 2) := by
  rw [oneStepDefect_def, increment_of_forall_eq fun _ _ _ ↦ rfl]
  simp [timeField]
  ring

/-- The bound of `TauCeti.implicitEuler_defect_le`, with `L = 0` and `M₂ = 1`, is attained for
`y' = t` and every step `h ≥ 0`. -/
example {t h : ℝ} (hh : 0 ≤ h) :
    ‖oneStepDefect (implicitEuler.increment timeField) (fun r ↦ r ^ 2 / 2) t h‖ =
      (1 : ℝ≥0) * h ^ 2 / (2 * (1 - h * (0 : ℝ≥0))) := by
  refine (implicitEuler_defect_le (isIntegralCurveOn_sq_div_two (Icc t (t + h)))
    lipschitzWith_timeField (lipschitzOnWith_timeField_sq_div_two _) le_rfl hh le_rfl
    (by simp)).antisymm ?_
  rw [implicitEuler_defect_timeField, norm_neg, Real.norm_of_nonneg (by positivity)]
  simp

/-- The midpoint interpolation residual of `t ↦ t² / 2` is `-h² / 8`, so the bound of
`TauCeti.norm_sub_half_smul_add_le_of_lipschitzOnWith` is attained with `M = 1` for every
step `h ≥ 0`. -/
example {t h : ℝ} (hh : 0 ≤ h) :
    ‖(t + h / 2) ^ 2 / 2 - (1 / 2 : ℝ) • (t ^ 2 / 2 + (t + h) ^ 2 / 2)‖ =
      (1 : ℝ≥0) * h ^ 2 / 8 := by
  refine (norm_sub_half_smul_add_le_of_lipschitzOnWith (w := fun r ↦ r ^ 2 / 2)
    (isIntegralCurveOn_sq_div_two (Icc t (t + h))) (lipschitzOnWith_timeField_sq_div_two _) le_rfl
    hh le_rfl).antisymm ?_
  rw [show (t + h / 2) ^ 2 / 2 - (1 / 2 : ℝ) • (t ^ 2 / 2 + (t + h) ^ 2 / 2) = -(h ^ 2 / 8) by
    rw [smul_eq_mul]; ring, norm_neg, Real.norm_of_nonneg (by positivity)]
  simp

/-- The global error of the explicit Euler method for `y' = t`, from the exact initial value, is
`∑ h k ² / 2` on every mesh. -/
theorem explicitEuler_error_timeField (t₀ : ℝ) (h : ℕ → ℝ) (n : ℕ) :
    meshNode t₀ h n ^ 2 / 2 - oneStepSeq (explicitEuler.increment timeField) t₀ h (t₀ ^ 2 / 2) n =
      ∑ k ∈ range n, h k ^ 2 / 2 :=
  sub_oneStepSeq_increment_eq_sum (y := fun r ↦ r ^ 2 / 2) (fun _ _ _ ↦ rfl)
    explicitEuler_defect_timeField t₀ h n

/-- **The global error bound of the explicit Euler method is attained** for `y' = t` from the
exact initial value on every uniform mesh with step `η ≥ 0`. The right side is the bound of
`TauCeti.explicitEuler_error_le` with `L = 0` and `M = 1`, which is `η (t_n - t₀) / 2`. -/
example (t₀ : ℝ) {η : ℝ} (hη : 0 ≤ η) (n : ℕ) :
    ‖meshNode t₀ (fun _ ↦ η) n ^ 2 / 2 -
        oneStepSeq (explicitEuler.increment timeField) t₀ (fun _ ↦ η) (t₀ ^ 2 / 2) n‖ =
      gronwallBound ‖t₀ ^ 2 / 2 - t₀ ^ 2 / 2‖ (0 : ℝ≥0) ((1 : ℝ≥0) * η / 2)
        (meshNode t₀ (fun _ ↦ η) n - t₀) :=
  (explicitEuler_error_le (isIntegralCurveOn_sq_div_two _) (lipschitzOnWith_timeField_sq_div_two _)
    (fun t _ ↦ lipschitzWith_timeField t) _ (fun _ _ ↦ ⟨hη, le_rfl⟩) le_rfl le_rfl).antisymm
  (norm_sub_increment_eq_gronwallBound (y := fun r ↦ r ^ 2 / 2) (c := 1 / 2) (p := 1)
    (fun _ _ _ ↦ rfl) (fun t r ↦ by rw [explicitEuler_defect_timeField]; ring)
    NNReal.coe_zero (by norm_num [abs_of_pos]; ring) t₀ hη n).ge

/-- The global error of the implicit Euler method for `y' = t`, from the exact initial value, is
`-∑ h k ² / 2` on every mesh. -/
theorem implicitEuler_error_timeField (t₀ : ℝ) (h : ℕ → ℝ) (n : ℕ) :
    meshNode t₀ h n ^ 2 / 2 - oneStepSeq (implicitEuler.increment timeField) t₀ h (t₀ ^ 2 / 2) n =
      -∑ k ∈ range n, h k ^ 2 / 2 := by
  rw [← Finset.sum_neg_distrib]
  exact sub_oneStepSeq_increment_eq_sum (y := fun r ↦ r ^ 2 / 2) (fun _ _ _ ↦ rfl)
    implicitEuler_defect_timeField t₀ h n

/-- **The global error bound of the implicit Euler method is attained** for `y' = t` from the
exact initial value on every uniform mesh with step `η ≥ 0`. The right side is the bound of
`TauCeti.implicitEuler_error_le` with `L = 0` and `M₂ = 1`, which is `η (t_n - t₀) / 2`. -/
example (t₀ : ℝ) {η : ℝ} (hη : 0 ≤ η) (n : ℕ) :
    ‖meshNode t₀ (fun _ ↦ η) n ^ 2 / 2 -
        oneStepSeq (implicitEuler.increment timeField) t₀ (fun _ ↦ η) (t₀ ^ 2 / 2) n‖ =
      gronwallBound ‖t₀ ^ 2 / 2 - t₀ ^ 2 / 2‖ ((0 : ℝ≥0) / (1 - η * (0 : ℝ≥0)))
        ((1 : ℝ≥0) * η / (2 * (1 - η * (0 : ℝ≥0)))) (meshNode t₀ (fun _ ↦ η) n - t₀) :=
  (implicitEuler_error_le (isIntegralCurveOn_sq_div_two _) lipschitzWith_timeField
    (lipschitzOnWith_timeField_sq_div_two _) _ (by simp) (fun _ _ ↦ ⟨hη, le_rfl⟩) le_rfl
    le_rfl).antisymm
  (norm_sub_increment_eq_gronwallBound (y := fun r ↦ r ^ 2 / 2) (c := -(1 / 2)) (p := 1)
    (fun _ _ _ ↦ rfl) (fun t r ↦ by rw [implicitEuler_defect_timeField]; ring) (by simp)
    (by norm_num [abs_of_neg]; ring) t₀ hη n).ge

/-! ### The equation `y' = t²` -/

/-- The defect of the implicit midpoint method for `y' = t²` along `t ↦ t³ / 3` is `h³ / 12` at
every time. -/
theorem implicitMidpoint_defect_sqField (t h : ℝ) :
    oneStepDefect (implicitMidpoint.increment sqField) (fun r ↦ r ^ 3 / 3) t h = h ^ 3 / 12 := by
  rw [oneStepDefect_def, increment_of_forall_eq sqField_eq_sqField]
  simp
  ring

/-- The defect of the trapezoidal rule for `y' = t²` along `t ↦ t³ / 3` is `-h³ / 6` at every
time. -/
theorem trapezoid_defect_sqField (t h : ℝ) :
    oneStepDefect (trapezoid.increment sqField) (fun r ↦ r ^ 3 / 3) t h = -(h ^ 3 / 6) := by
  rw [oneStepDefect_def, increment_of_forall_eq sqField_eq_sqField]
  simp [Fin.sum_univ_two]
  ring

/-- The bound of `TauCeti.implicitMidpoint_defect_le` on `[0, b]`, with `L = 0`, `M₂ = 2 b` and
`M₃ = 2`, is attained for `y' = t²` and every step `h ≥ 0` inside `[0, b]`. -/
example {b : ℝ≥0} {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) (hth : t + h ≤ b) :
    ‖oneStepDefect (implicitMidpoint.increment sqField) (fun r ↦ r ^ 3 / 3) t h‖ =
      ((2 : ℝ≥0) / 24 + (0 : ℝ≥0) * (2 * b : ℝ≥0) / 8) * h ^ 3 / (1 - h * (0 : ℝ≥0) / 2) := by
  refine (implicitMidpoint_defect_le (isIntegralCurveOn_cube _) lipschitzWith_sqField
    (lipschitzOnWith_sq b) (fun r _ ↦ hasDerivWithinAt_sq _ r) (lipschitzOnWith_two_mul _) ht hh
    hth (by simp)).antisymm ?_
  rw [implicitMidpoint_defect_sqField, Real.norm_of_nonneg (by positivity)]
  norm_num
  linarith

/-- The bound of `TauCeti.trapezoid_defect_le`, with `L = 0` and `M₃ = 2`, is attained for
`y' = t²` and every step `h ≥ 0`. -/
example {t h : ℝ} (hh : 0 ≤ h) :
    ‖oneStepDefect (trapezoid.increment sqField) (fun r ↦ r ^ 3 / 3) t h‖ =
      (2 : ℝ≥0) * h ^ 3 / (12 * (1 - h * (0 : ℝ≥0) / 2)) := by
  refine (trapezoid_defect_le (isIntegralCurveOn_cube (Icc t (t + h))) lipschitzWith_sqField
    (fun r _ ↦ hasDerivWithinAt_sq _ r) (lipschitzOnWith_two_mul _) le_rfl hh le_rfl
    (by simp)).antisymm ?_
  rw [trapezoid_defect_sqField, norm_neg, Real.norm_of_nonneg (by positivity)]
  norm_num
  linarith

/-- The global error of Heun's method for `y' = t²`, from the exact initial value, is
`-∑ h k ³ / 6` on every mesh. -/
theorem heun_error_sqField (t₀ : ℝ) (h : ℕ → ℝ) (n : ℕ) :
    meshNode t₀ h n ^ 3 / 3 - oneStepSeq (heun.increment sqField) t₀ h (t₀ ^ 3 / 3) n =
      -∑ k ∈ range n, h k ^ 3 / 6 := by
  rw [← Finset.sum_neg_distrib]
  exact sub_oneStepSeq_increment_eq_sum (y := fun r ↦ r ^ 3 / 3) sqField_eq_sqField
    heun_defect_sqField t₀ h n

/-- **The global error bound of Heun's method is attained** for `y' = t²` from the exact initial
value on every uniform mesh of `[0, b]` with step `η ≥ 0`. The right side is the bound of
`TauCeti.ButcherTableau.heun_error_le` with `L = 0`, `M₂ = 2 b` and `M₃ = 2`, which is
`η² t_n / 6`. -/
example {b : ℝ≥0} {η : ℝ} (hη : 0 ≤ η) {n : ℕ} (hb : meshNode 0 (fun _ ↦ η) n ≤ b) :
    ‖meshNode 0 (fun _ ↦ η) n ^ 3 / 3 -
        oneStepSeq (heun.increment sqField) 0 (fun _ ↦ η) (0 ^ 3 / 3) n‖ =
      gronwallBound ‖(0 : ℝ) ^ 3 / 3 - 0 ^ 3 / 3‖ ((0 : ℝ≥0) * (1 + η * (0 : ℝ≥0) / 2))
        (((2 : ℝ≥0) / 12 + (0 : ℝ≥0) * (2 * b : ℝ≥0) / 4) * η ^ 2)
        (meshNode 0 (fun _ ↦ η) n - 0) :=
  (heun_error_le (isIntegralCurveOn_cube _) lipschitzWith_sqField (lipschitzOnWith_sq b)
    (fun r _ ↦ hasDerivWithinAt_sq _ r) (lipschitzOnWith_two_mul _) _ (fun _ _ ↦ ⟨hη, le_rfl⟩) hb
    le_rfl).antisymm
  (norm_sub_increment_eq_gronwallBound (y := fun r ↦ r ^ 3 / 3) (c := -(1 / 6)) (p := 2)
    sqField_eq_sqField (fun t r ↦ by rw [heun_defect_sqField]; ring) (by simp)
    (by norm_num [abs_of_neg]) 0 hη n).ge

/-- The global error of the explicit midpoint method for `y' = t²`, from the exact initial value, is
`∑ h k ³ / 12` on every mesh. -/
theorem explicitMidpoint_error_sqField (t₀ : ℝ) (h : ℕ → ℝ) (n : ℕ) :
    meshNode t₀ h n ^ 3 / 3 - oneStepSeq (explicitMidpoint.increment sqField) t₀ h (t₀ ^ 3 / 3) n =
      ∑ k ∈ range n, h k ^ 3 / 12 :=
  sub_oneStepSeq_increment_eq_sum (y := fun r ↦ r ^ 3 / 3) sqField_eq_sqField
    explicitMidpoint_defect_sqField t₀ h n

/-- **The global error bound of the explicit midpoint method is attained** for `y' = t²` from the
exact initial value on every uniform mesh of `[0, b]` with step `η ≥ 0`. The right side is the bound
of `TauCeti.ButcherTableau.explicitMidpoint_error_le` with `L = 0`, `M₂ = 2 b` and `M₃ = 2`, which
is `η² t_n / 12`. -/
example {b : ℝ≥0} {η : ℝ} (hη : 0 ≤ η) {n : ℕ} (hb : meshNode 0 (fun _ ↦ η) n ≤ b) :
    ‖meshNode 0 (fun _ ↦ η) n ^ 3 / 3 -
        oneStepSeq (explicitMidpoint.increment sqField) 0 (fun _ ↦ η) (0 ^ 3 / 3) n‖ =
      gronwallBound ‖(0 : ℝ) ^ 3 / 3 - 0 ^ 3 / 3‖ ((0 : ℝ≥0) * (1 + η * (0 : ℝ≥0) / 2))
        (((2 : ℝ≥0) / 24 + (0 : ℝ≥0) * (2 * b : ℝ≥0) / 8) * η ^ 2)
        (meshNode 0 (fun _ ↦ η) n - 0) :=
  (explicitMidpoint_error_le (isIntegralCurveOn_cube _) lipschitzWith_sqField
    (lipschitzOnWith_sq b) (fun r _ ↦ hasDerivWithinAt_sq _ r) (lipschitzOnWith_two_mul _) _
    (fun _ _ ↦ ⟨hη, le_rfl⟩) hb le_rfl).antisymm
  (norm_sub_increment_eq_gronwallBound (y := fun r ↦ r ^ 3 / 3) (c := 1 / 12) (p := 2)
    sqField_eq_sqField (fun t r ↦ by rw [explicitMidpoint_defect_sqField]; ring) (by simp)
    (by norm_num [abs_of_pos]) 0 hη n).ge

/-- The global error of the implicit midpoint method for `y' = t²`, from the exact initial value, is
`∑ h k ³ / 12` on every mesh. -/
theorem implicitMidpoint_error_sqField (t₀ : ℝ) (h : ℕ → ℝ) (n : ℕ) :
    meshNode t₀ h n ^ 3 / 3 - oneStepSeq (implicitMidpoint.increment sqField) t₀ h (t₀ ^ 3 / 3) n =
      ∑ k ∈ range n, h k ^ 3 / 12 :=
  sub_oneStepSeq_increment_eq_sum (y := fun r ↦ r ^ 3 / 3) sqField_eq_sqField
    implicitMidpoint_defect_sqField t₀ h n

/-- **The global error bound of the implicit midpoint method is attained** for `y' = t²` from the
exact initial value on every uniform mesh of `[0, b]` with step `η ≥ 0`. The right side is the bound
of `TauCeti.implicitMidpoint_error_le` with `L = 0`, `M₂ = 2 b` and `M₃ = 2`, which is
`η² t_n / 12`. -/
example {b : ℝ≥0} {η : ℝ} (hη : 0 ≤ η) {n : ℕ} (hb : meshNode 0 (fun _ ↦ η) n ≤ b) :
    ‖meshNode 0 (fun _ ↦ η) n ^ 3 / 3 -
        oneStepSeq (implicitMidpoint.increment sqField) 0 (fun _ ↦ η) (0 ^ 3 / 3) n‖ =
      gronwallBound ‖(0 : ℝ) ^ 3 / 3 - 0 ^ 3 / 3‖ ((0 : ℝ≥0) / (1 - η * (0 : ℝ≥0) / 2))
        (((2 : ℝ≥0) / 24 + (0 : ℝ≥0) * (2 * b : ℝ≥0) / 8) * η ^ 2 / (1 - η * (0 : ℝ≥0) / 2))
        (meshNode 0 (fun _ ↦ η) n - 0) :=
  (implicitMidpoint_error_le (isIntegralCurveOn_cube _) lipschitzWith_sqField
    (lipschitzOnWith_sq b) (fun r _ ↦ hasDerivWithinAt_sq _ r) (lipschitzOnWith_two_mul _) _
    (by simp) (fun _ _ ↦ ⟨hη, le_rfl⟩) hb le_rfl).antisymm
  (norm_sub_increment_eq_gronwallBound (y := fun r ↦ r ^ 3 / 3) (c := 1 / 12) (p := 2)
    sqField_eq_sqField (fun t r ↦ by rw [implicitMidpoint_defect_sqField]; ring) (by simp)
    (by norm_num [abs_of_pos]) 0 hη n).ge

/-- The global error of the trapezoidal rule for `y' = t²`, from the exact initial value, is
`-∑ h k ³ / 6` on every mesh. -/
theorem trapezoid_error_sqField (t₀ : ℝ) (h : ℕ → ℝ) (n : ℕ) :
    meshNode t₀ h n ^ 3 / 3 - oneStepSeq (trapezoid.increment sqField) t₀ h (t₀ ^ 3 / 3) n =
      -∑ k ∈ range n, h k ^ 3 / 6 := by
  rw [← Finset.sum_neg_distrib]
  exact sub_oneStepSeq_increment_eq_sum (y := fun r ↦ r ^ 3 / 3) sqField_eq_sqField
    trapezoid_defect_sqField t₀ h n

/-- **The global error bound of the trapezoidal rule is attained** for `y' = t²` from the exact
initial value on every uniform mesh with step `η ≥ 0`. The right side is the bound of
`TauCeti.trapezoid_error_le` with `L = 0` and `M₃ = 2`, which is `η² (t_n - t₀) / 6`. -/
example (t₀ : ℝ) {η : ℝ} (hη : 0 ≤ η) (n : ℕ) :
    ‖meshNode t₀ (fun _ ↦ η) n ^ 3 / 3 -
        oneStepSeq (trapezoid.increment sqField) t₀ (fun _ ↦ η) (t₀ ^ 3 / 3) n‖ =
      gronwallBound ‖t₀ ^ 3 / 3 - t₀ ^ 3 / 3‖ ((0 : ℝ≥0) / (1 - η * (0 : ℝ≥0) / 2))
        ((2 : ℝ≥0) * η ^ 2 / (12 * (1 - η * (0 : ℝ≥0) / 2))) (meshNode t₀ (fun _ ↦ η) n - t₀) :=
  (trapezoid_error_le (isIntegralCurveOn_cube _) lipschitzWith_sqField
    (fun r _ ↦ hasDerivWithinAt_sq _ r) (lipschitzOnWith_two_mul _) _ (by simp)
    (fun _ _ ↦ ⟨hη, le_rfl⟩) le_rfl le_rfl).antisymm
  (norm_sub_increment_eq_gronwallBound (y := fun r ↦ r ^ 3 / 3) (c := -(1 / 6)) (p := 2)
    sqField_eq_sqField (fun t r ↦ by rw [trapezoid_defect_sqField]; ring) (by simp)
    (by norm_num [abs_of_neg]; ring) t₀ hη n).ge

/-! ### The rotation field -/

section Rotation

open Complex

/-- The rotation field `f r u = I u` of `ℂ`, the harmonic oscillator `q' = p`, `p' = -q` in the
variable `u = p + i q`. -/
def rotationField (_ : ℝ) (u : ℂ) : ℂ := I * u

/-- The value of `rotationField` is `I` times the state. -/
@[simp]
theorem rotationField_apply (r : ℝ) (u : ℂ) : rotationField r u = I * u := (rfl)

/-- The solution `t ↦ exp (i t) u` of the rotation field through `u` at the time `0`. -/
noncomputable def rotationCurve (u : ℂ) (t : ℝ) : ℂ := exp (I * t) * u

/-- The value of `rotationCurve u` at the time `t` is `exp (i t) u`. -/
theorem rotationCurve_apply (u : ℂ) (t : ℝ) : rotationCurve u t = exp (I * t) * u := (rfl)

/-- The curve `rotationCurve u` starts at `u`. -/
@[simp]
theorem rotationCurve_zero (u : ℂ) : rotationCurve u 0 = u := by
  simp [rotationCurve_apply]

/-- The rotation field is `1`-Lipschitz in the state. -/
theorem lipschitzWith_rotationField (r : ℝ) : LipschitzWith 1 (rotationField r) :=
  LipschitzWith.of_dist_le_mul fun x z ↦ by simp [rotationField, dist_eq]

/-- The curve `t ↦ exp (i t) u` solves the rotation field on every set. -/
theorem isIntegralCurveOn_rotationCurve (u : ℂ) (s : Set ℝ) :
    IsIntegralCurveOn (rotationCurve u) rotationField s := fun r _ ↦ by
  rw [rotationField_apply, funext (rotationCurve_apply u)]
  exact (hasDerivAt_exp_I_mul_mul u r).hasDerivWithinAt

/-- The velocity of a solution of the rotation field is the solution through `I u`. -/
theorem rotationField_rotationCurve (u : ℂ) (r : ℝ) :
    rotationField r (rotationCurve u r) = rotationCurve (I * u) r := by
  simp only [rotationField_apply, rotationCurve_apply]
  ring

/-- A solution of the rotation field has constant norm. -/
@[simp]
theorem norm_rotationCurve (u : ℂ) (r : ℝ) : ‖rotationCurve u r‖ = ‖u‖ := by
  rw [rotationCurve_apply, norm_exp_I_mul_mul]

/-- The solution of the rotation field through `u` is `‖u‖`-Lipschitz. -/
theorem lipschitzWith_rotationCurve (u : ℂ) : LipschitzWith ‖u‖₊ (rotationCurve u) := by
  rw [← lipschitzOnWith_univ]
  refine convex_univ.lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (isIntegralCurveOn_rotationCurve u univ) fun r _ ↦ ?_
  rw [rotationField_rotationCurve, ← NNReal.coe_le_coe, coe_nnNorm, norm_rotationCurve, norm_mul,
    norm_I, one_mul, coe_nnNorm]

/-- The velocity of the solution through `u` is `‖u‖`-Lipschitz: `M₂ = ‖u‖`. -/
theorem lipschitzWith_rotationField_rotationCurve (u : ℂ) :
    LipschitzWith ‖u‖₊ fun r ↦ rotationField r (rotationCurve u r) := by
  simpa only [rotationField_rotationCurve, nnNorm_mul, nnNorm_I, one_mul] using
    lipschitzWith_rotationCurve (I * u)

/-- The acceleration of the solution through `u` is the solution through `I (I u)`. -/
theorem hasDerivWithinAt_rotationField_rotationCurve (u : ℂ) (s : Set ℝ) (r : ℝ) :
    HasDerivWithinAt (fun r ↦ rotationField r (rotationCurve u r)) (rotationCurve (I * (I * u)) r)
      s r := by
  simp only [rotationField_rotationCurve]
  rw [← rotationField_rotationCurve]
  exact (isIntegralCurveOn_rotationCurve (I * u) univ r (mem_univ r)).mono (subset_univ s)

/-- The acceleration of the solution through `u` is `‖u‖`-Lipschitz: `M₃ = ‖u‖`. -/
theorem lipschitzWith_rotationCurve_I_mul_I_mul (u : ℂ) :
    LipschitzWith ‖u‖₊ (rotationCurve (I * (I * u))) := by
  simpa only [nnNorm_mul, nnNorm_I, one_mul] using lipschitzWith_rotationCurve (I * (I * u))

variable {t h : ℝ} (u : ℂ)

/-- The explicit Euler method on the rotation field has a defect of at most `‖u‖ h² / 2`, for steps
of either sign. -/
theorem norm_explicitEuler_defect_rotationField_le :
    ‖oneStepDefect (explicitEuler.increment rotationField) (rotationCurve u) t h‖ ≤
      ‖u‖ * h ^ 2 / 2 :=
  (explicitEuler_defect_le (isIntegralCurveOn_rotationCurve u (uIcc t (t + h)))
    (lipschitzWith_rotationField_rotationCurve u).lipschitzOnWith left_mem_uIcc
    right_mem_uIcc).trans_eq
    (by rw [coe_nnNorm]; ring)

/-- The implicit Euler method on the rotation field has a defect of at most
`‖u‖ h² / (2 (1 - h))`, for steps `0 ≤ h < 1`. -/
theorem norm_implicitEuler_defect_rotationField_le (hh : 0 ≤ h) (h1 : h < 1) :
    ‖oneStepDefect (implicitEuler.increment rotationField) (rotationCurve u) t h‖ ≤
      ‖u‖ * h ^ 2 / (2 * (1 - h)) := by
  simpa using implicitEuler_defect_le (isIntegralCurveOn_rotationCurve u (Icc t (t + h)))
    lipschitzWith_rotationField (lipschitzWith_rotationField_rotationCurve u).lipschitzOnWith le_rfl
    hh le_rfl (by simpa using h1)

/-- The explicit midpoint method on the rotation field has a defect of at most `‖u‖ h³ / 6`, for
steps `h ≥ 0`. -/
theorem norm_explicitMidpoint_defect_rotationField_le (hh : 0 ≤ h) :
    ‖oneStepDefect (explicitMidpoint.increment rotationField) (rotationCurve u) t h‖ ≤
      ‖u‖ * h ^ 3 / 6 :=
  (explicitMidpoint_defect_le (isIntegralCurveOn_rotationCurve u (Icc t (t + h)))
    (fun r _ ↦ lipschitzWith_rotationField r)
    (lipschitzWith_rotationField_rotationCurve u).lipschitzOnWith
    (fun r _ ↦ hasDerivWithinAt_rotationField_rotationCurve u _ r)
    (lipschitzWith_rotationCurve_I_mul_I_mul u).lipschitzOnWith le_rfl hh le_rfl).trans_eq
    (by rw [coe_nnNorm, NNReal.coe_one]; ring)

/-- Heun's method on the rotation field has a defect of at most `‖u‖ h³ / 3`, for steps `h ≥ 0`. -/
theorem norm_heun_defect_rotationField_le (hh : 0 ≤ h) :
    ‖oneStepDefect (heun.increment rotationField) (rotationCurve u) t h‖ ≤ ‖u‖ * h ^ 3 / 3 :=
  (heun_defect_le (isIntegralCurveOn_rotationCurve u (Icc t (t + h)))
    (fun r _ ↦ lipschitzWith_rotationField r)
    (lipschitzWith_rotationField_rotationCurve u).lipschitzOnWith
    (fun r _ ↦ hasDerivWithinAt_rotationField_rotationCurve u _ r)
    (lipschitzWith_rotationCurve_I_mul_I_mul u).lipschitzOnWith le_rfl hh le_rfl).trans_eq
    (by rw [coe_nnNorm, NNReal.coe_one]; ring)

/-- The implicit midpoint method on the rotation field has a defect of at most
`‖u‖ h³ / (6 (1 - h / 2))`, for steps `0 ≤ h < 2`. -/
theorem norm_implicitMidpoint_defect_rotationField_le (hh : 0 ≤ h) (h2 : h < 2) :
    ‖oneStepDefect (implicitMidpoint.increment rotationField) (rotationCurve u) t h‖ ≤
      ‖u‖ * h ^ 3 / (6 * (1 - h / 2)) :=
  (implicitMidpoint_defect_le (isIntegralCurveOn_rotationCurve u (Icc t (t + h)))
    lipschitzWith_rotationField (lipschitzWith_rotationField_rotationCurve u).lipschitzOnWith
    (fun r _ ↦ hasDerivWithinAt_rotationField_rotationCurve u _ r)
    (lipschitzWith_rotationCurve_I_mul_I_mul u).lipschitzOnWith le_rfl hh le_rfl
    (by simpa using h2)).trans_eq (by rw [coe_nnNorm, NNReal.coe_one, mul_one, ← div_div]; ring)

/-- The trapezoidal rule on the rotation field has a defect of at most
`‖u‖ h³ / (12 (1 - h / 2))`, for steps `0 ≤ h < 2`. -/
theorem norm_trapezoid_defect_rotationField_le (hh : 0 ≤ h) (h2 : h < 2) :
    ‖oneStepDefect (trapezoid.increment rotationField) (rotationCurve u) t h‖ ≤
      ‖u‖ * h ^ 3 / (12 * (1 - h / 2)) := by
  simpa using trapezoid_defect_le (isIntegralCurveOn_rotationCurve u (Icc t (t + h)))
    lipschitzWith_rotationField (fun r _ ↦ hasDerivWithinAt_rotationField_rotationCurve u _ r)
    (lipschitzWith_rotationCurve_I_mul_I_mul u).lipschitzOnWith le_rfl hh le_rfl (by simpa using h2)

end Rotation

/-! ### The equation `y' = arctan y` -/

/-- **Süli's example.** For a solution of `y' = arctan y` on `[a, b]` and steps in `[0, hmax]`, the
explicit Euler error at a node `t_n ≤ b` is at most
`exp (t_n - a) |y a - y₀| + (π / 4) hmax (exp (t_n - a) - 1)`. The bound uses no information on the
solution except its initial value. -/
theorem explicitEuler_error_arctan_le {y : ℝ → ℝ} {a b : ℝ}
    (hy : IsIntegralCurveOn y (fun _ u ↦ Real.arctan u) (Icc a b)) (y₀ : ℝ) {h : ℕ → ℝ} {hmax : ℝ}
    {n : ℕ} (hh : ∀ k < n, 0 ≤ h k ∧ h k ≤ hmax) (hb : meshNode a h n ≤ b) :
    |y (meshNode a h n) -
        oneStepSeq (explicitEuler.increment fun _ u ↦ Real.arctan u) a h y₀ n| ≤
      Real.exp (meshNode a h n - a) * |y a - y₀| +
        Real.pi / 4 * hmax * (Real.exp (meshNode a h n - a) - 1) := by
  have hM := hy.lipschitzOnWith_velocity (K := 0) (L := 1) (B := NNReal.pi / 2) (convex_Icc a b)
    (fun _ _ ↦ (LipschitzWith.const _).lipschitzOnWith)
    (fun _ _ ↦ Real.lipschitzWith_arctan.lipschitzOnWith) fun t _ ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_div, NNReal.coe_real_pi,
        NNReal.coe_ofNat]
      exact (Real.abs_arctan_lt_pi_div_two _).le
  rw [← Real.norm_eq_abs, ← Real.norm_eq_abs (y a - y₀)]
  refine (explicitEuler_error_le hy hM (fun _ _ ↦ Real.lipschitzWith_arctan) y₀ hh hb
    le_rfl).trans_eq ?_
  rw [gronwallBound_of_K_ne_0 (by simp)]
  simp only [one_mul, zero_add, NNReal.coe_one, NNReal.coe_div, NNReal.coe_real_pi,
    NNReal.coe_ofNat]
  ring

end TauCeti.Examples.ErrorBounds
