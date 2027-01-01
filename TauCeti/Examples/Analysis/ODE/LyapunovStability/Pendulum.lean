/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.ODE.LyapunovStability.IndirectMethod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Normed.Group.Pi
import TauCeti.Dynamics.Flow.OfLipschitz
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# Exponential stability of the damped pendulum

The pendulum with unit damping satisfies `x′ = y`, `y′ = -sin x - y`. At the downward
equilibrium the two eigenvalues of the linearization have real part `-1/2`.
Lyapunov's indirect method (`TauCeti.isExponentiallyStable_of_re_neg`) therefore gives
local exponential stability. We also exhibit the positive definite solution of the
Lyapunov equation for this linearization with identity forcing.

For the pendulum released from rest at angle `1/2`, we prove matching upper and lower
bounds on the norm at the exact rate `exp (-t / 2)`. Here we use a different quadratic
form `V = x² + xy + y²`, for which `exp t * V` would be constant under the linearized
dynamics. The nonlinear correction is small enough to keep this product between
`1/8` and `3/8` for all positive times.

## References

* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society, 2012, Theorem 6.10 (indirect method).
-/

public section

open Matrix Real Set

namespace TauCeti.LyapunovStabilityExample

/-- The vector field of the damped pendulum in angle and angular velocity coordinates. -/
noncomputable def dampedPendulum (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![p 1, -sin (p 0) - p 1]

theorem dampedPendulum_apply (p : Fin 2 → ℝ) :
    dampedPendulum p = ![p 1, -sin (p 0) - p 1] := (rfl)

@[simp]
theorem dampedPendulum_zero : dampedPendulum 0 = 0 := by
  ext i
  fin_cases i <;> simp [dampedPendulum_apply]

/-- The damped pendulum has a smooth vector field. -/
theorem contDiff_dampedPendulum {n : WithTop ℕ∞} : ContDiff ℝ n dampedPendulum := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp only [dampedPendulum_apply, Fin.zero_eta, Fin.mk_one, cons_val_zero,
    cons_val_one] <;> fun_prop

/-- The damped pendulum has a forward solution from every initial state. -/
theorem nonempty_forwardSolutions_dampedPendulum (p : Fin 2 → ℝ) :
    (forwardSolutions dampedPendulum p).Nonempty := by
  have hlip : LipschitzWith 2 dampedPendulum := by
    have h (i : Fin 2) : LipschitzWith 1 (fun q : Fin 2 → ℝ ↦ q i) := LipschitzWith.eval i
    apply LipschitzWith.pi
    intro i
    fin_cases i <;> simp only [dampedPendulum_apply, Fin.zero_eta, Fin.mk_one,
      cons_val_zero, cons_val_one]
    · exact (h 1).weaken (by norm_num)
    · simpa [one_add_one_eq_two] using ((Real.lipschitzWith_sin.comp (h 0)).neg.sub (h 1))
  exact ⟨_, mem_forwardSolutions_of_isIntegralCurve (isIntegralCurve_flowOfLipschitz hlip p)
    ((flowOfLipschitz _ hlip).map_zero_apply p)⟩

/-- The Jacobian at the downward equilibrium is the matrix of the damped linear oscillator. -/
theorem fderiv_dampedPendulum_zero (v : Fin 2 → ℝ) :
    fderiv ℝ dampedPendulum 0 v = !![0, 1; -1, -1] *ᵥ v := by
  have h (i : Fin 2) := hasFDerivAt_apply (𝕜 := ℝ) i (0 : Fin 2 → ℝ)
  ext i
  have hd := congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ ↦ L v)
    (fderiv_apply (contDiff_dampedPendulum.differentiable one_ne_zero 0) i)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at hd
  rw [← hd]
  fin_cases i
  · simp [dampedPendulum_apply, (h 1).fderiv, mulVec, dotProduct, Fin.sum_univ_two]
  · simp [dampedPendulum_apply, ((h 0).sin.fun_neg.fun_sub (h 1)).fderiv, mulVec, dotProduct,
      Fin.sum_univ_two]
    ring

/-- The complex eigenvalues of the linearization are the two primitive cube roots of unity. -/
theorem spectrum_dampedPendulum_linearization :
    spectrum ℂ ((!![0, 1; -1, -1] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)) =
      {(-1 + √3 * Complex.I) / 2, (-1 - √3 * Complex.I) / 2} := by
  apply spectrum_eq_pair_fin_two
  · simp [trace_fin_two]
    ring
  · have hs : (√3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    simp [det_fin_two]
    linear_combination Complex.I ^ 2 / 4 * hs + 3 / 4 * Complex.I_sq

/-- A positive definite solution of the Lyapunov equation for the pendulum linearization. -/
theorem posDef_and_lyapunov_eq_dampedPendulum :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, -1]
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 2, 1 / 2; 1 / 2, 1]
    P.PosDef ∧ Aᵀ * P + P * A = -1 := by
  constructor
  · apply IsSymm.posDef_of_card_le_two
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · simp
    · intro i
      fin_cases i <;> norm_num
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, one_apply]

/-- The downward equilibrium of the nonlinear damped pendulum is exponentially stable. -/
theorem isExponentiallyStable_dampedPendulum : IsExponentiallyStable dampedPendulum 0 := by
  refine isExponentiallyStable_of_re_neg contDiff_dampedPendulum dampedPendulum_zero
    fderiv_dampedPendulum_zero ?_
  rw [spectrum_dampedPendulum_linearization]
  simp only [Set.forall_mem_insert, Set.forall_mem_singleton]
  norm_num [div_eq_mul_inv]

/-! ## The decay rate for release from rest -/

private noncomputable def pendulumQuadratic (p : Fin 2 → ℝ) : ℝ :=
  p 0 ^ 2 + p 0 * p 1 + p 1 ^ 2

/-- The nonlinear correction to the derivative of the quadratic form is at most
half the square of that form in absolute value. -/
private theorem pendulum_remainder_le (p : Fin 2 → ℝ) :
    |(p 0 + 2 * p 1) * (p 0 - sin (p 0))| ≤ pendulumQuadratic p ^ 2 / 2 := by
  have hprod : |(p 0 + 2 * p 1) * p 0| ≤ 2 * pendulumQuadratic p := by
    unfold pendulumQuadratic
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (p 0 + p 1), sq_nonneg (p 0), sq_nonneg (p 1)]
  have hx : p 0 ^ 2 ≤ 3 / 2 * pendulumQuadratic p := by
    unfold pendulumQuadratic
    nlinarith [sq_nonneg (p 0 + 2 * p 1)]
  calc
    _ = |p 0 + 2 * p 1| * |p 0 - sin (p 0)| := abs_mul _ _
    _ ≤ |p 0 + 2 * p 1| * (|p 0| ^ 3 / 6) :=
      mul_le_mul_of_nonneg_left (abs_sub_sin_le _) (abs_nonneg _)
    _ = |(p 0 + 2 * p 1) * p 0| * p 0 ^ 2 / 6 := by
      rw [abs_mul, pow_succ, sq_abs]
      ring
    _ ≤ (2 * pendulumQuadratic p) * (3 / 2 * pendulumQuadratic p) / 6 :=
      div_le_div_of_nonneg_right (mul_le_mul hprod hx (sq_nonneg _)
        ((abs_nonneg _).trans hprod)) (by norm_num)
    _ = _ := by ring

/-- The linear terms cancel in the derivative of the rescaled quadratic form. -/
private theorem hasDerivWithinAt_exp_mul_pendulumQuadratic {γ : ℝ → Fin 2 → ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ dampedPendulum) (Ici 0)) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun t ↦ exp t * pendulumQuadratic (γ t))
      (exp s * ((γ s 0 + 2 * γ s 1) * (γ s 0 - sin (γ s 0)))) (Ici 0) s := by
  have hx := hasDerivWithinAt_pi.mp (hγ s hs) 0
  have hy := hasDerivWithinAt_pi.mp (hγ s hs) 1
  have hV := ((hx.pow 2).fun_add (hx.fun_mul hy)).fun_add (hy.pow 2)
  refine ((Real.hasDerivAt_exp s).hasDerivWithinAt.fun_mul hV).congr_deriv ?_
  simp only [dampedPendulum_apply, cons_val_zero, cons_val_one, Pi.pow_apply]
  ring

/-- Compare the change in `exp t * V` with the barrier `(1 - exp (-t)) / 8`. -/
private theorem abs_exp_mul_pendulumQuadratic_sub_le {γ : ℝ → Fin 2 → ℝ}
    (hγ : γ ∈ forwardSolutions dampedPendulum ![1 / 2, 0]) {t : ℝ} (ht : 0 ≤ t) :
    |exp t * pendulumQuadratic (γ t) - 1 / 4| ≤ (1 - exp (-t)) / 8 := by
  obtain ⟨h₀, hc⟩ := mem_forwardSolutions_iff.mp hγ
  let W := fun s ↦ exp s * pendulumQuadratic (γ s) - 1 / 4
  let D := fun s ↦ exp s * ((γ s 0 + 2 * γ s 1) * (γ s 0 - sin (γ s 0)))
  have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt W (D s) (Ici 0) s :=
    (hasDerivWithinAt_exp_mul_pendulumQuadratic hc hs).sub_const _
  have hb (s : ℝ) : HasDerivAt (fun r ↦ (1 - exp (-r)) / 8) (exp (-s) / 8) s := by
    simpa using (((hasDerivAt_id' s).neg.exp.const_sub 1).div_const 8)
  rw [← Real.norm_eq_abs]
  refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary (f := W) (f' := D)
    (fun s hs ↦ (hd s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs ↦ (hd s hs.1).mono (Ici_subset_Ici.mpr hs.1)) ?_ hb ?_ (right_mem_Icc.mpr ht)
  · norm_num [W, h₀, pendulumQuadratic]
  intro s _ he
  -- At contact, the rescaled form has absolute value strictly less than 1/2.
  rw [Real.norm_eq_abs] at he
  have hsmall : (exp s * pendulumQuadratic (γ s)) ^ 2 < 1 / 4 := by
    have hlt : |exp s * pendulumQuadratic (γ s) - 1 / 4| < 1 / 8 :=
      he.trans_lt (by linarith [exp_pos (-s)])
    rw [abs_lt] at hlt
    nlinarith
  calc
    ‖D s‖ ≤ exp s * (pendulumQuadratic (γ s) ^ 2 / 2) := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos s)]
      exact mul_le_mul_of_nonneg_left (pendulum_remainder_le _) (exp_pos s).le
    _ = exp (-s) * (exp s * pendulumQuadratic (γ s)) ^ 2 / 2 := by
      rw [Real.exp_neg]
      field_simp
    _ < exp (-s) / 8 := by linarith [mul_lt_mul_of_pos_left hsmall (exp_pos (-s))]

/-- Released from rest at angle `1/2`, the damped pendulum decays at exactly the
linearized rate. Its sup norm lies between `exp (-t / 2) / 5` and `exp (-t / 2)`. -/
theorem norm_mem_Icc_of_mem_forwardSolutions_dampedPendulum {γ : ℝ → Fin 2 → ℝ}
    (hγ : γ ∈ forwardSolutions dampedPendulum ![1 / 2, 0]) {t : ℝ} (ht : 0 ≤ t) :
    ‖γ t‖ ∈ Icc (exp (-t / 2) / 5) (exp (-t / 2)) := by
  have h := abs_le.mp (abs_exp_mul_pendulumQuadratic_sub_le hγ ht)
  have he : exp (-t / 2) ^ 2 = exp (-t) := by rw [sq, ← Real.exp_add, add_halves]
  have hV : exp (-t) / 8 ≤ pendulumQuadratic (γ t) ∧
      pendulumQuadratic (γ t) ≤ 3 * exp (-t) / 8 := by
    have hcancel : exp t * exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    constructor <;> apply le_of_mul_le_mul_left _ (exp_pos t) <;> linarith [exp_pos (-t)]
  unfold pendulumQuadratic at hV
  constructor
  · have hcoord (i : Fin 2) : γ t i ^ 2 ≤ ‖γ t‖ ^ 2 := by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (γ t) i) 2
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [div_pow, he]
    nlinarith [hcoord 0, hcoord 1, sq_nonneg (γ t 0 - γ t 1), exp_pos (-t)]
  · have hnorm : ‖γ t‖ ^ 2 ≤ γ t 0 ^ 2 + γ t 1 ^ 2 := by
      simpa [Fin.sum_univ_two] using Pi.norm_pow_le_sum_norm_pow (γ t) two_ne_zero
    apply le_of_sq_le_sq _ (exp_pos _).le
    rw [he]
    nlinarith [sq_nonneg (γ t 0 + γ t 1), exp_pos (-t)]

end TauCeti.LyapunovStabilityExample
