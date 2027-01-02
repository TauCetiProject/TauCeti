/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.ExplicitEuler
public import TauCeti.Analysis.ODE.RungeKutta.Implicit.Midpoint
public import TauCeti.Analysis.ODE.RungeKutta.Stability.Function
public import TauCeti.Analysis.ODE.RungeKutta.Symplectic
public import TauCeti.Examples.Analysis.ODE.RungeKutta.AlgebraicStability
public import TauCeti.Geometry.Symplectic.Hamiltonian.Oscillator.Basic
import TauCeti.Analysis.ODE.RungeKutta.Invariants
import TauCeti.Examples.Analysis.ODE.RungeKutta.HarmonicOscillator
import TauCeti.Examples.Analysis.ODE.RungeKutta.StabilityFunction

/-!
# Examples: symplectic and non-symplectic Runge–Kutta methods

* The implicit midpoint tableau `TauCeti.implicitMidpoint`, `A = (1/2)`, `b = (1)`, satisfies
  `b i * A i j + b j * A j i = b i * b j`. Its step map is symplectic for `C²` Hamiltonians,
  which may depend on time, with `L`-Lipschitz vector fields and every step with `|h| L < 2`.
* The two-stage Gauss tableau satisfies the same condition, and its absolute row sums are at most
  `1/2 + √3/6`. Its step map is symplectic for every step with `|h| L (1/2 + √3/6) < 1`.
* For the harmonic oscillator `H (q, p) = (q ^ 2 + p ^ 2) / 2` one step of a method with stability
  function `R` multiplies the symplectic form by `|R (-i h)| ^ 2`. This factor is `1` for the
  implicit midpoint and the two-stage Gauss methods, for steps of any size, `1 + h ^ 2` for the
  explicit Euler method and `1 / (1 + h ^ 2)` for the implicit Euler method. The two Euler tableaux
  do not satisfy the condition on the coefficients.
-/

public section

open scoped NNReal

namespace TauCeti.Examples.ButcherTableau

open TauCeti.ButcherTableau

/-- The implicit midpoint rule is symplectic. -/
theorem symplecticForm_fderiv_implicitMidpoint_step {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (ω₀ : SymplecticForm V) {H : ℝ → V → ℝ} {L : ℝ≥0}
    {h : ℝ} (hH : ∀ t, ContDiff ℝ 2 (H t))
    (hX : ∀ t, LipschitzWith L (ω₀.hamiltonianVectorField (H t)))
    (hsmall : |h| * L < 2) (t : ℝ) (y u v : V) :
    ω₀ (fderiv ℝ (fun x ↦ x + h • implicitMidpoint.increment
          (fun τ ↦ ω₀.hamiltonianVectorField (H τ)) t x h) y u)
        (fderiv ℝ (fun x ↦ x + h • implicitMidpoint.increment
          (fun τ ↦ ω₀.hamiltonianVectorField (H τ)) t x h) y v) = ω₀ u v := by
  exact symplecticForm_fderiv_step_eq ω₀
    ((algStabMatrix_eq_zero_iff _).1 implicitMidpoint_algStabMatrix)
    implicitMidpoint_sum_abs_A_le hH hX (by linarith) t y u v

/-- The absolute row sums of the two-stage Gauss matrix are at most `1/2 + √3/6`. -/
theorem gaussLegendre_sum_abs_A_le (i : Fin 2) : ∑ j, |gaussLegendre.A i j| ≤ 1 / 2 + √3 / 6 := by
  have h32 : 3 / 2 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have h1 : |1 / 4 - √3 / 6| = √3 / 6 - 1 / 4 := by
    rw [abs_of_nonpos (by linarith), neg_sub]
  have h2 : |1 / 4 + √3 / 6| = 1 / 4 + √3 / 6 := abs_of_nonneg (by positivity)
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · norm_num [Fin.sum_univ_two, h1]
  · norm_num [Fin.sum_univ_two, h2]
    linarith

/-- The two-stage Gauss method is symplectic. -/
theorem symplecticForm_fderiv_gaussLegendre_step {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (ω₀ : SymplecticForm V) {H : ℝ → V → ℝ} {L : ℝ≥0}
    {h : ℝ} (hH : ∀ t, ContDiff ℝ 2 (H t))
    (hX : ∀ t, LipschitzWith L (ω₀.hamiltonianVectorField (H t)))
    (hsmall : |h| * L * (1 / 2 + √3 / 6) < 1) (t : ℝ) (y u v : V) :
    ω₀ (fderiv ℝ (fun x ↦ x + h • gaussLegendre.increment
          (fun τ ↦ ω₀.hamiltonianVectorField (H τ)) t x h) y u)
        (fderiv ℝ (fun x ↦ x + h • gaussLegendre.increment
          (fun τ ↦ ω₀.hamiltonianVectorField (H τ)) t x h) y v) = ω₀ u v :=
  symplecticForm_fderiv_step_eq ω₀ ((algStabMatrix_eq_zero_iff _).1 gaussLegendre_algStabMatrix)
    gaussLegendre_sum_abs_A_le hH hX hsmall t y u v

/-! ### The harmonic oscillator -/

/-- One step of size `h` for the harmonic oscillator multiplies the area form by `|R (-i h)| ^ 2`,
where `R` is the stability function of the tableau. -/
theorem stdSymplecticForm_fderiv_step_oscillator {s : ℕ} (T : ButcherTableau s) (h t : ℝ)
    (y u v : ℝ × ℝ) :
    stdSymplecticForm
        (fderiv ℝ (fun x ↦ x + h • T.increment (fun _ ↦
          (stdSymplecticForm (V := ℝ)).hamiltonianVectorField
            fun z ↦ (z.1 ^ 2 + z.2 ^ 2) / 2) t x h) y u)
        (fderiv ℝ (fun x ↦ x + h • T.increment (fun _ ↦
          (stdSymplecticForm (V := ℝ)).hamiltonianVectorField
            fun z ↦ (z.1 ^ 2 + z.2 ^ 2) / 2) t x h) y v) =
      ‖T.stabilityFunction (h * -Complex.I)‖ ^ 2 * stdSymplecticForm u v := by
  set R := T.stabilityFunction (h * -Complex.I) with hR
  -- The step map is linear, with matrix `(Re R, -Im R; Im R, Re R)`.
  let D : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (R.re • ContinuousLinearMap.fst ℝ ℝ ℝ - R.im • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (R.im • ContinuousLinearMap.fst ℝ ℝ ℝ + R.re • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hstep : (fun x ↦ x + h • T.increment (fun _ ↦
      (stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        fun z ↦ (z.1 ^ 2 + z.2 ^ 2) / 2) t x h) = D := by
    funext x
    simp only [funext stdSymplecticForm_hamiltonianVectorField_oscillator]
    rw [add_smul_increment_oscillator, ← hR]
    simp [D]
  rw [hstep, D.fderiv, Complex.sq_norm, Complex.normSq_apply]
  simp only [stdSymplecticForm_real_apply]
  simp [D]
  ring

/-- The step of the explicit Euler method for the harmonic oscillator multiplies the area form by
`1 + h ^ 2`: the condition on the coefficients cannot be dropped. -/
theorem stdSymplecticForm_fderiv_explicitEuler_step (h t : ℝ) (y u v : ℝ × ℝ) :
    stdSymplecticForm
        (fderiv ℝ (fun x ↦ x + h • explicitEuler.increment (fun _ ↦
          (stdSymplecticForm (V := ℝ)).hamiltonianVectorField
            fun z ↦ (z.1 ^ 2 + z.2 ^ 2) / 2) t x h) y u)
        (fderiv ℝ (fun x ↦ x + h • explicitEuler.increment (fun _ ↦
          (stdSymplecticForm (V := ℝ)).hamiltonianVectorField
            fun z ↦ (z.1 ^ 2 + z.2 ^ 2) / 2) t x h) y v) =
      (1 + h ^ 2) * stdSymplecticForm u v := by
  rw [stdSymplecticForm_fderiv_step_oscillator, norm_stabilityFunction_explicitEuler_sq]

/-- The step of the implicit Euler method for the harmonic oscillator divides the area form by
`1 + h ^ 2`. -/
theorem stdSymplecticForm_fderiv_implicitEuler_step (h t : ℝ) (y u v : ℝ × ℝ) :
    stdSymplecticForm
        (fderiv ℝ (fun x ↦ x + h • implicitEuler.increment (fun _ ↦
          (stdSymplecticForm (V := ℝ)).hamiltonianVectorField
            fun z ↦ (z.1 ^ 2 + z.2 ^ 2) / 2) t x h) y u)
        (fderiv ℝ (fun x ↦ x + h • implicitEuler.increment (fun _ ↦
          (stdSymplecticForm (V := ℝ)).hamiltonianVectorField
            fun z ↦ (z.1 ^ 2 + z.2 ^ 2) / 2) t x h) y v) =
      (1 + h ^ 2)⁻¹ * stdSymplecticForm u v := by
  rw [stdSymplecticForm_fderiv_step_oscillator, norm_stabilityFunction_implicitEuler_sq]

/-- For the harmonic oscillator the step of the implicit midpoint method preserves the area form
for every `h`. The bound `|h| L < 2` in `symplecticForm_fderiv_implicitMidpoint_step` is not needed
for this system. -/
theorem stdSymplecticForm_fderiv_implicitMidpoint_step (h t : ℝ) (y u v : ℝ × ℝ) :
    stdSymplecticForm
        (fderiv ℝ (fun x ↦ x + h • implicitMidpoint.increment (fun _ ↦
          (stdSymplecticForm (V := ℝ)).hamiltonianVectorField
            fun z ↦ (z.1 ^ 2 + z.2 ^ 2) / 2) t x h) y u)
        (fderiv ℝ (fun x ↦ x + h • implicitMidpoint.increment (fun _ ↦
          (stdSymplecticForm (V := ℝ)).hamiltonianVectorField
            fun z ↦ (z.1 ^ 2 + z.2 ^ 2) / 2) t x h) y v) =
      stdSymplecticForm u v := by
  rw [stdSymplecticForm_fderiv_step_oscillator, norm_stabilityFunction_implicitMidpoint, one_pow,
    one_mul]

/-- For the harmonic oscillator the step of the two-stage Gauss method preserves the area form for
every `h`. -/
theorem stdSymplecticForm_fderiv_gaussLegendre_step (h t : ℝ) (y u v : ℝ × ℝ) :
    stdSymplecticForm
        (fderiv ℝ (fun x ↦ x + h • gaussLegendre.increment (fun _ ↦
          (stdSymplecticForm (V := ℝ)).hamiltonianVectorField
            fun z ↦ (z.1 ^ 2 + z.2 ^ 2) / 2) t x h) y u)
        (fderiv ℝ (fun x ↦ x + h • gaussLegendre.increment (fun _ ↦
          (stdSymplecticForm (V := ℝ)).hamiltonianVectorField
            fun z ↦ (z.1 ^ 2 + z.2 ^ 2) / 2) t x h) y v) =
      stdSymplecticForm u v := by
  rw [stdSymplecticForm_fderiv_step_oscillator, norm_stabilityFunction_gaussLegendre, one_pow,
    one_mul]

end TauCeti.Examples.ButcherTableau
