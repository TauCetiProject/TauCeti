/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.Implicit.Trapezoid
public import TauCeti.Analysis.ODE.RungeKutta.Stability.Function
public import TauCeti.Examples.Analysis.ODE.RungeKutta.AlgebraicStability
import TauCeti.Analysis.ODE.RungeKutta.Invariants
import TauCeti.Examples.Analysis.ODE.RungeKutta.StabilityFunction

/-!
# Runge–Kutta methods for the harmonic oscillator

The harmonic oscillator is the system `q' = p`, `p' = -q` on `ℝ × ℝ`. In the variable `u = q + i p`
it is the test equation `u' = -i u`, so one step of size `h` of a Runge–Kutta method with stability
function `R` multiplies `u` by `R (-i h)`. For the real variables this says that one step is the
linear map with matrix `(Re R, -Im R; Im R, Re R)`, a rotation composed with the scaling by
`|R (-i h)|`, and that the energy `q² + p²` is multiplied by `|R (-i h)|²`.

* The explicit Euler method multiplies the energy by `1 + h²` in each step, and the implicit Euler
  method by `1 / (1 + h²)`, while the exact solutions conserve it.
* Every method with vanishing algebraic-stability matrix conserves the energy on every mesh. The
  implicit midpoint method and the two-stage Gauss method are such methods.
* One step of the implicit midpoint method and of the trapezoidal rule is the rotation with matrix
  `(1 - h² / 4, h; -h, 1 - h² / 4) / (1 + h² / 4)`, and one step of the two-stage Gauss method is
  the rotation with matrix
  `(1 - 5 h² / 12 + h⁴ / 144, h (1 - h² / 12); -h (1 - h² / 12), 1 - 5 h² / 12 + h⁴ / 144)`
  divided by `1 + h² / 12 + h⁴ / 144`.

The corresponding statements about the area form `dq ∧ dp` are in
`TauCeti.Examples.Analysis.ODE.RungeKutta.Symplectic`.
-/

public section

open Finset

namespace TauCeti.Examples.ButcherTableau

open TauCeti TauCeti.ButcherTableau

variable {s : ℕ} {T : ButcherTableau s}

/-! ### One step of a general method -/

/-- **One step for the harmonic oscillator.** Let `R` be the stability function of the tableau. One
step of size `h` from `(q, p)` leads to `(Re R q - Im R p, Im R q + Re R p)`, where `R` is evaluated
at `-i h`. -/
theorem add_smul_increment_oscillator (t h : ℝ) (y : ℝ × ℝ) :
    y + h • T.increment (fun _ x ↦ (x.2, -x.1)) t y h =
      ((T.stabilityFunction (h * -Complex.I)).re * y.1 -
          (T.stabilityFunction (h * -Complex.I)).im * y.2,
        (T.stabilityFunction (h * -Complex.I)).im * y.1 +
          (T.stabilityFunction (h * -Complex.I)).re * y.2) := by
  -- The coordinates `u = q + i p` turn the system into `u' = -i u`.
  have hmap := increment_map (T := T) (f := fun _ u ↦ -Complex.I • u)
    (g := fun _ x ↦ (x.2, -x.1)) (t := t) (y := Complex.equivRealProdLm.symm y) (h := h)
    Complex.equivRealProdLm fun _ u ↦ by ext <;> simp
  rw [LinearEquiv.apply_symm_apply] at hmap
  have hstep := congrArg Complex.equivRealProdLm (add_smul_increment_eq_stabilityFunction_smul
    (T := T) (lam := -Complex.I) (t := t) (h := h) (y := Complex.equivRealProdLm.symm y))
  rw [map_add, map_smul, ← hmap, LinearEquiv.apply_symm_apply] at hstep
  rw [hstep]
  ext <;> simp [add_comm]

/-- One step for the harmonic oscillator multiplies the energy `q² + p²` by `|R (-i h)|²`. -/
theorem energy_add_smul_increment_oscillator (t h : ℝ) (y : ℝ × ℝ) :
    (y + h • T.increment (fun _ x ↦ (x.2, -x.1)) t y h).1 ^ 2 +
        (y + h • T.increment (fun _ x ↦ (x.2, -x.1)) t y h).2 ^ 2 =
      ‖T.stabilityFunction (h * -Complex.I)‖ ^ 2 * (y.1 ^ 2 + y.2 ^ 2) := by
  rw [add_smul_increment_oscillator, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- After `n` steps of sizes `h 0, …, h (n - 1)` the energy `q² + p²` of the numerical solution is
the initial energy times `∏ m < n, |R (-i h m)|²`. -/
theorem energy_oneStepSeq_oscillator (t₀ : ℝ) (h : ℕ → ℝ) (y₀ : ℝ × ℝ) (n : ℕ) :
    (oneStepSeq (T.increment fun _ x ↦ (x.2, -x.1)) t₀ h y₀ n).1 ^ 2 +
        (oneStepSeq (T.increment fun _ x ↦ (x.2, -x.1)) t₀ h y₀ n).2 ^ 2 =
      (∏ m ∈ range n, ‖T.stabilityFunction (h m * -Complex.I)‖ ^ 2) * (y₀.1 ^ 2 + y₀.2 ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [oneStepSeq_succ, energy_add_smul_increment_oscillator, ih, prod_range_succ]
    ring

/-! ### The two Euler methods -/

/-- **The explicit Euler method gains energy** on the harmonic oscillator: a step of size `h`
multiplies `q² + p²` by `1 + h²`. For `n` steps of the same size the factor is `(1 + h²) ^ n`. -/
theorem energy_oneStepSeq_explicitEuler_oscillator (t₀ : ℝ) (h : ℕ → ℝ) (y₀ : ℝ × ℝ) (n : ℕ) :
    (oneStepSeq (explicitEuler.increment fun _ x ↦ (x.2, -x.1)) t₀ h y₀ n).1 ^ 2 +
        (oneStepSeq (explicitEuler.increment fun _ x ↦ (x.2, -x.1)) t₀ h y₀ n).2 ^ 2 =
      (∏ m ∈ range n, (1 + h m ^ 2)) * (y₀.1 ^ 2 + y₀.2 ^ 2) := by
  simp only [energy_oneStepSeq_oscillator, norm_stabilityFunction_explicitEuler_sq]

/-- **The implicit Euler method loses energy** on the harmonic oscillator: a step of size `h`
divides `q² + p²` by `1 + h²`. -/
theorem energy_oneStepSeq_implicitEuler_oscillator (t₀ : ℝ) (h : ℕ → ℝ) (y₀ : ℝ × ℝ) (n : ℕ) :
    (oneStepSeq (implicitEuler.increment fun _ x ↦ (x.2, -x.1)) t₀ h y₀ n).1 ^ 2 +
        (oneStepSeq (implicitEuler.increment fun _ x ↦ (x.2, -x.1)) t₀ h y₀ n).2 ^ 2 =
      (∏ m ∈ range n, (1 + h m ^ 2)⁻¹) * (y₀.1 ^ 2 + y₀.2 ^ 2) := by
  simp only [energy_oneStepSeq_oscillator, norm_stabilityFunction_implicitEuler_sq]

/-! ### Conservation of energy -/

/-- **Conservation of energy.** If the algebraic-stability matrix of the tableau vanishes, the
numerical solutions of the harmonic oscillator conserve `q² + p²` on every mesh, with steps of any
size and sign. This applies to the implicit midpoint method (`implicitMidpoint_algStabMatrix`) and
to the two-stage Gauss method (`gaussLegendre_algStabMatrix`). -/
theorem energy_oneStepSeq_oscillator_of_algStabMatrix_eq_zero (hT : T.algStabMatrix = 0) (t₀ : ℝ)
    (h : ℕ → ℝ) (y₀ : ℝ × ℝ) (n : ℕ) :
    (oneStepSeq (T.increment fun _ x ↦ (x.2, -x.1)) t₀ h y₀ n).1 ^ 2 +
        (oneStepSeq (T.increment fun _ x ↦ (x.2, -x.1)) t₀ h y₀ n).2 ^ 2 =
      y₀.1 ^ 2 + y₀.2 ^ 2 := by
  let B : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ →ₗ[ℝ] ℝ :=
    (LinearMap.mul ℝ ℝ).compl₁₂ (.fst ℝ ℝ ℝ) (.fst ℝ ℝ ℝ) +
      (LinearMap.mul ℝ ℝ).compl₁₂ (.snd ℝ ℝ ℝ) (.snd ℝ ℝ ℝ)
  have hB (u v : ℝ × ℝ) : B u v = u.1 * v.1 + u.2 * v.2 := by simp [B]
  have := bilin_oneStepSeq_increment hT B (f := fun _ x ↦ (x.2, -x.1))
    (fun _ u ↦ by simp only [hB]; ring) t₀ h y₀ n
  simpa only [hB, ← sq] using this

/-! ### The steps of three implicit methods -/

/-- One step of the implicit midpoint method for the harmonic oscillator is the rotation with
matrix `(1 - h² / 4, h; -h, 1 - h² / 4) / (1 + h² / 4)`, for every `h`. -/
theorem add_smul_increment_implicitMidpoint_oscillator (t h : ℝ) (y : ℝ × ℝ) :
    y + h • implicitMidpoint.increment (fun _ x ↦ (x.2, -x.1)) t y h =
      (((1 - h ^ 2 / 4) * y.1 + h * y.2) / (1 + h ^ 2 / 4),
        (-h * y.1 + (1 - h ^ 2 / 4) * y.2) / (1 + h ^ 2 / 4)) := by
  have hR : implicitMidpoint.stabilityFunction (h * -Complex.I) =
      ⟨(1 - h ^ 2 / 4) / (1 + h ^ 2 / 4), -h / (1 + h ^ 2 / 4)⟩ := by
    have _ : 1 + h ^ 2 / 4 ≠ 0 := by positivity
    rw [stabilityFunction_implicitMidpoint fun hz ↦ by simpa using congrArg Complex.re hz,
      div_eq_iff fun h0 ↦ by simpa using congrArg Complex.re h0]
    apply Complex.ext <;> simp <;> field_simp <;> ring
  rw [add_smul_increment_oscillator, hR]
  ext <;> dsimp only <;> ring

/-- For the harmonic oscillator the trapezoidal rule and the implicit midpoint method make the same
steps. -/
theorem add_smul_increment_trapezoid_oscillator (t h : ℝ) (y : ℝ × ℝ) :
    y + h • trapezoid.increment (fun _ x ↦ (x.2, -x.1)) t y h =
      y + h • implicitMidpoint.increment (fun _ x ↦ (x.2, -x.1)) t y h := by
  rw [add_smul_increment_oscillator, add_smul_increment_oscillator, stabilityFunction_trapezoid]

/-- One step of the two-stage Gauss method for the harmonic oscillator is the rotation with matrix
`(1 - 5 h² / 12 + h⁴ / 144, h (1 - h² / 12); -h (1 - h² / 12), 1 - 5 h² / 12 + h⁴ / 144)` divided by
`1 + h² / 12 + h⁴ / 144`, for every `h`. -/
theorem add_smul_increment_gaussLegendre_oscillator (t h : ℝ) (y : ℝ × ℝ) :
    y + h • gaussLegendre.increment (fun _ x ↦ (x.2, -x.1)) t y h =
      (((1 - 5 * h ^ 2 / 12 + h ^ 4 / 144) * y.1 + h * (1 - h ^ 2 / 12) * y.2) /
          (1 + h ^ 2 / 12 + h ^ 4 / 144),
        (-(h * (1 - h ^ 2 / 12)) * y.1 + (1 - 5 * h ^ 2 / 12 + h ^ 4 / 144) * y.2) /
          (1 + h ^ 2 / 12 + h ^ 4 / 144)) := by
  have hden := det_one_sub_smul_gaussLegendre_ne_zero h
  rw [det_one_sub_smul_gaussLegendre] at hden
  have hR : gaussLegendre.stabilityFunction (h * -Complex.I) =
      ⟨(1 - 5 * h ^ 2 / 12 + h ^ 4 / 144) / (1 + h ^ 2 / 12 + h ^ 4 / 144),
        -(h * (1 - h ^ 2 / 12)) / (1 + h ^ 2 / 12 + h ^ 4 / 144)⟩ := by
    have _ : 1 + h ^ 2 / 12 + h ^ 4 / 144 ≠ 0 := by positivity
    rw [stabilityFunction_gaussLegendre hden, div_eq_iff hden]
    apply Complex.ext <;> simp [pow_two] <;> field_simp <;> ring
  rw [add_smul_increment_oscillator, hR]
  ext <;> dsimp only <;> ring

end TauCeti.Examples.ButcherTableau
