/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import TauCeti.Analysis.SpecialFunctions.Legendre.SecondKind.Ferrers
public import TauCeti.RingTheory.Polynomial.ShiftedLegendre.SecondKindWEquation
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Analysis.SpecialFunctions.Jacobi.Legendre
import TauCeti.Analysis.SpecialFunctions.Legendre.Derivative
import TauCeti.Analysis.SpecialFunctions.Legendre.Wronskian
import TauCeti.RingTheory.Polynomial.ShiftedLegendre.Derivative
import TauCeti.RingTheory.Polynomial.ShiftedLegendre.Rodrigues

/-!
# The Ferrers function of the second kind at integer degree

In this file `Qₙ` denotes the Ferrers function of the second kind `Complex.ferrersQ n 0`, not the
Legendre function `Complex.legendreQ`. For `n : ℕ` it is elementary (DLMF 14.7.2): on the doubly cut
plane `ℂ \ ((-∞, -1] ∪ [1, ∞))`

`Q₀(z) = ½ (log(1 + z) - log(1 - z))`, `Qₙ₊₁(z) = Pₙ₊₁(z) Q₀(z) - Wₙ(z)`,

where `Pₙ(z)` is the Legendre polynomial, Mathlib's shifted Legendre polynomial evaluated at
`(1 - z)/2`, and `Wₙ = TauCeti.legendreW n` is the polynomial of DLMF 14.7.3.

The proof: the right side solves Legendre's equation, because `Pₙ₊₁` solves it and `Wₙ` solves the
inhomogeneous equation with right side `2 Pₙ₊₁'`. A solution is determined by its value and its
derivative at `0`, and these agree with those of `Qₙ` by induction on `n`: on one side by Bonnet's
recurrence for `Pₙ` and `Wₙ`, on the other by the values of `Q_ν` and `Q_ν'` at `0` in terms of
the Gamma function.

## Main results

* `Complex.ferrersQ_zero_order_zero`: `Q₀`.
* `Complex.ferrersQ_nat_add_one`: `Qₙ₊₁(z) = Pₙ₊₁(z) Q₀(z) - Wₙ(z)` on the doubly cut plane.
* `Complex.ferrersQ_nat`: DLMF 14.7.2 for `-1 < x < 1`, with the polynomial expanded at `x = 1` and
  coefficients in terms of the digamma function (the first form of 14.7.3).
* `Complex.add_two_mul_ferrersQ_nat_add_two`: Bonnet's recurrence for `Qₙ`, at every `z`.

## References

* NIST Digital Library of Mathematical Functions, 14.7.2–14.7.3, <https://dlmf.nist.gov/14.7>.
-/

public section

open Polynomial
open scoped Nat

namespace Complex

/-! ### Solutions built from polynomials -/

/-- On the doubly cut plane `½ (log (1 + z) - log (1 - z))` is a primitive of `1/(1 - z²)`. -/
private theorem hasDerivAt_log_sub_log {z : ℂ} (hz : 1 - z ∈ slitPlane ∧ 1 + z ∈ slitPlane) :
    HasDerivAt (fun w ↦ (log (1 + w) - log (1 - w)) / 2) (1 / (1 - z ^ 2)) z := by
  have h := ((((hasDerivAt_id z).const_add 1).clog hz.2).sub
    (((hasDerivAt_id z).const_sub 1).clog hz.1)).div_const 2
  have h₁ := slitPlane_ne_zero hz.1
  have h₂ := slitPlane_ne_zero hz.2
  have h₃ : 1 - z ^ 2 ≠ 0 := by
    rw [show 1 - z ^ 2 = (1 - z) * (1 + z) by ring]
    exact mul_ne_zero h₁ h₂
  refine h.congr_deriv ?_
  simp only [id]
  field_simp
  ring

/-- `p((1 - z)/2) · ½ log((1 + z)/(1 - z)) - q((1 - z)/2)`, in the form that is holomorphic on the
doubly cut plane. -/
private noncomputable def logSolution (p q : ℂ[X]) (z : ℂ) : ℂ :=
  p.eval ((1 - z) / 2) * ((log (1 + z) - log (1 - z)) / 2) - q.eval ((1 - z) / 2)

private theorem hasDerivAt_logSolution (p q : ℂ[X]) {z : ℂ}
    (hz : 1 - z ∈ slitPlane ∧ 1 + z ∈ slitPlane) :
    HasDerivAt (logSolution p q) (-(derivative p).eval ((1 - z) / 2) / 2 *
      ((log (1 + z) - log (1 - z)) / 2) + p.eval ((1 - z) / 2) / (1 - z ^ 2) +
        (derivative q).eval ((1 - z) / 2) / 2) z :=
  (((hasDerivAt_eval_one_sub_div_two p z).mul (hasDerivAt_log_sub_log hz)).sub
    (hasDerivAt_eval_one_sub_div_two q z)).congr_deriv (by ring)

/-- If `p` solves Legendre's equation and `q` the inhomogeneous equation with right side `-p'`, both
in the variable `u = (1 - z)/2`, then `logSolution p q` solves Legendre's equation. -/
private theorem logSolution_legendreEquation {p q : ℂ[X]} {ν : ℂ}
    (hp : X * (1 - X) * derivative (derivative p) + (1 - 2 * X) * derivative p +
      C (ν * (ν + 1)) * p = 0)
    (hq : X * (1 - X) * derivative (derivative q) + (1 - 2 * X) * derivative q +
      C (ν * (ν + 1)) * q = -derivative p) {z : ℂ}
    (hz : 1 - z ∈ slitPlane ∧ 1 + z ∈ slitPlane) :
    (1 - z ^ 2) * deriv^[2] (logSolution p q) z - 2 * z * deriv (logSolution p q) z +
      (ν * (ν + 1) - 0 ^ 2 / (1 - z ^ 2)) * logSolution p q z = 0 := by
  have hV := isOpen_setOf_one_sub_mem_slitPlane_and_one_add_mem_slitPlane
  have hz₀ : 1 - z ^ 2 ≠ 0 := slitPlane_ne_zero (one_sub_sq_mem_slitPlane_iff.2 hz)
  have hinv : HasDerivAt (fun w : ℂ ↦ (1 - w ^ 2)⁻¹) (2 * z / (1 - z ^ 2) ^ 2) z :=
    (((hasDerivAt_pow 2 z).const_sub 1).inv hz₀).congr_deriv (by simp)
  have h₂ : HasDerivAt (deriv (logSolution p q))
      ((derivative (derivative p)).eval ((1 - z) / 2) / 4 * ((log (1 + z) - log (1 - z)) / 2) -
        (derivative p).eval ((1 - z) / 2) / (1 - z ^ 2) +
          p.eval ((1 - z) / 2) * (2 * z / (1 - z ^ 2) ^ 2) -
            (derivative (derivative q)).eval ((1 - z) / 2) / 4) z := by
    have h := ((((hasDerivAt_eval_one_sub_div_two (derivative p) z).neg.div_const 2).mul
      (hasDerivAt_log_sub_log hz)).add ((hasDerivAt_eval_one_sub_div_two p z).mul hinv)).add
        ((hasDerivAt_eval_one_sub_div_two (derivative q) z).div_const 2)
    refine (h.congr_deriv (by simp only [Pi.neg_apply]; ring)).congr_of_eventuallyEq ?_
    filter_upwards [hV.mem_nhds hz] with w hw
    exact (hasDerivAt_logSolution p q hw).deriv
  have hp' := congrArg (eval ((1 - z) / 2)) hp
  have hq' := congrArg (eval ((1 - z) / 2)) hq
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_one, eval_ofNat, eval_C, eval_zero,
    eval_neg] at hp' hq'
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
  rw [h₂.deriv, (hasDerivAt_logSolution p q hz).deriv, logSolution]
  linear_combination (norm := (field_simp; ring)) (log (1 + z) - log (1 - z)) / 2 * hp' - hq'

/-! ### Comparison with the Ferrers function -/

/-- A solution of Legendre's equation of degree `n` on the doubly cut plane with the initial values
of `Qₙ` at `0` is `Qₙ`: at natural degree the even and the odd component are a fundamental pair. -/
private theorem eq_ferrersQ_of_legendreEquation {n : ℕ} {w : ℂ → ℂ}
    (hw : DifferentiableOn ℂ w {z | 1 - z ∈ slitPlane ∧ 1 + z ∈ slitPlane})
    (hwe : ∀ z ∈ {z | 1 - z ∈ slitPlane ∧ 1 + z ∈ slitPlane}, (1 - z ^ 2) * deriv^[2] w z -
      2 * z * deriv w z + ((n : ℂ) * (n + 1) - 0 ^ 2 / (1 - z ^ 2)) * w z = 0)
    (h₀ : w 0 = ferrersQ n 0 0) (h₁ : deriv w 0 = deriv (ferrersQ n 0) 0) {z : ℂ}
    (hz : 1 - z ∈ slitPlane ∧ 1 + z ∈ slitPlane) : w z = ferrersQ n 0 z := by
  set V := {z : ℂ | 1 - z ∈ slitPlane ∧ 1 + z ∈ slitPlane} with hVdef
  have hV : IsOpen V := isOpen_setOf_one_sub_mem_slitPlane_and_one_add_mem_slitPlane
  have h0 : (0 : ℂ) ∈ V := by simp [hVdef]
  have hf₁ : DifferentiableOn ℂ (ferrersW₁ n 0) V := fun z hz ↦
    (analyticOnNhd_ferrersW₁ n 0 z hz).differentiableAt
      |>.differentiableWithinAt
  have hf₂ : DifferentiableOn ℂ (ferrersW₂ n 0) V := fun z hz ↦
    (analyticOnNhd_ferrersW₂ n 0 z hz).differentiableAt
      |>.differentiableWithinAt
  have hΓ {s : ℂ} (hs : 0 < s.re) : Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos hs
  have hW₁ : ferrersW₁ n 0 0 ≠ 0 := by
    rw [ferrersW₁_zero]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by simp) (hΓ ?_)) (inv_ne_zero (hΓ ?_)))
      (inv_ne_zero (hΓ ?_)) <;> norm_num <;> positivity
  have hW₂ : deriv (ferrersW₂ n 0) 0 ≠ 0 := by
    rw [deriv_ferrersW₂_zero]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by simp) (hΓ ?_)) (inv_ne_zero (hΓ ?_)))
      (inv_ne_zero (hΓ ?_)) <;> norm_num <;> positivity
  obtain ⟨α, β, h⟩ := TauCeti.exists_eq_mul_add_mul_of_legendreEquation hV
    isConnected_setOf_one_sub_mem_slitPlane_and_one_add_mem_slitPlane.isPreconnected hf₁ hf₂ hw
    (fun z _ _ ↦ ferrersW₁_legendreEquation n 0 z) (fun z _ _ ↦ ferrersW₂_legendreEquation n 0 z)
    (fun z hz _ ↦ hwe z hz) h0
    (by rw [ferrersW₂_zero, mul_zero, sub_zero]; exact mul_ne_zero hW₁ hW₂)
  have hd : deriv w 0 = β * deriv (ferrersW₂ n 0) 0 := by
    have he : w =ᶠ[nhds 0] fun z ↦ α * ferrersW₁ n 0 z + β * ferrersW₂ n 0 z :=
      Filter.eventually_of_mem (hV.mem_nhds h0) h
    have hd₁ := (hf₁.differentiableAt (hV.mem_nhds h0)).const_mul α
    have hd₂ := (hf₂.differentiableAt (hV.mem_nhds h0)).const_mul β
    rw [he.deriv_eq, deriv_fun_add hd₁ hd₂]
    simp only [deriv_const_mul_field', deriv_ferrersW₁_zero, mul_zero, zero_add]
  rw [h 0 h0, ferrersQ_def, ferrersW₂_zero, mul_zero, mul_zero, add_zero, add_zero] at h₀
  rw [hd, deriv_ferrersQ_zero, ← deriv_ferrersW₂_zero] at h₁
  rw [h z hz, ferrersQ_def, mul_right_cancel₀ hW₁ h₀, mul_right_cancel₀ hW₂ h₁]

/-- `(n + 1) Qₙ₊₁(0) = -Qₙ'(0)`. -/
private theorem add_one_mul_ferrersQ_nat_add_one_zero (n : ℕ) :
    ((n : ℂ) + 1) * ferrersQ (n + 1 : ℕ) 0 0 = -deriv (ferrersQ n 0) 0 := by
  rw [Nat.cast_add_one]
  have hν : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  generalize (n : ℂ) = ν at hν ⊢
  have hs : sin ((ν + 1 + 0) * Real.pi / 2) = cos ((ν + 0) * Real.pi / 2) := by
    rw [← sin_add_pi_div_two]
    ring_nf
  have h₁ : Gamma ((ν + 1) / 2 + 0 / 2 + 1 / 2) = Gamma (ν / 2 + 0 / 2 + 1) := by ring_nf
  have h₂ : Gamma ((ν + 1) / 2 - 0 / 2 + 1) =
      (ν / 2 - 0 / 2 + 1 / 2) * Gamma (ν / 2 - 0 / 2 + 1 / 2) := by
    rw [← Gamma_add_one]
    · ring_nf
    · rw [show ν / 2 - 0 / 2 + 1 / 2 = (ν + 1) / 2 by ring]
      exact div_ne_zero hν two_ne_zero
  rw [ferrersQ_zero, deriv_ferrersQ_zero, hs, h₁, h₂,
    show (3 / 2 : ℂ) = 1 / 2 + 1 by norm_num, Gamma_add_one (1 / 2) (by norm_num), mul_inv, mul_inv,
    show ν / 2 - 0 / 2 + 1 / 2 = (ν + 1) / 2 by ring]
  field_simp

/-- `Qₙ₊₁'(0) = (n + 1) Qₙ(0)`. -/
private theorem deriv_ferrersQ_nat_add_one_zero (n : ℕ) :
    deriv (ferrersQ (n + 1 : ℕ) 0) 0 = ((n : ℂ) + 1) * ferrersQ n 0 0 := by
  rw [Nat.cast_add_one]
  have hν : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  generalize (n : ℂ) = ν at hν ⊢
  have hs : cos ((ν + 1 + 0) * Real.pi / 2) = -sin ((ν + 0) * Real.pi / 2) := by
    rw [← cos_add_pi_div_two]
    ring_nf
  have h₁ : Gamma ((ν + 1) / 2 - 0 / 2 + 1 / 2) = Gamma (ν / 2 - 0 / 2 + 1) := by ring_nf
  have h₂ : Gamma ((ν + 1) / 2 + 0 / 2 + 1) =
      (ν / 2 + 0 / 2 + 1 / 2) * Gamma (ν / 2 + 0 / 2 + 1 / 2) := by
    rw [← Gamma_add_one]
    · ring_nf
    · rw [show ν / 2 + 0 / 2 + 1 / 2 = (ν + 1) / 2 by ring]
      exact div_ne_zero hν two_ne_zero
  rw [ferrersQ_zero, deriv_ferrersQ_zero, hs, h₁, h₂,
    show (3 / 2 : ℂ) = 1 / 2 + 1 by norm_num, Gamma_add_one (1 / 2) (by norm_num), mul_inv,
    show ν / 2 + 0 / 2 + 1 / 2 = (ν + 1) / 2 by ring]
  field_simp

/-! ### Integer degree -/

/-- `Wₙ₋₁` as a polynomial in `(1 - z)/2`, with the value `0` for `n = 0`. -/
private noncomputable def shiftedW : ℕ → ℂ[X]
  | 0 => 0
  | n + 1 => TauCeti.shiftedLegendreW ℂ n

private theorem shiftedW_equation (n : ℕ) :
    X * (1 - X) * derivative (derivative (shiftedW n)) + (1 - 2 * X) * derivative (shiftedW n) +
      C ((n : ℂ) * (n + 1)) * shiftedW n =
        -derivative ((shiftedLegendre n).map (Int.castRingHom ℂ)) := by
  rcases n with _ | n
  · simp [shiftedW]
  · have h := TauCeti.X_mul_one_sub_X_mul_derivative_derivative_shiftedLegendreW (K := ℂ) n
    rw [show ((n + 1 : ℕ) : ℂ) * ((n + 1 : ℕ) + 1) = (n + 1) * (n + 2) by push_cast; ring]
    exact h

private theorem legP_equation (n : ℕ) :
    X * (1 - X) * derivative (derivative ((shiftedLegendre n).map (Int.castRingHom ℂ))) +
      (1 - 2 * X) * derivative ((shiftedLegendre n).map (Int.castRingHom ℂ)) +
        C ((n : ℂ) * (n + 1)) * (shiftedLegendre n).map (Int.castRingHom ℂ) = 0 := by
  have h := congrArg (Polynomial.map (Int.castRingHom ℂ))
    (TauCeti.X_mul_one_sub_X_mul_derivative_derivative_shiftedLegendre n)
  simpa [derivative_map] using h

/-- Bonnet's recurrence for the elementary functions `Pₙ(z) ½ log((1 + z)/(1 - z)) - Wₙ₋₁(z)`. -/
private theorem logSolution_add_two (n : ℕ) (z : ℂ) :
    ((n : ℂ) + 2) * logSolution ((shiftedLegendre (n + 2)).map (Int.castRingHom ℂ))
        (shiftedW (n + 2)) z =
      (2 * n + 3) * (z * logSolution ((shiftedLegendre (n + 1)).map (Int.castRingHom ℂ))
        (shiftedW (n + 1)) z) -
        (n + 1) * logSolution ((shiftedLegendre n).map (Int.castRingHom ℂ)) (shiftedW n) z := by
  have hP := TauCeti.legP_succ_succ n z
  have hW : ((n : ℂ) + 2) * (shiftedW (n + 2)).eval ((1 - z) / 2) =
      (2 * n + 3) * z * (shiftedW (n + 1)).eval ((1 - z) / 2) -
        (n + 1) * (shiftedW n).eval ((1 - z) / 2) := by
    rcases n with _ | n
    · simp only [shiftedW, ← TauCeti.legendreW_eq_eval_shiftedLegendreW, TauCeti.legendreW_zero,
        TauCeti.legendreW_one, eval_zero]
      push_cast
      ring
    · simp only [shiftedW, ← TauCeti.legendreW_eq_eval_shiftedLegendreW]
      push_cast
      linear_combination TauCeti.legendreW_succ_succ n z
  simp only [logSolution]
  linear_combination (log (1 + z) - log (1 - z)) / 2 * hP - hW

/-- The initial values at `0` of the elementary function and of the Ferrers function agree. -/
private theorem logSolution_initial_values (n : ℕ) :
    logSolution ((shiftedLegendre n).map (Int.castRingHom ℂ)) (shiftedW n) 0 = ferrersQ n 0 0 ∧
      deriv (logSolution ((shiftedLegendre n).map (Int.castRingHom ℂ)) (shiftedW n)) 0 =
        deriv (ferrersQ n 0) 0 := by
  have h0 : (1 : ℂ) - 0 ∈ slitPlane ∧ (1 : ℂ) + 0 ∈ slitPlane := by simp
  have hQ₀ : ferrersQ (0 : ℕ) 0 0 = 0 := by simp [ferrersQ_zero]
  have hQ₀' : deriv (ferrersQ (0 : ℕ) 0) 0 = 1 := by
    have hπ : Gamma (1 / 2 : ℂ) * Gamma (1 / 2) = Real.pi := by
      rw [Gamma_one_half_eq, ← cpow_add _ _ (ofReal_ne_zero.2 Real.pi_ne_zero)]
      norm_num
    have hπ₀ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have hΓ : Gamma (1 / 2 : ℂ) ≠ 0 := left_ne_zero_of_mul (hπ ▸ hπ₀)
    rw [deriv_ferrersQ_zero, show (3 / 2 : ℂ) = 1 / 2 + 1 by norm_num,
      Gamma_add_one (1 / 2) (by norm_num), ← hπ]
    simp
    field_simp
  induction n using Nat.twoStepInduction with
  | zero =>
    refine ⟨by rw [hQ₀]; simp [logSolution, shiftedW], ?_⟩
    rw [(hasDerivAt_logSolution _ _ h0).deriv, hQ₀']
    simp [shiftedW, shiftedLegendre_zero]
  | one =>
    have h₁ := add_one_mul_ferrersQ_nat_add_one_zero 0
    have h₁' := deriv_ferrersQ_nat_add_one_zero 0
    rw [hQ₀'] at h₁
    rw [hQ₀] at h₁'
    constructor
    · simpa [logSolution, shiftedW, TauCeti.shiftedLegendreW_def] using h₁.symm
    · rw [(hasDerivAt_logSolution _ _ h0).deriv, h₁']
      simp [shiftedW, TauCeti.shiftedLegendreW_def]
  | more n ih₀ ih₁ =>
    have hn : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (n + 1).succ_ne_zero
    have hd (n : ℕ) := (hasDerivAt_logSolution ((shiftedLegendre n).map (Int.castRingHom ℂ))
      (shiftedW n) h0).differentiableAt.hasDerivAt
    have hrec := ((hd (n + 2)).const_mul ((n : ℂ) + 2)).unique
      (((((hasDerivAt_id (0 : ℂ)).mul (hd (n + 1))).const_mul (2 * (n : ℂ) + 3)).sub
        ((hd n).const_mul ((n : ℂ) + 1))).congr_of_eventuallyEq
          (.of_forall fun z ↦ logSolution_add_two n z))
    have hval := logSolution_add_two n 0
    have h₁ := add_one_mul_ferrersQ_nat_add_one_zero n
    have h₂ := add_one_mul_ferrersQ_nat_add_one_zero (n + 1)
    have h₁' := deriv_ferrersQ_nat_add_one_zero n
    have h₂' := deriv_ferrersQ_nat_add_one_zero (n + 1)
    push_cast at h₁ h₂ h₁' h₂' ih₀ ih₁ ⊢
    rw [show (n : ℂ) + 1 + 1 = n + 2 by ring] at h₂ h₂'
    rw [ih₀.1, ih₁.1] at hval
    simp only [id, ih₀.2, ih₁.1, ih₁.2] at hrec
    constructor <;> refine mul_left_cancel₀ hn ?_
    · linear_combination hval - h₂ + h₁'
    · linear_combination hrec - ((n : ℂ) + 2) * h₂' - ((n : ℂ) + 1) * h₁

private theorem ferrersQ_natCast_eq_logSolution (n : ℕ) {z : ℂ}
    (hz : 1 - z ∈ slitPlane ∧ 1 + z ∈ slitPlane) :
    ferrersQ n 0 z =
      logSolution ((shiftedLegendre n).map (Int.castRingHom ℂ)) (shiftedW n) z :=
  (eq_ferrersQ_of_legendreEquation
    (fun _ hw ↦ (hasDerivAt_logSolution _ _ hw).differentiableAt.differentiableWithinAt)
    (fun _ hw ↦ logSolution_legendreEquation (legP_equation n) (shiftedW_equation n) hw)
    (logSolution_initial_values n).1 (logSolution_initial_values n).2 hz).symm

/-- `Q₀(z) = ½ (log(1 + z) - log(1 - z))` on the doubly cut plane `ℂ \ ((-∞, -1] ∪ [1, ∞))`. -/
theorem ferrersQ_zero_order_zero {z : ℂ} (hz₁ : 1 - z ∈ slitPlane) (hz₂ : 1 + z ∈ slitPlane) :
    ferrersQ 0 0 z = (log (1 + z) - log (1 - z)) / 2 := by
  have h := ferrersQ_natCast_eq_logSolution 0 ⟨hz₁, hz₂⟩
  simpa [logSolution, shiftedW, shiftedLegendre_zero] using h

/-- **The Ferrers function of the second kind of integer degree** (DLMF 14.7.2) on the doubly cut
plane `ℂ \ ((-∞, -1] ∪ [1, ∞))`: `Qₙ₊₁(z) = Pₙ₊₁(z) Q₀(z) - Wₙ(z)`, with the polynomial `Wₙ` of
DLMF 14.7.3. -/
theorem ferrersQ_nat_add_one (n : ℕ) {z : ℂ} (hz₁ : 1 - z ∈ slitPlane)
    (hz₂ : 1 + z ∈ slitPlane) :
    ferrersQ (n + 1 : ℕ) 0 z =
      ((shiftedLegendre (n + 1)).map (Int.castRingHom ℂ)).eval ((1 - z) / 2) * ferrersQ 0 0 z -
        TauCeti.legendreW n z := by
  rw [ferrersQ_natCast_eq_logSolution _ ⟨hz₁, hz₂⟩, ferrersQ_zero_order_zero hz₁ hz₂,
    TauCeti.legendreW_eq_eval_shiftedLegendreW, logSolution, shiftedW]

/-- **Bonnet's recurrence** for the Ferrers functions of the second kind of integer degree (DLMF
14.10.3 at order `0`): `(n + 2) Qₙ₊₂(z) = (2n + 3) z Qₙ₊₁(z) - (n + 1) Qₙ(z)`. -/
theorem add_two_mul_ferrersQ_nat_add_two (n : ℕ) (z : ℂ) :
    ((n : ℂ) + 2) * ferrersQ (n + 2 : ℕ) 0 z =
      (2 * n + 3) * z * ferrersQ (n + 1 : ℕ) 0 z - (n + 1) * ferrersQ n 0 z := by
  by_cases hz : 1 - z ∈ slitPlane ∧ 1 + z ∈ slitPlane
  · simp only [ferrersQ_natCast_eq_logSolution _ hz]
    linear_combination logSolution_add_two n z
  · have h (ν : ℂ) : ferrersQ ν 0 z = 0 :=
      ferrersQ_of_one_sub_sq_notMem_slitPlane ν 0 (one_sub_sq_mem_slitPlane_iff.not.2 hz)
    simp [h]

/-- **The Ferrers function of the second kind of integer degree** (DLMF 14.7.2, with the first form
of 14.7.3): for `-1 < x < 1`,
`Qₙ(x) = ½ Pₙ(x) log((1 + x)/(1 - x)) - ∑_{s<n} aₙₛ (x - 1)ˢ` with
`aₙₛ = (n + s)! (ψ(n + 1) - ψ(s + 1)) / (2ˢ (n - s)! s!²)`. -/
theorem ferrersQ_nat (n : ℕ) {x : ℝ} (hx₀ : -1 < x) (hx₁ : x < 1) :
    ferrersQ n 0 x =
      1 / 2 * ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - (x : ℂ)) / 2) *
          Real.log ((1 + x) / (1 - x)) -
        ∑ s ∈ Finset.range n, ((n + s)! : ℂ) * (digamma (n + 1) - digamma (s + 1)) /
          (2 ^ s * (n - s)! * (s ! : ℂ) ^ 2) * ((x : ℂ) - 1) ^ s := by
  have h₁ : (0 : ℝ) < 1 - x := by linarith
  have h₂ : (0 : ℝ) < 1 + x := by linarith
  have hz : 1 - (x : ℂ) ∈ slitPlane ∧ 1 + (x : ℂ) ∈ slitPlane := by
    constructor
    · exact_mod_cast ofReal_mem_slitPlane.2 h₁
    · exact_mod_cast ofReal_mem_slitPlane.2 h₂
  have hlog : log (1 + (x : ℂ)) - log (1 - x) = Real.log ((1 + x) / (1 - x)) := by
    rw [Real.log_div h₂.ne' h₁.ne', ofReal_sub, ofReal_log h₂.le, ofReal_log h₁.le]
    push_cast
    rfl
  have hW : (shiftedW n).eval ((1 - (x : ℂ)) / 2) = ∑ s ∈ Finset.range n,
      ((n + s)! : ℂ) * (digamma (n + 1) - digamma (s + 1)) /
        (2 ^ s * (n - s)! * (s ! : ℂ) ^ 2) * ((x : ℂ) - 1) ^ s := by
    rcases n with _ | n
    · simp [shiftedW]
    rw [shiftedW, TauCeti.shiftedLegendreW_def, eval_finsetSum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsn : s ≤ n + 1 := (Finset.mem_range.1 hs).le
    rw [digamma_nat_add_one, digamma_nat_add_one, eval_mul, eval_C, eval_pow, eval_X,
      coeff_shiftedLegendre, show (1 - (x : ℂ)) / 2 = -1 * ((x - 1) / 2) by
        ring, mul_pow, div_pow]
    push_cast [Nat.cast_choose ℂ hsn, Nat.cast_add_choose]
    have hf (k : ℕ) : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
    have := hf s
    have := hf (n + 1)
    have := hf (n + 1 - s)
    have h1 : ((-1 : ℂ) ^ s) * (-1) ^ s = 1 := by rw [← mul_pow]; simp
    field_simp
    linear_combination (harmonic (n + 1) - harmonic s : ℂ) * (x - 1) ^ s * h1
  rw [ferrersQ_natCast_eq_logSolution n hz, logSolution, hlog, hW]
  ring

end Complex
