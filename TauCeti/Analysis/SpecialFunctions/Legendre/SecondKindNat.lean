/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import TauCeti.Analysis.SpecialFunctions.Legendre.SecondKind
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Jacobi.Legendre
import TauCeti.Analysis.SpecialFunctions.Jacobi.Orthogonality
import TauCeti.Analysis.SpecialFunctions.Legendre.GeneratingFunction
import TauCeti.RingTheory.Polynomial.ShiftedLegendre.Rodrigues

/-!
# The Legendre functions of the second kind at integer degree

For `t > 1` and `n : ℕ`, the Legendre function of the second kind `Qₙ(t)` (`Complex.legendreQ`,
Heine's integral) satisfies Bonnet's recurrence, Neumann's integral
`Qₙ(t) = ½ ∫₋₁¹ Pₙ(s) / (t − s) ds` (DLMF 14.12.13) and Christoffel's second formula
(DLMF 14.18.7)
`(z − t) Σ_{k ≤ n} (2k + 1) Pₖ(z) Qₖ(t) = (n + 1) (Pₙ₊₁(z) Qₙ(t) − Pₙ(z) Qₙ₊₁(t)) − 1`
for every complex `z`. Here `Pₙ(z)` is the Legendre polynomial, Mathlib's shifted Legendre
polynomial evaluated at `(1 − z)/2`. Only real `t > 1` is covered, the domain of
`Complex.legendreQ`.

## Main results

* `Complex.legendreQ_nat_add_two`: `(n + 2) Qₙ₊₂(t) = (2n + 3) t Qₙ₊₁(t) − (n + 1) Qₙ(t)`.
* `Complex.legendreQ_nat_eq_integral`: **Neumann's integral** (DLMF 14.12.13) for `t > 1`.
* `Complex.sub_mul_sum_legP_mul_legendreQ`: **Christoffel's second formula** (DLMF 14.18.7) for
  complex `z` and `t > 1`.

Neumann's integral and Christoffel's second formula are proved by induction on `n` from the
three-term recurrences of `Pₙ` and `Qₙ`, with `Q₀(t) = ½ log((t + 1)/(t − 1))` and
`Q₁(t) = t Q₀(t) − 1`. For Neumann's integral the recurrence of the integrals uses
`s/(t − s) = t/(t − s) − 1` and `∫₋₁¹ Pₙ₊₁ = 0`.

Christoffel's second formula is adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Legendre/Sums.lean`
(`legendre_christoffel_7`).

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974; reprinted
  A K Peters, 1997, Chapter 5, §14.3, p. 183 (Neumann's integral).
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge
  University Press, 1927, §15·34, p. 320 (Neumann's integral).
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, (8.34), p. 202 (Neumann's integral).
* *NIST Digital Library of Mathematical Functions*, 14.12.13 and 14.18.7.
-/

public section

open Polynomial intervalIntegral

namespace Complex

variable {t : ℝ}

/-- Bonnet's recurrence for `Qₙ` at integer degree:
`(n + 2) Qₙ₊₂(t) = (2n + 3) t Qₙ₊₁(t) − (n + 1) Qₙ(t)` for `t > 1`. -/
theorem legendreQ_nat_add_two (n : ℕ) (ht : 1 < t) :
    ((n : ℂ) + 2) * legendreQ ((n + 2 : ℕ) : ℂ) t =
      (2 * n + 3) * t * legendreQ ((n + 1 : ℕ) : ℂ) t - (n + 1) * legendreQ n t := by
  have h := add_one_mul_legendreQ_add_one (ν := (n : ℂ) + 1)
    (by simp only [add_re, natCast_re, one_re]; positivity) ht
  rw [add_sub_cancel_right] at h
  push_cast
  rw [show (n : ℂ) + 2 = n + 1 + 1 by ring]
  linear_combination h

/-- The real Legendre polynomial `Pₙ(s)`, Mathlib's shifted Legendre polynomial at `(1 − s)/2`. -/
private noncomputable def legPReal (n : ℕ) (s : ℝ) : ℝ :=
  ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval ((1 - s) / 2)

/-- Neumann's integral `½ ∫₋₁¹ Pₙ(s) / (t − s) ds` as a real number. -/
private noncomputable def neumannIntegral (n : ℕ) (t : ℝ) : ℝ :=
  (∫ s in (-1 : ℝ)..1, legPReal n s / (t - s)) / 2

/-- For `t > 1` the kernel `t − s` does not vanish on `[−1, 1]`. -/
private theorem sub_ne_zero_of_mem_uIcc (ht : 1 < t) {s : ℝ} (hs : s ∈ Set.uIcc (-1 : ℝ) 1) :
    t - s ≠ 0 := by
  rw [Set.uIcc_of_le (by norm_num)] at hs
  linarith [hs.2]

/-- The integrand `Pₙ(s) / (t − s)` of Neumann's integral is integrable on `[−1, 1]`. -/
private theorem intervalIntegrable_legPReal_div (n : ℕ) (ht : 1 < t) :
    IntervalIntegrable (fun s => legPReal n s / (t - s)) MeasureTheory.volume (-1) 1 :=
  (ContinuousOn.div ((Polynomial.continuous _).comp (by fun_prop)).continuousOn (by fun_prop)
    fun _ hs => sub_ne_zero_of_mem_uIcc ht hs).intervalIntegrable

/-- `∫₋₁¹ Pₙ₊₁ = 0`, by orthogonality of `Pₙ₊₁` to the constants. -/
private theorem integral_legPReal_succ (n : ℕ) : ∫ s in (-1 : ℝ)..1, legPReal (n + 1) s = 0 := by
  rw [integral_of_le (by norm_num), MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have := integral_eval_mul_jacobi_jacobiMeasure_of_degree_lt (α := 0) (β := 0) (n := n + 1)
    (q := 1) (by norm_num) (by norm_num) (by rw [degree_one]; exact_mod_cast n.succ_pos)
  simpa [jacobiMeasure_zero_zero, jacobi_zero_zero_eq_shiftedLegendre_comp, eval_comp,
    div_eq_mul_inv, mul_comm, legPReal] using this

/-- Neumann's integrals satisfy Bonnet's recurrence: Bonnet's recurrence for `Pₙ(s)` with
`s = t − (t − s)` and `∫₋₁¹ Pₙ₊₁ = 0`. -/
private theorem neumannIntegral_add_two (n : ℕ) (ht : 1 < t) :
    ((n : ℝ) + 2) * neumannIntegral (n + 2) t =
      (2 * n + 3) * t * neumannIntegral (n + 1) t - (n + 1) * neumannIntegral n t := by
  have hi := fun k => intervalIntegrable_legPReal_div k ht
  have hpt : ∀ s ∈ Set.uIcc (-1 : ℝ) 1, ((n : ℝ) + 2) * (legPReal (n + 2) s / (t - s)) -
      (2 * n + 3) * t * (legPReal (n + 1) s / (t - s)) + (n + 1) * (legPReal n s / (t - s)) =
        -(2 * n + 3) * legPReal (n + 1) s := fun s hs => by
    have h := TauCeti.shiftedLegendre_eval₂_succ_succ n ((1 - s) / 2 : ℝ)
    simp only [eval₂_eq_eval_map] at h
    field_simp [sub_ne_zero_of_mem_uIcc ht hs]
    simp only [legPReal]
    linear_combination h
  have h := integral_congr (μ := MeasureTheory.volume) hpt
  rw [integral_add (((hi _).const_mul _).sub ((hi _).const_mul _)) ((hi _).const_mul _),
    integral_sub ((hi _).const_mul _) ((hi _).const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_legPReal_succ,
    mul_zero] at h
  simp only [neumannIntegral]
  linear_combination h / 2

/-- `∫₋₁¹ (t − s)⁻¹ ds = log((t + 1)/(t − 1))` for `t > 1`. -/
private theorem integral_inv_sub (ht : 1 < t) :
    ∫ s in (-1 : ℝ)..1, (t - s)⁻¹ = Real.log ((t + 1) / (t - 1)) := by
  rw [integral_comp_sub_left (fun u => u⁻¹) t, sub_neg_eq_add,
    integral_inv_of_pos (by linarith) (by linarith)]

/-- Neumann's integral at `n = 0` is `½ log((t + 1)/(t − 1))`. -/
private theorem neumannIntegral_zero (ht : 1 < t) :
    neumannIntegral 0 t = Real.log ((t + 1) / (t - 1)) / 2 := by
  simp only [neumannIntegral, legPReal, shiftedLegendre_zero, Polynomial.map_one, eval_one,
    one_div, integral_inv_sub ht]

/-- `P₁(s) = s`. -/
private theorem legPReal_one (s : ℝ) : legPReal 1 s = s := by
  simp only [legPReal, shiftedLegendre_one, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_X, eval_sub, eval_one, eval_mul,
    eval_ofNat, eval_X]
  ring

/-- Neumann's integral at `n = 1` is `t` times its value at `n = 0`, minus `1`. -/
private theorem neumannIntegral_one (ht : 1 < t) :
    neumannIntegral 1 t = t * neumannIntegral 0 t - 1 := by
  have hpt : ∀ s ∈ Set.uIcc (-1 : ℝ) 1, legPReal 1 s / (t - s) = t * (t - s)⁻¹ - 1 :=
    fun s hs => by
      rw [legPReal_one]
      field_simp [sub_ne_zero_of_mem_uIcc ht hs]
      ring
  rw [neumannIntegral_zero ht, neumannIntegral, integral_congr hpt,
    integral_sub ((intervalIntegrable_inv (fun s hs => sub_ne_zero_of_mem_uIcc ht hs)
      (by fun_prop)).const_mul _) intervalIntegrable_const, integral_const_mul,
    integral_inv_sub ht, integral_const, smul_eq_mul]
  ring

/-- **Neumann's integral** (DLMF 14.12.13): for `n : ℕ` and `t > 1`,
`Qₙ(t) = ½ ∫₋₁¹ Pₙ(s) / (t − s) ds`. -/
theorem legendreQ_nat_eq_integral (n : ℕ) (ht : 1 < t) :
    legendreQ n t = ((∫ s in (-1 : ℝ)..1,
      ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval ((1 - s) / 2) / (t - s)) / 2 : ℝ) := by
  have key : ∀ n : ℕ, legendreQ n t = neumannIntegral n t ∧
      legendreQ (n + 1 : ℕ) t = neumannIntegral (n + 1) t := by
    intro n
    induction n with
    | zero =>
      refine ⟨by rw [Nat.cast_zero, legendreQ_zero ht, neumannIntegral_zero ht], ?_⟩
      rw [zero_add, Nat.cast_one, legendreQ_one ht, legendreQ_zero ht, neumannIntegral_one ht,
        neumannIntegral_zero ht]
      push_cast
      ring
    | succ n ih =>
      refine ⟨ih.2, mul_left_cancel₀ (show (n : ℂ) + 2 ≠ 0 by norm_cast) ?_⟩
      have hN := congrArg (fun r : ℝ => (r : ℂ)) (neumannIntegral_add_two n ht)
      push_cast at hN
      rw [legendreQ_nat_add_two n ht, ih.1, ih.2, hN]
  simp only [(key n).1, neumannIntegral, legPReal]

/-- **Christoffel's second formula** (DLMF 14.18.7): for `n : ℕ`, complex `z` and `t > 1`,
`(z − t) Σ_{k ≤ n} (2k + 1) Pₖ(z) Qₖ(t) = (n + 1) (Pₙ₊₁(z) Qₙ(t) − Pₙ(z) Qₙ₊₁(t)) − 1`. -/
theorem sub_mul_sum_legP_mul_legendreQ (n : ℕ) (z : ℂ) (ht : 1 < t) :
    (z - t) * ∑ k ∈ Finset.range (n + 1), (2 * k + 1) *
        ((shiftedLegendre k).map (Int.castRingHom ℂ)).eval ((1 - z) / 2) * legendreQ k t =
      (n + 1) * (((shiftedLegendre (n + 1)).map (Int.castRingHom ℂ)).eval ((1 - z) / 2) *
          legendreQ n t -
        ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - z) / 2) *
          legendreQ ((n + 1 : ℕ) : ℂ) t) - 1 := by
  induction n with
  | zero =>
    have h1 := legendreQ_one ht
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, Nat.cast_one,
      legP_zero, legP_one] at h1 ⊢
    rw [h1]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, show n + 1 + 1 = n + 2 from rfl]
    have hP := legP_succ_succ n z
    have hQ := legendreQ_nat_add_two n ht
    push_cast at hP hQ ⊢
    linear_combination ((shiftedLegendre (n + 1)).map (Int.castRingHom ℂ)).eval ((1 - z) / 2) * hQ -
      legendreQ ((n : ℂ) + 1) t * hP

end Complex
