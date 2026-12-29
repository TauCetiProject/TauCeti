/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.ElementaryPairs
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Moment
import TauCeti.Analysis.SpecialFunctions.Jacobi.Legendre
import TauCeti.Analysis.SpecialFunctions.Legendre.Orthogonality
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.RingTheory.Polynomial.ShiftedLegendre.Rodrigues
import TauCeti.RingTheory.Polynomial.ShiftedLegendre.GeneratingFunction

/-!
# Hilbert transforms of the Legendre polynomials

For `-1 < x < 1`, the Hilbert transform on `(-1, 1)` of a Legendre polynomial is, as a principal
value at `x`,

`π⁻¹ ∫₋₁¹ Pₖ(t) / (x - t) dt =
  (2/π) (½ Pₖ(x) log ((1 + x)/(1 - x)) - ∑_{1 ≤ j ≤ k} P_{j-1}(x) P_{k-j}(x) / j)`.

The bracket is the Legendre function of the second kind `Qₖ(x)` on the cut. By orthogonality, the
Hilbert transform of `p Pₖ` is `p(x)` times that of `Pₖ`, for every polynomial `p` of degree at
most `k` (Neumann's formula).

The functions on `(-1, 1)` are written as indicators, extended by `0` to the real line.

## Main results

* `TauCeti.hasHilbertTransformAt_indicator_legP`: the Hilbert transform of `Pₖ` on `(-1, 1)`.
* `TauCeti.hasHilbertTransformAt_indicator_mul_legP`: the Hilbert transform of `p Pₖ` on
  `(-1, 1)`, for a polynomial `p` of degree at most `k`.

In the theorem names, `legP` stands for `Pₖ(x)`, that is, for the evaluation
`((shiftedLegendre k).map (Int.castRingHom ℝ)).eval ((1 - x) / 2)` displayed in the statements; it
is not a separate definition.

## References

* F. W. King, *Hilbert Transforms*, Volume 1, Cambridge University Press, 2009, (11.265)–(11.269),
  p. 564, and (11.277), p. 566.
* DLMF, *NIST Digital Library of Mathematical Functions*, 14.7.2, 14.7.4.
-/

public section

open MeasureTheory Polynomial Set

namespace TauCeti

variable {x : ℝ}

private theorem integrable_indicator_Ioo {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable ((Ioo (-1 : ℝ) 1).indicator g) :=
  (integrable_indicator_iff measurableSet_Ioo).2
    (hg.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)

private theorem integral_indicator_Ioo (g : ℝ → ℝ) :
    ∫ y, (Ioo (-1 : ℝ) 1).indicator g y = ∫ y in (-1 : ℝ)..1, g y := by
  rw [integral_indicator measurableSet_Ioo,
    TauCeti.intervalIntegral.integral_eq_integral_Ioo_of_le (by norm_num)]

private theorem continuous_legP (k : ℕ) : Continuous fun t : ℝ ↦
    ((shiftedLegendre k).map (Int.castRingHom ℝ)).eval ((1 - t) / 2) :=
  (Polynomial.continuous _).comp (by fun_prop)

/-- The sum in the Hilbert transform of `P_{k+1}` is the polynomial `Wₖ`. -/
private theorem sum_Icc_legP_mul_legP (k : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.Icc 1 (k + 1),
      ((shiftedLegendre (j - 1)).map (Int.castRingHom ℝ)).eval ((1 - x) / 2) *
        ((shiftedLegendre (k + 1 - j)).map (Int.castRingHom ℝ)).eval ((1 - x) / 2) / j =
      legendreW k x := by
  rw [legendreW_eq_sum_range_mul, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.add_sub_cancel_left, show k + 1 - (1 + j) = k - j by omega]
  push_cast
  rw [add_comm (1 : ℝ)]

/-- The sums in the Hilbert transforms of `Pₖ`, `P_{k+1}`, `P_{k+2}` satisfy Bonnet's recurrence. -/
private theorem sum_Icc_legP_mul_legP_rec (k : ℕ) (x : ℝ) :
    ((k : ℝ) + 2) * ∑ j ∈ Finset.Icc 1 (k + 2),
      ((shiftedLegendre (j - 1)).map (Int.castRingHom ℝ)).eval ((1 - x) / 2) *
        ((shiftedLegendre (k + 2 - j)).map (Int.castRingHom ℝ)).eval ((1 - x) / 2) / j =
      (2 * k + 3) * x * ∑ j ∈ Finset.Icc 1 (k + 1),
        ((shiftedLegendre (j - 1)).map (Int.castRingHom ℝ)).eval ((1 - x) / 2) *
          ((shiftedLegendre (k + 1 - j)).map (Int.castRingHom ℝ)).eval ((1 - x) / 2) / j -
      ((k : ℝ) + 1) * ∑ j ∈ Finset.Icc 1 k,
        ((shiftedLegendre (j - 1)).map (Int.castRingHom ℝ)).eval ((1 - x) / 2) *
          ((shiftedLegendre (k - j)).map (Int.castRingHom ℝ)).eval ((1 - x) / 2) / j := by
  rw [sum_Icc_legP_mul_legP (k + 1), sum_Icc_legP_mul_legP k]
  rcases k with _ | k
  · simp
    ring
  · rw [sum_Icc_legP_mul_legP k]
    have h := legendreW_succ_succ k x
    push_cast
    linear_combination h

private theorem hasHilbertTransformAt_indicator_one (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator fun _ ↦ (1 : ℝ))
      (Real.pi⁻¹ * Real.log ((1 + x) / (1 - x))) x := by
  have h := hasHilbertTransformAt_indicator_Icc (a := -1) (b := 1) (by norm_num) hx.1.ne' hx.2.ne
    (1 : ℝ)
  rw [abs_of_pos (by linarith [hx.1]), abs_sub_comm, abs_of_pos (by linarith [hx.2]),
    sub_neg_eq_add, add_comm x, smul_eq_mul, mul_one] at h
  exact (hasHilbertTransformAt_congr_ae (indicator_ae_eq_of_ae_eq_set Ioo_ae_eq_Icc)).2 h

/-- **The Hilbert transforms of the Legendre polynomials**: for `-1 < x < 1`, the Hilbert transform
of `Pₖ` on `(-1, 1)` is
`(2/π) (½ Pₖ(x) log ((1 + x)/(1 - x)) - ∑_{1 ≤ j ≤ k} P_{j-1}(x) P_{k-j}(x) / j)`. -/
theorem hasHilbertTransformAt_indicator_legP (k : ℕ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator fun t ↦
        ((shiftedLegendre k).map (Int.castRingHom ℝ)).eval ((1 - t) / 2))
      (2 / Real.pi * (1 / 2 * ((shiftedLegendre k).map (Int.castRingHom ℝ)).eval ((1 - x) / 2) *
          Real.log ((1 + x) / (1 - x)) -
        ∑ j ∈ Finset.Icc 1 k,
          ((shiftedLegendre (j - 1)).map (Int.castRingHom ℝ)).eval ((1 - x) / 2) *
            ((shiftedLegendre (k - j)).map (Int.castRingHom ℝ)).eval ((1 - x) / 2) / j)) x := by
  have h₀ : HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator fun t ↦
      ((shiftedLegendre 0).map (Int.castRingHom ℝ)).eval ((1 - t) / 2))
      (Real.pi⁻¹ * Real.log ((1 + x) / (1 - x))) x := by
    simpa using hasHilbertTransformAt_indicator_one hx
  have hint (k : ℕ) := integrable_indicator_Ioo (continuous_legP k)
  induction k using Nat.twoStepInduction with
  | zero =>
    convert h₀ using 1
    simp
    ring
  | one =>
    convert h₀.of_three_term (a := 1) (b := 0) h₀ (hint 0) (hint 0)
      (h := (Ioo (-1 : ℝ) 1).indicator fun t ↦
        ((shiftedLegendre 1).map (Int.castRingHom ℝ)).eval ((1 - t) / 2))
      (fun y ↦ ?_) using 1
    · rw [integral_indicator_Ioo, sum_Icc_legP_mul_legP 0, legP_one, legendreW_zero]
      norm_num
      ring
    · by_cases hy : y ∈ Ioo (-1 : ℝ) 1
      · simp only [hy, indicator_of_mem, legP_one]
        simp
      · simp [hy]
  | more k ih₀ ih₁ =>
    have hk : (k : ℝ) + 2 ≠ 0 := by positivity
    convert ih₁.of_three_term (a := (2 * k + 3) / (k + 2)) (b := (k + 1) / (k + 2)) ih₀
      (hint _) (hint _)
      (h := (Ioo (-1 : ℝ) 1).indicator fun t ↦
        ((shiftedLegendre (k + 2)).map (Int.castRingHom ℝ)).eval ((1 - t) / 2))
      (fun y ↦ ?_) using 1
    · have h₁ := legP_succ_succ k x
      have h₂ := sum_Icc_legP_mul_legP_rec k x
      have hi := integral_eval_mul_legP_eq_zero 1 (n := k + 1)
        (by rw [degree_one]; exact_mod_cast k.succ_pos)
      simp only [eval_one, one_mul] at hi
      rw [integral_indicator_Ioo, hi]
      simp only [smul_eq_mul]
      field_simp
      linear_combination Real.log ((1 + x) / (1 - x)) * h₁ - 2 * h₂
    · by_cases hy : y ∈ Ioo (-1 : ℝ) 1
      · simp only [hy, indicator_of_mem, smul_eq_mul]
        field_simp
        linear_combination legP_succ_succ k y
      · simp [hy]

/-- **Neumann's formula**: for `-1 < x < 1` and a polynomial `p` of degree at most `k`, the Hilbert
transform of `p Pₖ` on `(-1, 1)` is `p(x)` times the Hilbert transform of `Pₖ`, that is
`(2/π) p(x) (½ Pₖ(x) log ((1 + x)/(1 - x)) - ∑_{1 ≤ j ≤ k} P_{j-1}(x) P_{k-j}(x) / j)`. -/
theorem hasHilbertTransformAt_indicator_mul_legP (k : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ k)
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator fun t ↦
        p.eval t * ((shiftedLegendre k).map (Int.castRingHom ℝ)).eval ((1 - t) / 2))
      (2 / Real.pi * p.eval x *
        (1 / 2 * ((shiftedLegendre k).map (Int.castRingHom ℝ)).eval ((1 - x) / 2) *
          Real.log ((1 + x) / (1 - x)) -
        ∑ j ∈ Finset.Icc 1 k,
          ((shiftedLegendre (j - 1)).map (Int.castRingHom ℝ)).eval ((1 - x) / 2) *
            ((shiftedLegendre (k - j)).map (Int.castRingHom ℝ)).eval ((1 - x) / 2) / j)) x := by
  -- `p = p(x) + (X - x) q` with `deg q < k`, so `∫ q Pₖ = 0`.
  set q := p /ₘ (X - C x)
  have hpq (y : ℝ) : p.eval y - p.eval x = (y - x) * q.eval y := by
    simpa [q, modByMonic_X_sub_C_eq_C_eval] using
      congrArg (eval y) (X_sub_C_mul_divByMonic_eq_sub_modByMonic p x).symm
  have hq : ∫ t in (-1 : ℝ)..1,
      q.eval t * ((shiftedLegendre k).map (Int.castRingHom ℝ)).eval ((1 - t) / 2) = 0 := by
    rcases eq_or_ne p 0 with h | h
    · simp [q, h]
    exact integral_eval_mul_legP_eq_zero q ((degree_divByMonic_lt p (X - C x) h
      (by simp)).trans_le (degree_le_of_natDegree_le hp))
  have hmul (r : ℝ[X]) : (fun y ↦ r.eval y • (Ioo (-1 : ℝ) 1).indicator (fun t ↦
      ((shiftedLegendre k).map (Int.castRingHom ℝ)).eval ((1 - t) / 2)) y) =
      (Ioo (-1 : ℝ) 1).indicator fun t ↦
        r.eval t * ((shiftedLegendre k).map (Int.castRingHom ℝ)).eval ((1 - t) / 2) := by
    ext y
    exact (indicator_mul_right _ (fun y ↦ r.eval y) _).symm
  have h := (hasHilbertTransformAt_indicator_legP k hx).smul_of_sub_eq hpq
    ((integrable_indicator_Ioo (continuous_legP k)).eventually_integrableOn_inv_sub_smul x)
    (by
      rw [hmul]
      exact integrable_indicator_Ioo (q.continuous.mul (continuous_legP k)))
  rw [hmul, hmul, integral_indicator_Ioo, hq] at h
  convert h using 1
  simp only [smul_eq_mul]
  ring

end TauCeti
