/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Analysis.SpecialFunctions.Legendre.Measure
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.OrthogonalPolynomials.LeastSquares
import TauCeti.Analysis.SpecialFunctions.Legendre.Orthogonality
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The `H¹` error of the Legendre projection

Let `π_N u` be the `L²(-1, 1)` projection of `u` onto the polynomials of degree at most `N`. For
`u` absolutely continuous on `[-1, 1]` its error in the `H¹` seminorm is compared with that of an
arbitrary polynomial `q` of degree at most `N`:

  `‖(u - π_N u)'‖ ≤ √((N + 2) (N + 3) / (2 (2N + 3))) ‖(u - q)'‖`, in `L²(-1, 1)`.

The constant is the least possible for every `N`. It lies between `√N / 2` and `√(N + 1)`, so the
truncated Legendre expansion, which is the best approximation in `L²`, loses a factor of the exact
order `√N` against the best approximation in the `H¹` seminorm. For `q = 0` the estimate reads
`‖(u - π_N u)'‖ ≤ √(N + 1) ‖u'‖`.

The least constant is attained at `u = P_{N+2} - P_N`, where `Pₙ` is the Legendre polynomial,
here `Polynomial.jacobi 0 0 n`: the projection of `u` is `-P_N`, and `0` is a best approximation of
`u` in the `H¹` seminorm.

The projection is not constructed here. The results hold for every polynomial `p` of degree at most
`N` such that `u - p` is orthogonal on `[-1, 1]` to all polynomials of degree at most `N`. The
`L²` norms are those of `TauCeti.legendreMeasure`, Lebesgue measure on `[-1, 1]`, with values in
`[0, ∞]`, so `u'` need not be square integrable.

## Main results

* `AbsolutelyContinuousOnInterval.eLpNorm_deriv_sub_legendreProjection_le`: the estimate.
* `TauCeti.isLeast_const_eLpNorm_deriv_sub_legendreProjection_le`: its constant is the least one.
* `TauCeti.const_legendreProjection_mem_Icc`: the constant lies in `[√N / 2, √(N + 1)]`.

## References

* C. Canuto, M. Y. Hussaini, A. Quarteroni and T. A. Zang, *Spectral Methods: Fundamentals in
  Single Domains*, Scientific Computation, Springer, 2006, (5.4.18), p. 285, where the loss is
  stated as the rate `N^{3/2 - m}` for `u` in `H^m`.
-/

public section

open MeasureTheory Polynomial Set
open TauCeti.OrthogonalPolynomials
open scoped ENNReal

namespace TauCeti

/-- The moments of the Legendre measure are finite. -/
private theorem integrable_pow_legendreMeasure (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) legendreMeasure := by
  rw [legendreMeasure_def]
  exact (isOrthogonalityMeasure_volume_restrict_Icc (by norm_num)).integrable_pow n

/-- Polynomials are square integrable for the Legendre measure. -/
private theorem memLp_two_eval (p : ℝ[X]) : MemLp (fun x ↦ p.eval x) 2 legendreMeasure :=
  memLp_eval integrable_pow_legendreMeasure ENNReal.ofNat_ne_top p

/-- The pairing for the Legendre measure is the interval integral over `[-1, 1]`. -/
private theorem pairing_eq_integral (p q : ℝ[X]) :
    pairing legendreMeasure p q = ∫ x in (-1 : ℝ)..1, p.eval x * q.eval x := by
  rw [pairing_def, integral_legendreMeasure]

variable {u : ℝ → ℝ} {N : ℕ} {p q : ℝ[X]}

/-- Integration by parts for the error `u - p` against a polynomial of degree at most `N + 1`:
the derivative of the polynomial has degree at most `N`, so only the boundary terms remain. -/
private theorem integral_deriv_sub_mul_eval (hu : AbsolutelyContinuousOnInterval u (-1) 1)
    (horth : ∀ r : ℝ[X], r.natDegree ≤ N → ∫ x in (-1 : ℝ)..1, (u x - p.eval x) * r.eval x = 0)
    {r : ℝ[X]} (hr : r.natDegree ≤ N + 1) :
    ∫ x, (deriv u x - (derivative p).eval x) * r.eval x ∂legendreMeasure =
      (u 1 - p.eval 1) * r.eval 1 - (u (-1) - p.eval (-1)) * r.eval (-1) := by
  have hAC (s : ℝ[X]) : AbsolutelyContinuousOnInterval (fun x ↦ s.eval x) (-1) 1 :=
    (s.contDiff_aeval 1).contDiffOn.absolutelyContinuousOnInterval
  have hparts := (hu.fun_sub (hAC p)).integral_mul_deriv_eq_deriv_mul (hAC r)
  simp only [Polynomial.deriv] at hparts
  rw [horth _ ((natDegree_derivative_le r).trans (by omega))] at hparts
  rw [integral_legendreMeasure, sub_eq_zero.1 hparts.symm]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hu.ae_differentiableAt] with x hx hx'
  rw [deriv_fun_sub (hx (uIoc_subset_uIcc hx')) p.differentiableAt, Polynomial.deriv]

/-- Bessel's inequality for the Legendre polynomials of degrees `n` and `n + 1`. -/
private theorem bessel_two {v : ℝ → ℝ} (hv : MemLp v 2 legendreMeasure) (n : ℕ) :
    (2 * n + 1) / 2 * (∫ x, v x * (jacobi (0 : ℝ) 0 n).eval x ∂legendreMeasure) ^ 2 +
      (2 * n + 3) / 2 * (∫ x, v x * (jacobi (0 : ℝ) 0 (n + 1)).eval x ∂legendreMeasure) ^ 2 ≤
      ∫ x, v x ^ 2 ∂legendreMeasure := by
  have hpair (i j : ℕ) : pairing legendreMeasure (jacobi 0 0 i) (jacobi 0 0 j) =
      if i = j then 2 / (2 * (j : ℝ) + 1) else 0 := by
    rw [pairing_eq_integral, integral_jacobi_zero_zero_mul_jacobi_zero_zero]
  have h := sum_normSq_mul_sq_le_integral_sq (p := jacobi (0 : ℝ) 0) (s := {n, n + 1})
    (fun i _ j _ hij ↦ (hpair i j).trans (ite_eq_right hij)) hv
  rw [Finset.sum_pair (by omega)] at h
  simp only [normSq_def, hpair, ite_true] at h
  refine le_trans (le_of_eq ?_) h
  push_cast
  field_simp
  ring

/-- On polynomials of degree at most `M`, a combination of the values at `1` and `-1` is the pairing
with a combination of the derivatives `P_M'` and `P_{M+1}'`. -/
private theorem pairing_boundary (a b : ℝ) (M : ℕ) {T : ℝ[X]} (hT : T.natDegree ≤ M) :
    pairing legendreMeasure T (C (a / 2) * derivative (jacobi 0 0 M) +
        C (b / 2) * derivative (jacobi 0 0 (M + 1))) =
      (a + b) / 2 * T.eval 1 - (-1) ^ M * ((a - b) / 2) * T.eval (-1) := by
  rw [pairing_add_right integrable_pow_legendreMeasure, pairing_C_mul_right, pairing_C_mul_right,
    pairing_eq_integral, pairing_eq_integral, integral_eval_mul_derivative_jacobi_zero_zero _ hT,
    integral_eval_mul_derivative_jacobi_zero_zero _ (by omega : T.natDegree ≤ M + 1)]
  ring

/-- The squared norm of the polynomial that represents the boundary values. -/
private theorem pairing_boundary_self (a b : ℝ) (M : ℕ) :
    pairing legendreMeasure
        (C (a / 2) * derivative (jacobi 0 0 M) + C (b / 2) * derivative (jacobi 0 0 (M + 1)))
        (C (a / 2) * derivative (jacobi 0 0 M) + C (b / 2) * derivative (jacobi 0 0 (M + 1))) =
      a ^ 2 * (M * (M + 1) / 4) + b ^ 2 * ((M + 1) * (M + 2) / 4) := by
  have hint := integrable_pow_legendreMeasure
  simp only [pairing_add_right hint, pairing_add_left hint, pairing_C_mul_right,
    pairing_C_mul_left, pairing_comm legendreMeasure (derivative (jacobi 0 0 (M + 1)))
      (derivative (jacobi 0 0 M)), pairing_eq_integral,
    integral_derivative_jacobi_zero_zero_mul_derivative le_rfl,
    integral_derivative_jacobi_zero_zero_mul_derivative M.le_succ]
  have hodd : ¬ Even (M + (M + 1)) := by grind
  simp only [Even.add_self, ite_true, ite_eq_right hodd]
  push_cast
  ring

/-- The boundary terms of the integration by parts, for `u' - p' = v + T` with a polynomial `T` of
degree at most `M`, as a pairing of `T` with a polynomial whose coefficients are moments of `v`. -/
private theorem pairing_boundary_eq {M : ℕ} (hu : AbsolutelyContinuousOnInterval u (-1) 1)
    (horth : ∀ r : ℝ[X], r.natDegree ≤ M + 1 →
      ∫ x in (-1 : ℝ)..1, (u x - p.eval x) * r.eval x = 0)
    {v : ℝ → ℝ} {T : ℝ[X]} (hT : T.natDegree ≤ M)
    (hdv : ∀ x, deriv u x - (derivative p).eval x = v x + T.eval x) :
    pairing legendreMeasure T
        (C ((∫ x, v x * (jacobi (0 : ℝ) 0 (M + 1)).eval x ∂legendreMeasure) / 2) *
            derivative (jacobi 0 0 M) +
          C ((∫ x, v x * (jacobi (0 : ℝ) 0 (M + 2)).eval x ∂legendreMeasure) / 2) *
            derivative (jacobi 0 0 (M + 1))) =
      ∫ x, v x * T.eval x ∂legendreMeasure + pairing legendreMeasure T T := by
  have hint := integrable_pow_legendreMeasure
  have hvi (r : ℝ[X]) : Integrable (fun x ↦ v x * r.eval x) legendreMeasure := by
    rw [legendreMeasure_def, ← IntegrableOn, ← intervalIntegrable_iff_integrableOn_Icc_of_le
      (by norm_num)]
    have h := (hu.intervalIntegrable_deriv.sub
      ((derivative p + T).continuous.intervalIntegrable _ _)).mul_continuousOn
        r.continuous.continuousOn
    refine h.congr fun x _ ↦ ?_
    simp only [eval_add, ← sub_sub, hdv, add_sub_cancel_right]
  -- The moments of `u' - p'` differ from those of `v` by moments of the polynomial `T`.
  have hmom (r : ℝ[X]) : ∫ x, (deriv u x - (derivative p).eval x) * r.eval x ∂legendreMeasure =
      ∫ x, v x * r.eval x ∂legendreMeasure + pairing legendreMeasure T r := by
    rw [pairing_def, ← integral_add (hvi r) (integrable_eval_mul_eval hint T r)]
    simp only [hdv, add_mul]
  have hlow (n : ℕ) (hn : M < n) : pairing legendreMeasure T (jacobi 0 0 n) = 0 := by
    rw [pairing_eq_integral]
    exact integral_eval_mul_jacobi_zero_zero_eq_zero _
      (degree_le_natDegree.trans_lt (by exact_mod_cast hT.trans_lt hn))
  have ha := integral_deriv_sub_mul_eval hu horth
    ((natDegree_jacobi_le (0 : ℝ) 0 (M + 1)).trans (by omega))
  have hb := integral_deriv_sub_mul_eval hu horth
    ((natDegree_jacobi_le (0 : ℝ) 0 (M + 2)).trans (by omega))
  have ht := integral_deriv_sub_mul_eval hu horth (hT.trans (by omega))
  rw [hmom, hlow _ (by omega), eval_one_jacobi_zero_zero, eval_neg_one_jacobi_zero_zero] at ha hb
  rw [hmom] at ht
  have hs : ((-1 : ℝ) ^ M) * (-1) ^ M = 1 := by rw [← mul_pow]; norm_num
  rw [ht, pairing_boundary _ _ _ hT]
  linear_combination (T.eval 1 / 2 - (-1) ^ M * T.eval (-1) / 2) * ha +
    (T.eval 1 / 2 + (-1) ^ M * T.eval (-1) / 2) * hb -
    (u (-1) - p.eval (-1)) * T.eval (-1) * hs

/-- The step from Bessel's inequality in degree `N = M + 1` to the constant
`(N + 2) (N + 3) / (2 (2N + 3))`. -/
private theorem growth_le (M : ℕ) {a b V : ℝ}
    (h : (2 * ((M + 1 : ℕ) : ℝ) + 1) / 2 * a ^ 2 + (2 * ((M + 1 : ℕ) : ℝ) + 3) / 2 * b ^ 2 ≤ V) :
    V + (a ^ 2 * (M * (M + 1) / 4) + b ^ 2 * ((M + 1) * (M + 2) / 4)) ≤
      ((M + 1 : ℝ) + 2) * ((M + 1 : ℝ) + 3) / (2 * (2 * (M + 1 : ℝ) + 3)) * V := by
  push_cast at h
  have hc : ((M + 1 : ℝ) + 2) * ((M + 1 : ℝ) + 3) / (2 * (2 * (M + 1 : ℝ) + 3)) =
      1 + (M + 1) * (M + 2) / (2 * (2 * M + 5)) := by
    field_simp
    ring
  have h' : a ^ 2 * (M * (M + 1) / 4) + b ^ 2 * ((M + 1) * (M + 2) / 4) ≤
      (M + 1) * (M + 2) / (2 * (2 * M + 5)) * V := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg a) (by positivity : (0 : ℝ) ≤ (M + 1) * (4 * M + 6))]
  rw [hc]
  linarith

/-- **The `H¹` error of the Legendre projection.** Let `u` be absolutely continuous on `[-1, 1]`
and let `p` be its `L²(-1, 1)` projection onto the polynomials of degree at most `N`. Then, for
every polynomial `q` of degree at most `N`,
`‖u' - p'‖ ≤ √((N + 2) (N + 3) / (2 (2N + 3))) ‖u' - q'‖` in `L²(-1, 1)`. The right-hand side is
infinite when `u'` is not square integrable. -/
theorem _root_.AbsolutelyContinuousOnInterval.eLpNorm_deriv_sub_legendreProjection_le
    (hu : AbsolutelyContinuousOnInterval u (-1) 1) (hp : p.natDegree ≤ N)
    (horth : ∀ r : ℝ[X], r.natDegree ≤ N → ∫ x in (-1 : ℝ)..1, (u x - p.eval x) * r.eval x = 0)
    (hq : q.natDegree ≤ N) :
    eLpNorm (fun x ↦ deriv u x - (derivative p).eval x) 2 legendreMeasure ≤
      ENNReal.ofReal √((N + 2) * (N + 3) / (2 * (2 * N + 3))) *
        eLpNorm (fun x ↦ deriv u x - (derivative q).eval x) 2 legendreMeasure := by
  rcases N with _ | M
  · rw [derivative_of_natDegree_zero (by omega : p.natDegree = 0),
      derivative_of_natDegree_zero (by omega : q.natDegree = 0)]
    norm_num
  have hTdeg : (derivative (q - p)).natDegree ≤ M :=
    (natDegree_derivative_le _).trans (by grind [natDegree_sub_le_of_le hq hp])
  have hdv (x : ℝ) : deriv u x - (derivative p).eval x =
      (deriv u x - (derivative q).eval x) + (derivative (q - p)).eval x := by
    rw [derivative_sub, eval_sub]
    ring
  set T : ℝ[X] := derivative (q - p)
  set v : ℝ → ℝ := fun x ↦ deriv u x - (derivative q).eval x
  by_cases hv : MemLp v 2 legendreMeasure
  swap
  · -- Here the right-hand side is infinite.
    have htop : eLpNorm v 2 legendreMeasure = ⊤ :=
      not_lt_top_iff.1 fun h ↦ hv <| memLp_iff.2 <|
        (inhmgELpNorm_eq_eLpNorm one_le_two).trans_lt h
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 (by positivity))).ne']
    exact le_top
  simp only [hdv]
  rw [hv.eLpNorm_two_eq_ofReal_sqrt_integral, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  refine (hv.add (memLp_two_eval T)).eLpNorm_two_le_ofReal_mul_sqrt (Real.sqrt_nonneg _) ?_
  rw [Real.sq_sqrt (by positivity)]
  simp only [Real.norm_eq_abs, sq_abs, Pi.add_apply]
  have hint := integrable_pow_legendreMeasure
  have hkey := pairing_boundary_eq hu horth hTdeg hdv
  have hbessel := bessel_two hv (M + 1)
  set a := ∫ x, v x * (jacobi (0 : ℝ) 0 (M + 1)).eval x ∂legendreMeasure
  set b := ∫ x, v x * (jacobi (0 : ℝ) 0 (M + 1 + 1)).eval x ∂legendreMeasure
  -- `S` represents the boundary terms on polynomials of degree at most `M`.
  have hSS := pairing_boundary_self a b M
  set S : ℝ[X] :=
    C (a / 2) * derivative (jacobi 0 0 M) + C (b / 2) * derivative (jacobi 0 0 (M + 1))
  have hnn := pairing_self_nonneg legendreMeasure (T - S)
  rw [pairing_sub_left hint, pairing_sub_right hint, pairing_sub_right hint,
    pairing_comm _ S T] at hnn
  have hgrow := growth_le M hbessel
  rw [hv.integral_add_sq (memLp_two_eval T)]
  simp only [sq (T.eval _), ← pairing_def]
  push_cast
  linarith

/-- The derivative of `P_{N+2} - P_N` has squared `L²(-1, 1)` norm `2 (2N + 3)`. -/
private theorem pairing_derivative_sub_self (N : ℕ) :
    pairing legendreMeasure (derivative (jacobi 0 0 (N + 2) - jacobi 0 0 N))
      (derivative (jacobi 0 0 (N + 2) - jacobi 0 0 N)) = 2 * (2 * N + 3) := by
  have hint := integrable_pow_legendreMeasure
  have heven : Even (N + (N + 2)) := by grind
  rw [derivative_sub, pairing_sub_left hint, pairing_sub_right hint, pairing_sub_right hint,
    pairing_comm _ (derivative (jacobi 0 0 (N + 2))) (derivative (jacobi 0 0 N))]
  simp only [pairing_eq_integral, integral_derivative_jacobi_zero_zero_mul_derivative le_rfl,
    integral_derivative_jacobi_zero_zero_mul_derivative (Nat.le_add_right N 2), Even.add_self,
    ite_true, ite_eq_left heven]
  push_cast
  ring

/-- A constant that works for the extremal function `P_{N+2} - P_N`, with error `P_{N+2}` of the
projection, is at least `√((N + 2) (N + 3) / (2 (2N + 3)))`. -/
private theorem le_of_extremal {K : ℝ≥0∞}
    (h : eLpNorm (fun x ↦ (derivative (jacobi (0 : ℝ) 0 (N + 2))).eval x) 2 legendreMeasure ≤
      K * eLpNorm (fun x ↦ (derivative (jacobi (0 : ℝ) 0 (N + 2) - jacobi 0 0 N)).eval x) 2
        legendreMeasure) :
    ENNReal.ofReal √((N + 2) * (N + 3) / (2 * (2 * N + 3))) ≤ K := by
  have h1 : pairing legendreMeasure (derivative (jacobi 0 0 (N + 2)))
      (derivative (jacobi 0 0 (N + 2))) = (N + 2) * (N + 3) := by
    rw [pairing_eq_integral, integral_derivative_jacobi_zero_zero_mul_derivative le_rfl,
      ite_eq_left (Even.add_self _)]
    push_cast
    ring
  have hpos : (0 : ℝ) < √(2 * (2 * N + 3)) := Real.sqrt_pos.2 (by positivity)
  have hnorm (r : ℝ[X]) : eLpNorm (fun x ↦ r.eval x) 2 legendreMeasure =
      ENNReal.ofReal √(pairing legendreMeasure r r) := by
    rw [(memLp_two_eval r).eLpNorm_two_eq_ofReal_sqrt_integral, pairing_def]
    simp only [Real.norm_eq_abs, sq_abs, ← sq]
  rw [hnorm, hnorm, h1, pairing_derivative_sub_self] at h
  rw [Real.sqrt_div (by positivity), ENNReal.ofReal_div_of_pos hpos]
  exact ENNReal.div_le_of_le_mul h

/-- **The constant in the `H¹` estimate of the Legendre projection is optimal.** For every `N`, the
least constant `K` such that `‖u' - p'‖ ≤ K ‖u' - q'‖` in `L²(-1, 1)`, for all `u` absolutely
continuous on `[-1, 1]` with `L²(-1, 1)` projection `p` onto the polynomials of degree at most `N`
and all polynomials `q` of degree at most `N`, is `√((N + 2) (N + 3) / (2 (2N + 3)))`. -/
theorem isLeast_const_eLpNorm_deriv_sub_legendreProjection_le (N : ℕ) :
    IsLeast {K : ℝ≥0∞ | ∀ (u : ℝ → ℝ) (p q : ℝ[X]), AbsolutelyContinuousOnInterval u (-1) 1 →
        p.natDegree ≤ N →
        (∀ r : ℝ[X], r.natDegree ≤ N → ∫ x in (-1 : ℝ)..1, (u x - p.eval x) * r.eval x = 0) →
        q.natDegree ≤ N →
        eLpNorm (fun x ↦ deriv u x - (derivative p).eval x) 2 legendreMeasure ≤
          K * eLpNorm (fun x ↦ deriv u x - (derivative q).eval x) 2 legendreMeasure}
      (ENNReal.ofReal √((N + 2) * (N + 3) / (2 * (2 * N + 3)))) := by
  refine ⟨fun u p q hu hp horth hq ↦ hu.eLpNorm_deriv_sub_legendreProjection_le hp horth hq,
    fun K hK ↦ ?_⟩
  -- For a polynomial `w` with projection `w - e`, compare with the approximation `0`.
  have hpoly (w e : ℝ[X]) (hdeg : (w - e).natDegree ≤ N)
      (horth : ∀ r : ℝ[X], r.natDegree ≤ N → ∫ x in (-1 : ℝ)..1, r.eval x * e.eval x = 0) :
      eLpNorm (fun x ↦ (derivative e).eval x) 2 legendreMeasure ≤
        K * eLpNorm (fun x ↦ (derivative w).eval x) 2 legendreMeasure := by
    simpa using hK (fun x ↦ w.eval x) (w - e) 0
      (w.contDiff_aeval 1).contDiffOn.absolutelyContinuousOnInterval hdeg
      (fun r hr ↦ by simpa [mul_comm] using horth r hr) (by simp)
  -- The extremal function is `P_{N+2} - P_N`, with projection `-P_N`.
  refine le_of_extremal (hpoly _ _ ?_ fun r hr ↦ integral_eval_mul_jacobi_zero_zero_eq_zero r
    (degree_le_natDegree.trans_lt (by exact_mod_cast (by omega : r.natDegree < N + 2))))
  rw [sub_sub_cancel_left, natDegree_neg]
  exact natDegree_jacobi_le 0 0 N

/-- The least constant in the `H¹` estimate of the Legendre projection has the exact order `√N`: it
lies between `√N / 2` and `√(N + 1)`. -/
theorem const_legendreProjection_mem_Icc (N : ℕ) :
    √((N + 2) * (N + 3) / (2 * (2 * N + 3))) ∈ Icc (√N / 2) √(N + 1) := by
  constructor
  · refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, Real.sq_sqrt N.cast_nonneg, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [N.cast_nonneg (α := ℝ)]
  · refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [N.cast_nonneg (α := ℝ), sq_nonneg (N : ℝ)]

end TauCeti
