/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.DegreeLT
public import TauCeti.Analysis.Polynomial.Integral
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Polynomial.TaylorApproximation
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz

/-!
# Right Radau polynomial projection

On the unit interval, the right Radau projection of order `m + 1` matches the value
at the right endpoint and the first `m` integral moments. These conditions determine
a polynomial of degree at most `m` uniquely. Its uniform error is bounded, up to a
constant depending only on `m`, by the uniform error of any polynomial of that degree.
For a function of class `C^(m+1)` its error is therefore bounded, pointwise and in `L²`,
by a constant depending only on `m` times the `L²` norm of the `(m+1)`st derivative.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer,
  2006, (12.9), p. 207, and the proof of Theorem 12.1.
-/

public section

noncomputable section

open MeasureTheory Set

namespace TauCeti

/-- Right endpoint and the first `m` moments on the unit interval, with the endpoint
in coordinate zero. -/
def rightRadauMoments (m : ℕ) (u : ℝ → ℝ) : Fin (m + 1) → ℝ :=
  Fin.cases (u 1) (fun i : Fin m ↦ ∫ t in (0 : ℝ)..1, u t * t ^ (i : ℕ))

/-- The zero coordinate is the right endpoint value. -/
@[simp]
theorem rightRadauMoments_apply_zero (m : ℕ) (u : ℝ → ℝ) :
    rightRadauMoments m u 0 = u 1 := by
  simp [rightRadauMoments]

/-- The other coordinates are the integral moments. -/
@[simp]
theorem rightRadauMoments_apply_succ {m : ℕ} (u : ℝ → ℝ) (i : Fin m) :
    rightRadauMoments m u i.succ = ∫ t in (0 : ℝ)..1, u t * t ^ (i : ℕ) := by
  simp [rightRadauMoments]

/-- For interval-integrable functions the endpoint and moment vector respects subtraction. -/
theorem rightRadauMoments_sub (m : ℕ) {u v : ℝ → ℝ}
    (hu : IntervalIntegrable u volume 0 1) (hv : IntervalIntegrable v volume 0 1) :
    rightRadauMoments m (u - v) = rightRadauMoments m u - rightRadauMoments m v := by
  ext i
  refine Fin.cases (by simp) (fun j ↦ ?_) i
  simp only [rightRadauMoments_apply_succ, Pi.sub_apply, sub_mul]
  exact intervalIntegral.integral_sub
    (hu.mul_continuousOn (continuous_pow _).continuousOn)
    (hv.mul_continuousOn (continuous_pow _).continuousOn)

/-- The moment vector is bounded by any nonnegative uniform bound on the unit interval. -/
theorem norm_rightRadauMoments_le (m : ℕ) {u : ℝ → ℝ} {B : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ‖u t‖ ≤ B) : ‖rightRadauMoments m u‖ ≤ B := by
  have hB := (norm_nonneg (u 1)).trans (h 1 (by simp))
  apply (pi_norm_le_iff_of_nonneg hB).2
  intro i
  refine Fin.cases (by simpa using h 1 (by simp)) (fun j ↦ ?_) i
  rw [rightRadauMoments_apply_succ]
  calc
    _ ≤ B * |(1 : ℝ) - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
      have ht' := uIoc_subset_uIcc ht
      rw [uIcc_of_le zero_le_one] at ht'
      rw [norm_mul, Real.norm_of_nonneg (pow_nonneg ht'.1 _)]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht'.1 ht'.2)).trans (h t ht')
    _ = B := by simp

open Polynomial

/-- Linear endpoint and moment data on degree-bounded polynomials. -/
private def rightRadauMomentMap (m : ℕ) : degreeLT ℝ (m + 1) →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
  LinearMap.pi (Fin.cases ((leval 1).comp (degreeLT ℝ (m + 1)).subtype)
    (fun i : Fin m ↦ (intervalIntegralMulEval (μ := volume)
      ((continuous_pow (i : ℕ)).intervalIntegrable 0 1)).comp (degreeLT ℝ (m + 1)).subtype))

private theorem rightRadauMomentMap_apply (m : ℕ) (p : degreeLT ℝ (m + 1)) :
    rightRadauMomentMap m p = rightRadauMoments m (p : ℝ[X]).eval := by
  ext i
  refine Fin.cases (by simp [rightRadauMomentMap]) (fun j ↦ ?_) i
  simp [rightRadauMomentMap, mul_comm]

/-- A polynomial of degree at most `m` with zero right endpoint and zero first `m`
moments is zero. -/
private theorem rightRadauMomentMap_injective (m : ℕ) :
    Function.Injective (rightRadauMomentMap m) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  apply Subtype.ext
  by_contra hne
  have hzero : (p : ℝ[X]).eval 1 = 0 := by
    simpa [rightRadauMomentMap_apply] using congrFun hp 0
  obtain ⟨r, hr⟩ := (dvd_iff_isRoot.2 hzero : X - C 1 ∣ (p : ℝ[X]))
  have hrne : r ≠ 0 := by
    intro he
    apply hne
    simp [hr, he]
  have hdeg : r ∈ degreeLT ℝ m := by
    have h := mem_degreeLT_succ_iff_natDegree_le.1 p.property
    rw [hr, natDegree_mul (X_sub_C_ne_zero _) hrne, natDegree_X_sub_C] at h
    exact mem_degreeLT.2 ((natDegree_lt_iff_degree_lt hrne).1 (by omega))
  have hI := integral_mul_eval_eq_zero_of_moments (m := m) (u := (p : ℝ[X]).eval)
    ((p : ℝ[X]).continuous.intervalIntegrable 0 1)
    (fun i hi ↦ by
      simpa only [rightRadauMomentMap_apply, rightRadauMoments_apply_succ,
        Fin.val_mk, Pi.zero_apply]
        using congrFun hp (Fin.succ ⟨i, hi⟩))
    hdeg
  have hpos : 0 < ∫ t in (0 : ℝ)..1, ((C 1 - X) * r ^ 2).eval t :=
    integral_eval_pos (mul_ne_zero (sub_ne_zero.2 (Ne.symm (X_ne_C _))) (pow_ne_zero _ hrne))
      zero_lt_one fun t ht ↦ by
        simp only [eval_mul, eval_sub, eval_C, eval_X, eval_pow]
        exact mul_nonneg (sub_nonneg.2 ht.2) (sq_nonneg _)
  have hneg : ∫ t in (0 : ℝ)..1, ((C 1 - X) * r ^ 2).eval t =
      -(∫ t in (0 : ℝ)..1, (p : ℝ[X]).eval t * r.eval t) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [hr, eval_mul, eval_sub, eval_C, eval_X, eval_pow]
    ring
  linarith

/-- The endpoint and first `m` moments form a linear coordinate system on polynomials of
degree at most `m`. -/
def rightRadauMomentEquiv (m : ℕ) : degreeLT ℝ (m + 1) ≃ₗ[ℝ] (Fin (m + 1) → ℝ) :=
  letI : FiniteDimensional ℝ (degreeLT ℝ (m + 1)) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv ℝ (m + 1)).symm
  (rightRadauMomentMap m).linearEquivOfInjective (rightRadauMomentMap_injective m)
    (degreeLTEquiv ℝ (m + 1)).finrank_eq

/-- The forward equivalence returns endpoint and moment data. -/
@[simp]
theorem rightRadauMomentEquiv_apply (m : ℕ) (p : degreeLT ℝ (m + 1)) :
    rightRadauMomentEquiv m p = rightRadauMoments m (p : ℝ[X]).eval := by
  simp [rightRadauMomentEquiv, rightRadauMomentMap_apply]

/-- The polynomial formed from prescribed moment data has exactly those data. -/
@[simp]
theorem rightRadauMoments_eval_rightRadauMomentEquiv_symm (m : ℕ) (v : Fin (m + 1) → ℝ) :
    rightRadauMoments m ((rightRadauMomentEquiv m).symm v : ℝ[X]).eval = v := by
  rw [← rightRadauMomentEquiv_apply, LinearEquiv.apply_symm_apply]

/-- The polynomial of degree at most `m` matching the right endpoint and the first
`m` moments of a function on the unit interval. -/
def rightRadauProjection (m : ℕ) (u : ℝ → ℝ) : degreeLT ℝ (m + 1) :=
  (rightRadauMomentEquiv m).symm (rightRadauMoments m u)

/-- The right Radau projection preserves endpoint and moment data. -/
@[simp]
theorem rightRadauMoments_eval_rightRadauProjection (m : ℕ) (u : ℝ → ℝ) :
    rightRadauMoments m (rightRadauProjection m u : ℝ[X]).eval = rightRadauMoments m u := by
  simp [rightRadauProjection]

/-- The right Radau projection fixes every polynomial of degree at most `m`. -/
@[simp]
theorem rightRadauProjection_eval (m : ℕ) (p : degreeLT ℝ (m + 1)) :
    rightRadauProjection m (p : ℝ[X]).eval = p := by
  rw [rightRadauProjection, ← rightRadauMomentEquiv_apply, LinearEquiv.symm_apply_apply]

/-- A polynomial with the endpoint and moment data of `u` is its right Radau projection. -/
theorem rightRadauProjection_eq_iff (m : ℕ) (u : ℝ → ℝ) (p : degreeLT ℝ (m + 1)) :
    rightRadauProjection m u = p ↔ rightRadauMoments m u =
      rightRadauMoments m (p : ℝ[X]).eval := by
  rw [← rightRadauMomentEquiv_apply, rightRadauProjection, LinearEquiv.symm_apply_eq]

/-- The right Radau projection interpolates at the right endpoint. -/
@[simp]
theorem eval_one_rightRadauProjection (m : ℕ) (u : ℝ → ℝ) :
    (rightRadauProjection m u : ℝ[X]).eval 1 = u 1 := by
  simpa using congrFun (rightRadauMoments_eval_rightRadauProjection m u) 0

/-- The defect of the right Radau projection is orthogonal to every polynomial of
degree less than `m`, for interval-integrable input. -/
theorem integral_sub_rightRadauProjection_mul_eval_eq_zero (m : ℕ) {u : ℝ → ℝ}
    (hu : IntervalIntegrable u volume 0 1)
    {p : ℝ[X]} (hp : p ∈ degreeLT ℝ m) :
    ∫ t in (0 : ℝ)..1, (u t - (rightRadauProjection m u : ℝ[X]).eval t) * p.eval t = 0 := by
  apply integral_mul_eval_eq_zero_of_moments
    (hu.sub ((rightRadauProjection m u : ℝ[X]).continuous.intervalIntegrable 0 1)) (m := m) ?_ hp
  intro i hi
  have h := congrFun (rightRadauMoments_sub m hu
    ((rightRadauProjection m u : ℝ[X]).continuous.intervalIntegrable 0 1)) (Fin.succ ⟨i, hi⟩)
  simpa only [rightRadauMoments_eval_rightRadauProjection, sub_self, rightRadauMoments_apply_succ,
    Fin.val_mk, Pi.zero_apply, Pi.sub_apply] using h

/-- The uniform norm of the right Radau projection is bounded by a constant depending only on
`m` times any nonnegative uniform bound for its input on the unit interval. -/
theorem exists_norm_eval_rightRadauProjection_le (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : ℝ → ℝ) (B : ℝ),
      (∀ t ∈ Icc (0 : ℝ) 1, ‖u t‖ ≤ B) →
      ∀ t ∈ Icc (0 : ℝ) 1, ‖(rightRadauProjection m u : ℝ[X]).eval t‖ ≤ C * B := by
  let L := ((rightRadauMomentEquiv m).symm.trans
    (degreeLTEquiv ℝ (m + 1))).toLinearMap.toContinuousLinearMap
  refine ⟨(m + 1 : ℝ) * ‖L‖, by positivity, fun u B hu t ht ↦ ?_⟩
  have hL : L (rightRadauMoments m u) = degreeLTEquiv ℝ (m + 1) (rightRadauProjection m u) := by
    simp [L, rightRadauProjection]
  have hp := (rightRadauProjection m u).property
  rw [eval_eq_sum_degreeLTEquiv hp]
  calc
    _ ≤ ∑ i : Fin (m + 1), ‖degreeLTEquiv ℝ (m + 1) (rightRadauProjection m u) i * t ^ (i : ℕ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i : Fin (m + 1), ‖L‖ * B := Finset.sum_le_sum fun i _ ↦ by
      rw [← hL, norm_mul, Real.norm_of_nonneg (pow_nonneg ht.1 _)]
      have hi := (norm_le_pi_norm (L (rightRadauMoments m u)) i).trans
        ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_rightRadauMoments_le m hu)
          (norm_nonneg _)))
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht.1 ht.2)).trans hi
    _ = _ := by simp [mul_assoc]

/-- Subtracting a polynomial of degree at most `m` commutes with the right Radau projection
of an interval-integrable function. -/
theorem rightRadauProjection_sub_eval (m : ℕ) {u : ℝ → ℝ}
    (hu : IntervalIntegrable u volume 0 1)
    (p : degreeLT ℝ (m + 1)) :
    rightRadauProjection m (u - (p : ℝ[X]).eval) = rightRadauProjection m u - p := by
  rw [rightRadauProjection_eq_iff,
    rightRadauMoments_sub m hu ((p : ℝ[X]).continuous.intervalIntegrable 0 1),
    ← rightRadauMomentEquiv_apply m (rightRadauProjection m u - p), map_sub]
  simp only [rightRadauMomentEquiv_apply, rightRadauMoments_eval_rightRadauProjection]

/-- The uniform error of the right Radau projection of an interval-integrable function is bounded
by a constant depending only on `m` times the error of any degree-at-most-`m` polynomial
approximation, on the unit interval. -/
theorem exists_norm_sub_eval_rightRadauProjection_le (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : ℝ → ℝ), IntervalIntegrable u volume 0 1 →
      ∀ (p : degreeLT ℝ (m + 1)) (B : ℝ),
        (∀ t ∈ Icc (0 : ℝ) 1, ‖u t - (p : ℝ[X]).eval t‖ ≤ B) →
        ∀ t ∈ Icc (0 : ℝ) 1, ‖u t - (rightRadauProjection m u : ℝ[X]).eval t‖ ≤ C * B := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_eval_rightRadauProjection_le m
  refine ⟨1 + C, by positivity, fun u hu p B hp t ht ↦ ?_⟩
  have hi := hbound (u - (p : ℝ[X]).eval) B hp t ht
  rw [rightRadauProjection_sub_eval m hu p] at hi
  simp only [Submodule.coe_sub, eval_sub] at hi
  calc
    _ ≤ ‖u t - (p : ℝ[X]).eval t‖ +
        ‖(rightRadauProjection m u : ℝ[X]).eval t - (p : ℝ[X]).eval t‖ := by
      rw [norm_sub_rev ((rightRadauProjection m u : ℝ[X]).eval t)]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ B + C * B := add_le_add (hp t ht) hi
    _ = _ := by ring

/-- The defect of the right Radau projection of a continuously differentiable function
has zero upwind derivative pairing against every polynomial of degree at most `m`. -/
theorem integral_deriv_sub_rightRadauProjection_mul_eval_add_eq_zero (m : ℕ) {u : ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) {p : ℝ[X]} (hp : p ∈ degreeLT ℝ (m + 1)) :
    (∫ t in (0 : ℝ)..1, (deriv u t - (rightRadauProjection m u : ℝ[X]).derivative.eval t) *
      p.eval t) + (u 0 - (rightRadauProjection m u : ℝ[X]).eval 0) * p.eval 0 = 0 := by
  let P : ℝ[X] := rightRadauProjection m u
  have hD : Continuous (deriv u) := hu.continuous_deriv (by simp)
  have horth := integral_sub_rightRadauProjection_mul_eval_eq_zero m
    (hu.continuous.intervalIntegrable 0 1) (derivative_mem_degreeLT hp)
  have hprod := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (u := fun t ↦ u t - P.eval t) (v := p.eval)
    (u' := fun t ↦ deriv u t - P.derivative.eval t) (v' := p.derivative.eval)
    (hu.continuous.sub P.continuous).continuousOn p.continuous.continuousOn
    (fun t _ ↦ ((hu.differentiable (by simp) t).hasDerivAt).sub (P.hasDerivAt t))
    (fun t _ ↦ p.hasDerivAt t)
    ((hD.sub P.derivative.continuous).intervalIntegrable _ _)
    (p.derivative.continuous.intervalIntegrable _ _)
  rw [intervalIntegral.integral_add
    (f := fun t ↦ (deriv u t - P.derivative.eval t) * p.eval t)
    (g := fun t ↦ (u t - P.eval t) * p.derivative.eval t)
    ((hD.sub P.derivative.continuous).mul p.continuous |>.intervalIntegrable _ _)
    ((hu.continuous.sub P.continuous).mul p.derivative.continuous |>.intervalIntegrable _ _)]
    at hprod
  simp only [P, horth, eval_one_rightRadauProjection, sub_self, zero_mul,
    add_zero, zero_sub] at hprod
  linarith

/-- The squared right Radau projection defect of a function of class `C^(m+1)` is bounded at
every point of the unit interval by a constant depending only on `m` times the squared integral
norm of its `(m+1)`st derivative. -/
theorem exists_sq_sub_eval_rightRadauProjection_le (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ → ℝ, ContDiff ℝ (m + 1 : ℕ) u → ∀ t ∈ Icc (0 : ℝ) 1,
      (u t - (rightRadauProjection m u : ℝ[X]).eval t) ^ 2 ≤
        C * ∫ s in (0 : ℝ)..1, (iteratedDeriv (m + 1) u s) ^ 2 := by
  obtain ⟨B, -, hbound⟩ := exists_norm_sub_eval_rightRadauProjection_le m
  refine ⟨(B / m.factorial) ^ 2, sq_nonneg _, fun u hu t ht ↦ ?_⟩
  obtain ⟨p, hp⟩ := exists_polynomial_norm_sub_eval_le_integral_iteratedDeriv hu zero_le_one
  have hc := hu.continuous_iteratedDeriv' (m + 1)
  have hCS := integral_le_sqrt_mul_sqrt_integral_sq (g := fun s ↦ ‖iteratedDeriv (m + 1) u s‖)
    zero_le_one ((hc.norm.pow 2).intervalIntegrable 0 1)
  simp only [sub_zero, Real.sqrt_one, one_mul, Real.norm_eq_abs, sq_abs] at hCS
  have hI : 0 ≤ ∫ s in (0 : ℝ)..1, (iteratedDeriv (m + 1) u s) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hpt := hbound u (hu.continuous.intervalIntegrable 0 1) p
    (√(∫ s in (0 : ℝ)..1, (iteratedDeriv (m + 1) u s) ^ 2) / m.factorial)
    (fun x hx ↦ (hp x hx).trans (by
      simpa only [sub_zero, one_pow, Real.norm_eq_abs, div_eq_inv_mul, mul_one] using
        mul_le_mul_of_nonneg_left hCS (inv_nonneg.2 (Nat.cast_nonneg m.factorial)))) t ht
  have hval : |u t - (rightRadauProjection m u : ℝ[X]).eval t| ≤
      B / m.factorial * √(∫ s in (0 : ℝ)..1, (iteratedDeriv (m + 1) u s) ^ 2) := by
    rw [← Real.norm_eq_abs]
    exact hpt.trans_eq (by ring)
  calc
    _ = |u t - (rightRadauProjection m u : ℝ[X]).eval t| ^ 2 := (sq_abs _).symm
    _ ≤ (B / m.factorial * √(∫ s in (0 : ℝ)..1, (iteratedDeriv (m + 1) u s) ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hval 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hI]

/-- The squared integral norm of the right Radau projection defect of a function of
class `C^(m+1)` is bounded on the unit interval by a constant depending only on `m`
times the squared integral norm of its `(m+1)`st derivative. -/
theorem exists_integral_sq_sub_rightRadauProjection_le (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ → ℝ, ContDiff ℝ (m + 1 : ℕ) u →
      (∫ t in (0 : ℝ)..1, (u t - (rightRadauProjection m u : ℝ[X]).eval t) ^ 2) ≤
        C * ∫ t in (0 : ℝ)..1, (iteratedDeriv (m + 1) u t) ^ 2 := by
  obtain ⟨C, hC, hpt⟩ := exists_sq_sub_eval_rightRadauProjection_le m
  refine ⟨C, hC, fun u hu ↦ ?_⟩
  calc
    _ ≤ ∫ _ in (0 : ℝ)..1, C * ∫ s in (0 : ℝ)..1, (iteratedDeriv (m + 1) u s) ^ 2 :=
      intervalIntegral.integral_mono_on zero_le_one
        (((hu.continuous.sub (rightRadauProjection m u : ℝ[X]).continuous).pow 2).intervalIntegrable
          0 1) intervalIntegrable_const fun t ht ↦ hpt u hu t ht
    _ = _ := by simp

end TauCeti
