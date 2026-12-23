/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import TauCeti.Analysis.MvPolynomial.PolynomialSpace

/-!
# Multivariate Taylor polynomials

For a function `u : E → F` between real normed spaces, the **Taylor polynomial of degree `m` of
`u` centred at `y`** is

`T^m_y u (x) = ∑_{k ≤ m} (1/k!) D^k u(y) (x - y, …, x - y)`,

where `D^k u(y) = iteratedFDeriv ℝ k u y`. This file defines it as `TauCeti.taylorPolynomial m u y`
and records its basic properties:

* the **integral form of the remainder**: if `u` is `C^(m + 1)` along the segment from `y` to `x`,
  then
  `u x - T^m_y u x = (1/m!) ∫₀¹ (1 - t)^m D^(m+1) u(y + t (x - y)) (x - y, …, x - y) dt`;
* reversing the segment parameter gives the integral remainder along the segment from `x` to
  `y`, with weight `t^m`;
* the norm of the remainder is bounded by the segment integral of the norm of the top derivative
  weighted by the `m`th power of the distance from `x`, times `‖x - y‖ / m!`;
* for a `C^m` function on an open set, the Taylor polynomial is jointly continuous in its centre and
  in the point at which it is evaluated;
* the Taylor polynomial of degree two is written in terms of `fderiv`, and the Taylor polynomials of
  a function of a real variable are Mathlib's `taylorWithinEval`;
* the second-order remainder of a `C²` function, written in terms of `fderiv`, is jointly continuous
  in the centre and in the evaluation point;
* on `EuclideanSpace ℝ ι`, `T^m_y u` is a polynomial function of total degree at most `m`, for
  every real-valued `u : EuclideanSpace ℝ ι → ℝ` and every `y`;
* a polynomial function of total degree at most `m` is its own Taylor polynomial of degree `m` at
  every centre.

Averaging `T^m_y u` over centres `y` in a ball against a bump function gives the averaged Taylor
polynomial used in polynomial approximation of Sobolev functions (Bramble–Hilbert estimates); the
integral remainder is the starting point of the Sobolev representation formula for the error.

## Main declarations

* `TauCeti.taylorPolynomial`: the Taylor polynomial of degree `m` of `u` centred at `y`.
* `TauCeti.sub_taylorPolynomial_eq_integral`: the integral form of the remainder.
* `TauCeti.sub_taylorPolynomial_eq_integral_rev`: the reversed integral form of the remainder.
* `TauCeti.eNorm_sub_taylorPolynomial_le_lintegral`: the pointwise norm bound for the remainder.
* `ContDiffOn.continuousOn_taylorPolynomial`, `ContDiff.continuous_taylorPolynomial`: joint
  continuity in the centre and in the evaluation point.
* `ContDiff.continuous_taylorRemainder_fderiv`: joint continuity of the second-order remainder.
* `ContDiffOn.continuousOn_taylorPolynomial_center`: continuity in the centre.
* `TauCeti.taylorPolynomial_two`: the Taylor polynomial of degree two in terms of `fderiv`.
* `TauCeti.taylorPolynomial_eq_taylorWithinEval`: the comparison with Mathlib's Taylor polynomials
  of a function of a real variable.
* `TauCeti.taylorPolynomial_mem_polynomialsDegLE`: on Euclidean space the Taylor polynomial of
  degree `m` lies in `polynomialsDegLE ι m`.
* `TauCeti.taylorPolynomial_eq_of_mem_polynomialsDegLE`: polynomial functions of degree at most `m`
  are fixed by taking the Taylor polynomial of degree `m`.

## References

* S. C. Brenner, L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer (2008), §4.1.
-/

public section

noncomputable section

open scoped Nat ENNReal
open MeasureTheory Set

namespace TauCeti

section Normed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The **Taylor polynomial** of degree `m` of `u : E → F` centred at `y`, as a function of `x`:
`∑_{k ≤ m} (1/k!) D^k u(y) (x - y, …, x - y)`, with `D^k u(y) = iteratedFDeriv ℝ k u y`. -/
def taylorPolynomial (m : ℕ) (u : E → F) (y : E) : E → F := fun x ↦
  ∑ k ∈ Finset.range (m + 1), (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k u y (fun _ ↦ x - y)

theorem taylorPolynomial_apply (m : ℕ) (u : E → F) (y x : E) :
    taylorPolynomial m u y x =
      ∑ k ∈ Finset.range (m + 1), (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k u y (fun _ ↦ x - y) :=
  (rfl)

/-- The Taylor polynomial of degree `0` is the constant function with value `u y`. -/
@[simp]
theorem taylorPolynomial_zero (u : E → F) (y : E) : taylorPolynomial 0 u y = fun _ ↦ u y := by
  ext x
  simp [taylorPolynomial_apply]

/-- Raising the degree by one adds the next term of the Taylor expansion. -/
theorem taylorPolynomial_succ (m : ℕ) (u : E → F) (y x : E) :
    taylorPolynomial (m + 1) u y x = taylorPolynomial m u y x +
      ((m + 1)! : ℝ)⁻¹ • iteratedFDeriv ℝ (m + 1) u y (fun _ ↦ x - y) := by
  rw [taylorPolynomial_apply, Finset.sum_range_succ, ← taylorPolynomial_apply]

/-- A Taylor polynomial takes the value `u y` at its centre `y`. -/
@[simp]
theorem taylorPolynomial_self (m : ℕ) (u : E → F) (y : E) : taylorPolynomial m u y y = u y := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [taylorPolynomial_succ, ih, sub_self,
      (iteratedFDeriv ℝ (m + 1) u y).map_coord_zero 0 rfl, smul_zero, add_zero]

/-- The Taylor polynomial of degree two, in terms of `fderiv`. -/
theorem taylorPolynomial_two (u : E → F) (y x : E) :
    taylorPolynomial 2 u y x = u y + fderiv ℝ u y (x - y) +
      (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ u) y (x - y) (x - y) := by
  simp [taylorPolynomial_apply, Finset.sum_range_succ, iteratedFDeriv_two_apply]

/-- For a function of a real variable, the Taylor polynomial is Mathlib's `taylorWithinEval` on the
whole line. -/
theorem taylorPolynomial_eq_taylorWithinEval (m : ℕ) (u : ℝ → F) (y x : ℝ) :
    taylorPolynomial m u y x = taylorWithinEval u m univ y x := by
  simp [taylorPolynomial_apply, taylor_within_apply, iteratedDerivWithin_univ, mul_smul,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]

/-- **Taylor's formula with integral remainder.** If `u` is `C^(m + 1)` at every point of the
segment from `y` to `x`, then
`u x - T^m_y u x = (1/m!) ∫₀¹ (1 - t)^m D^(m+1) u(y + t (x - y)) (x - y, …, x - y) dt`. -/
theorem sub_taylorPolynomial_eq_integral [CompleteSpace F] {m : ℕ} {u : E → F} {y x : E}
    (hu : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (m + 1) u (y + t • (x - y))) :
    u x - taylorPolynomial m u y x = (m ! : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
      (1 - t) ^ m • iteratedFDeriv ℝ (m + 1) u (y + t • (x - y)) (fun _ ↦ x - y) := by
  have h := map_add_eq_sum_add_integral_iteratedFDeriv hu
  rw [add_sub_cancel] at h
  rw [taylorPolynomial_apply]
  exact sub_eq_of_eq_add' h

/-- If `u` is `C^m` on an open set, the Taylor polynomial of degree `m` is jointly continuous in its
centre, on that set, and in the point at which it is evaluated. -/
theorem _root_.ContDiffOn.continuousOn_taylorPolynomial {m : ℕ} {u : E → F} {s : Set E}
    (hu : ContDiffOn ℝ m u s) (hs : IsOpen s) :
    ContinuousOn (fun p : E × E ↦ taylorPolynomial m u p.1 p.2) (s ×ˢ univ) := by
  simp only [taylorPolynomial_apply]
  refine continuousOn_finsetSum _ fun j hj ↦ ContinuousOn.const_smul ?_ _
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hc : ContinuousOn (fun p : E × E ↦ iteratedFDeriv ℝ j u p.1) (s ×ˢ univ) :=
    (ContinuousOn.continuousOn_iteratedFDeriv hu hs (by exact_mod_cast hjm)).comp
      continuousOn_fst fun _ hp ↦ hp.1
  exact hc.eval (continuous_pi fun _ ↦ continuous_snd.sub continuous_fst).continuousOn

/-- If `u` is `C^m`, the Taylor polynomial of degree `m` is jointly continuous in its centre and in
the point at which it is evaluated. -/
theorem _root_.ContDiff.continuous_taylorPolynomial {m : ℕ} {u : E → F} (hu : ContDiff ℝ m u) :
    Continuous fun p : E × E ↦ taylorPolynomial m u p.1 p.2 := by
  rw [← continuousOn_univ, ← univ_prod_univ]
  exact hu.contDiffOn.continuousOn_taylorPolynomial isOpen_univ

/-- The second-order Taylor remainder of a map of class `C²` is a continuous function of the base
point and of the evaluation point. -/
theorem _root_.ContDiff.continuous_taylorRemainder_fderiv {u : E → F} (hu : ContDiff ℝ 2 u) :
    Continuous fun p : E × E ↦ u p.2 - u p.1 - fderiv ℝ u p.1 (p.2 - p.1) -
      (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ u) p.1 (p.2 - p.1) (p.2 - p.1) := by
  refine ((hu.continuous.comp continuous_snd).sub
    (hu.continuous_taylorPolynomial (m := 2))).congr fun p ↦ ?_
  simp only [Pi.sub_apply, Function.comp_apply, taylorPolynomial_two, ← sub_sub]

/-- If `u` is `C^m` on an open set, the Taylor polynomial evaluated at a fixed
point depends continuously on its centre. -/
theorem _root_.ContDiffOn.continuousOn_taylorPolynomial_center {m : ℕ} {u : E → F} {s : Set E}
    (hu : ContDiffOn ℝ m u s) (hs : IsOpen s) (x : E) :
    ContinuousOn (fun y ↦ taylorPolynomial m u y x) s :=
  (hu.continuousOn_taylorPolynomial hs).comp (f := fun y ↦ (y, x)) (by fun_prop)
    fun _ hy ↦ ⟨hy, mem_univ x⟩

/-- The Taylor remainder, integrated along the segment starting at the evaluation point
rather than at the centre, with the parameter weight `t^m`. -/
theorem sub_taylorPolynomial_eq_integral_rev [CompleteSpace F] {m : ℕ} {u : E → F} {y x : E}
    (hu : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (m + 1) u (x + t • (y - x))) :
    u x - taylorPolynomial m u y x = (m ! : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
      t ^ m • iteratedFDeriv ℝ (m + 1) u (x + t • (y - x)) (fun _ ↦ x - y) := by
  have he (t : ℝ) : x + (1 - t) • (y - x) = y + t • (x - y) := by module
  rw [sub_taylorPolynomial_eq_integral (fun t ht ↦ by
    rw [← he]
    exact hu (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)]
  simp_rw [← he]
  simpa using congrArg ((m ! : ℝ)⁻¹ • ·)
    (intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ t ^ m • iteratedFDeriv ℝ (m + 1) u (x + t • (y - x))
        (fun _ ↦ x - y)) (a := 0) (b := 1) 1)

/-- For a function of class `C^(m+1)` along the segment from `x` to `y`, the Taylor remainder at
`x` is bounded by the segment integral of the norm of the top derivative weighted by the
`m`th power of the distance from `x`, times `‖x - y‖ / m!`. -/
theorem eNorm_sub_taylorPolynomial_le_lintegral [CompleteSpace F] {m : ℕ} {u : E → F} {y x : E}
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (m + 1) u (x + t • (y - x))) :
    ‖u x - taylorPolynomial m u y x‖ₑ ≤
      ENNReal.ofReal (m ! : ℝ)⁻¹ *
        ((∫⁻ t in Ioc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (m + 1) u (x + t • (y - x))‖ₑ *
          ‖x - (x + t • (y - x))‖ₑ ^ m) * ‖x - y‖ₑ) := by
  rw [sub_taylorPolynomial_eq_integral_rev hu, eNorm_smul,
    Real.eNorm_of_nonneg (by positivity : 0 ≤ (m ! : ℝ)⁻¹),
    intervalIntegral.integral_of_le zero_le_one]
  gcongr
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [← lintegral_mul_const' _ _ eNorm_ne_top]
  refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
  have hdist : ‖x - (x + t • (y - x))‖ₑ = ENNReal.ofReal t * ‖x - y‖ₑ := by
    simp [sub_add_cancel_left, eNorm_smul, Real.eNorm_of_nonneg ht.1.le, eNorm_sub_rev y x]
  have hnorm := ENNReal.ofReal_le_ofReal
    ((iteratedFDeriv ℝ (m + 1) u (x + t • (y - x))).le_opNorm (fun _ ↦ x - y))
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_mul
    (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at hnorm
  rw [eNorm_smul, Real.eNorm_of_nonneg (pow_nonneg ht.1.le _), ENNReal.ofReal_pow ht.1.le,
    hdist, mul_pow]
  calc
    _ ≤ ENNReal.ofReal t ^ m *
        (‖iteratedFDeriv ℝ (m + 1) u (x + t • (y - x))‖ₑ * (‖x - y‖ₑ ^ m * ‖x - y‖ₑ)) :=
      mul_le_mul_right (by simpa only [pow_succ] using hnorm) _
    _ = _ := by ac_rfl

end Normed

section Euclidean

variable {ι : Type*} [Fintype ι]

/-- A polynomial function of total degree at most `m` on `EuclideanSpace ℝ ι` is its own Taylor
polynomial of degree `m`, at every centre `y`. -/
theorem taylorPolynomial_eq_of_mem_polynomialsDegLE {m : ℕ} {q : EuclideanSpace ℝ ι → ℝ}
    (hq : q ∈ polynomialsDegLE ι m) (y : EuclideanSpace ℝ ι) :
    taylorPolynomial m q y = q := by
  ext x
  have hcd : ContDiff ℝ (m + 1) q := contDiff_of_mem_polynomialsDegLE hq
  have h := sub_taylorPolynomial_eq_integral (m := m) (y := y) (x := x)
    fun _ _ ↦ hcd.contDiffAt
  rw [iteratedFDeriv_eq_zero_of_mem_polynomialsDegLE (Nat.lt_succ_self m) hq] at h
  have h0 : q x - taylorPolynomial m q y x = 0 := by simpa using h
  exact (sub_eq_zero.1 h0).symm

/-- On `EuclideanSpace ℝ ι`, the Taylor polynomial of degree `m` of any real-valued function, at
any centre, is a polynomial function of total degree at most `m`. -/
theorem taylorPolynomial_mem_polynomialsDegLE (m : ℕ) (u : EuclideanSpace ℝ ι → ℝ)
    (y : EuclideanSpace ℝ ι) :
    taylorPolynomial m u y ∈ polynomialsDegLE ι m := by
  let p : FormalMultilinearSeries ℝ (EuclideanSpace ℝ ι) ℝ :=
    fun k ↦ (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k u y
  have hexp : taylorPolynomial m u y = fun x ↦ p.partialSum (m + 1) (x + -y) := by
    ext x
    simp [taylorPolynomial_apply, FormalMultilinearSeries.partialSum, p, sub_eq_add_neg]
  rw [hexp]
  exact comp_add_mem_polynomialsDegLE
    (by simpa using p.partialSum_mem_polynomialsDegLE (m + 1)) (-y)

end Euclidean

end TauCeti
