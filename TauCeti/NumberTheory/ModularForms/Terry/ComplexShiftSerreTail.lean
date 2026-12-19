/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Certified Serre-derivative tails for complex cusp shifts

This file keeps a finite Laurent principal part exact and estimates only the
Taylor remainder of the holomorphic part.  In particular, negative powers of
the cusp parameter never enter a small-tail estimate.
-/

public section

open Filter UpperHalfPlane Derivative
open scoped BigOperators LaurentPolynomial Manifold Topology

namespace TauCetiRoadmap.ModularCovariantDifferentialEquations

noncomputable section

/-- The first `N` Taylor terms of `H` at the origin. -/
def taylorPartialSum (H : ℂ → ℂ) (N : ℕ) (q : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N,
    (iteratedDeriv n H 0 / (n.factorial : ℂ)) * q ^ n

/-- The actual Taylor remainder, rather than an abstract error function. -/
def taylorRemainder (H : ℂ → ℂ) (N : ℕ) (q : ℂ) : ℂ :=
  H q - taylorPartialSum H N q

/-- Regard the nonzero cusp parameter as a unit, so a Laurent polynomial may
be evaluated without discarding its negative powers. -/
def qParamUnit (h : ℝ) (z : ℂ) : ℂˣ :=
  Units.mk0 (Function.Periodic.qParam h z) (Function.Periodic.qParam_ne_zero z)

/-- Evaluation of a finite Laurent principal part at the actual cusp
parameter. -/
def evalLaurentAtQ (h : ℝ) (P : LaurentPolynomial ℂ) (τ : ℍ) : ℂ :=
  LaurentPolynomial.eval₂ (RingHom.id ℂ) (qParamUnit h τ) P

/-- The complex exponential shift occurring in a cusp expansion. -/
def complexCuspShift (h : ℝ) (r : ℂ) (τ : ℍ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * r * τ / h)

/-- The exact shifted cusp model with its finite Laurent part retained. -/
def shiftedCuspModel (h : ℝ) (r : ℂ) (P : LaurentPolynomial ℂ)
    (H : ℂ → ℂ) (τ : ℍ) : ℂ :=
  complexCuspShift h r τ *
    (evalLaurentAtQ h P τ + H (Function.Periodic.qParam h τ))

private theorem differentiable_taylorPartialSum (H : ℂ → ℂ) (N : ℕ) :
    Differentiable ℂ (taylorPartialSum H N) := by
  change Differentiable ℂ (fun q : ℂ ↦ ∑ n ∈ Finset.range N,
    (iteratedDeriv n H 0 / (n.factorial : ℂ)) * q ^ n)
  fun_prop

/-- A Laurent polynomial in the nonvanishing cusp parameter is holomorphic on
the upper half-plane, including when it has negative powers. -/
theorem mdifferentiable_evalLaurentAtQ (h : ℝ) (P : LaurentPolynomial ℂ) :
    MDiff (evalLaurentAtQ h P) := by
  change MDiff (fun τ : ℍ ↦
    LaurentPolynomial.eval₂ (RingHom.id ℂ) (qParamUnit h τ) P)
  have hq : MDiff (fun τ : ℍ ↦ Function.Periodic.qParam h τ) := by
    simpa only [Function.comp_def] using
      Function.Periodic.differentiable_qParam.mdifferentiable.comp mdifferentiable_coe
  induction P using LaurentPolynomial.induction_on_mul_T with
  | mul_T p n =>
      simp only [map_mul, LaurentPolynomial.eval₂_toLaurent,
        LaurentPolynomial.eval₂_T]
      apply MDifferentiable.mul
      · simpa only [Polynomial.eval₂_id, qParamUnit, Units.val_mk0,
          Function.comp_def] using p.differentiable.mdifferentiable.comp hq
      · intro τ
        have heval :
            (fun z : ℍ ↦ ((qParamUnit h z) ^ (-(n : ℤ)) : ℂˣ) : ℍ → ℂ) =
              fun z : ℍ ↦ (Function.Periodic.qParam h z ^ n)⁻¹ := by
          ext z
          rw [Units.val_zpow_eq_zpow_val]
          simp [qParamUnit]
        rw [heval]
        have hfun :
            (fun z : ℍ ↦ (Function.Periodic.qParam h z ^ n)⁻¹) =
              ((fun z : ℍ ↦ Function.Periodic.qParam h z) ^ n)⁻¹ := rfl
        rw [hfun]
        exact ((hq.pow n).inv (fun z ↦ pow_ne_zero n
          (Function.Periodic.qParam_ne_zero (h := h) (z : ℂ)))) τ

/-- The full complex cusp shift is holomorphic; neither the real nor imaginary
part of `r` is restricted. -/
theorem mdifferentiable_complexCuspShift (h : ℝ) (r : ℂ) :
    MDiff (complexCuspShift h r) := by
  intro τ
  apply DifferentiableAt.comp_mdifferentiableAt (g := Complex.exp)
    Complex.differentiableAt_exp
  have hinner : MDiffAt
      (fun τ : ℍ ↦ (2 * Real.pi * Complex.I * r) * (τ : ℂ) / h) τ :=
    (mdifferentiableAt_const.mul (mdifferentiable_coe τ)).mul mdifferentiableAt_const
  simpa [complexCuspShift, div_eq_mul_inv, mul_assoc] using hinner

private def complexCuspShiftOn (h : ℝ) (r z : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * r * z / h)

private theorem qParam_eq_exp (h : ℝ) (z : ℂ) :
    Function.Periodic.qParam h z =
      Complex.exp (2 * Real.pi * Complex.I * z / h) := rfl

private theorem hasDerivAt_complexCuspShiftOn (h : ℝ) (r z : ℂ) :
    HasDerivAt (complexCuspShiftOn h r)
      (complexCuspShiftOn h r z * (2 * Real.pi * Complex.I * r / h)) z := by
  have hlin : HasDerivAt (fun w : ℂ ↦ (2 * Real.pi * Complex.I * r) * w / h)
      (2 * Real.pi * Complex.I * r / h) z :=
    by simpa only [id_eq, mul_one] using
      ((hasDerivAt_id z).const_mul (2 * Real.pi * Complex.I * r)).div_const h
  have heq : complexCuspShiftOn h r =
      fun w : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I * r * w / h) := by
    rfl
  rw [heq]
  simpa only [Function.comp_def, mul_assoc] using
    (Complex.hasDerivAt_exp _).comp z hlin

private theorem hasDerivAt_qParam (h : ℝ) (z : ℂ) :
    HasDerivAt (Function.Periodic.qParam h)
      (Function.Periodic.qParam h z * (2 * Real.pi * Complex.I / h)) z := by
  have hlin : HasDerivAt (fun w : ℂ ↦ (2 * Real.pi * Complex.I) * w / h)
      (2 * Real.pi * Complex.I / h) z :=
    by simpa only [id_eq, mul_one] using
      ((hasDerivAt_id z).const_mul (2 * Real.pi * Complex.I)).div_const h
  have heq : Function.Periodic.qParam h =
      fun w : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I * w / h) := by
    funext w
    exact qParam_eq_exp h w
  rw [heq]
  simpa only [Function.comp_def, mul_assoc] using
    (Complex.hasDerivAt_exp _).comp z hlin

private theorem mdifferentiableAt_qParam_comp (h : ℝ) (H : ℂ → ℂ) (τ : ℍ)
    (hH : DifferentiableAt ℂ H (Function.Periodic.qParam h τ)) :
    MDiffAt (fun z : ℍ ↦ H (Function.Periodic.qParam h z)) τ := by
  apply DifferentiableAt.comp_mdifferentiableAt
    (f := fun z : ℍ ↦ Function.Periodic.qParam h z) (x := τ) hH
  exact (Function.Periodic.differentiable_qParam.mdifferentiable.comp
    mdifferentiable_coe) τ

/-- Local holomorphy of the actual shifted model only needs `H` to be
holomorphic at the cusp parameter under consideration. -/
theorem mdifferentiableAt_shiftedCuspModel (h : ℝ) (r : ℂ)
    (P : LaurentPolynomial ℂ) (H : ℂ → ℂ) (τ : ℍ)
    (hH : DifferentiableAt ℂ H (Function.Periodic.qParam h τ)) :
    MDiffAt (shiftedCuspModel h r P H) τ := by
  exact (mdifferentiable_complexCuspShift h r τ).mul
    ((mdifferentiable_evalLaurentAtQ h P τ).add
      (mdifferentiableAt_qParam_comp h H τ hH))

private theorem shiftedCuspModel_sub (h : ℝ) (r : ℂ)
    (P : LaurentPolynomial ℂ) (H : ℂ → ℂ) (N : ℕ) :
    shiftedCuspModel h r P H -
        shiftedCuspModel h r P (taylorPartialSum H N) =
      fun τ ↦ complexCuspShift h r τ *
        taylorRemainder H N (Function.Periodic.qParam h τ) := by
  ext τ
  simp only [shiftedCuspModel, Pi.sub_apply, taylorRemainder]
  ring

/-- Exact Serre-derivative identity for the actual remainder.  The same
Laurent polynomial occurs on both sides and cancels before any estimate; `E2`
is still evaluated exactly in both Serre derivatives. -/
theorem serreDerivative_shiftedCuspModel_sub (h : ℝ) (r : ℂ) (k : ℤ)
    (P : LaurentPolynomial ℂ) (H : ℂ → ℂ) (N : ℕ) (τ : ℍ)
    (hH : DifferentiableAt ℂ H (Function.Periodic.qParam h τ)) :
    Derivative.serreDerivative (k : ℂ) (shiftedCuspModel h r P H) τ -
        Derivative.serreDerivative (k : ℂ)
          (shiftedCuspModel h r P (taylorPartialSum H N)) τ =
      complexCuspShift h r τ *
        (((r / h) - (k : ℂ) * 12⁻¹ * EisensteinSeries.E2 τ) *
          taylorRemainder H N (Function.Periodic.qParam h τ) +
        (Function.Periodic.qParam h τ / h) *
          deriv (taylorRemainder H N) (Function.Periodic.qParam h τ)) := by
  let q := Function.Periodic.qParam h (τ : ℂ)
  let rem := taylorRemainder H N
  have hrem : DifferentiableAt ℂ rem q := by
    exact hH.sub (differentiable_taylorPartialSum H N q)
  have hf := mdifferentiableAt_shiftedCuspModel h r P H τ hH
  have hfN := mdifferentiableAt_shiftedCuspModel h r P (taylorPartialSum H N) τ
    (differentiable_taylorPartialSum H N q)
  have hremcomp : HasDerivAt
      (rem ∘ Function.Periodic.qParam h)
      (deriv rem q * (q * (2 * Real.pi * Complex.I / h))) (τ : ℂ) := by
    simpa only [q] using
      hrem.hasDerivAt.comp (τ : ℂ) (hasDerivAt_qParam h τ)
  have hprod : HasDerivAt
      (fun z : ℂ ↦ complexCuspShiftOn h r z *
        (rem ∘ Function.Periodic.qParam h) z)
      ((complexCuspShiftOn h r (τ : ℂ) * (2 * Real.pi * Complex.I * r / h)) * rem q +
        complexCuspShiftOn h r (τ : ℂ) *
          (deriv rem q * (q * (2 * Real.pi * Complex.I / h)))) (τ : ℂ) := by
    exact (hasDerivAt_complexCuspShiftOn h r τ).fun_mul hremcomp
  have hevent :
      ((shiftedCuspModel h r P H -
        shiftedCuspModel h r P (taylorPartialSum H N)) ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)]
        fun z : ℂ ↦ complexCuspShiftOn h r z *
          (rem ∘ Function.Periodic.qParam h) z := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    rw [Function.comp_apply, Pi.sub_apply, ofComplex_apply_of_im_pos hz]
    have hzval : shiftedCuspModel h r P H ⟨z, hz⟩ -
        shiftedCuspModel h r P (taylorPartialSum H N) ⟨z, hz⟩ =
          complexCuspShift h r ⟨z, hz⟩ *
            taylorRemainder H N (Function.Periodic.qParam h z) := by
      simpa only [Pi.sub_apply] using
        congrFun (shiftedCuspModel_sub h r P H N) ⟨z, hz⟩
    rw [hzval]
    change complexCuspShift h r ⟨z, hz⟩ *
        taylorRemainder H N (Function.Periodic.qParam h z) =
      complexCuspShiftOn h r z * rem (Function.Periodic.qParam h z)
    rfl
  have hderiv :
      deriv (((shiftedCuspModel h r P H -
        shiftedCuspModel h r P (taylorPartialSum H N)) ∘ ofComplex)) (τ : ℂ) =
        (complexCuspShiftOn h r (τ : ℂ) * (2 * Real.pi * Complex.I * r / h)) * rem q +
          complexCuspShiftOn h r (τ : ℂ) *
            (deriv rem q * (q * (2 * Real.pi * Complex.I / h))) :=
    (hprod.congr_of_eventuallyEq hevent).deriv
  have hD : Derivative.normalizedDerivOfComplex (shiftedCuspModel h r P H) τ -
        Derivative.normalizedDerivOfComplex
          (shiftedCuspModel h r P (taylorPartialSum H N)) τ =
      complexCuspShift h r τ *
        ((r / h) * taylorRemainder H N (Function.Periodic.qParam h τ) +
          (Function.Periodic.qParam h τ / h) *
            deriv (taylorRemainder H N) (Function.Periodic.qParam h τ)) := by
    rw [Derivative.normalizedDerivOfComplex, Derivative.normalizedDerivOfComplex,
      ← mul_sub, ← deriv_sub (UpperHalfPlane.mdifferentiableAt_iff.mp hf)
        (UpperHalfPlane.mdifferentiableAt_iff.mp hfN)]
    have hfunsub :
        shiftedCuspModel h r P H ∘ ofComplex -
            shiftedCuspModel h r P (taylorPartialSum H N) ∘ ofComplex =
          (shiftedCuspModel h r P H -
            shiftedCuspModel h r P (taylorPartialSum H N)) ∘ ofComplex := rfl
    rw [hfunsub, hderiv]
    dsimp only [q, rem, complexCuspShiftOn, complexCuspShift]
    field_simp [Real.pi_ne_zero]
  have hval := congrFun (shiftedCuspModel_sub h r P H N) τ
  have hval' : shiftedCuspModel h r P H τ -
      shiftedCuspModel h r P (taylorPartialSum H N) τ =
        complexCuspShift h r τ *
          taylorRemainder H N (Function.Periodic.qParam h τ) := by
    simpa only [Pi.sub_apply] using hval
  rw [Derivative.serreDerivative_apply, Derivative.serreDerivative_apply]
  calc
    _ = (Derivative.normalizedDerivOfComplex (shiftedCuspModel h r P H) τ -
          Derivative.normalizedDerivOfComplex
            (shiftedCuspModel h r P (taylorPartialSum H N)) τ) -
        (k : ℂ) * 12⁻¹ * EisensteinSeries.E2 τ *
          (shiftedCuspModel h r P H τ -
            shiftedCuspModel h r P (taylorPartialSum H N) τ) := by ring
    _ = complexCuspShift h r τ *
          ((r / h) * taylorRemainder H N (Function.Periodic.qParam h τ) +
            (Function.Periodic.qParam h τ / h) *
              deriv (taylorRemainder H N) (Function.Periodic.qParam h τ)) -
        (k : ℂ) * 12⁻¹ * EisensteinSeries.E2 τ *
          (complexCuspShift h r τ *
            taylorRemainder H N (Function.Periodic.qParam h τ)) := by rw [hD, hval']
    _ = _ := by ring

/-- The required Taylor value-tail estimate, proved here from pinned Mathlib.
This helper retains the empty partial sum and zero-radius cases. -/
private theorem norm_sub_taylor_partialSum_le (H : ℂ → ℂ) (ρ M r : ℝ)
    (hH : DiffContOnCl ℂ H (Metric.ball (0 : ℂ) ρ))
    (hM : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, ‖H z‖ ≤ M)
    (hrρ : r < ρ) (N : ℕ) (q : ℂ) (hq : ‖q‖ ≤ r) :
    ‖H q - ∑ n ∈ Finset.range N,
      (iteratedDeriv n H 0 / (n.factorial : ℂ)) * q ^ n‖ ≤
      M * (r / ρ) ^ N / (1 - r / ρ) := by
  have hr : 0 ≤ r := (norm_nonneg q).trans hq
  have hρ : 0 < ρ := hr.trans_lt hrρ
  have hM0 : 0 ≤ M := by
    refine (norm_nonneg (H (ρ : ℂ))).trans (hM (ρ : ℂ) ?_)
    rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
  let a : ℕ → ℂ := fun n ↦
    (iteratedDeriv n H 0 / (n.factorial : ℂ)) * q ^ n
  have hqρ : ‖q‖ < ρ := hq.trans_lt hrρ
  have hqball : q ∈ Metric.ball (0 : ℂ) ρ := by
    exact mem_ball_zero_iff.mpr hqρ
  have hseries : HasSum a (H q) := by
    have hs := Complex.hasSum_taylorSeries_on_ball hH.differentiableOn hqball
    simpa [a, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hs
  have htail : HasSum (fun n ↦ a (n + N))
      (H q - ∑ n ∈ Finset.range N, a n) :=
    (hasSum_nat_add_iff' N).2 hseries
  have ht0 : 0 ≤ r / ρ := div_nonneg hr hρ.le
  have ht1 : r / ρ < 1 := (div_lt_one hρ).2 hrρ
  have hgeom : HasSum (fun n : ℕ ↦ M * (r / ρ) ^ N * (r / ρ) ^ n)
      (M * (r / ρ) ^ N / (1 - r / ρ)) := by
    simpa [div_eq_mul_inv, mul_assoc] using
      (hasSum_geometric_of_lt_one ht0 ht1).mul_left (M * (r / ρ) ^ N)
  have hterm (k : ℕ) : ‖a k‖ ≤ M * (r / ρ) ^ k := by
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      k hρ hH hM
    have _hkfac : 0 < (k.factorial : ℝ) := by positivity
    calc
      ‖a k‖ = ‖iteratedDeriv k H 0‖ / k.factorial * ‖q‖ ^ k := by
        simp [a]
      _ ≤ (k.factorial * M / ρ ^ k) / k.factorial * r ^ k := by
        gcongr
      _ = M * (r / ρ) ^ k := by
        rw [div_pow]
        field_simp [hρ.ne']
  have htail_bound : ‖H q - ∑ n ∈ Finset.range N, a n‖ ≤
      M * (r / ρ) ^ N / (1 - r / ρ) := by
    apply htail.norm_le_of_bounded hgeom
    intro n
    simpa [pow_add, mul_assoc, mul_left_comm, mul_comm] using hterm (n + N)
  simpa [a] using htail_bound

/-- The value estimate for the actual Taylor remainder. -/
theorem norm_taylorRemainder_le (H : ℂ → ℂ) (ρ M R : ℝ)
    (hH : DiffContOnCl ℂ H (Metric.ball (0 : ℂ) ρ))
    (hM : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, ‖H z‖ ≤ M)
    (hRρ : R < ρ) (N : ℕ) (q : ℂ) (hq : ‖q‖ ≤ R) :
    ‖taylorRemainder H N q‖ ≤ M * (R / ρ) ^ N / (1 - R / ρ) := by
  simpa [taylorRemainder, taylorPartialSum] using
    norm_sub_taylor_partialSum_le
      H ρ M R hH hM hRρ N q hq

/-- Cauchy's estimate for the derivative of the actual Taylor remainder.  The
larger radius `R'` is used on a sphere of radius `R' - R` around `q`. -/
theorem norm_deriv_taylorRemainder_le (H : ℂ → ℂ) (ρ M R R' : ℝ)
    (hH : DiffContOnCl ℂ H (Metric.ball (0 : ℂ) ρ))
    (hM : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, ‖H z‖ ≤ M)
    (hRR' : R < R') (hR'ρ : R' < ρ) (N : ℕ) (q : ℂ) (hq : ‖q‖ ≤ R) :
    ‖deriv (taylorRemainder H N) q‖ ≤
      M * (R' / ρ) ^ N / ((R' - R) * (1 - R' / ρ)) := by
  have hδ : 0 < R' - R := sub_pos.mpr hRR'
  have hsub : Metric.ball q (R' - R) ⊆ Metric.ball (0 : ℂ) ρ := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right]
    have hzq : ‖z - q‖ < R' - R := by
      simpa [dist_eq_norm] using hz
    calc
      ‖z‖ ≤ ‖z - q‖ + ‖q‖ := by
        simpa only [sub_add_cancel] using norm_add_le (z - q) q
      _ < (R' - R) + R := add_lt_add_of_lt_of_le hzq hq
      _ = R' := sub_add_cancel R' R
      _ < ρ := hR'ρ
  have htail : DiffContOnCl ℂ (taylorRemainder H N) (Metric.ball q (R' - R)) := by
    exact (hH.sub (differentiable_taylorPartialSum H N).diffContOnCl).mono hsub
  have hsphere (z : ℂ) (hz : z ∈ Metric.sphere q (R' - R)) : ‖z‖ ≤ R' := by
    have hzq : ‖z - q‖ = R' - R := by
      simpa [Metric.mem_sphere, dist_eq_norm] using hz
    calc
      ‖z‖ ≤ ‖z - q‖ + ‖q‖ := by
        simpa only [sub_add_cancel] using norm_add_le (z - q) q
      _ ≤ (R' - R) + R := add_le_add (le_of_eq hzq) hq
      _ = R' := sub_add_cancel R' R
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ htail
    (fun z hz ↦ norm_taylorRemainder_le H ρ M R' hH hM hR'ρ N z (hsphere z hz))
  calc
    ‖deriv (taylorRemainder H N) q‖ ≤
        (M * (R' / ρ) ^ N / (1 - R' / ρ)) / (R' - R) := hcauchy
    _ = M * (R' / ρ) ^ N / ((R' - R) * (1 - R' / ρ)) := by
      rw [div_div]
      congr 1
      ring

private theorem mul_le_max_mul_endpoints {a lo hi x : ℝ}
    (hlo : lo ≤ x) (hhi : x ≤ hi) :
    a * x ≤ max (a * lo) (a * hi) := by
  by_cases ha : 0 ≤ a
  · exact (mul_le_mul_of_nonneg_left hhi ha).trans (le_max_right _ _)
  · have ha' : a ≤ 0 := le_of_not_ge ha
    exact (mul_le_mul_of_nonpos_left hlo ha').trans (le_max_left _ _)

/-- The absolute value of a genuinely complex cusp shift on a rectangular
strip.  Both `re r` and `im r` contribute; no unitarity assumption is made. -/
theorem norm_complexCuspShift_le (h y₀ y₁ : ℝ) (r : ℂ) (τ : ℍ)
    (hh : 0 < h) (hx₀ : 0 ≤ τ.re) (hxh : τ.re ≤ h)
    (hy₀ : y₀ ≤ τ.im) (hy₁ : τ.im ≤ y₁) :
    ‖complexCuspShift h r τ‖ ≤
      Real.exp
        (max (-2 * Real.pi * r.re * y₀ / h) (-2 * Real.pi * r.re * y₁ / h) +
          max 0 (-2 * Real.pi * r.im)) := by
  have hy := mul_le_max_mul_endpoints
    (a := -2 * Real.pi * r.re / h) hy₀ hy₁
  have hx := mul_le_max_mul_endpoints
    (a := -2 * Real.pi * r.im / h) (lo := 0) (hi := h) hx₀ hxh
  rw [complexCuspShift, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  calc
    (2 * Real.pi * Complex.I * r * (τ : ℂ) / h).re =
        (-2 * Real.pi * r.re / h) * τ.im +
          (-2 * Real.pi * r.im / h) * τ.re := by
      simp only [Complex.div_ofReal_re, Complex.mul_re, Complex.mul_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
        mul_one, add_zero, sub_zero, sub_self, zero_sub, neg_mul,
        UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
      ring
    _ ≤ max ((-2 * Real.pi * r.re / h) * y₀)
          ((-2 * Real.pi * r.re / h) * y₁) +
        max ((-2 * Real.pi * r.im / h) * 0)
          ((-2 * Real.pi * r.im / h) * h) := add_le_add hy hx
    _ = max (-2 * Real.pi * r.re * y₀ / h)
          (-2 * Real.pi * r.re * y₁ / h) +
        max 0 (-2 * Real.pi * r.im) := by
      field_simp [hh.ne']
      ring_nf

/-- The cusp parameter is bounded by its value at the bottom of the strip. -/
theorem norm_qParam_le (h y₀ : ℝ) (τ : ℍ) (hh : 0 < h)
    (hy₀ : y₀ ≤ τ.im) :
    ‖Function.Periodic.qParam h τ‖ ≤
      Real.exp (-2 * Real.pi * y₀ / h) := by
  rw [Function.Periodic.norm_qParam]
  apply Real.exp_le_exp.mpr
  apply (div_le_div_iff_of_pos_right hh).2
  have hcoeff : -2 * Real.pi ≤ 0 := by nlinarith [Real.pi_pos]
  exact mul_le_mul_of_nonpos_left hy₀ hcoeff

private theorem norm_serreCoefficient_le (h Bₑ : ℝ) (r : ℂ) (k : ℤ)
    (τ : ℍ) (hh : 0 < h) (hE₂ : ‖EisensteinSeries.E2 τ‖ ≤ Bₑ) :
    ‖r / h - (k : ℂ) * 12⁻¹ * EisensteinSeries.E2 τ‖ ≤
      ‖r‖ / h + |(k : ℝ)| * Bₑ / 12 := by
  calc
    _ ≤ ‖r / h‖ + ‖(k : ℂ) * 12⁻¹ * EisensteinSeries.E2 τ‖ :=
      norm_sub_le _ _
    _ = ‖r‖ / h + |(k : ℝ)| * ‖EisensteinSeries.E2 τ‖ / 12 := by
      simp only [norm_div, norm_mul, norm_inv, Complex.norm_intCast,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hh]
      ring
    _ ≤ ‖r‖ / h + |(k : ℝ)| * Bₑ / 12 := by gcongr

/-- Certified Serre-derivative tail bound for a shifted cusp expansion with a
finite Laurent principal part.  The principal part is retained exactly and
cancels; only the Taylor remainder of `H` is estimated. -/
theorem norm_serreDerivative_shiftedCuspModel_sub_le
    (h y₀ y₁ ρ M R' Bₑ : ℝ) (r : ℂ) (k : ℤ)
    (P : LaurentPolynomial ℂ) (H : ℂ → ℂ) (N : ℕ) (τ : ℍ)
    (hh : 0 < h) (hx₀ : 0 ≤ τ.re) (hxh : τ.re ≤ h)
    (hy₀ : y₀ ≤ τ.im) (hy₁ : τ.im ≤ y₁)
    (hRR' : Real.exp (-2 * Real.pi * y₀ / h) < R') (hR'ρ : R' < ρ)
    (hH : DiffContOnCl ℂ H (Metric.ball (0 : ℂ) ρ))
    (hM : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, ‖H z‖ ≤ M)
    (hE₂ : ‖EisensteinSeries.E2 τ‖ ≤ Bₑ) :
    ‖Derivative.serreDerivative (k : ℂ) (shiftedCuspModel h r P H) τ -
        Derivative.serreDerivative (k : ℂ)
          (shiftedCuspModel h r P (taylorPartialSum H N)) τ‖ ≤
      Real.exp
          (max (-2 * Real.pi * r.re * y₀ / h) (-2 * Real.pi * r.re * y₁ / h) +
            max 0 (-2 * Real.pi * r.im)) *
        (((‖r‖ / h + |(k : ℝ)| * Bₑ / 12) * M *
              (Real.exp (-2 * Real.pi * y₀ / h) / ρ) ^ N /
                (1 - Real.exp (-2 * Real.pi * y₀ / h) / ρ)) +
          (Real.exp (-2 * Real.pi * y₀ / h) / h) * M * (R' / ρ) ^ N /
            ((R' - Real.exp (-2 * Real.pi * y₀ / h)) * (1 - R' / ρ))) := by
  let R := Real.exp (-2 * Real.pi * y₀ / h)
  let q := Function.Periodic.qParam h (τ : ℂ)
  have hq : ‖q‖ ≤ R := norm_qParam_le h y₀ τ hh hy₀
  have hRρ : R < ρ := hRR'.trans hR'ρ
  have hqρ : ‖q‖ < ρ := hq.trans_lt hRρ
  have hHq : DifferentiableAt ℂ H q := by
    exact hH.differentiableAt Metric.isOpen_ball
      (mem_ball_zero_iff.mpr hqρ)
  have hrem := norm_taylorRemainder_le H ρ M R hH hM hRρ N q hq
  have hderiv := norm_deriv_taylorRemainder_le H ρ M R R' hH hM
    hRR' hR'ρ N q hq
  have hcoeff := norm_serreCoefficient_le h Bₑ r k τ hh hE₂
  have hshift := norm_complexCuspShift_le h y₀ y₁ r τ hh hx₀ hxh hy₀ hy₁
  have hBₑ : 0 ≤ Bₑ := (norm_nonneg (EisensteinSeries.E2 τ)).trans hE₂
  have hA : 0 ≤ ‖r‖ / h + |(k : ℝ)| * Bₑ / 12 := by positivity
  have hqdiv : ‖q / h‖ ≤ R / h := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
    exact (div_le_div_iff_of_pos_right hh).2 hq
  have hRdiv : 0 ≤ R / h := by positivity
  have hinside :
      ‖((r / h) - (k : ℂ) * 12⁻¹ * EisensteinSeries.E2 τ) *
            taylorRemainder H N q +
          (q / h) * deriv (taylorRemainder H N) q‖ ≤
        ((‖r‖ / h + |(k : ℝ)| * Bₑ / 12) * M * (R / ρ) ^ N /
            (1 - R / ρ)) +
          (R / h) * M * (R' / ρ) ^ N /
            ((R' - R) * (1 - R' / ρ)) := by
    calc
      _ ≤ ‖(r / h - (k : ℂ) * 12⁻¹ * EisensteinSeries.E2 τ) *
              taylorRemainder H N q‖ +
            ‖(q / h) * deriv (taylorRemainder H N) q‖ := norm_add_le _ _
      _ = ‖r / h - (k : ℂ) * 12⁻¹ * EisensteinSeries.E2 τ‖ *
              ‖taylorRemainder H N q‖ +
            ‖q / h‖ * ‖deriv (taylorRemainder H N) q‖ := by
        rw [norm_mul, norm_mul]
      _ ≤ (‖r‖ / h + |(k : ℝ)| * Bₑ / 12) *
              (M * (R / ρ) ^ N / (1 - R / ρ)) +
            (R / h) *
              (M * (R' / ρ) ^ N / ((R' - R) * (1 - R' / ρ))) := by
        exact add_le_add
          (mul_le_mul hcoeff hrem (norm_nonneg _) hA)
          (mul_le_mul hqdiv hderiv (norm_nonneg _) hRdiv)
      _ = _ := by ring
  rw [serreDerivative_shiftedCuspModel_sub h r k P H N τ hHq]
  rw [norm_mul]
  exact mul_le_mul hshift hinside (norm_nonneg _)
    (Real.exp_pos _).le

end

end TauCetiRoadmap.ModularCovariantDifferentialEquations
