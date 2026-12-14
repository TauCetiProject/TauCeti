/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.NumberTheory.ModularForms.Cusps
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.LinearAlgebra.End.FiniteOrder
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent

/-!
# Reindexing fractional cusp coefficients at a supplied kernel width

This file converts one eigencomponent at width `w` to scalar Laurent coefficients at an
independently supplied width `t * w`.  It does not infer a congruence kernel or a smallest cusp
width from finite order of the translation operator.
-/

open scoped UpperHalfPlane LaurentSeries

namespace TauCeti.VvmfKernelWidthResidueReindexing

public section

/-- The scalar Laurent series at the enlarged width: substitute `X ^ t` and then shift by the
integer `z = t * r`. -/
noncomputable def kernelWidthSeries (t : ℕ+) (z : ℤ) (a : LaurentSeries ℂ) : LaurentSeries ℂ :=
  HahnSeries.single z 1 * LaurentSeries.expand ℂ t a

/-- Exact coefficient conversion.  Unsupported residue classes are zero, while supported
indices retain the coefficient at `(ell - z) / t`, including negative and zero indices. -/
theorem coeff_kernelWidthSeries (t : ℕ+) (z ell : ℤ) (a : LaurentSeries ℂ) :
    (kernelWidthSeries t z a).coeff ell =
      if (t : ℤ) ∣ ell - z then a.coeff ((ell - z) / t) else 0 := by
  rw [kernelWidthSeries, HahnSeries.coeff_single_mul, one_mul]
  split_ifs with h
  · obtain ⟨n, hn⟩ := h
    rw [hn, Int.mul_ediv_cancel_left _ (by exact_mod_cast t.ne_zero)]
    simp
  · exact LaurentSeries.coeff_expand_of_not_dvd t a h

/-- A supported scalar coefficient is exactly the original coefficient. -/
theorem coeff_kernelWidthSeries_mul_add (t : ℕ+) (z n : ℤ) (a : LaurentSeries ℂ) :
    (kernelWidthSeries t z a).coeff ((t : ℤ) * n + z) = a.coeff n := by
  rw [coeff_kernelWidthSeries, ite_eq_left ⟨n, by ring⟩]
  congr 1
  rw [show (t : ℤ) * n + z - z = (t : ℤ) * n by ring,
    Int.mul_ediv_cancel_left _ (by exact_mod_cast t.ne_zero)]

/-- Reindexing transports the Laurent lower bound from `a.order` to `t * a.order + z`. -/
theorem coeff_kernelWidthSeries_eq_zero_of_lt (t : ℕ+) (z ell : ℤ) (a : LaurentSeries ℂ)
    (hell : ell < (t : ℤ) * a.order + z) :
    (kernelWidthSeries t z a).coeff ell = 0 := by
  rw [coeff_kernelWidthSeries]
  split_ifs with hdiv
  · obtain ⟨n, hn⟩ := hdiv
    rw [hn, Int.mul_ediv_cancel_left _ (by exact_mod_cast t.ne_zero)]
    apply HahnSeries.coeff_eq_zero_of_lt_order
    have ht : (0 : ℤ) < t := by exact_mod_cast t.pos
    have hmul : (t : ℤ) * n < (t : ℤ) * a.order := by omega
    exact (Int.mul_lt_mul_left ht).mp hmul
  · rfl

/-- The exponential condition forced by a finite-order translation eigenvalue makes `t * r`
an integer. -/
theorem exists_integer_shift_of_exp_eq_one (t : ℕ+) (r : ℝ)
    (h : Complex.exp (2 * Real.pi * Complex.I * ((t : ℝ) * r)) = 1) :
    ∃ z : ℤ, (t : ℝ) * r = z := by
  obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨z, ?_⟩
  have hfac : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hc : (t : ℂ) * (r : ℂ) = (z : ℂ) := by
    apply mul_left_cancel₀ hfac
    calc
      2 * (Real.pi : ℂ) * Complex.I * ((t : ℂ) * (r : ℂ)) =
          (z : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hz
      _ = 2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) := by ring
  exact_mod_cast hc

/-- Raising the normalized shift exponential to the supplied positive order produces the exact
integer lift used by `kernelWidthSeries`. -/
theorem exists_integer_shift_of_exp_pow_eq_one (t : ℕ+) (r : ℝ)
    (h : Complex.exp (2 * Real.pi * Complex.I * r) ^ (t : ℕ) = 1) :
    ∃ z : ℤ, (t : ℝ) * r = z := by
  apply exists_integer_shift_of_exp_eq_one t r
  have h' : Complex.exp ((t : ℂ) * (2 * Real.pi * Complex.I * r)) = 1 := by
    rwa [Complex.exp_natCast_mul]
  convert h' using 1
  push_cast
  ring_nf

/-- For the normalized representative `0 ≤ r < 1`, the integral lift lies in the canonical
residue interval `0 ≤ z < t`. -/
theorem exists_normalized_integer_shift_of_exp_pow_eq_one (t : ℕ+) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h : Complex.exp (2 * Real.pi * Complex.I * r) ^ (t : ℕ) = 1) :
    ∃ z : ℤ, (t : ℝ) * r = z ∧ 0 ≤ z ∧ z < t := by
  obtain ⟨z, hz⟩ := exists_integer_shift_of_exp_pow_eq_one t r h
  refine ⟨z, hz, ?_, ?_⟩
  · have hz0 : (0 : ℝ) ≤ z := by
      rw [← hz]
      exact mul_nonneg (by positivity) hr0
    exact_mod_cast hz0
  · have hzlt : (z : ℝ) < t := by
      rw [← hz]
      nlinarith [show (0 : ℝ) < t by positivity]
    exact_mod_cast hzlt

/-- A genuine translation eigenvector for an operator satisfying `M ^ t = 1` has an integral
shift after passage to the independently supplied width `t`.  Semisimplicity is not needed on a
single eigencomponent. -/
theorem exists_integer_shift_of_translation_eigenvector {V : Type*} [AddCommGroup V] [Module ℂ V]
    (M : Module.End ℂ V) (t : ℕ+) (r : ℝ) (v : V)
    (hv : M.HasEigenvector (Complex.exp (2 * Real.pi * Complex.I * r)) v)
    (hMt : M ^ (t : ℕ) = 1) :
    ∃ z : ℤ, (t : ℝ) * r = z := by
  apply exists_integer_shift_of_exp_pow_eq_one t r
  exact Module.End.pow_eq_one_of_hasEigenvalue hMt
    (Module.End.hasEigenvalue_of_hasEigenvector hv)

/-- The reindexing loses no coefficient information: coefficients in the supported residue class
recover every coefficient of the original Laurent series. -/
theorem kernelWidthSeries_injective (t : ℕ+) (z : ℤ) :
    Function.Injective (kernelWidthSeries t z) := by
  intro a b hab
  ext n
  have h := congrArg (fun s : LaurentSeries ℂ ↦ s.coeff ((t : ℤ) * n + z)) hab
  simpa only [coeff_kernelWidthSeries_mul_add] using h

/-- Analytic realization of the reindexing.  The native period-change theorem supplies
`expand`; multiplication by the integral power of the enlarged local parameter supplies the
residue shift. -/
theorem laurentQExpansion_qParam_zpow_mul_pnat_mul {w : ℝ} (hw : 0 < w)
    {g : ℍ → ℂ} (hgper : Function.Periodic (g ∘ UpperHalfPlane.ofComplex) w)
    (hg : MeromorphicAt (UpperHalfPlane.cuspFunction w g) 0) (t : ℕ+) (z : ℤ) :
    UpperHalfPlane.laurentQExpansion ((t : ℕ) * w)
        (fun τ ↦ Function.Periodic.qParam ((t : ℕ) * w) τ ^ z * g τ) =
      kernelWidthSeries t z (UpperHalfPlane.laurentQExpansion w g) := by
  have htw : 0 < (t : ℕ) * w := mul_pos (by exact_mod_cast t.pos) hw
  have hq := UpperHalfPlane.analyticAt_cuspFunction_qParam ((t : ℕ) * w)
  have hg' := UpperHalfPlane.meromorphicAt_cuspFunction_pnat_mul hw hgper hg t
  change UpperHalfPlane.laurentQExpansion ((t : ℕ) * w)
      (((fun τ : ℍ ↦ Function.Periodic.qParam ((t : ℕ) * w) τ) ^ z) * g) = _
  rw [UpperHalfPlane.laurentQExpansion_mul
      (UpperHalfPlane.meromorphicAt_cuspFunction_zpow hq.meromorphicAt z) hg',
    UpperHalfPlane.laurentQExpansion_zpow hq.meromorphicAt,
    UpperHalfPlane.laurentQExpansion_of_analyticAt hq,
    UpperHalfPlane.qExpansion_qParam htw,
    UpperHalfPlane.laurentQExpansion_pnat_mul hgper hg]
  rw [HahnSeries.ofPowerSeries_X, kernelWidthSeries]
  exact congrArg (fun x : LaurentSeries ℂ ↦
    x * LaurentSeries.expand ℂ t (UpperHalfPlane.laurentQExpansion w g))
      (RatFunc.single_zpow (F := ℂ) z).symm

/-- A fixed invertible change of basis mixes scalar Laurent series by a finite coordinate sum. -/
noncomputable def mixSeries {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : GL ι ℂ) (a : ι → LaurentSeries ℂ) (i : ι) : LaurentSeries ℂ :=
  ∑ j, (P : Matrix ι ι ℂ) i j • a j

/-- Coefficients commute with the finite coordinate mixing, before any scalar comparison. -/
theorem coeff_mixSeries {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : GL ι ℂ) (a : ι → LaurentSeries ℂ) (i : ι) (ell : ℤ) :
    (mixSeries P a i).coeff ell = ∑ j, (P : Matrix ι ι ℂ) i j * (a j).coeff ell := by
  simp [mixSeries]

end

end TauCeti.VvmfKernelWidthResidueReindexing
