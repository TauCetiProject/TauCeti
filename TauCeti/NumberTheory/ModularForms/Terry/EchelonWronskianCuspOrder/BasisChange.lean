/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin Cheng Guu
-/
module

public import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
public import TauCeti.NumberTheory.ModularForms.Terry.EchelonWronskianCuspOrder.NormalConvergence

/-!
# Recovering the original Wronskian after echelon row reduction

A constant row change multiplies the Laurent-series determinant by its ordinary determinant.
This file records the exact order invariance and the division of the leading coefficient needed
to return from an echelon basis to the originally supplied component functions.
-/

public noncomputable section

namespace TauCeti.EchelonWronskian

/-- The complete exact-order statement transported from an echelon basis back to the original
rows.  In particular, nonvanishing of the original determinant is a consequence of the Serre
Vandermonde calculation and invertibility of the row change. -/
theorem exact_original_of_echelon_serreLeading {n : ℕ} (nu : Fin n → ℤ)
    (B : Matrix (Fin n) (Fin n) (PowerSeries ℂ))
    (A : Matrix (Fin n) (Fin n) (LaurentSeries ℂ))
    (U : Matrix (Fin n) (Fin n) ℂ) (width weight : ℂ) (alpha c : Fin n → ℂ)
    (hrow : shiftedLaurentMatrix nu B = HahnSeries.C.mapMatrix U * A)
    (hleading : ∀ i j, (B i j).constantCoeff =
      c i * (serreLeadingPolynomial weight j).eval (alpha i / width))
    (hU : U.det ≠ 0) (hwidth : width ≠ 0) (halpha : Function.Injective alpha)
    (hc : ∀ i, c i ≠ 0) :
    A.det.order = ∑ i, nu i ∧
      A.det.coeff (∑ i, nu i) = U.det⁻¹ *
        (width⁻¹ ^ n.choose 2 * (∏ i, c i) *
          ∏ i, ∏ j ∈ Finset.Ioi i, (alpha j - alpha i)) := by
  have hexact := exact_det_shiftedLaurentMatrix_of_serreLeading
    nu B width weight alpha c hleading hwidth halpha hc
  have hlead : width⁻¹ ^ n.choose 2 * (∏ i, c i) *
      ∏ i, ∏ j ∈ Finset.Ioi i, (alpha j - alpha i) ≠ 0 := by
    have hs := det_serreLeadingMatrix_ne_zero n (width := width) (weight := weight)
      (alpha := alpha) (c := c) hwidth halpha hc
    rw [det_serreLeadingMatrix_exact] at hs
    exact hs
  have hechelon : (shiftedLaurentMatrix nu B).det ≠ 0 :=
    HahnSeries.ne_zero_of_coeff_ne_zero (hexact.2.symm ▸ hlead)
  have hA : A.det ≠ 0 := by
    intro hzero
    apply hechelon
    rw [hrow, Matrix.det_mul, ← RingHom.map_det, hzero, mul_zero]
  constructor
  · calc
      A.det.order = (HahnSeries.C.mapMatrix U * A).det.order := by
        rw [Matrix.det_mul, ← RingHom.map_det, HahnSeries.order_mul_of_ne_zero]
        · rw [HahnSeries.order_C, zero_add]
        · exact mul_ne_zero (by simpa using hU) (HahnSeries.leadingCoeff_ne_zero.mpr hA)
      _ = (shiftedLaurentMatrix nu B).det.order := by rw [hrow]
      _ = ∑ i, nu i := hexact.1
  · have hdet : (shiftedLaurentMatrix nu B).det = HahnSeries.C U.det * A.det := by
      rw [hrow, Matrix.det_mul, ← RingHom.map_det]
    have hcoeff := congrArg (fun W : LaurentSeries ℂ ↦ W.coeff (∑ i, nu i)) hdet
    rw [HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero] at hcoeff
    calc
      A.det.coeff (∑ i, nu i) = U.det⁻¹ * (U.det * A.det.coeff (∑ i, nu i)) := by
        field_simp
      _ = U.det⁻¹ * (shiftedLaurentMatrix nu B).det.coeff (∑ i, nu i) := by
        rw [← hcoeff]
      _ = U.det⁻¹ * (width⁻¹ ^ n.choose 2 * (∏ i, c i) *
          ∏ i, ∏ j ∈ Finset.Ioi i, (alpha j - alpha i)) := by rw [hexact.2]

/-- An actual nonzero function with both a multiplier law and its shifted-expansion translation
law identifies the multiplier.  A killing power therefore gives the required integral shifted
order; the exponential condition is derived rather than assumed in isolation. -/
theorem multiplier_killing_power_integral_of_actual_multiplier {X : Type*}
    (W : X → ℂ) (T : X → X) (mu shiftedOrder : ℂ) (t : ℕ)
    (hnonzero : ∃ x, W x ≠ 0)
    (hmult : ∀ x, W (T x) = mu * W x)
    (hshift : ∀ x, W (T x) =
      Complex.exp ((2 * Real.pi * Complex.I) * shiftedOrder) * W x)
    (hkill : mu ^ t = 1) :
    (t : ℂ) * shiftedOrder ∈ Set.range (fun r : ℤ => (r : ℂ)) := by
  obtain ⟨x, hx⟩ := hnonzero
  have hmu : mu = Complex.exp ((2 * Real.pi * Complex.I) * shiftedOrder) := by
    apply mul_right_cancel₀ hx
    exact (hmult x).symm.trans (hshift x)
  have hexp : Complex.exp ((2 * Real.pi * Complex.I) * (t : ℂ) * shiftedOrder) = 1 := by
    rw [← Complex.exp_two_pi_mul_I_mul_pow, ← hmu, hkill]
  have hexp' : Complex.exp ((2 * Real.pi * Complex.I) *
      ((t : ℂ) * shiftedOrder)) = 1 := by simpa [mul_assoc] using hexp
  obtain ⟨r, hr⟩ := Complex.exp_two_pi_mul_I_mul_eq_one_iff.mp hexp'
  exact ⟨r, hr.symm⟩

/-- The Laurent series of the `t`-th power of a shifted expansion once its total shifted
order has become integral. -/
def poweredShiftedLaurentSeries (m : ℤ) (P : PowerSeries ℂ) (t : ℕ) :
    LaurentSeries ℂ :=
  HahnSeries.single m 1 * HahnSeries.ofPowerSeries ℤ ℂ (P ^ t)

/-- Its exact order is the integral shifted order when the original residual series has
nonzero constant coefficient. -/
theorem order_poweredShiftedLaurentSeries (m : ℤ) (P : PowerSeries ℂ) (t : ℕ)
    (hP : P.constantCoeff ≠ 0) :
    (poweredShiftedLaurentSeries m P t).order = m := by
  rw [poweredShiftedLaurentSeries]
  exact order_single_mul_ofPowerSeries m (P ^ t) (by simpa using pow_ne_zero t hP)

/-- Separate period-one conclusion.  Period one is supplied as an actual translation law and
is not inferred from finite-index automorphy or from an exponential equation alone. -/
theorem period_one_shiftedOrder_integral_of_actual_period {X : Type*}
    (W : X → ℂ) (T : X → X) (shiftedOrder : ℂ)
    (hnonzero : ∃ x, W x ≠ 0)
    (hperiod : ∀ x, W (T x) = W x)
    (hshift : ∀ x, W (T x) =
      Complex.exp ((2 * Real.pi * Complex.I) * shiftedOrder) * W x) :
    shiftedOrder ∈ Set.range (fun r : ℤ => (r : ℂ)) := by
  obtain ⟨x, hx⟩ := hnonzero
  have hexp : Complex.exp ((2 * Real.pi * Complex.I) * shiftedOrder) = 1 := by
    apply mul_right_cancel₀ hx
    simpa using (hshift x).symm.trans (hperiod x)
  obtain ⟨r, hr⟩ := Complex.exp_two_pi_mul_I_mul_eq_one_iff.mp hexp
  exact ⟨r, hr.symm⟩

/-- Changing an integer lift and compensating the complex shift leaves the actual shifted order
unchanged. -/
theorem shiftedOrder_change_integerLift {n : ℕ} (nu d : Fin n → ℤ)
    (shift : Fin n → ℂ) (i : Fin n) :
    (((nu i + d i : ℤ) : ℂ) + (shift i - d i)) = (nu i : ℂ) + shift i := by
  push_cast
  ring

/-- Simultaneously changing all integer lifts leaves the total shifted order unchanged. -/
theorem sum_shiftedOrder_change_integerLift {n : ℕ} (nu d : Fin n → ℤ)
    (shift : Fin n → ℂ) :
    ∑ i, (((nu i + d i : ℤ) : ℂ) + (shift i - d i)) =
      ∑ i, ((nu i : ℂ) + shift i) := by
  apply Finset.sum_congr rfl
  intro i _
  exact shiftedOrder_change_integerLift nu d shift i

/-- Two valid echelon bases for the same original Laurent matrix give the same exact order and
the same determinant-corrected leading coefficient. -/
theorem exact_echelon_result_basis_independent {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (LaurentSeries ℂ))
    (nu mu : Fin n → ℤ)
    (B C : Matrix (Fin n) (Fin n) (PowerSeries ℂ))
    (U V : Matrix (Fin n) (Fin n) ℂ) (width weight : ℂ)
    (alpha beta c d : Fin n → ℂ)
    (hrowU : shiftedLaurentMatrix nu B = HahnSeries.C.mapMatrix U * A)
    (hrowV : shiftedLaurentMatrix mu C = HahnSeries.C.mapMatrix V * A)
    (hleadU : ∀ i j, (B i j).constantCoeff =
      c i * (serreLeadingPolynomial weight j).eval (alpha i / width))
    (hleadV : ∀ i j, (C i j).constantCoeff =
      d i * (serreLeadingPolynomial weight j).eval (beta i / width))
    (hU : U.det ≠ 0) (hV : V.det ≠ 0) (hwidth : width ≠ 0)
    (halpha : Function.Injective alpha) (hbeta : Function.Injective beta)
    (hc : ∀ i, c i ≠ 0) (hd : ∀ i, d i ≠ 0) :
    (∑ i, nu i) = ∑ i, mu i ∧
      U.det⁻¹ * (width⁻¹ ^ n.choose 2 * (∏ i, c i) *
        ∏ i, ∏ j ∈ Finset.Ioi i, (alpha j - alpha i)) =
      V.det⁻¹ * (width⁻¹ ^ n.choose 2 * (∏ i, d i) *
        ∏ i, ∏ j ∈ Finset.Ioi i, (beta j - beta i)) := by
  have hfirst := exact_original_of_echelon_serreLeading nu B A U width weight alpha c
    hrowU hleadU hU hwidth halpha hc
  have hsecond := exact_original_of_echelon_serreLeading mu C A V width weight beta d
    hrowV hleadV hV hwidth hbeta hd
  have horders : (∑ i, nu i) = ∑ i, mu i := hfirst.1.symm.trans hsecond.1
  refine ⟨horders, ?_⟩
  rw [← hfirst.2, horders, hsecond.2]

end TauCeti.EchelonWronskian

end
