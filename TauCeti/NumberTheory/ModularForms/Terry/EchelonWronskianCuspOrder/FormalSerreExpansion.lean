/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin Cheng Guu
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.EchelonWronskianCuspOrder.NormalConvergence
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

/-!
# Formal shifted expansions of changing-weight Serre derivatives

After extracting the shifted leading power `q^alpha`, normalized differentiation acts on the
remaining power series by `alpha / width + width⁻¹ X d/dX`.  The Serre correction multiplies by
the `E₂` expansion.  This file proves that successive formal Serre derivatives have exactly the
leading constants used in the Vandermonde calculation.
-/

public noncomputable section

open Finset Matrix Polynomial PowerSeries Set UpperHalfPlane

namespace TauCeti.EchelonWronskian

/-- One formal Serre step on the residual power series after extracting `q^alpha`. -/
@[expose]
public def formalSerreStep (width currentWeight alpha : ℂ) (E B : PowerSeries ℂ) :
    PowerSeries ℂ :=
  (alpha / width) • B + width⁻¹ • (PowerSeries.X * PowerSeries.derivative B) -
    (currentWeight * 12⁻¹) • (E * B)

/-- The normalized derivative part of a formal shifted Serre step, before the `E₂` correction. -/
@[expose]
public def formalShiftedDeriv (width alpha : ℂ) (B : PowerSeries ℂ) : PowerSeries ℂ :=
  (alpha / width) • B + width⁻¹ • (PowerSeries.X * PowerSeries.derivative B)

theorem formalSerreStep_eq_formalShiftedDeriv (width currentWeight alpha : ℂ)
    (E B : PowerSeries ℂ) :
    formalSerreStep width currentWeight alpha E B =
      formalShiftedDeriv width alpha B - (currentWeight / 12) • (E * B) := by
  simp [formalSerreStep, formalShiftedDeriv]
  ring

/-- The coefficient multiplier of the formal normalized derivative is `(alpha + m) / width`. -/
theorem coeff_formalShiftedDeriv (width alpha : ℂ) (B : PowerSeries ℂ) (m : ℕ) :
    (formalShiftedDeriv width alpha B).coeff m =
      ((alpha + m) / width) * B.coeff m := by
  cases m with
  | zero =>
      simp [formalShiftedDeriv]
  | succ m =>
      simp [formalShiftedDeriv, PowerSeries.coeff_derivative]
      ring_nf

/-- A coefficient term in the analytic realization of a complex power series. -/
@[expose]
public def powerSeriesTerm (B : PowerSeries ℂ) (q : ℂ) (m : ℕ) : ℂ :=
  B.coeff m * q ^ m

/-- The Cauchy product of two absolutely convergent complex power-series realizations is the
realization of their formal product.  This is the analytic multiplication rule needed for the
`E₂` correction, stated without imposing an inappropriate linear topology on `ℂ`. -/
theorem sum_antidiagonal_powerSeriesTerm_mul (E B : PowerSeries ℂ) (q : ℂ) (m : ℕ) :
    (∑ p ∈ HasAntidiagonal.antidiagonal m,
      powerSeriesTerm E q p.1 * powerSeriesTerm B q p.2) =
      powerSeriesTerm (E * B) q m := by
  rw [powerSeriesTerm, PowerSeries.coeff_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  simp only [powerSeriesTerm]
  rw [← hp, pow_add]
  ring

/-- Absolute convergence of power-series realizations is preserved by their Cauchy product. -/
theorem summable_norm_powerSeriesTerm_mul (E B : PowerSeries ℂ) (q : ℂ)
    (hE : Summable fun m ↦ ‖powerSeriesTerm E q m‖)
    (hB : Summable fun m ↦ ‖powerSeriesTerm B q m‖) :
    Summable fun m ↦ ‖powerSeriesTerm (E * B) q m‖ := by
  apply (summable_norm_sum_mul_antidiagonal_of_summable_norm hE hB).congr
  intro m
  exact congrArg norm (sum_antidiagonal_powerSeriesTerm_mul E B q m)

theorem tsum_powerSeriesTerm_mul (E B : PowerSeries ℂ) (q : ℂ)
    (hE : Summable fun m ↦ ‖powerSeriesTerm E q m‖)
    (hB : Summable fun m ↦ ‖powerSeriesTerm B q m‖) :
    (∑' m, powerSeriesTerm E q m) * (∑' m, powerSeriesTerm B q m) =
      ∑' m, powerSeriesTerm (E * B) q m := by
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hE hB]
  apply tsum_congr
  intro m
  exact sum_antidiagonal_powerSeriesTerm_mul E B q m

/-- Absolute convergence and evaluation are preserved by a constant scalar. -/
theorem summable_norm_and_tsum_powerSeriesTerm_smul (c : ℂ) (B : PowerSeries ℂ) (q : ℂ)
    (hB : Summable fun m ↦ ‖powerSeriesTerm B q m‖) :
    Summable (fun m ↦ ‖powerSeriesTerm (c • B) q m‖) ∧
      (∑' m, powerSeriesTerm (c • B) q m) =
        c * ∑' m, powerSeriesTerm B q m := by
  have hnorm : Summable fun m ↦ ‖c‖ * ‖powerSeriesTerm B q m‖ := hB.mul_left ‖c‖
  have hscaled : Summable fun m ↦ ‖powerSeriesTerm (c • B) q m‖ := by
    apply hnorm.congr
    intro m
    simp [powerSeriesTerm, mul_assoc]
  refine ⟨hscaled, ?_⟩
  rw [← hB.of_norm.tsum_mul_left c]
  apply tsum_congr
  intro m
  simp [powerSeriesTerm, mul_assoc]

/-- Absolute convergence and evaluation are preserved by addition. -/
theorem summable_norm_and_tsum_powerSeriesTerm_add (A B : PowerSeries ℂ) (q : ℂ)
    (hA : Summable fun m ↦ ‖powerSeriesTerm A q m‖)
    (hB : Summable fun m ↦ ‖powerSeriesTerm B q m‖) :
    Summable (fun m ↦ ‖powerSeriesTerm (A + B) q m‖) ∧
      (∑' m, powerSeriesTerm (A + B) q m) =
        (∑' m, powerSeriesTerm A q m) + ∑' m, powerSeriesTerm B q m := by
  have hmajor : Summable fun m ↦
      ‖powerSeriesTerm A q m‖ + ‖powerSeriesTerm B q m‖ := hA.add hB
  have hadd : Summable fun m ↦ ‖powerSeriesTerm (A + B) q m‖ := by
    apply hmajor.of_nonneg_of_le
    · exact fun _ ↦ norm_nonneg _
    · intro m
      change ‖(A.coeff m + B.coeff m) * q ^ m‖ ≤
        ‖powerSeriesTerm A q m‖ + ‖powerSeriesTerm B q m‖
      simpa only [powerSeriesTerm, add_mul] using
        norm_add_le (powerSeriesTerm A q m) (powerSeriesTerm B q m)
  refine ⟨hadd, ?_⟩
  rw [← hA.of_norm.tsum_add hB.of_norm]
  apply tsum_congr
  intro m
  simp [powerSeriesTerm, add_mul]

/-- The constant coefficient of one formal Serre step. -/
theorem constantCoeff_formalSerreStep (width currentWeight alpha : ℂ)
    (E B : PowerSeries ℂ) (hE : E.constantCoeff = 1) :
    (formalSerreStep width currentWeight alpha E B).constantCoeff =
      (alpha / width - currentWeight / 12) * B.constantCoeff := by
  simp [formalSerreStep, hE]
  ring

/-- Every coefficient of one formal Serre step has the multiplier obtained by termwise
normalized differentiation, followed by the `E₂` correction. -/
theorem coeff_formalSerreStep (width currentWeight alpha : ℂ)
    (E B : PowerSeries ℂ) (m : ℕ) :
    (formalSerreStep width currentWeight alpha E B).coeff m =
      ((alpha + m) / width) * B.coeff m -
        (currentWeight / 12) * (E * B).coeff m := by
  cases m with
  | zero =>
      simp [formalSerreStep]
      ring_nf
      simp
  | succ m =>
      simp [formalSerreStep, PowerSeries.coeff_derivative]
      ring_nf

/-- Successive formal changing-weight Serre derivatives. -/
@[expose]
public def formalSerreIterate (width weight alpha : ℂ) (E : PowerSeries ℂ) :
    ℕ → PowerSeries ℂ → PowerSeries ℂ
  | 0, B => B
  | j + 1, B => formalSerreStep width (weight + 2 * j) alpha E
      (formalSerreIterate width weight alpha E j B)

@[simp]
theorem formalSerreIterate_zero (width weight alpha : ℂ) (E B : PowerSeries ℂ) :
    formalSerreIterate width weight alpha E 0 B = B := rfl

@[simp]
theorem formalSerreIterate_succ (width weight alpha : ℂ) (E B : PowerSeries ℂ) (j : ℕ) :
    formalSerreIterate width weight alpha E (j + 1) B =
      formalSerreStep width (weight + 2 * j) alpha E
        (formalSerreIterate width weight alpha E j B) := rfl

/-- The polynomial recurrence matching one further changing-weight Serre derivative. -/
theorem serreLeadingPolynomial_succ (weight : ℂ) (j : ℕ) :
    serreLeadingPolynomial weight (j + 1) =
      serreLeadingPolynomial weight j *
        (Polynomial.X - Polynomial.C ((weight + 2 * (j : ℂ)) / 12)) := by
  simp [serreLeadingPolynomial, Finset.prod_range_succ]

/-- The leading constant after `j` formal Serre steps is the original leading constant times the
monic Serre leading polynomial evaluated at `alpha / width`. -/
theorem constantCoeff_formalSerreIterate (width weight alpha : ℂ)
    (E B : PowerSeries ℂ) (hE : E.constantCoeff = 1) (j : ℕ) :
    (formalSerreIterate width weight alpha E j B).constantCoeff =
      B.constantCoeff * (serreLeadingPolynomial weight j).eval (alpha / width) := by
  induction j with
  | zero => simp [serreLeadingPolynomial]
  | succ j ih =>
      rw [formalSerreIterate_succ,
        constantCoeff_formalSerreStep width (weight + 2 * j) alpha E _ hE, ih,
        serreLeadingPolynomial_succ, Polynomial.eval_mul]
      simp
      ring

/-- The formal Serre-jet matrix associated to residual row expansions. -/
@[expose]
public def formalSerreMatrix {n : ℕ} (width weight : ℂ) (alpha : Fin n → ℂ)
    (E : PowerSeries ℂ) (B : Fin n → PowerSeries ℂ) :
    Matrix (Fin n) (Fin n) (PowerSeries ℂ) :=
  Matrix.of fun i j => formalSerreIterate width weight (alpha i) E j (B i)

/-- Entrywise leading constants of the formal Serre-jet matrix are the required Serre leading
matrix.  This discharges the previous `hleading` premise whenever the matrix comes from the
supplied residual expansions. -/
theorem constantCoeff_formalSerreMatrix {n : ℕ} (width weight : ℂ)
    (alpha : Fin n → ℂ) (E : PowerSeries ℂ) (B : Fin n → PowerSeries ℂ)
    (hE : E.constantCoeff = 1) (i j : Fin n) :
    (formalSerreMatrix width weight alpha E B i j).constantCoeff =
      (B i).constantCoeff *
        (serreLeadingPolynomial weight j).eval (alpha i / width) := by
  exact constantCoeff_formalSerreIterate width weight (alpha i) E (B i) hE j

/-- The residual formal Serre determinant has the exact width-normalized Vandermonde constant
coefficient. -/
theorem constantCoeff_det_formalSerreMatrix {n : ℕ} (width weight : ℂ)
    (alpha : Fin n → ℂ) (E : PowerSeries ℂ) (B : Fin n → PowerSeries ℂ)
    (hE : E.constantCoeff = 1) :
    (formalSerreMatrix width weight alpha E B).det.constantCoeff =
      width⁻¹ ^ n.choose 2 * (∏ i, (B i).constantCoeff) *
        ∏ i, ∏ j ∈ Finset.Ioi i, (alpha j - alpha i) := by
  rw [constantCoeff_det]
  have hmatrix : (Matrix.of fun i j ↦
      (formalSerreMatrix width weight alpha E B i j).constantCoeff) =
      serreLeadingMatrix n width weight alpha (fun i ↦ (B i).constantCoeff) := by
    ext i j
    rw [serreLeadingMatrix_apply]
    exact constantCoeff_formalSerreMatrix width weight alpha E B hE i j
  rw [hmatrix, det_serreLeadingMatrix_exact]

/-- Under the genuine separation hypotheses, that residual determinant constant is nonzero. -/
theorem constantCoeff_det_formalSerreMatrix_ne_zero {n : ℕ} (width weight : ℂ)
    (alpha : Fin n → ℂ) (E : PowerSeries ℂ) (B : Fin n → PowerSeries ℂ)
    (hE : E.constantCoeff = 1) (hwidth : width ≠ 0)
    (halpha : Function.Injective alpha) (hB : ∀ i, (B i).constantCoeff ≠ 0) :
    (formalSerreMatrix width weight alpha E B).det.constantCoeff ≠ 0 := by
  rw [constantCoeff_det]
  have hmatrix : (Matrix.of fun i j ↦
      (formalSerreMatrix width weight alpha E B i j).constantCoeff) =
      serreLeadingMatrix n width weight alpha (fun i ↦ (B i).constantCoeff) := by
    ext i j
    rw [serreLeadingMatrix_apply]
    exact constantCoeff_formalSerreMatrix width weight alpha E B hE i j
  rw [hmatrix]
  exact det_serreLeadingMatrix_ne_zero n hwidth halpha hB

/-- The residual power series obtained after an echelon row change and removal of the integral
pivot power.  Its coefficient of `X^m` is the transformed coefficient at `p i + m`. -/
@[expose]
public def echelonResidualSeries {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (a : Fin n → ℤ → ℂ) (p : Fin n → ℤ) (i : Fin n) : PowerSeries ℂ :=
  PowerSeries.mk fun m ↦ transformCoefficients U a i (p i + m)

@[simp]
theorem constantCoeff_echelonResidualSeries {n : ℕ}
    (U : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → ℤ → ℂ)
    (p : Fin n → ℤ) (i : Fin n) :
    (echelonResidualSeries U a p i).constantCoeff =
      transformCoefficients U a i (p i) := by
  simp [echelonResidualSeries]

/-- One term of a normally convergent shifted expansion on the upper half-plane. -/
@[expose]
public def shiftedExponentialTerm (width alpha : ℂ) (a : ℕ → ℂ) (m : ℕ) (z : ℂ) : ℂ :=
  a m * Complex.exp (2 * Real.pi * Complex.I * ((alpha + m) / width) * z)

/-- Multiplication by an unshifted absolutely convergent expansion preserves the shift and
realizes the formal Cauchy product of coefficients. -/
theorem sum_antidiagonal_shiftedExponentialTerm_mul_zero (width alpha : ℂ)
    (E B : PowerSeries ℂ) (z : ℂ) (m : ℕ) :
    (∑ p ∈ HasAntidiagonal.antidiagonal m,
      shiftedExponentialTerm width 0 (fun r ↦ E.coeff r) p.1 z *
        shiftedExponentialTerm width alpha (fun r ↦ B.coeff r) p.2 z) =
      shiftedExponentialTerm width alpha (fun r ↦ (E * B).coeff r) m z := by
  change (∑ p ∈ HasAntidiagonal.antidiagonal m,
      shiftedExponentialTerm width 0 (fun r ↦ E.coeff r) p.1 z *
        shiftedExponentialTerm width alpha (fun r ↦ B.coeff r) p.2 z) =
    (E * B).coeff m *
      Complex.exp (2 * Real.pi * Complex.I * ((alpha + m) / width) * z)
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  simp only [shiftedExponentialTerm]
  rw [mul_mul_mul_comm, ← Complex.exp_add]
  congr 2
  rw [← hp]
  push_cast
  ring

/-- Absolute convergence is likewise preserved by that shifted Cauchy product. -/
theorem summable_norm_shiftedExponentialTerm_mul_zero (width alpha : ℂ)
    (E B : PowerSeries ℂ) (z : ℂ)
    (hE : Summable fun m ↦
      ‖shiftedExponentialTerm width 0 (fun r ↦ E.coeff r) m z‖)
    (hB : Summable fun m ↦
      ‖shiftedExponentialTerm width alpha (fun r ↦ B.coeff r) m z‖) :
    Summable fun m ↦
      ‖shiftedExponentialTerm width alpha (fun r ↦ (E * B).coeff r) m z‖ := by
  apply (summable_norm_sum_mul_antidiagonal_of_summable_norm hE hB).congr
  intro m
  exact congrArg norm (sum_antidiagonal_shiftedExponentialTerm_mul_zero width alpha E B z m)

theorem tsum_shiftedExponentialTerm_mul_zero (width alpha : ℂ)
    (E B : PowerSeries ℂ) (z : ℂ)
    (hE : Summable fun m ↦
      ‖shiftedExponentialTerm width 0 (fun r ↦ E.coeff r) m z‖)
    (hB : Summable fun m ↦
      ‖shiftedExponentialTerm width alpha (fun r ↦ B.coeff r) m z‖) :
    (∑' m, shiftedExponentialTerm width 0 (fun r ↦ E.coeff r) m z) *
        (∑' m, shiftedExponentialTerm width alpha (fun r ↦ B.coeff r) m z) =
      ∑' m, shiftedExponentialTerm width alpha (fun r ↦ (E * B).coeff r) m z := by
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hE hB]
  apply tsum_congr
  intro m
  exact sum_antidiagonal_shiftedExponentialTerm_mul_zero width alpha E B z m

/-- The ordinary complex derivative of a shifted exponential term. -/
theorem derivWithin_shiftedExponentialTerm (width alpha : ℂ) (a : ℕ → ℂ)
    (m : ℕ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    derivWithin (shiftedExponentialTerm width alpha a m) upperHalfPlaneSet z =
      (2 * Real.pi * Complex.I * ((alpha + m) / width)) *
        shiftedExponentialTerm width alpha a m z := by
  rw [derivWithin_of_isOpen isOpen_upperHalfPlaneSet hz]
  apply HasDerivAt.deriv
  have hlin : HasDerivAt
      (fun w : ℂ ↦ (2 * Real.pi * Complex.I * ((alpha + m) / width)) * w)
      (2 * Real.pi * Complex.I * ((alpha + m) / width)) z :=
    hasDerivAt_const_mul _
  have hexp := (Complex.hasDerivAt_exp
    ((2 * Real.pi * Complex.I * ((alpha + m) / width)) * z)).comp z hlin
  change HasDerivAt
    (fun w ↦ a m * Complex.exp
      (2 * Real.pi * Complex.I * ((alpha + m) / width) * w)) _ z
  convert hexp.const_mul (a m) using 1
  · funext w
    congr 2
  · rw [shiftedExponentialTerm]
    ring

/-- Normal convergence of the supplied shifted expansion justifies differentiating it term by
term.  This is the analytic step used to identify the actual normalized derivative with the
formal operator `alpha / width + width⁻¹ X d/dX`; no convergence is inferred from coefficient
data alone. -/
theorem derivWithin_tsum_shiftedExponentialTerm (width alpha : ℂ) (a : ℕ → ℂ)
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet)
    (hsum : ∀ w ∈ upperHalfPlaneSet,
      Summable fun m ↦ shiftedExponentialTerm width alpha a m w)
    (hderiv : SummableLocallyUniformlyOn
      (fun m w ↦ (2 * Real.pi * Complex.I * ((alpha + m) / width)) *
        shiftedExponentialTerm width alpha a m w) upperHalfPlaneSet) :
    derivWithin (fun w ↦ ∑' m, shiftedExponentialTerm width alpha a m w)
        upperHalfPlaneSet z =
      ∑' m, (2 * Real.pi * Complex.I * ((alpha + m) / width)) *
        shiftedExponentialTerm width alpha a m z := by
  have hloc : SummableLocallyUniformlyOn
      (fun m ↦ derivWithin (shiftedExponentialTerm width alpha a m)
        upperHalfPlaneSet) upperHalfPlaneSet :=
    SummableLocallyUniformlyOn_congr
      (fun m w hw ↦ (derivWithin_shiftedExponentialTerm width alpha a m hw).symm)
      hderiv
  have hdiff : ∀ m w, w ∈ upperHalfPlaneSet →
      DifferentiableAt ℂ (shiftedExponentialTerm width alpha a m) w := by
    intro m w _hw
    have hlin : HasDerivAt
        (fun u : ℂ ↦ (2 * Real.pi * Complex.I * ((alpha + m) / width)) * u)
        (2 * Real.pi * Complex.I * ((alpha + m) / width)) w :=
      hasDerivAt_const_mul _
    have hexp := (Complex.hasDerivAt_exp
      ((2 * Real.pi * Complex.I * ((alpha + m) / width)) * w)).comp w hlin
    exact (hexp.const_mul (a m)).differentiableAt
  rw [derivWithin_tsum isOpen_upperHalfPlaneSet hz hsum hloc hdiff]
  apply tsum_congr
  intro m
  exact derivWithin_shiftedExponentialTerm width alpha a m hz

/-- Dividing the preceding derivative by `2πi` gives exactly the coefficient multiplier
`(alpha + m) / width` used by the formal shifted derivative. -/
theorem normalizedDerivWithin_tsum_shiftedExponentialTerm (width alpha : ℂ) (a : ℕ → ℂ)
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet)
    (hsum : ∀ w ∈ upperHalfPlaneSet,
      Summable fun m ↦ shiftedExponentialTerm width alpha a m w)
    (hderiv : SummableLocallyUniformlyOn
      (fun m w ↦ (2 * Real.pi * Complex.I * ((alpha + m) / width)) *
        shiftedExponentialTerm width alpha a m w) upperHalfPlaneSet) :
    (2 * Real.pi * Complex.I)⁻¹ *
        derivWithin (fun w ↦ ∑' m, shiftedExponentialTerm width alpha a m w)
          upperHalfPlaneSet z =
      ∑' m, ((alpha + m) / width) * shiftedExponentialTerm width alpha a m z := by
  let c : ℂ := 2 * Real.pi * Complex.I
  let x : ℕ → ℂ := fun m ↦
    ((alpha + m) / width) * shiftedExponentialTerm width alpha a m z
  have hc : c ≠ 0 := by
    simp [c, Real.pi_ne_zero]
  have hcx : Summable fun m ↦ c * x m := by
    apply (hderiv.summable hz).congr
    intro m
    simp only [c, x]
    ring
  have hx : Summable x := (summable_mul_left_iff hc).mp hcx
  rw [derivWithin_tsum_shiftedExponentialTerm width alpha a hz hsum hderiv]
  have hterms :
      (∑' m, (2 * Real.pi * Complex.I * ((alpha + m) / width)) *
        shiftedExponentialTerm width alpha a m z) = ∑' m, c * x m := by
    apply tsum_congr
    intro m
    simp only [c, x]
    ring
  rw [hterms, hx.tsum_mul_left]
  change c⁻¹ * (c * ∑' m, x m) = ∑' m, x m
  rw [inv_mul_cancel_left₀ hc]

/-- The actual normalized derivative and `E₂` correction of a normally convergent shifted
expansion realize one complete formal Serre step. -/
theorem serreStep_tsum_shiftedExponentialTerm (width currentWeight alpha : ℂ)
    (E B : PowerSeries ℂ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet)
    (hsum : ∀ w ∈ upperHalfPlaneSet,
      Summable fun m ↦ shiftedExponentialTerm width alpha (fun r ↦ B.coeff r) m w)
    (hderiv : SummableLocallyUniformlyOn
      (fun m w ↦ (2 * Real.pi * Complex.I * ((alpha + m) / width)) *
        shiftedExponentialTerm width alpha (fun r ↦ B.coeff r) m w) upperHalfPlaneSet)
    (hE : Summable fun m ↦
      ‖shiftedExponentialTerm width 0 (fun r ↦ E.coeff r) m z‖)
    (hB : Summable fun m ↦
      ‖shiftedExponentialTerm width alpha (fun r ↦ B.coeff r) m z‖) :
    (2 * Real.pi * Complex.I)⁻¹ *
        derivWithin (fun w ↦ ∑' m,
          shiftedExponentialTerm width alpha (fun r ↦ B.coeff r) m w)
          upperHalfPlaneSet z -
      (currentWeight / 12) *
        (∑' m, shiftedExponentialTerm width 0 (fun r ↦ E.coeff r) m z) *
        (∑' m, shiftedExponentialTerm width alpha (fun r ↦ B.coeff r) m z) =
      ∑' m, shiftedExponentialTerm width alpha
        (fun r ↦ (formalSerreStep width currentWeight alpha E B).coeff r) m z := by
  let c : ℂ := 2 * Real.pi * Complex.I
  let d : ℕ → ℂ := fun m ↦ ((alpha + m) / width) *
    shiftedExponentialTerm width alpha (fun r ↦ B.coeff r) m z
  let e : ℕ → ℂ := fun m ↦
    shiftedExponentialTerm width alpha (fun r ↦ (E * B).coeff r) m z
  have hc : c ≠ 0 := by
    simp [c, Real.pi_ne_zero]
  have hcd : Summable fun m ↦ c * d m := by
    apply (hderiv.summable hz).congr
    intro m
    simp only [c, d]
    ring
  have hd : Summable d := (summable_mul_left_iff hc).mp hcd
  have heNorm : Summable fun m ↦ ‖e m‖ := by
    exact summable_norm_shiftedExponentialTerm_mul_zero width alpha E B z hE hB
  have he : Summable e := heNorm.of_norm
  rw [normalizedDerivWithin_tsum_shiftedExponentialTerm width alpha
    (fun r ↦ B.coeff r) hz hsum hderiv]
  rw [mul_assoc (currentWeight / 12)
    (∑' m, shiftedExponentialTerm width 0 (fun r ↦ E.coeff r) m z)]
  rw [tsum_shiftedExponentialTerm_mul_zero width alpha E B z hE hB]
  change (∑' m, d m) - (currentWeight / 12) * (∑' m, e m) = _
  rw [← he.tsum_mul_left (currentWeight / 12)]
  rw [← hd.tsum_sub (he.mul_left (currentWeight / 12))]
  apply tsum_congr
  intro m
  simp only [shiftedExponentialTerm]
  rw [coeff_formalSerreStep]
  simp only [d, e, shiftedExponentialTerm]
  ring

/-- A finite separating coefficient window gives the complete formal exact-order calculation for
the changing-weight Serre Wronskian.  The pivots, invertible row change, leading scalars and their
nonvanishing are all derived from the coefficient data. -/
theorem exists_exact_formalSerreWronskian_of_coefficient_window {n : ℕ}
    (a : Fin n → ℤ → ℂ) (b N : ℤ)
    (hbelow : ∀ i k, k < b → a i k = 0)
    (hwindow : ∀ x : Fin n → ℂ,
      (∀ k, b ≤ k → k ≤ N → coefficientEval a k x = 0) → x = 0)
    (width weight shift : ℂ) (E : PowerSeries ℂ)
    (hwidth : width ≠ 0) (hE : E.constantCoeff = 1) :
    ∃ (p : Fin n → ℤ) (U : Matrix (Fin n) (Fin n) ℂ),
      StrictMono p ∧ (∀ i, b ≤ p i ∧ p i ≤ N) ∧ U.det ≠ 0 ∧
      (∀ i k, k < p i → transformCoefficients U a i k = 0) ∧
      (shiftedLaurentMatrix p
        (formalSerreMatrix width weight (fun i ↦ (p i : ℂ) + shift) E
          (echelonResidualSeries U a p))).det.order = ∑ i, p i ∧
      (shiftedLaurentMatrix p
        (formalSerreMatrix width weight (fun i ↦ (p i : ℂ) + shift) E
          (echelonResidualSeries U a p))).det.coeff (∑ i, p i) =
        width⁻¹ ^ n.choose 2 *
          (∏ i, transformCoefficients U a i (p i)) *
          ∏ i, ∏ j ∈ Finset.Ioi i,
            (((p j : ℂ) + shift) - ((p i : ℂ) + shift)) := by
  classical
  obtain ⟨p, U, hp, hpwindow, hU, hminor, hzero⟩ :=
    exists_exact_coefficient_echelon a b N hbelow hwindow
  let alpha : Fin n → ℂ := fun i ↦ (p i : ℂ) + shift
  let B : Fin n → PowerSeries ℂ := echelonResidualSeries U a p
  let c : Fin n → ℂ := fun i ↦ transformCoefficients U a i (p i)
  have hc_one (i : Fin n) : c i = 1 := by
    have hii := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i i) hminor
    simpa [c, coefficientMinor] using hii
  have hc (i : Fin n) : c i ≠ 0 := by
    rw [hc_one i]
    exact one_ne_zero
  have halpha : Function.Injective alpha := by
    intro i j hij
    apply hp.injective
    have hcast : (p i : ℂ) = (p j : ℂ) := add_right_cancel hij
    exact_mod_cast hcast
  have hexact := exact_det_shiftedLaurentMatrix_of_serreLeading
    p (formalSerreMatrix width weight alpha E B) width weight alpha c
    (fun i j ↦ by
      rw [constantCoeff_formalSerreMatrix width weight alpha E B hE i j]
      rw [show (B i).constantCoeff = c i by
        exact constantCoeff_echelonResidualSeries U a p i])
    hwidth halpha hc
  refine ⟨p, U, hp, hpwindow, hU, hzero, ?_, ?_⟩
  · exact hexact.1
  · exact hexact.2

end TauCeti.EchelonWronskian

end
