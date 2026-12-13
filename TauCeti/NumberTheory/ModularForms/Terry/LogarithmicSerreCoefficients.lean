/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Serre coefficients for logarithmic cusp blocks

This file gives the coefficient calculus for a logarithmic cusp block.  The matrix term in the
first derivative is retained: it is the contribution that disappears in a semisimple scalar
shift.  Iteration changes the weight by two at every step.

The analytic realization below uses the native normalized and Serre derivatives.  Its hypotheses
describe an independently supplied logarithmic Laurent expansion; it does not construct an
automorphic carrier or an expansion.
-/

open scoped ArithmeticFunction.sigma BigOperators Manifold Matrix MatrixGroups Matrix.Norms.Operator
  ModularForm

open ArithmeticFunction
open Complex
open Filter
open Real
open UpperHalfPlane

namespace TauCeti.LogarithmicSerreCoefficients

public noncomputable section

variable {d : ℕ}

/-- The coefficient space of a logarithmic block of dimension `d`. -/
abbrev Coeff (d : ℕ) := Fin d → ℂ

/-- The constant infinitesimal generator of the `n`th logarithmic Fourier mode. -/
def modeExponent (w : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (n : ℤ) :
    Matrix (Fin d) (Fin d) ℂ :=
  (2 * π * Complex.I) • ((w : ℂ)⁻¹ • (A + (n : ℂ) • 1))

/-- Increasing the Fourier index by `w * m` adds the scalar exponent of `q^m`. -/
theorem modeExponent_add_width (w : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (n : ℤ) (m : ℕ) (hw : w ≠ 0) :
    modeExponent w A (n + (w * m : ℕ)) =
      modeExponent w A n + (2 * π * Complex.I * (m : ℂ)) • 1 := by
  have hwC : (w : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hw
  ext i j
  by_cases hij : i = j
  · subst j
    simp [modeExponent]
    field_simp
    ring
  · simp [modeExponent, hij]

/-- The exponential of a scalar identity matrix acts by the scalar exponential. -/
theorem exp_smul_one_mulVec (c : ℂ) (v : Coeff d) :
    (NormedSpace.exp (c • (1 : Matrix (Fin d) (Fin d) ℂ))).mulVec v =
      Complex.exp c • v := by
  rw [show c • (1 : Matrix (Fin d) (Fin d) ℂ) = Matrix.diagonal (fun _ ↦ c) by
    ext i j
    simp [Matrix.one_apply, Matrix.diagonal_apply]]
  rw [Matrix.exp_diagonal]
  have hfun : NormedSpace.exp (fun _ : Fin d ↦ c) = fun _ ↦ Complex.exp c := by
    ext i
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  rw [hfun, Matrix.diagonal_const_mulVec]

/-- A single holomorphic logarithmic Fourier mode, written using the matrix exponential. -/
def logarithmicMode (w : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (n : ℤ) (v : Coeff d) (z : ℂ) : Coeff d :=
  (NormedSpace.exp (z • modeExponent w A n)).mulVec v

/-- Multiplication by `q^m` shifts the logarithmic Fourier index by exactly `w * m`. -/
theorem logarithmicMode_add_width (w : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (n : ℤ) (m : ℕ) (v : Coeff d) (z : ℂ) (hw : w ≠ 0) :
    logarithmicMode w A (n + (w * m : ℕ)) v z =
      Complex.exp (2 * π * Complex.I * (m : ℂ) * z) • logarithmicMode w A n v z := by
  simp only [logarithmicMode, modeExponent_add_width w A n m hw, smul_add, smul_smul]
  rw [Matrix.exp_add_of_commute]
  · rw [← Matrix.mulVec_mulVec, exp_smul_one_mulVec, Matrix.mulVec_smul]
    congr 2
    ring
  · change (z • modeExponent w A n) * ((z * (2 * π * Complex.I * (m : ℂ))) • 1) =
      ((z * (2 * π * Complex.I * (m : ℂ))) • 1) * (z • modeExponent w A n)
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
    ring

/-- The actual complex derivative of one logarithmic Fourier mode. -/
theorem hasDerivAt_logarithmicMode (w : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (n : ℤ) (v : Coeff d) (z : ℂ) :
    HasDerivAt (logarithmicMode w A n v)
      ((NormedSpace.exp (z • modeExponent w A n) * modeExponent w A n).mulVec v) z := by
  have hM := hasDerivAt_exp_smul_const (modeExponent w A n) z
  rw [hasDerivAt_pi]
  intro i
  change HasDerivAt
    (fun y ↦ ∑ j, NormedSpace.exp (y • modeExponent w A n) i j * v j)
    (∑ j, (NormedSpace.exp (z • modeExponent w A n) * modeExponent w A n) i j * v j) z
  exact HasDerivAt.fun_sum fun j _ ↦
    ((hasDerivAt_pi.mp (hasDerivAt_pi.mp hM i) j).mul_const (v j))

/-- The native normalized derivative of one mode retains the same matrix-exponential gauge.

Its new coefficient is exactly `((A + n I) / w) v`; in particular, the full matrix `A`, rather
than only its scalar part, contributes. -/
theorem normalizedDeriv_logarithmicMode (w : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (n : ℤ) (v : Coeff d) (z : ℂ) :
    (2 * π * Complex.I)⁻¹ • deriv (logarithmicMode w A n v) z =
      logarithmicMode w A n
        (((w : ℂ)⁻¹ • (A + (n : ℂ) • 1)).mulVec v) z := by
  rw [(hasDerivAt_logarithmicMode w A n v z).deriv]
  simp only [logarithmicMode, modeExponent, Matrix.mulVec_mulVec]
  rw [Matrix.mul_smul, Matrix.smul_mulVec, smul_smul, inv_mul_cancel₀, one_smul]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

/-- Multiplying one logarithmic mode by the native `E₂` function has the native `q`-expansion.

This is the analytic source of the `-24 σ₁(m)` terms in the coefficient convolution below. -/
theorem hasSum_E2_smul_logarithmicMode (z : UpperHalfPlane) (w : ℕ)
    (A : Matrix (Fin d) (Fin d) ℂ) (n : ℤ) (v : Coeff d) :
    HasSum
      (fun m : ℕ ↦
        ((if m = 0 then 1 else -24 * σ 1 m : ℂ) •
            Complex.exp (2 * (π : ℂ) * Complex.I * (z : ℂ)) ^ m) •
          logarithmicMode w A n v (z : ℂ))
      (EisensteinSeries.E2 z • logarithmicMode w A n v (z : ℂ)) :=
  (EisensteinSeries.hasSum_qExpansion_E2 (z := z)).smul_const _

/-- The native `E₂` product can be indexed directly by shifted logarithmic modes. -/
theorem hasSum_E2_smul_logarithmicMode_shifted (z : UpperHalfPlane) (w : ℕ)
    (A : Matrix (Fin d) (Fin d) ℂ) (n : ℤ) (v : Coeff d) (hw : w ≠ 0) :
    HasSum
      (fun m : ℕ ↦ (if m = 0 then 1 else -24 * σ 1 m : ℂ) •
        logarithmicMode w A (n + (w * m : ℕ)) v (z : ℂ))
      (EisensteinSeries.E2 z • logarithmicMode w A n v (z : ℂ)) := by
  refine HasSum.congr_fun (hasSum_E2_smul_logarithmicMode z w A n v) fun m ↦ ?_
  rw [logarithmicMode_add_width w A n m v (z : ℂ) hw]
  simp only [smul_smul]
  congr 2
  rw [← Complex.exp_mul_natCast]
  congr 1
  ring

/-- The actual sum of all logarithmic Fourier modes attached to a coefficient family. -/
@[expose] def logarithmicSeries (w : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (a : ℤ → Coeff d) (z : ℂ) : Coeff d :=
  ∑' n : ℤ, logarithmicMode w A n (a n) z

@[simp]
theorem logarithmicSeries_apply (w : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (a : ℤ → Coeff d) (z : ℂ) :
    logarithmicSeries w A a z = ∑' n : ℤ, logarithmicMode w A n (a n) z := rfl

/-- Finite partial sums of a normally convergent logarithmic series have derivatives converging
locally uniformly on the same open region, hence uniformly on every smaller compact region. -/
theorem tendstoLocallyUniformlyOn_deriv_logarithmicSeries {U : Set ℂ} (hU : IsOpen U)
    (w : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (a : ℤ → Coeff d)
    (u : ℤ → ℝ) (hu : Summable u)
    (hbound : ∀ n z, z ∈ U → ‖logarithmicMode w A n (a n) z‖ ≤ u n) :
    TendstoLocallyUniformlyOn
      (fun s : Finset ℤ ↦ deriv fun z ↦ ∑ n ∈ s, logarithmicMode w A n (a n) z)
      (deriv (logarithmicSeries w A a)) atTop U := by
  have hsum : TendstoLocallyUniformlyOn
      (fun s : Finset ℤ ↦ fun z ↦ ∑ n ∈ s, logarithmicMode w A n (a n) z)
      (logarithmicSeries w A a) atTop U :=
    (tendstoUniformlyOn_tsum hu hbound).tendstoLocallyUniformlyOn
  apply hsum.deriv (Eventually.of_forall fun s ↦ ?_) hU
  exact DifferentiableOn.fun_sum fun n _ z _ ↦
    (hasDerivAt_logarithmicMode w A n (a n) z).differentiableAt.differentiableWithinAt

/-- Under the standard product-summability hypothesis, `E₂` times a logarithmic series is the
double sum of the modes whose indices are shifted by multiples of the cusp width. -/
theorem hasSum_E2_smul_logarithmicSeries (z : UpperHalfPlane) (w : ℕ)
    (A : Matrix (Fin d) (Fin d) ℂ) (a : ℤ → Coeff d) (hw : w ≠ 0)
    (hprod : Summable fun p : ℕ × ℤ ↦
      ((if p.1 = 0 then 1 else -24 * σ 1 p.1 : ℂ) •
          Complex.exp (2 * (π : ℂ) * Complex.I * (z : ℂ)) ^ p.1) •
        logarithmicMode w A p.2 (a p.2) (z : ℂ)) :
    HasSum
      (fun p : ℕ × ℤ ↦ (if p.1 = 0 then 1 else -24 * σ 1 p.1 : ℂ) •
        logarithmicMode w A (p.2 + (w * p.1 : ℕ)) (a p.2) (z : ℂ))
      (EisensteinSeries.E2 z • logarithmicSeries w A a (z : ℂ)) := by
  have hseries : HasSum (fun n : ℤ ↦ logarithmicMode w A n (a n) (z : ℂ))
      (logarithmicSeries w A a (z : ℂ)) := by
    have hsummable := hprod.comp_injective (i := fun n : ℤ ↦ (0, n)) (by
      intro n m h
      exact congrArg Prod.snd h)
    simpa [Function.comp_def, logarithmicSeries] using hsummable.hasSum
  have hraw := (EisensteinSeries.hasSum_qExpansion_E2 (z := z)).smul hseries hprod
  refine HasSum.congr_fun hraw fun p ↦ ?_
  rw [logarithmicMode_add_width w A p.2 p.1 (a p.2) (z : ℂ) hw]
  simp only [smul_smul]
  congr 2
  rw [← Complex.exp_mul_natCast]
  congr 1
  ring

/-- Termwise normalized differentiation of a normally convergent logarithmic Laurent expansion.

The summable majorant is precisely the independently supplied normal-convergence datum.  The
conclusion proves convergence of the derivative series on every open region on which that datum
holds; it does not assume an expansion theorem or construct an automorphic carrier. -/
theorem hasSum_normalizedDeriv_logarithmicSeries {U : Set ℂ} (hU : IsOpen U)
    (w : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (a : ℤ → Coeff d)
    (u : ℤ → ℝ) (hu : Summable u)
    (hbound : ∀ n z, z ∈ U → ‖logarithmicMode w A n (a n) z‖ ≤ u n)
    {z : ℂ} (hz : z ∈ U) :
    HasSum
      (fun n ↦ logarithmicMode w A n
        (((w : ℂ)⁻¹ • (A + (n : ℂ) • 1)).mulVec (a n)) z)
      ((2 * π * Complex.I)⁻¹ • deriv (logarithmicSeries w A a) z) := by
  have hraw : HasSum
      (fun n ↦ deriv (logarithmicMode w A n (a n)) z)
      (deriv (logarithmicSeries w A a) z) := by
    apply Complex.hasSum_deriv_of_summable_norm (U := U) hu
    · intro n y _
      exact (hasDerivAt_logarithmicMode w A n (a n) y).differentiableAt
        |>.differentiableWithinAt
    · exact hU
    · exact hbound
    · exact hz
  refine HasSum.congr_fun (hraw.const_smul (2 * π * Complex.I)⁻¹) fun n ↦ ?_
  exact (normalizedDeriv_logarithmicMode w A n (a n) z).symm

/-- Apply the native scalar Serre derivative to every coordinate of a finite-dimensional
complex-valued function. -/
def componentwiseSerreDerivative (k : ℤ) (F : UpperHalfPlane → Coeff d) :
    UpperHalfPlane → Coeff d :=
  fun z i ↦ Derivative.serreDerivative k (fun τ ↦ F τ i) z

/-- The native componentwise Serre derivative of a normally convergent logarithmic series is
the sum of its normalized derivative modes and its shifted native `E₂` product modes. -/
theorem componentwiseSerreDerivative_logarithmicSeries_eq {U : Set ℂ} (hU : IsOpen U)
    (k : ℤ) (w : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (a : ℤ → Coeff d)
    (u : ℤ → ℝ) (hu : Summable u)
    (hbound : ∀ n z, z ∈ U → ‖logarithmicMode w A n (a n) z‖ ≤ u n)
    (z : UpperHalfPlane) (hz : (z : ℂ) ∈ U) (hw : w ≠ 0) :
    componentwiseSerreDerivative k (fun τ ↦ logarithmicSeries w A a (τ : ℂ)) z =
      (∑' n : ℤ, logarithmicMode w A n
        (((w : ℂ)⁻¹ • (A + (n : ℂ) • 1)).mulVec (a n)) (z : ℂ)) +
      (-(k : ℂ) / 12) • ∑' p : ℕ × ℤ,
        (if p.1 = 0 then 1 else -24 * σ 1 p.1 : ℂ) •
          logarithmicMode w A (p.2 + (w * p.1 : ℕ)) (a p.2) (z : ℂ) := by
  let e : ℕ → ℂ := fun m ↦ (if m = 0 then 1 else -24 * σ 1 m : ℂ) •
    Complex.exp (2 * (π : ℂ) * Complex.I * (z : ℂ)) ^ m
  have he : Summable e := by
    simpa [e, Function.Periodic.qParam] using
      (EisensteinSeries.hasSum_qExpansion_E2 (z := z)).summable
  have hm : Summable fun n : ℤ ↦ logarithmicMode w A n (a n) (z : ℂ) :=
    hu.of_norm_bounded fun n ↦ hbound n z hz
  have hprod : Summable fun p : ℕ × ℤ ↦ e p.1 •
      logarithmicMode w A p.2 (a p.2) (z : ℂ) := by
    apply Summable.of_norm_bounded
      (he.norm.mul_of_nonneg hm.norm (fun _ ↦ norm_nonneg _) fun _ ↦ norm_nonneg _)
    exact fun p ↦ norm_smul_le _ _
  have hD := hasSum_normalizedDeriv_logarithmicSeries hU w A a u hu hbound hz
  have hE := hasSum_E2_smul_logarithmicSeries z w A a hw (by simpa [e] using hprod)
  rw [hD.tsum_eq, hE.tsum_eq]
  have hdiff : DifferentiableAt ℂ (logarithmicSeries w A a) (z : ℂ) :=
    (Complex.differentiableOn_tsum_of_summable_norm hu
      (fun n y _ ↦ (hasDerivAt_logarithmicMode w A n (a n) y).differentiableAt
        |>.differentiableWithinAt) hU hbound).differentiableAt (hU.mem_nhds hz)
  ext i
  have hrestrict :
      ((fun τ : UpperHalfPlane ↦ logarithmicSeries w A a (τ : ℂ) i) ∘
          UpperHalfPlane.ofComplex) =ᶠ[nhds (z : ℂ)]
        fun y ↦ logarithmicSeries w A a y i := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with y hy
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos hy]
  have hderiv_i : deriv (fun y ↦ logarithmicSeries w A a y i) (z : ℂ) =
      deriv (logarithmicSeries w A a) (z : ℂ) i := by
    exact (congrFun (deriv_pi fun j ↦
      (differentiableAt_apply j _).comp (z : ℂ) hdiff) i).symm
  rw [componentwiseSerreDerivative, Derivative.serreDerivative_apply,
    Derivative.normalizedDerivOfComplex, hrestrict.deriv_eq,
    hderiv_i]
  simp [smul_eq_mul]
  ring

private theorem serreDerivative_finset_sum {ι : Type*} (s : Finset ι) (k : ℂ)
    (F : ι → UpperHalfPlane → ℂ) (hF : ∀ i ∈ s, MDiff (F i)) :
    Derivative.serreDerivative k (∑ i ∈ s, F i) =
      ∑ i ∈ s, Derivative.serreDerivative k (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      ext z
      simp [Derivative.serreDerivative, Derivative.normalizedDerivOfComplex]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      rw [Derivative.serreDerivative_add k (hF a (Finset.mem_insert_self a s))
        (.sum fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))]
      rw [ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

private theorem closedBall_one_subset_upperHalfPlane {z : UpperHalfPlane} (hz : 2 ≤ z.im) :
    Metric.closedBall (z : ℂ) 1 ⊆ upperHalfPlaneSet := by
  intro y hy
  have hynorm : ‖y - (z : ℂ)‖ ≤ 1 := by
    simpa [Complex.dist_eq] using (Metric.mem_closedBall.mp hy)
  have habs := (abs_im_le_norm (y - (z : ℂ))).trans hynorm
  rw [Complex.sub_im, UpperHalfPlane.coe_im, abs_le] at habs
  change 0 < y.im
  linarith [habs.1]

private theorem norm_comp_ofComplex_le_exp_on_sphere {f : UpperHalfPlane → ℂ}
    {A B C : ℝ} (hC : 0 < C) (hB : 0 ≤ B)
    (hA : ∀ z : UpperHalfPlane, A ≤ z.im → ‖f z‖ ≤ B * ‖Real.exp (C * z.im)‖)
    {z : UpperHalfPlane} (hzA : A + 1 ≤ z.im) (hz2 : 2 ≤ z.im)
    {y : ℂ} (hy : y ∈ Metric.sphere (z : ℂ) 1) :
    ‖(f ∘ UpperHalfPlane.ofComplex) y‖ ≤ B * Real.exp (C * (z.im + 1)) := by
  have hyball := Metric.sphere_subset_closedBall hy
  have hynorm : ‖y - (z : ℂ)‖ ≤ 1 := by
    simpa [Complex.dist_eq] using (Metric.mem_closedBall.mp hyball)
  have habs := (abs_im_le_norm (y - (z : ℂ))).trans hynorm
  rw [Complex.sub_im, UpperHalfPlane.coe_im, abs_le] at habs
  have hyim_lower : A ≤ y.im := by linarith [habs.1]
  have hyim_upper : y.im ≤ z.im + 1 := by linarith [habs.2]
  have hypos : 0 < y.im :=
    (show y ∈ upperHalfPlaneSet from closedBall_one_subset_upperHalfPlane hz2 hyball)
  rw [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hypos]
  have hAy := hA (UpperHalfPlane.ofComplex y) (by
    simpa [UpperHalfPlane.ofComplex_apply_of_im_pos hypos] using hyim_lower)
  have hnorm : ‖f (UpperHalfPlane.ofComplex y)‖ ≤ B * Real.exp (C * y.im) := by
    simpa [Real.norm_eq_abs, abs_exp,
      UpperHalfPlane.ofComplex_apply_of_im_pos hypos] using hAy
  simpa [UpperHalfPlane.ofComplex_apply_of_im_pos hypos] using
    hnorm.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hyim_upper hC.le)) hB)

private theorem normalizedDeriv_isBigO_exp {f : UpperHalfPlane → ℂ} (hf : MDiff f)
    {C : ℝ} (hC : 0 < C)
    (hgrowth : f =O[UpperHalfPlane.atImInfty] fun z ↦ Real.exp (C * z.im)) :
    Derivative.normalizedDerivOfComplex f =O[UpperHalfPlane.atImInfty]
      fun z ↦ Real.exp (C * z.im) := by
  obtain ⟨B₀, hB₀⟩ := hgrowth.bound
  let B := max B₀ 0
  have hB : ∀ᶠ z in UpperHalfPlane.atImInfty,
      ‖f z‖ ≤ B * ‖Real.exp (C * z.im)‖ := hB₀.mono fun z hz ↦
    hz.trans (mul_le_mul_of_nonneg_right (le_max_left B₀ 0) (norm_nonneg _))
  obtain ⟨A, hA⟩ := UpperHalfPlane.atImInfty_mem _ |>.mp hB
  rw [UpperHalfPlane.mdifferentiable_iff] at hf
  refine Asymptotics.IsBigO.of_bound (‖(2 * π * Complex.I)⁻¹‖ * B * Real.exp C) ?_
  apply UpperHalfPlane.atImInfty_mem _ |>.mpr
  refine ⟨max (A + 1) 2, fun z hz ↦ ?_⟩
  have hzA : A + 1 ≤ z.im := (le_max_left _ _).trans hz
  have hz2 : 2 ≤ z.im := (le_max_right _ _).trans hz
  have hsubset := closedBall_one_subset_upperHalfPlane hz2
  have hcircle (y : ℂ) (hy : y ∈ Metric.sphere (z : ℂ) 1) :
      ‖(f ∘ UpperHalfPlane.ofComplex) y‖ ≤ B * Real.exp (C * (z.im + 1)) :=
    norm_comp_ofComplex_le_exp_on_sphere hC (le_max_right B₀ 0) hA hzA hz2 hy
  have hderiv := Complex.norm_cderiv_le (z := (z : ℂ)) (f := f ∘ UpperHalfPlane.ofComplex)
    (M := B * Real.exp (C * (z.im + 1))) zero_lt_one hcircle
  rw [Complex.cderiv_eq_deriv isOpen_upperHalfPlaneSet hf zero_lt_one hsubset] at hderiv
  simp only [Real.norm_eq_abs, abs_exp]
  change ‖(2 * π * Complex.I)⁻¹ * deriv (f ∘ UpperHalfPlane.ofComplex) (z : ℂ)‖ ≤ _
  rw [norm_mul]
  calc
    _ ≤ ‖(2 * π * Complex.I)⁻¹‖ * (B * Real.exp (C * (z.im + 1))) :=
      mul_le_mul_of_nonneg_left (by simpa using hderiv) (norm_nonneg _)
    _ = ‖(2 * π * Complex.I)⁻¹‖ * B * Real.exp C * Real.exp (C * z.im) := by
      rw [show C * (z.im + 1) = C + C * z.im by ring, Real.exp_add]
      ring

/-- Componentwise Serre differentiation commutes with a constant complex matrix.

This is the finite-coordinate form of basis independence; no invertibility or unitarity of the
matrix is required. -/
theorem componentwiseSerreDerivative_mulVec (k : ℤ)
    (M : Matrix (Fin d) (Fin d) ℂ) (F : UpperHalfPlane → Coeff d)
    (hF : ∀ i, MDiff fun z ↦ F z i) :
    componentwiseSerreDerivative k (fun z ↦ M.mulVec (F z)) =
      fun z ↦ M.mulVec (componentwiseSerreDerivative k F z) := by
  funext z i
  change Derivative.serreDerivative k (fun y ↦ ∑ j, M i j * F y j) z =
    ∑ j, M i j * Derivative.serreDerivative k (fun y ↦ F y j) z
  have hsum := serreDerivative_finset_sum Finset.univ (k : ℂ)
    (fun j ↦ M i j • (fun y ↦ F y j))
    (fun j _ ↦ (hF j).const_smul (M i j))
  rw [show (fun y ↦ ∑ j, M i j * F y j) =
      ∑ j, M i j • (fun y ↦ F y j) by ext y; simp [smul_eq_mul]]
  rw [hsum]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  simpa [smul_eq_mul] using
    congrFun (Derivative.serreDerivative_smul (k : ℂ) (M i j) (hF j)) z

/-- Native slash covariance, coordinatewise, preserves a constant matrix representation.

If the coordinates of `F` transform at weight `k` by `ρ`, then their componentwise Serre
derivative transforms at weight `k + 2` by the same matrix `ρ`. The matrix need not be
semisimple or unitary. -/
theorem componentwiseSerreDerivative_slash_equivariant (k : ℤ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (F : UpperHalfPlane → Coeff d)
    (hF : ∀ i, MDiff fun z ↦ F z i) (γ : SL(2, ℤ))
    (hslash : ∀ i, (fun z ↦ F z i) ∣[k] γ = fun z ↦ (ρ.mulVec (F z)) i) :
    ∀ i, (fun z ↦ componentwiseSerreDerivative k F z i) ∣[k + 2] γ =
      fun z ↦ (ρ.mulVec (componentwiseSerreDerivative k F z)) i := by
  intro i
  calc
    (fun z ↦ componentwiseSerreDerivative k F z i) ∣[k + 2] γ =
        Derivative.serreDerivative k ((fun z ↦ F z i) ∣[k] γ) :=
      Derivative.serreDerivative_slash_equivariant (hF i)
    _ = Derivative.serreDerivative k (fun z ↦ (ρ.mulVec (F z)) i) := by rw [hslash i]
    _ = fun z ↦ (ρ.mulVec (componentwiseSerreDerivative k F z)) i := by
      exact congrArg (fun G : UpperHalfPlane → Coeff d ↦ fun z ↦ G z i)
        (componentwiseSerreDerivative_mulVec k ρ F hF)

/-- Componentwise Serre differentiation preserves exponential growth at every supplied cusp.

The index type `κ` represents any chosen family of cusp representatives. Each input coordinate
may have its own growth rate; the conclusion supplies a rate for the corresponding output
coordinate. This uses no semisimplicity or unitarity hypothesis. -/
theorem componentwiseSerreDerivative_exists_isBigO_exp {κ : Type*} (k : ℤ)
    (F : κ → UpperHalfPlane → Coeff d)
    (hF : ∀ c i, MDiff fun z ↦ F c z i)
    (hgrowth : ∀ c i, ∃ C : ℝ,
      (fun z ↦ F c z i) =O[UpperHalfPlane.atImInfty] fun z ↦ Real.exp (C * z.im)) :
    ∀ c i, ∃ C : ℝ,
      (fun z ↦ componentwiseSerreDerivative k (F c) z i) =O[UpperHalfPlane.atImInfty]
        fun z ↦ Real.exp (C * z.im) := by
  intro c i
  obtain ⟨C₀, hC₀⟩ := hgrowth c i
  let C := max C₀ 0 + 1
  have hC : 0 < C := by dsimp [C]; linarith [le_max_right C₀ 0]
  have hmono : (fun z : UpperHalfPlane ↦ Real.exp (C₀ * z.im))
      =O[UpperHalfPlane.atImInfty] fun z ↦ Real.exp (C * z.im) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    apply UpperHalfPlane.atImInfty_mem _ |>.mpr
    refine ⟨0, fun z hz ↦ ?_⟩
    simp only [one_mul, Real.norm_eq_abs, abs_exp]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (le_trans (le_max_left C₀ 0) (le_add_of_nonneg_right zero_le_one)) hz)
  have hg := hC₀.trans hmono
  refine ⟨C, ?_⟩
  apply Asymptotics.IsBigO.sub (normalizedDeriv_isBigO_exp (hF c i) hC hg)
  have hcorr := Asymptotics.IsBigO.mul
    ((Filter.const_boundedAtFilter UpperHalfPlane.atImInfty ((k : ℂ) * 12⁻¹)).mul
      EisensteinSeries.isBoundedAtImInfty_E2) hg
  simpa [Pi.mul_apply, one_mul] using hcorr

/-- The indices that can contribute to the `E₂` convolution at exponent `n`.

The coarse upper bound `n - n₀` is intersected with the exact width condition.  In particular,
this is empty when `n < n₀`, and it works without a separate case for dimension zero. -/
def convolutionIndices (w : ℕ) (n₀ n : ℤ) : Finset ℕ :=
  (Finset.Icc 1 (n - n₀).toNat).filter fun m ↦ n₀ ≤ n - (w * m : ℕ)

/-- The matrix multiplying the old coefficient at exponent `n` in one Serre step. -/
def diagonalStep (w : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (k n : ℤ) :
    Matrix (Fin d) (Fin d) ℂ :=
  (((n : ℂ) / (w : ℂ) - (k : ℂ) / 12) • 1) + ((w : ℂ)⁻¹ • A)

/-- The diagonal step is the normalized mode derivative followed by the constant `E₂` term. -/
theorem diagonalStep_mulVec (w : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (k n : ℤ) (v : Coeff d) :
    (diagonalStep w A k n).mulVec v =
      (((w : ℂ)⁻¹ • (A + (n : ℂ) • 1)).mulVec v) + (-(k : ℂ) / 12) • v := by
  ext i
  simp [diagonalStep, Matrix.add_mulVec, Matrix.smul_mulVec]
  ring

/-- The diagonal step visibly retains the nilpotent term when `A = r I + N`. -/
theorem diagonalStep_add_scalar (w : ℕ) (N : Matrix (Fin d) (Fin d) ℂ)
    (r : ℂ) (k n : ℤ) :
    diagonalStep w (r • 1 + N) k n =
      ((((n : ℂ) + r) / (w : ℂ) - (k : ℂ) / 12) • 1) + ((w : ℂ)⁻¹ • N) := by
  ext i j
  simp [diagonalStep, div_eq_mul_inv]
  ring

/-- Moving an integer scalar from the coefficient index into the matrix exponent does not change
the diagonal step. -/
theorem diagonalStep_integerGauge (w : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (s k n : ℤ) :
    diagonalStep w (A + (s : ℂ) • 1) k n = diagonalStep w A k (n + s) := by
  ext i j
  simp [diagonalStep, div_eq_mul_inv]
  ring

/-- The finite positive-index `E₂` convolution in one Serre step. -/
def e2Convolution (w : ℕ) (k n₀ n : ℤ) (a : ℤ → Coeff d) : Coeff d :=
  (2 * (k : ℂ)) • ∑ m ∈ convolutionIndices w n₀ n,
    (σ 1 m : ℂ) • a (n - (w * m : ℕ))

/-- The coefficient of the native `E₂` product before multiplying by the Serre factor `-k/12`. -/
def e2ProductCoefficient (w : ℕ) (n₀ n : ℤ) (a : ℤ → Coeff d) : Coeff d :=
  a n + ∑ m ∈ convolutionIndices w n₀ n,
    (-24 * (σ 1 m : ℂ)) • a (n - (w * m : ℕ))

/-- Multiplication by the Serre factor turns the native `-24 σ₁` coefficients into the
`2 k σ₁` convolution. -/
theorem neg_weight_smul_e2ProductCoefficient (w : ℕ) (k n₀ n : ℤ)
    (a : ℤ → Coeff d) :
    (-(k : ℂ) / 12) • e2ProductCoefficient w n₀ n a =
      (-(k : ℂ) / 12) • a n + e2Convolution w k n₀ n a := by
  rw [e2ProductCoefficient, smul_add, e2Convolution, Finset.smul_sum, Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  simp only [smul_smul]
  congr 1
  ring

/-- Integer gauge shifts preserve the exact finite set of convolution indices. -/
theorem convolutionIndices_integerGauge (w : ℕ) (s n₀ n : ℤ) :
    convolutionIndices w (n₀ - s) n = convolutionIndices w n₀ (n + s) := by
  ext m
  simp [convolutionIndices]
  constructor <;> omega

/-- The `E₂` convolution commutes with an integer change of gauge. -/
theorem e2Convolution_integerGauge (w : ℕ) (s k n₀ n : ℤ) (a : ℤ → Coeff d) :
    e2Convolution w k (n₀ - s) n (fun j ↦ a (j + s)) =
      e2Convolution w k n₀ (n + s) a := by
  simp only [e2Convolution, convolutionIndices_integerGauge]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  congr 2
  ring

/-- One exact coefficient step for the Serre derivative in a fixed logarithmic gauge. -/
def serreCoefficient (w : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (k n₀ n : ℤ)
    (a : ℤ → Coeff d) : Coeff d :=
  (diagonalStep w A k n).mulVec (a n) + e2Convolution w k n₀ n a

/-- For `A = r I + N`, the exact coefficient visibly retains the full `N / w` term.

No nilpotency index or nilpotency proof occurs in the formula, so the coefficient is independent
of any chosen witness `N ^ ℓ = 0`. -/
theorem serreCoefficient_add_scalar (w : ℕ) (N : Matrix (Fin d) (Fin d) ℂ)
    (r : ℂ) (k n₀ n : ℤ) (a : ℤ → Coeff d) :
    serreCoefficient w (r • 1 + N) k n₀ n a =
      (((((n : ℂ) + r) / (w : ℂ) - (k : ℂ) / 12) • 1) + ((w : ℂ)⁻¹ • N)).mulVec
          (a n) +
        e2Convolution w k n₀ n a := by
  rw [serreCoefficient, diagonalStep_add_scalar]

/-- The discrete Serre coefficient is exactly the normalized derivative coefficient minus
`k / 12` times the native `E₂` product coefficient. -/
theorem serreCoefficient_eq_normalized_sub_E2 (w : ℕ)
    (A : Matrix (Fin d) (Fin d) ℂ) (k n₀ n : ℤ) (a : ℤ → Coeff d) :
    serreCoefficient w A k n₀ n a =
      ((w : ℂ)⁻¹ • (A + (n : ℂ) • 1)).mulVec (a n) +
        (-(k : ℂ) / 12) • e2ProductCoefficient w n₀ n a := by
  rw [serreCoefficient, diagonalStep_mulVec,
    neg_weight_smul_e2ProductCoefficient, add_assoc]

/-- The displayed normalized-derivative-minus-`E₂` rule uniquely determines the complete
coefficient family.  General uniqueness of independently supplied Laurent expansions remains in
the Laurent supplier; this is the exact uniqueness adapter for the logarithmic Serre rule. -/
theorem serreCoefficient_unique (w : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (k n₀ : ℤ) (a b : ℤ → Coeff d)
    (hb : ∀ n, b n = ((w : ℂ)⁻¹ • (A + (n : ℂ) • 1)).mulVec (a n) +
      (-(k : ℂ) / 12) • e2ProductCoefficient w n₀ n a) :
    b = fun n ↦ serreCoefficient w A k n₀ n a := by
  funext n
  rw [hb n, serreCoefficient_eq_normalized_sub_E2]

/-- The coefficient rule is independent of the chosen integer lift of the logarithmic gauge. -/
theorem serreCoefficient_integerGauge (w : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (s k n₀ n : ℤ) (a : ℤ → Coeff d) :
    serreCoefficient w (A + (s : ℂ) • 1) k (n₀ - s) n (fun j ↦ a (j + s)) =
      serreCoefficient w A k n₀ (n + s) a := by
  rw [serreCoefficient, serreCoefficient, diagonalStep_integerGauge,
    e2Convolution_integerGauge]

/-- No convolution index contributes below the supplied lower cutoff. -/
theorem convolutionIndices_eq_empty_of_lt (w : ℕ) {n₀ n : ℤ} (hn : n < n₀) :
    convolutionIndices w n₀ n = ∅ := by
  simp [convolutionIndices, Int.toNat_eq_zero.mpr (sub_nonpos.mpr hn.le)]

/-- A Serre step preserves the same lower cutoff. -/
theorem serreCoefficient_eq_zero_of_lt (w : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (k n₀ n : ℤ) (a : ℤ → Coeff d) (ha : ∀ j < n₀, a j = 0) (hn : n < n₀) :
    serreCoefficient w A k n₀ n a = 0 := by
  simp [serreCoefficient, e2Convolution, convolutionIndices_eq_empty_of_lt w hn, ha n hn]

/-- At the lower cutoff the positive-index `E₂` convolution is empty. -/
theorem serreCoefficient_at_lower (w : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (k n₀ : ℤ) (a : ℤ → Coeff d) :
    serreCoefficient w A k n₀ n₀ a = (diagonalStep w A k n₀).mulVec (a n₀) := by
  simp [serreCoefficient, e2Convolution, convolutionIndices]

/-- Coefficients of the changing-weight Serre iterates. -/
def iterateCoefficients (w : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (k n₀ : ℤ)
    (a : ℤ → Coeff d) : ℕ → ℤ → Coeff d
  | 0 => a
  | j + 1 => fun n ↦ serreCoefficient w A (k + 2 * j) n₀ n
      (iterateCoefficients w A k n₀ a j)

/-- The full finite convolution recursion for the changing-weight Serre iterates. -/
theorem iterateCoefficients_succ (w : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (k n₀ : ℤ) (a : ℤ → Coeff d) (j : ℕ) (n : ℤ) :
    iterateCoefficients w A k n₀ a (j + 1) n =
      (diagonalStep w A (k + 2 * j) n).mulVec (iterateCoefficients w A k n₀ a j n) +
        (2 * ((k + 2 * j : ℤ) : ℂ)) • ∑ m ∈ convolutionIndices w n₀ n,
          (σ 1 m : ℂ) • iterateCoefficients w A k n₀ a j (n - (w * m : ℕ)) := by
  rw [iterateCoefficients]
  unfold serreCoefficient e2Convolution
  rfl

/-- The lower-cutoff vector obtained by the ordered product of diagonal Serre steps. -/
def leadingVector (w : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (k n₀ : ℤ)
    (v : Coeff d) : ℕ → Coeff d
  | 0 => v
  | j + 1 => (diagonalStep w A (k + 2 * j) n₀).mulVec (leadingVector w A k n₀ v j)

/-- The ordered product of the diagonal matrices in the first `j` Serre steps. -/
def leadingOperator (w : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (k n₀ : ℤ) :
    ℕ → Matrix (Fin d) (Fin d) ℂ
  | 0 => 1
  | j + 1 => diagonalStep w A (k + 2 * j) n₀ * leadingOperator w A k n₀ j

/-- The recursive leading vector is the ordered matrix product applied to the initial vector. -/
theorem leadingVector_eq_mulVec (w : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (k n₀ : ℤ) (v : Coeff d) (j : ℕ) :
    leadingVector w A k n₀ v j = (leadingOperator w A k n₀ j).mulVec v := by
  induction j with
  | zero => simp [leadingVector, leadingOperator]
  | succ j ih =>
      rw [leadingVector, leadingOperator, ih, Matrix.mulVec_mulVec]

/-- Every changing-weight iterate retains the original lower cutoff. -/
theorem iterateCoefficients_eq_zero_of_lt (w : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (k n₀ : ℤ) (a : ℤ → Coeff d) (ha : ∀ n < n₀, a n = 0) (j : ℕ) {n : ℤ}
    (hn : n < n₀) : iterateCoefficients w A k n₀ a j n = 0 := by
  induction j generalizing n with
  | zero => exact ha n hn
  | succ j ih =>
      exact serreCoefficient_eq_zero_of_lt w A (k + 2 * j) n₀ n
        (iterateCoefficients w A k n₀ a j) (fun m hm ↦ ih hm) hn

/-- The exact leading-vector recursion for every changing-weight iterate.

No nonvanishing conclusion is made: one of the displayed matrices may kill the current leading
vector. -/
theorem iterateCoefficients_at_lower (w : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (k n₀ : ℤ) (a : ℤ → Coeff d) (j : ℕ) :
    iterateCoefficients w A k n₀ a j n₀ = leadingVector w A k n₀ (a n₀) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
      change serreCoefficient w A (k + 2 * j) n₀ n₀
        (iterateCoefficients w A k n₀ a j) = _
      rw [serreCoefficient_at_lower, leadingVector, ih]

/-- The leading coefficient is the ordered product of all preceding diagonal steps.

This theorem deliberately has no nonzero conclusion. -/
theorem iterateCoefficients_at_lower_eq_mulVec (w : ℕ)
    (A : Matrix (Fin d) (Fin d) ℂ) (k n₀ : ℤ) (a : ℤ → Coeff d) (j : ℕ) :
    iterateCoefficients w A k n₀ a j n₀ =
      (leadingOperator w A k n₀ j).mulVec (a n₀) := by
  rw [iterateCoefficients_at_lower, leadingVector_eq_mulVec]

/-- The finite `E₂` product coefficient is the sum of the full native coefficient sequence
when the supplied Laurent coefficients vanish below `n₀`. -/
private theorem e2CoefficientTerm_eq_zero_of_not_mem (w : ℕ) (n₀ n : ℤ)
    (a : ℤ → Coeff d) (hw : 0 < w) (ha : ∀ j < n₀, a j = 0) (m : ℕ)
    (hm : m ∉ insert 0 (convolutionIndices w n₀ n)) :
    (if m = 0 then 1 else -24 * sigma 1 m : ℂ) • a (n - (w * m : ℕ)) = 0 := by
  have hm0 : m ≠ 0 := by
    intro h
    subst m
    exact hm (Finset.mem_insert_self 0 _)
  have hlt : n - (w * m : ℕ) < n₀ := by
    by_contra h
    have hcut : n₀ ≤ n - (w * m : ℕ) := le_of_not_gt h
    have hmpos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hmle : m ≤ w * m := by
      simpa [Nat.mul_comm] using Nat.le_mul_of_pos_right m hw
    have hmleZ : (m : ℤ) ≤ (w * m : ℕ) := by exact_mod_cast hmle
    have hmnZ : (m : ℤ) ≤ n - n₀ :=
      hmleZ.trans (by omega)
    have hdiff : 0 ≤ n - n₀ := le_trans (by positivity : (0 : ℤ) ≤ m) hmnZ
    have hmupper : m ≤ (n - n₀).toNat := by
      exact (Int.le_toNat hdiff).2 hmnZ
    have hmem : m ∈ convolutionIndices w n₀ n := by
      simp only [convolutionIndices, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hmpos, hmupper⟩, hcut⟩
    exact hm (Finset.mem_insert_of_mem hmem)
  rw [ha _ hlt]
  simp

theorem hasSum_e2ProductCoefficient (w : ℕ) (n₀ n : ℤ) (a : ℤ → Coeff d) (hw : 0 < w)
    (ha : ∀ j < n₀, a j = 0) :
    HasSum
      (fun m : ℕ ↦ (if m = 0 then 1 else -24 * sigma 1 m : ℂ) •
        a (n - (w * m : ℕ)))
      (e2ProductCoefficient w n₀ n a) := by
  let s : Finset ℕ := insert 0 (convolutionIndices w n₀ n)
  have hout : ∀ m ∉ s,
      (if m = 0 then 1 else -24 * sigma 1 m : ℂ) • a (n - (w * m : ℕ)) = 0 := by
    intro m hm
    exact e2CoefficientTerm_eq_zero_of_not_mem w n₀ n a hw ha m (by simpa [s] using hm)
  have hsum :
      HasSum
        (fun m : ℕ ↦ (if m = 0 then 1 else -24 * sigma 1 m : ℂ) •
          a (n - (w * m : ℕ)))
        (∑ m ∈ s, (if m = 0 then 1 else -24 * sigma 1 m : ℂ) •
          a (n - (w * m : ℕ))) :=
    hasSum_sum_of_ne_finset_zero hout
  have hzero : 0 ∉ convolutionIndices w n₀ n := by
    simp [convolutionIndices]
  have hvalue :
      (∑ m ∈ s, (if m = 0 then 1 else -24 * sigma 1 m : ℂ) •
        a (n - (w * m : ℕ))) = e2ProductCoefficient w n₀ n a := by
    rw [show s = insert 0 (convolutionIndices w n₀ n) from rfl,
      Finset.sum_insert hzero]
    simp only [Nat.mul_zero, Nat.cast_zero, sub_zero, one_smul,
      e2ProductCoefficient, ite_true]
    congr 1
    apply Finset.sum_congr rfl
    intro m hm
    have hmdata : (1 ≤ m ∧ m ≤ (n - n₀).toNat) ∧ n₀ ≤ n - (w * m : ℕ) := by
      simpa [convolutionIndices] using hm
    have hm0 : m ≠ 0 := by
      exact Nat.ne_of_gt hmdata.1.1
    simp [hm0]
  rwa [hvalue] at hsum

private def shiftedIndexFiberEquiv (w : ℕ) (n : ℤ) :
    ℕ ≃ {p : ℕ × ℤ // p.2 + (w * p.1 : ℕ) = n} where
  toFun m := ⟨(m, n - (w * m : ℕ)), by simp⟩
  invFun p := p.val.1
  left_inv m := rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · dsimp
      omega

private theorem hasSum_E2_shiftedFiber (w : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (n₀ n : ℤ)
    (a : ℤ → Coeff d) (hw : 0 < w) (ha : ∀ j < n₀, a j = 0) (z : ℂ) :
    HasSum
      (fun p : {p : ℕ × ℤ // p.2 + (w * p.1 : ℕ) = n} ↦
        (if p.val.1 = 0 then 1 else -24 * sigma 1 p.val.1 : ℂ) •
          logarithmicMode w A n (a p.val.2) z)
      (logarithmicMode w A n (e2ProductCoefficient w n₀ n a) z) := by
  let L : Coeff d →L[ℂ] Coeff d :=
    ContinuousLinearMap.mk (Matrix.mulVecLin (NormedSpace.exp (z • modeExponent w A n)))
      (Matrix.mulVecLin
        (NormedSpace.exp (z • modeExponent w A n))).continuous_of_finiteDimensional
  have hmapped := (hasSum_e2ProductCoefficient w n₀ n a hw ha).map L L.continuous
  apply (shiftedIndexFiberEquiv w n).hasSum_iff.mp
  refine HasSum.congr_fun hmapped fun m ↦ ?_
  by_cases hm : m = 0
  · simp [hm, shiftedIndexFiberEquiv, L, logarithmicMode]
  · simp only [shiftedIndexFiberEquiv, Equiv.coe_fn_mk, hm, ite_false,
      Int.natCast_mul, neg_mul, ite_smul, one_smul, _root_.neg_smul,
      Function.comp_apply, Nat.cast_mul, L, ContinuousLinearMap.coe_mk', Matrix.mulVecLin_apply,
      logarithmicMode, Matrix.mulVec_neg, Matrix.mulVec_smul]

private def shiftedE2ModeTerm (w : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (a : ℤ → Coeff d) (z : ℂ) (p : ℕ × ℤ) : Coeff d :=
  (if p.1 = 0 then 1 else -24 * sigma 1 p.1 : ℂ) •
    logarithmicMode w A (p.2 + (w * p.1 : ℕ)) (a p.2) z

private def e2CoefficientMode (w : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (n₀ : ℤ) (a : ℤ → Coeff d) (z : ℂ) (n : ℤ) : Coeff d :=
  logarithmicMode w A n (e2ProductCoefficient w n₀ n a) z

private theorem hasSum_shiftedE2ModeTerm_fiber (w : ℕ)
    (A : Matrix (Fin d) (Fin d) ℂ) (n₀ n : ℤ) (a : ℤ → Coeff d)
    (hw : 0 < w) (ha : ∀ j < n₀, a j = 0) (z : ℂ) :
    HasSum
      (fun p : {p : ℕ × ℤ // p.2 + (w * p.1 : ℕ) = n} ↦
        shiftedE2ModeTerm w A a z p)
      (e2CoefficientMode w A n₀ a z n) := by
  simpa only [e2CoefficientMode] using
    HasSum.congr_fun (hasSum_E2_shiftedFiber w A n₀ n a hw ha z) fun p ↦ by
      simp only [shiftedE2ModeTerm]
      rw [p.property]

private theorem hasSum_E2_coefficients_of_shifted (w : ℕ)
    (A : Matrix (Fin d) (Fin d) ℂ) (n₀ : ℤ) (a : ℤ → Coeff d)
    (hw : 0 < w) (ha : ∀ j < n₀, a j = 0) (z : ℂ) {v : Coeff d}
    (hE : HasSum (shiftedE2ModeTerm w A a z) v) :
    HasSum (e2CoefficientMode w A n₀ a z) v := by
  refine HasSum.congr_fun
    (hE.tsum_fiberwise fun p : ℕ × ℤ ↦ p.2 + (w * p.1 : ℕ)) fun n ↦ ?_
  exact (hasSum_shiftedE2ModeTerm_fiber w A n₀ n a hw ha z).tsum_eq.symm

/-- The logarithmic Laurent series whose coefficients are the exact discrete Serre step. -/
def serreCoefficientSeries (w : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (k n₀ : ℤ) (a : ℤ → Coeff d) (z : ℂ) : Coeff d :=
  ∑' n : ℤ, logarithmicMode w A n (serreCoefficient w A k n₀ n a) z

/-- The native componentwise Serre derivative has the Laurent expansion with the exact
`serreCoefficient` coefficient family. -/
theorem componentwiseSerreDerivative_logarithmicSeries_eq_serreCoefficientSeries
    {U : Set ℂ} (hU : IsOpen U) (k : ℤ) (w : ℕ)
    (A : Matrix (Fin d) (Fin d) ℂ) (n₀ : ℤ) (a : ℤ → Coeff d)
    (u : ℤ → ℝ) (hu : Summable u)
    (hbound : ∀ n z, z ∈ U → ‖logarithmicMode w A n (a n) z‖ ≤ u n)
    (ha : ∀ j < n₀, a j = 0) (z : UpperHalfPlane) (hz : (z : ℂ) ∈ U)
    (hw : 0 < w) :
    componentwiseSerreDerivative k (fun τ ↦ logarithmicSeries w A a (τ : ℂ)) z =
      serreCoefficientSeries (d := d) w A k n₀ a (z : ℂ) := by
  let e : ℕ → ℂ := fun m ↦ (if m = 0 then 1 else -24 * sigma 1 m : ℂ) •
    Complex.exp (2 * (π : ℂ) * Complex.I * (z : ℂ)) ^ m
  have he : Summable e := by
    simpa [e, Function.Periodic.qParam] using
      (EisensteinSeries.hasSum_qExpansion_E2 (z := z)).summable
  have hm : Summable fun n : ℤ ↦ logarithmicMode w A n (a n) (z : ℂ) :=
    hu.of_norm_bounded fun n ↦ hbound n z hz
  have hprod : Summable fun p : ℕ × ℤ ↦ e p.1 •
      logarithmicMode w A p.2 (a p.2) (z : ℂ) := by
    apply Summable.of_norm_bounded
      (he.norm.mul_of_nonneg hm.norm (fun _ ↦ norm_nonneg _) fun _ ↦ norm_nonneg _)
    exact fun p ↦ norm_smul_le _ _
  have hD := hasSum_normalizedDeriv_logarithmicSeries hU w A a u hu hbound hz
  have hE := hasSum_E2_smul_logarithmicSeries z w A a hw.ne' (by simpa [e] using hprod)
  have hE' : HasSum (shiftedE2ModeTerm w A a (z : ℂ))
      (EisensteinSeries.E2 z • logarithmicSeries w A a (z : ℂ)) := by
    change HasSum
      (fun p : ℕ × ℤ ↦ (if p.1 = 0 then 1 else -24 * sigma 1 p.1 : ℂ) •
        logarithmicMode w A (p.2 + (w * p.1 : ℕ)) (a p.2) (z : ℂ))
      (EisensteinSeries.E2 z • logarithmicSeries w A a (z : ℂ))
    exact hE
  have hEc := hasSum_E2_coefficients_of_shifted w A n₀ a hw ha (z : ℂ) hE'
  have hCoeff := hD.add (hEc.const_smul (-(k : ℂ) / 12))
  have hCoeff' : HasSum
      (fun n : ℤ ↦ logarithmicMode w A n (serreCoefficient w A k n₀ n a) (z : ℂ))
      ((2 * π * Complex.I)⁻¹ • deriv (logarithmicSeries w A a) (z : ℂ) +
        (-(k : ℂ) / 12) •
          (EisensteinSeries.E2 z • logarithmicSeries w A a (z : ℂ))) := by
    refine HasSum.congr_fun hCoeff fun n ↦ ?_
    rw [serreCoefficient_eq_normalized_sub_E2]
    simp [e2CoefficientMode, logarithmicMode, Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [componentwiseSerreDerivative_logarithmicSeries_eq hU k w A a u hu hbound z hz hw.ne',
    hD.tsum_eq, hE.tsum_eq, serreCoefficientSeries]
  exact hCoeff'.tsum_eq.symm

end

end TauCeti.LogarithmicSerreCoefficients
