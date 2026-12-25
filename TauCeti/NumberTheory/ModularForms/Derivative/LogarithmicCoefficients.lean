/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
public import TauCeti.Analysis.Calculus.Deriv.Matrix
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Topology.Algebra.Module.Matrix
public import TauCeti.NumberTheory.ModularForms.Derivative.Componentwise
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Serre coefficients for logarithmic cusp blocks

This file retains the full A/w matrix contribution in a logarithmic Fourier mode.
For A = r I + N the extra nilpotent contribution N/w vanishes when N = 0; the
scalar shift r/w remains. The file proves termwise differentiation, the Serre
coefficient rule, lower-cutoff preservation, formal changing-weight iteration,
and its ordered leading product. General componentwise covariance and growth
are imported from `TauCeti.NumberTheory.ModularForms.Derivative.Componentwise`.

The analytic endpoints assume independently supplied normal convergence and a
finite negative part. They construct neither an automorphic carrier nor an expansion.
For diagonal A with entries rᵢ, the normalized mode derivative has coordinate shift (n + rᵢ)/w.

## References

* Knopp and Mason, *Logarithmic vector-valued modular forms*, arXiv:0910.3976v1,
  §2.2, Theorem 2.2, pp.4–6: logarithmic Fourier expansions; pp.6–7 define the
  logarithmic holomorphic forms, and p.17 equation (41) gives their componentwise
  modular derivative. Their global setting uses integral weights and unit-circle
  eigenvalues of the translation matrix.
* Gannon, *The theory of vector-valued modular forms for the modular group*,
  arXiv:1310.4458v1, §2.4, equation (15), p.7: Serre normalization and covariance.
  The paper assumes diagonal translation on p.6.

The general nonsemisimple coefficient calculation below is derived here, not
quoted from either paper; the stated expansion hypotheses are inputs.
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

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coefficient space indexed by the chosen basis type. -/
abbrev Coeff (ι : Type*) := ι → ℂ

/-- The constant infinitesimal generator of the `n`th logarithmic Fourier mode. -/
def modeExponent (w : ℕ) (A : Matrix ι ι ℂ) (n : ℤ) :
    Matrix ι ι ℂ :=
  (2 * π * Complex.I) • ((w : ℂ)⁻¹ • (A + (n : ℂ) • 1))

omit [Fintype ι] in
/-- Increasing the Fourier index by `w * m` adds the scalar exponent of `q^m`. -/
theorem modeExponent_add_width (w : ℕ) (A : Matrix ι ι ℂ)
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

/-- A single holomorphic logarithmic Fourier mode, written using the matrix exponential. -/
def logarithmicMode (w : ℕ) (A : Matrix ι ι ℂ)
    (n : ℤ) (v : Coeff ι) (z : ℂ) : Coeff ι :=
  (NormedSpace.exp (z • modeExponent w A n)).mulVec v

/-- Multiplication by `q^m` shifts the logarithmic Fourier index by exactly `w * m`. -/
theorem logarithmicMode_add_width (w : ℕ) (A : Matrix ι ι ℂ)
    (n : ℤ) (m : ℕ) (v : Coeff ι) (z : ℂ) (hw : w ≠ 0) :
    logarithmicMode w A (n + (w * m : ℕ)) v z =
      Complex.exp (2 * π * Complex.I * (m : ℂ) * z) • logarithmicMode w A n v z := by
  simp only [logarithmicMode, modeExponent_add_width w A n m hw, smul_add, smul_smul]
  rw [Matrix.exp_add_of_commute]
  · rw [← Matrix.mulVec_mulVec,
      Matrix.exp_mulVec_of_mulVec_eq_smul (show
        (((z * (2 * π * Complex.I * (m : ℂ))) • (1 : Matrix ι ι ℂ))).mulVec v =
          (2 * π * Complex.I * (m : ℂ) * z) • v by
            ext i
            rw [Matrix.smul_mulVec, Matrix.one_mulVec]
            simp only [Pi.smul_apply, smul_eq_mul]
            ring),
      Matrix.mulVec_smul]
    rw [← Complex.exp_eq_exp_ℂ]
  · exact (Commute.one_right _).smul_right _

/-- The actual complex derivative of one logarithmic Fourier mode. -/
theorem hasDerivAt_logarithmicMode (w : ℕ) (A : Matrix ι ι ℂ)
    (n : ℤ) (v : Coeff ι) (z : ℂ) :
    HasDerivAt (logarithmicMode w A n v)
      ((NormedSpace.exp (z • modeExponent w A n) * modeExponent w A n).mulVec v) z := by
  unfold logarithmicMode
  simpa using
    Matrix.hasDerivAt_mulVec_of_entries
      (fun i j ↦ Matrix.hasDerivAt_exp_smul_apply (modeExponent w A n) i j z)
      (hasDerivAt_const z v)

/-- The native normalized derivative of one mode retains the same matrix-exponential gauge.

Its new coefficient is exactly `((A + n I) / w) v`; in particular, the full matrix `A`, rather
than only its scalar part, contributes. -/
theorem normalizedDeriv_logarithmicMode (w : ℕ) (A : Matrix ι ι ℂ)
    (n : ℤ) (v : Coeff ι) (z : ℂ) :
    (2 * π * Complex.I)⁻¹ • deriv (logarithmicMode w A n v) z =
      logarithmicMode w A n
        (((w : ℂ)⁻¹ • (A + (n : ℂ) • 1)).mulVec v) z := by
  rw [(hasDerivAt_logarithmicMode w A n v z).deriv]
  simp only [logarithmicMode, modeExponent, Matrix.mulVec_mulVec]
  rw [Matrix.mul_smul, Matrix.smul_mulVec, smul_smul, inv_mul_cancel₀, one_smul]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private theorem e2Term_smul_logarithmicMode_eq_shifted (z : UpperHalfPlane) (w : ℕ)
    (A : Matrix ι ι ℂ) (n : ℤ) (v : Coeff ι) (m : ℕ) (hw : w ≠ 0) :
    (((if m = 0 then 1 else -24 * σ 1 m : ℂ) •
        Complex.exp (2 * (π : ℂ) * Complex.I * (z : ℂ)) ^ m) •
      logarithmicMode w A n v (z : ℂ)) =
      (if m = 0 then 1 else -24 * σ 1 m : ℂ) •
        logarithmicMode w A (n + (w * m : ℕ)) v (z : ℂ) := by
  rw [logarithmicMode_add_width w A n m v (z : ℂ) hw]
  simp only [smul_smul]
  congr 2
  rw [← Complex.exp_mul_natCast]
  congr 1
  ring

/-- The native `E₂` product can be indexed directly by shifted logarithmic modes. -/
theorem hasSum_E2_smul_logarithmicMode_shifted (z : UpperHalfPlane) (w : ℕ)
    (A : Matrix ι ι ℂ) (n : ℤ) (v : Coeff ι) (hw : w ≠ 0) :
    HasSum
      (fun m : ℕ ↦ (if m = 0 then 1 else -24 * σ 1 m : ℂ) •
        logarithmicMode w A (n + (w * m : ℕ)) v (z : ℂ))
      (EisensteinSeries.E2 z • logarithmicMode w A n v (z : ℂ)) := by
  refine HasSum.congr_fun
    ((EisensteinSeries.hasSum_qExpansion_E2 (z := z)).smul_const _) fun m ↦ ?_
  exact (e2Term_smul_logarithmicMode_eq_shifted z w A n v m hw).symm

/-- The actual sum of all logarithmic Fourier modes attached to a coefficient family. -/
def logarithmicSeries (w : ℕ) (A : Matrix ι ι ℂ)
    (a : ℤ → Coeff ι) (z : ℂ) : Coeff ι :=
  ∑' n : ℤ, logarithmicMode w A n (a n) z

theorem logarithmicSeries_apply (w : ℕ) (A : Matrix ι ι ℂ)
    (a : ℤ → Coeff ι) (z : ℂ) :
    logarithmicSeries w A a z = ∑' n : ℤ, logarithmicMode w A n (a n) z := (rfl)

/-- Finite partial sums of a normally convergent logarithmic series have derivatives converging
locally uniformly on the same open region, hence uniformly on every smaller compact region. -/
theorem tendstoLocallyUniformlyOn_deriv_logarithmicSeries {U : Set ℂ} (hU : IsOpen U)
    (w : ℕ) (A : Matrix ι ι ℂ) (a : ℤ → Coeff ι)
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

private theorem summable_E2_prod_logarithmicMode (w : ℕ)
    (A : Matrix ι ι ℂ) (a : ℤ → Coeff ι)
    (z : UpperHalfPlane)
    (hm : Summable fun n : ℤ ↦ logarithmicMode w A n (a n) (z : ℂ)) :
    Summable fun p : ℕ × ℤ ↦
      (((if p.1 = 0 then 1 else -24 * σ 1 p.1 : ℂ) •
          Complex.exp (2 * (π : ℂ) * Complex.I * (z : ℂ)) ^ p.1) •
        logarithmicMode w A p.2 (a p.2) (z : ℂ)) := by
  have he : Summable fun m : ℕ ↦
      (if m = 0 then 1 else -24 * σ 1 m : ℂ) •
        Complex.exp (2 * (π : ℂ) * Complex.I * (z : ℂ)) ^ m := by
    simpa [Function.Periodic.qParam] using
      (EisensteinSeries.hasSum_qExpansion_E2 (z := z)).summable
  apply Summable.of_norm_bounded
    (he.norm.mul_of_nonneg hm.norm (fun _ ↦ norm_nonneg _) fun _ ↦ norm_nonneg _)
  exact fun p ↦ norm_smul_le _ _

/-- For a summable mode family, E₂ times the logarithmic series is the
double sum of the modes whose indices are shifted by multiples of the cusp width. -/
theorem hasSum_E2_smul_logarithmicSeries (z : UpperHalfPlane) (w : ℕ)
    (A : Matrix ι ι ℂ) (a : ℤ → Coeff ι) (hw : w ≠ 0)
    (hm : Summable fun n : ℤ ↦ logarithmicMode w A n (a n) (z : ℂ)) :
    HasSum
      (fun p : ℕ × ℤ ↦ (if p.1 = 0 then 1 else -24 * σ 1 p.1 : ℂ) •
        logarithmicMode w A (p.2 + (w * p.1 : ℕ)) (a p.2) (z : ℂ))
      (EisensteinSeries.E2 z • logarithmicSeries w A a (z : ℂ)) := by
  have hprod := summable_E2_prod_logarithmicMode w A a z hm
  have hseries : HasSum (fun n : ℤ ↦ logarithmicMode w A n (a n) (z : ℂ))
      (logarithmicSeries w A a (z : ℂ)) := by
    simpa [logarithmicSeries] using hm.hasSum
  have hraw := (EisensteinSeries.hasSum_qExpansion_E2 (z := z)).smul hseries hprod
  refine HasSum.congr_fun hraw fun p ↦ ?_
  exact (e2Term_smul_logarithmicMode_eq_shifted z w A p.2 (a p.2) p.1 hw).symm

/-- Termwise normalized differentiation of a normally convergent logarithmic Laurent expansion.

The summable majorant is precisely the independently supplied normal-convergence datum.  The
conclusion proves convergence of the derivative series on every open region on which that datum
holds; it does not assume an expansion theorem or construct an automorphic carrier. -/
theorem hasSum_normalizedDeriv_logarithmicSeries {U : Set ℂ} (hU : IsOpen U)
    (w : ℕ) (A : Matrix ι ι ℂ) (a : ℤ → Coeff ι)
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

/-- The native componentwise Serre derivative of a normally convergent logarithmic series is
the sum of its normalized derivative modes and its shifted native `E₂` product modes. -/
theorem componentwiseSerreDerivative_logarithmicSeries_eq_split {U : Set ℂ} (hU : IsOpen U)
    (k : ℂ) (w : ℕ) (A : Matrix ι ι ℂ) (a : ℤ → Coeff ι)
    (u : ℤ → ℝ) (hu : Summable u)
    (hbound : ∀ n z, z ∈ U → ‖logarithmicMode w A n (a n) z‖ ≤ u n)
    (z : UpperHalfPlane) (hz : (z : ℂ) ∈ U) (hw : w ≠ 0) :
    componentwiseSerreDerivative k (fun τ ↦ logarithmicSeries w A a (τ : ℂ)) z =
      (∑' n : ℤ, logarithmicMode w A n
        (((w : ℂ)⁻¹ • (A + (n : ℂ) • 1)).mulVec (a n)) (z : ℂ)) +
      (-(k : ℂ) / 12) • ∑' p : ℕ × ℤ,
        (if p.1 = 0 then 1 else -24 * σ 1 p.1 : ℂ) •
          logarithmicMode w A (p.2 + (w * p.1 : ℕ)) (a p.2) (z : ℂ) := by
  have hm : Summable fun n : ℤ ↦ logarithmicMode w A n (a n) (z : ℂ) :=
    hu.of_norm_bounded fun n ↦ hbound n z hz
  have hD := hasSum_normalizedDeriv_logarithmicSeries hU w A a u hu hbound hz
  have hE := hasSum_E2_smul_logarithmicSeries z w A a hw hm
  rw [hD.tsum_eq, hE.tsum_eq]
  have hdiff : DifferentiableAt ℂ (logarithmicSeries w A a) (z : ℂ) :=
    (Complex.differentiableOn_tsum_of_summable_norm hu
      (fun n y _ ↦ (hasDerivAt_logarithmicMode w A n (a n) y).differentiableAt
        |>.differentiableWithinAt) hU hbound).differentiableAt (hU.mem_nhds hz)
  ext i
  have hrestrict :
      ((fun τ : UpperHalfPlane ↦ logarithmicSeries w A a (τ : ℂ) i) ∘
          UpperHalfPlane.ofComplex) =ᶠ[nhds (z : ℂ)]
        fun y ↦ logarithmicSeries w A a y i :=
    (UpperHalfPlane.eventuallyEq_coe_comp_ofComplex z.im_pos).fun_comp
      fun y ↦ logarithmicSeries w A a y i
  have hderiv_i : deriv (fun y ↦ logarithmicSeries w A a y i) (z : ℂ) =
      deriv (logarithmicSeries w A a) (z : ℂ) i := by
    exact (congrFun (deriv_pi fun j ↦
      (differentiableAt_apply j _).comp (z : ℂ) hdiff) i).symm
  rw [componentwiseSerreDerivative_apply, Derivative.serreDerivative_apply,
    Derivative.normalizedDerivOfComplex, hrestrict.deriv_eq,
    hderiv_i]
  simp [smul_eq_mul]
  ring

/-- The indices that can contribute to the `E₂` convolution at exponent `n`.

The coarse upper bound `n - n₀` is intersected with the exact width condition.  In particular,
this is empty when `n < n₀`. -/
def convolutionIndices (w : ℕ) (n₀ n : ℤ) : Finset ℕ :=
  (Finset.Icc 1 (n - n₀).toNat).filter fun m ↦ n₀ ≤ n - (w * m : ℕ)

/-- Membership imposes positivity, the coarse upper bound and the exact shifted cutoff. -/
@[simp] theorem mem_convolutionIndices (w : ℕ) (n₀ n : ℤ) (m : ℕ) :
    m ∈ convolutionIndices w n₀ n ↔
      1 ≤ m ∧ m ≤ (n - n₀).toNat ∧ n₀ ≤ n - (w * m : ℕ) := by
  simp only [convolutionIndices, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- Raising the lower cutoff can only remove convolution indices. -/
theorem convolutionIndices_mono_cutoff (w : ℕ) {n₀' n₀ n : ℤ} (hn₀ : n₀' ≤ n₀) :
    convolutionIndices w n₀ n ⊆ convolutionIndices w n₀' n := by
  intro m hm
  rw [mem_convolutionIndices] at hm ⊢
  exact ⟨hm.1, hm.2.1.trans (Int.toNat_le_toNat (by omega)), by omega⟩

/-- The matrix multiplying the old coefficient at exponent `n` in one Serre step. -/
def serreFactor (w : ℕ) (A : Matrix ι ι ℂ) (k : ℂ) (n : ℤ) :
    Matrix ι ι ℂ :=
  (((n : ℂ) / (w : ℂ) - (k : ℂ) / 12) • 1) + ((w : ℂ)⁻¹ • A)

/-- The Serre factor combines the normalized mode derivative with the constant `E₂` term. -/
theorem serreFactor_mulVec (w : ℕ) (A : Matrix ι ι ℂ)
    (k : ℂ) (n : ℤ) (v : Coeff ι) :
    (serreFactor w A k n).mulVec v =
      (((w : ℂ)⁻¹ • (A + (n : ℂ) • 1)).mulVec v) + (-(k : ℂ) / 12) • v := by
  ext i
  simp [serreFactor, Matrix.add_mulVec, Matrix.smul_mulVec]
  ring

omit [Fintype ι] in
/-- The Serre factor retains the nilpotent term when `A = r I + N`. -/
theorem serreFactor_smul_one_add (w : ℕ) (N : Matrix ι ι ℂ)
    (r : ℂ) (k : ℂ) (n : ℤ) :
    serreFactor w (r • 1 + N) k n =
      ((((n : ℂ) + r) / (w : ℂ) - (k : ℂ) / 12) • 1) + ((w : ℂ)⁻¹ • N) := by
  ext i j
  simp [serreFactor, div_eq_mul_inv]
  ring

omit [Fintype ι] in
/-- Moving an integer scalar from the coefficient index into the matrix exponent does not change
the Serre factor. -/
theorem serreFactor_integerGauge (w : ℕ) (A : Matrix ι ι ℂ)
    (s : ℤ) (k : ℂ) (n : ℤ) :
    serreFactor w (A + (s : ℂ) • 1) k n = serreFactor w A k (n + s) := by
  ext i j
  simp [serreFactor, div_eq_mul_inv]
  ring

/-- The finite positive-index `E₂` convolution in one Serre step. -/
def e2Convolution (w : ℕ) (k : ℂ) (n₀ n : ℤ) (a : ℤ → Coeff ι) : Coeff ι :=
  (2 * (k : ℂ)) • ∑ m ∈ convolutionIndices w n₀ n,
    (σ 1 m : ℂ) • a (n - (w * m : ℕ))

/-- The coefficient of the native `E₂` product before multiplying by the Serre factor `-k/12`. -/
def e2ProductCoefficient (w : ℕ) (n₀ n : ℤ) (a : ℤ → Coeff ι) : Coeff ι :=
  a n + ∑ m ∈ convolutionIndices w n₀ n,
    (-24 * (σ 1 m : ℂ)) • a (n - (w * m : ℕ))

private theorem shifted_lt_cutoff_of_mem_not_mem (w : ℕ) {n₀' n₀ n : ℤ}
    (hw : 0 < w) {m : ℕ} (hm : m ∈ convolutionIndices w n₀' n)
    (hm' : m ∉ convolutionIndices w n₀ n) : n - (w * m : ℕ) < n₀ := by
  have hmle : m ≤ w * m := by
    simpa [Nat.mul_comm] using Nat.le_mul_of_pos_right m hw
  have hmleZ : (m : ℤ) ≤ (w * m : ℕ) := by exact_mod_cast hmle
  rw [mem_convolutionIndices] at hm
  simp only [mem_convolutionIndices] at hm'
  omega

omit [Fintype ι] [DecidableEq ι] in
/-- The finite E₂ convolution is independent of a lower cutoff below the actual support. -/
theorem e2Convolution_eq_of_cutoff_le (w : ℕ) (k : ℂ) {n₀' n₀ n : ℤ}
    (a : ℤ → Coeff ι) (hw : 0 < w) (hn₀ : n₀' ≤ n₀) (ha : ∀ j < n₀, a j = 0) :
    e2Convolution w k n₀' n a = e2Convolution w k n₀ n a := by
  unfold e2Convolution
  congr 1
  symm
  apply Finset.sum_subset (convolutionIndices_mono_cutoff w hn₀)
  intro m hm hm'
  rw [ha _ (shifted_lt_cutoff_of_mem_not_mem w hw hm hm')]
  simp

omit [Fintype ι] [DecidableEq ι] in
/-- The native E₂ product coefficient is independent of a cutoff below the actual support. -/
theorem e2ProductCoefficient_eq_of_cutoff_le (w : ℕ) {n₀' n₀ n : ℤ}
    (a : ℤ → Coeff ι) (hw : 0 < w) (hn₀ : n₀' ≤ n₀) (ha : ∀ j < n₀, a j = 0) :
    e2ProductCoefficient w n₀' n a = e2ProductCoefficient w n₀ n a := by
  unfold e2ProductCoefficient
  congr 1
  symm
  apply Finset.sum_subset (convolutionIndices_mono_cutoff w hn₀)
  intro m hm hm'
  rw [ha _ (shifted_lt_cutoff_of_mem_not_mem w hw hm hm')]
  simp

omit [Fintype ι] [DecidableEq ι] in
/-- Multiplication by the Serre factor turns the native `-24 σ₁` coefficients into the
`2 k σ₁` convolution. -/
theorem neg_weight_smul_e2ProductCoefficient (w : ℕ) (k : ℂ) (n₀ n : ℤ)
    (a : ℤ → Coeff ι) :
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

omit [Fintype ι] [DecidableEq ι] in
/-- The `E₂` convolution commutes with an integer change of gauge. -/
theorem e2Convolution_integerGauge (w : ℕ) (s : ℤ) (k : ℂ) (n₀ n : ℤ) (a : ℤ → Coeff ι) :
    e2Convolution w k (n₀ - s) n (fun j ↦ a (j + s)) =
      e2Convolution w k n₀ (n + s) a := by
  simp only [e2Convolution, convolutionIndices_integerGauge]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  congr 2
  ring

/-- One exact coefficient step for the Serre derivative in a fixed logarithmic gauge. -/
def serreCoefficient (w : ℕ) (A : Matrix ι ι ℂ) (k : ℂ) (n₀ n : ℤ)
    (a : ℤ → Coeff ι) : Coeff ι :=
  (serreFactor w A k n).mulVec (a n) + e2Convolution w k n₀ n a

/-- A Serre coefficient is independent of a lower cutoff below the actual support. -/
theorem serreCoefficient_eq_of_cutoff_le (w : ℕ) (A : Matrix ι ι ℂ) (k : ℂ)
    {n₀' n₀ n : ℤ} (a : ℤ → Coeff ι) (hw : 0 < w) (hn₀ : n₀' ≤ n₀)
    (ha : ∀ j < n₀, a j = 0) :
    serreCoefficient w A k n₀' n a = serreCoefficient w A k n₀ n a := by
  rw [serreCoefficient, serreCoefficient, e2Convolution_eq_of_cutoff_le w k a hw hn₀ ha]

/-- For `A = r I + N`, the exact coefficient visibly retains the full `N / w` term.

No nilpotency index or nilpotency proof occurs in the formula, so the coefficient is independent
of any chosen witness `N ^ ℓ = 0`. -/
theorem serreCoefficient_smul_one_add (w : ℕ) (N : Matrix ι ι ℂ)
    (r : ℂ) (k : ℂ) (n₀ n : ℤ) (a : ℤ → Coeff ι) :
    serreCoefficient w (r • 1 + N) k n₀ n a =
      (((((n : ℂ) + r) / (w : ℂ) - (k : ℂ) / 12) • 1) + ((w : ℂ)⁻¹ • N)).mulVec
          (a n) +
        e2Convolution w k n₀ n a := by
  rw [serreCoefficient, serreFactor_smul_one_add]

/-- The discrete Serre coefficient is exactly the normalized derivative coefficient minus
`k / 12` times the native `E₂` product coefficient. -/
theorem serreCoefficient_eq_mulVec_add_smul_e2ProductCoefficient (w : ℕ)
    (A : Matrix ι ι ℂ) (k : ℂ) (n₀ n : ℤ) (a : ℤ → Coeff ι) :
    serreCoefficient w A k n₀ n a =
      ((w : ℂ)⁻¹ • (A + (n : ℂ) • 1)).mulVec (a n) +
        (-(k : ℂ) / 12) • e2ProductCoefficient w n₀ n a := by
  rw [serreCoefficient, serreFactor_mulVec,
    neg_weight_smul_e2ProductCoefficient, add_assoc]

/-- The coefficient rule is independent of the chosen integer lift of the logarithmic gauge. -/
theorem serreCoefficient_integerGauge (w : ℕ) (A : Matrix ι ι ℂ)
    (s : ℤ) (k : ℂ) (n₀ n : ℤ) (a : ℤ → Coeff ι) :
    serreCoefficient w (A + (s : ℂ) • 1) k (n₀ - s) n (fun j ↦ a (j + s)) =
      serreCoefficient w A k n₀ (n + s) a := by
  rw [serreCoefficient, serreCoefficient, serreFactor_integerGauge,
    e2Convolution_integerGauge]

/-- No convolution index contributes below the supplied lower cutoff. -/
theorem convolutionIndices_eq_empty_of_lt (w : ℕ) {n₀ n : ℤ} (hn : n < n₀) :
    convolutionIndices w n₀ n = ∅ := by
  simp [convolutionIndices, Int.toNat_eq_zero.mpr (sub_nonpos.mpr hn.le)]

/-- A Serre step preserves the same lower cutoff. -/
theorem serreCoefficient_eq_zero_of_lt (w : ℕ) (A : Matrix ι ι ℂ)
    (k : ℂ) (n₀ n : ℤ) (a : ℤ → Coeff ι) (ha : ∀ j < n₀, a j = 0) (hn : n < n₀) :
    serreCoefficient w A k n₀ n a = 0 := by
  simp [serreCoefficient, e2Convolution, convolutionIndices_eq_empty_of_lt w hn, ha n hn]

/-- At the lower cutoff the positive-index `E₂` convolution is empty. -/
theorem serreCoefficient_at_lower (w : ℕ) (A : Matrix ι ι ℂ)
    (k : ℂ) (n₀ : ℤ) (a : ℤ → Coeff ι) :
    serreCoefficient w A k n₀ n₀ a = (serreFactor w A k n₀).mulVec (a n₀) := by
  simp [serreCoefficient, e2Convolution, convolutionIndices]

/-- Formal iteration of the coefficient rule at weights k, k+2, …; only the one-step
analytic identification is established in this file. -/
def iterateCoefficients (w : ℕ) (A : Matrix ι ι ℂ) (k : ℂ) (n₀ : ℤ)
    (a : ℤ → Coeff ι) : ℕ → ℤ → Coeff ι
  | 0 => a
  | j + 1 => fun n ↦ serreCoefficient w A (k + 2 * j) n₀ n
      (iterateCoefficients w A k n₀ a j)

/-- The finite convolution recursion for the formal changing-weight coefficient iteration. -/
theorem iterateCoefficients_succ (w : ℕ) (A : Matrix ι ι ℂ)
    (k : ℂ) (n₀ : ℤ) (a : ℤ → Coeff ι) (j : ℕ) (n : ℤ) :
    iterateCoefficients w A k n₀ a (j + 1) n =
      (serreFactor w A (k + 2 * j) n).mulVec (iterateCoefficients w A k n₀ a j n) +
        (2 * (k + 2 * (j : ℂ))) • ∑ m ∈ convolutionIndices w n₀ n,
          (σ 1 m : ℂ) • iterateCoefficients w A k n₀ a j (n - (w * m : ℕ)) := by
  rw [iterateCoefficients]
  unfold serreCoefficient e2Convolution
  rfl

/-- The ordered product of the first `j` Serre factors at weights `k`, `k + 2`, and so on.

Each factor is `(A + n₀ I)/w − (k + 2r) I/12`; later factors multiply on the left.
The matrix `A` need not be diagonal. -/
def leadingOperator (w : ℕ) (A : Matrix ι ι ℂ) (k : ℂ) (n₀ : ℤ) :
    ℕ → Matrix ι ι ℂ
  | 0 => 1
  | j + 1 => serreFactor w A (k + 2 * j) n₀ * leadingOperator w A k n₀ j

/-- Every changing-weight iterate retains the original lower cutoff. -/
theorem iterateCoefficients_eq_zero_of_lt (w : ℕ) (A : Matrix ι ι ℂ)
    (k : ℂ) (n₀ : ℤ) (a : ℤ → Coeff ι) (ha : ∀ n < n₀, a n = 0) (j : ℕ) {n : ℤ}
    (hn : n < n₀) : iterateCoefficients w A k n₀ a j n = 0 := by
  induction j generalizing n with
  | zero => exact ha n hn
  | succ j ih =>
      exact serreCoefficient_eq_zero_of_lt w A (k + 2 * j) n₀ n
        (iterateCoefficients w A k n₀ a j) (fun m hm ↦ ih hm) hn

/-- Formal coefficient iteration is independent of a lower cutoff below the actual support. -/
theorem iterateCoefficients_eq_of_cutoff_le (w : ℕ) (A : Matrix ι ι ℂ) (k : ℂ)
    {n₀' n₀ : ℤ} (a : ℤ → Coeff ι) (hw : 0 < w) (hn₀ : n₀' ≤ n₀)
    (ha : ∀ n < n₀, a n = 0) (j : ℕ) :
    iterateCoefficients w A k n₀' a j = iterateCoefficients w A k n₀ a j := by
  induction j with
  | zero => rfl
  | succ j ih =>
      simp only [iterateCoefficients]
      rw [ih]
      funext n
      exact serreCoefficient_eq_of_cutoff_le w A (k + 2 * j)
        (iterateCoefficients w A k n₀ a j) hw hn₀
        (fun m hm ↦ iterateCoefficients_eq_zero_of_lt w A k n₀ a ha j hm)

/-- The leading coefficient is the ordered product of all preceding Serre factors.

This theorem deliberately has no nonzero conclusion. -/
theorem iterateCoefficients_at_lower_eq_mulVec (w : ℕ)
    (A : Matrix ι ι ℂ) (k : ℂ) (n₀ : ℤ) (a : ℤ → Coeff ι) (j : ℕ) :
    iterateCoefficients w A k n₀ a j n₀ =
      (leadingOperator w A k n₀ j).mulVec (a n₀) := by
  induction j with
  | zero => simp [iterateCoefficients, leadingOperator]
  | succ j ih =>
      simp only [iterateCoefficients, serreCoefficient_at_lower, leadingOperator, ih,
        Matrix.mulVec_mulVec]

omit [Fintype ι] [DecidableEq ι] in
/-- Terms outside the finite shifted-index support vanish below the Laurent cutoff. -/
private theorem e2CoefficientTerm_eq_zero_of_not_mem (w : ℕ) (n₀ n : ℤ)
    (a : ℤ → Coeff ι) (hw : 0 < w) (ha : ∀ j < n₀, a j = 0) (m : ℕ)
    (hm : m ∉ insert 0 (convolutionIndices w n₀ n)) :
    (if m = 0 then 1 else -24 * sigma 1 m : ℂ) • a (n - (w * m : ℕ)) = 0 := by
  have hlt : n - (w * m : ℕ) < n₀ := by
    have hmle : m ≤ w * m := by
      simpa [Nat.mul_comm] using Nat.le_mul_of_pos_right m hw
    have _hmleZ : (m : ℤ) ≤ (w * m : ℕ) := by exact_mod_cast hmle
    simp only [Finset.mem_insert, convolutionIndices, Finset.mem_filter, Finset.mem_Icc] at hm
    omega
  rw [ha _ hlt]
  simp

omit [Fintype ι] [DecidableEq ι] in
/-- The finite E₂ product coefficient is the sum of the native coefficient sequence. -/
theorem hasSum_e2ProductCoefficient (w : ℕ) (n₀ n : ℤ) (a : ℤ → Coeff ι) (hw : 0 < w)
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
    dsimp only [s]
    rw [Finset.sum_insert hzero]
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
  left_inv m := (rfl)
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · dsimp
      omega

private theorem hasSum_E2_shiftedFiber (w : ℕ) (A : Matrix ι ι ℂ) (n₀ n : ℤ)
    (a : ℤ → Coeff ι) (hw : 0 < w) (ha : ∀ j < n₀, a j = 0) (z : ℂ) :
    HasSum
      (fun p : {p : ℕ × ℤ // p.2 + (w * p.1 : ℕ) = n} ↦
        (if p.val.1 = 0 then 1 else -24 * sigma 1 p.val.1 : ℂ) •
          logarithmicMode w A n (a p.val.2) z)
      (logarithmicMode w A n (e2ProductCoefficient w n₀ n a) z) := by
  unfold logarithmicMode
  let L := (NormedSpace.exp (z • modeExponent w A n)).mulVecCLM
  have hmapped := (hasSum_e2ProductCoefficient w n₀ n a hw ha).map L L.continuous
  simp only [L, Matrix.mulVecCLM_apply] at hmapped
  apply (shiftedIndexFiberEquiv w n).hasSum_iff.mp
  refine HasSum.congr_fun hmapped fun m ↦ ?_
  by_cases hm : m = 0
  · simp [hm, shiftedIndexFiberEquiv]
  · simp only [shiftedIndexFiberEquiv, Equiv.coe_fn_mk, hm, ite_false,
      Int.natCast_mul, neg_mul, ite_smul, one_smul, _root_.neg_smul,
      Function.comp_apply, Nat.cast_mul, Matrix.mulVecCLM_apply,
      Matrix.mulVec_neg, Matrix.mulVec_smul]

private def e2CoefficientMode (w : ℕ) (A : Matrix ι ι ℂ)
    (n₀ : ℤ) (a : ℤ → Coeff ι) (z : ℂ) (n : ℤ) : Coeff ι :=
  logarithmicMode w A n (e2ProductCoefficient w n₀ n a) z

private theorem hasSum_shiftedE2ModeTerm_fiber (w : ℕ)
    (A : Matrix ι ι ℂ) (n₀ n : ℤ) (a : ℤ → Coeff ι)
    (hw : 0 < w) (ha : ∀ j < n₀, a j = 0) (z : ℂ) :
    HasSum
      (fun p : {p : ℕ × ℤ // p.2 + (w * p.1 : ℕ) = n} ↦
        (fun p : ℕ × ℤ ↦ (if p.1 = 0 then 1 else -24 * sigma 1 p.1 : ℂ) •
      logarithmicMode w A (p.2 + (w * p.1 : ℕ)) (a p.2) z) p)
      (e2CoefficientMode w A n₀ a z n) := by
  simpa only [e2CoefficientMode] using
    HasSum.congr_fun (hasSum_E2_shiftedFiber w A n₀ n a hw ha z) fun p ↦ by
      rw [p.property]

/-- The native componentwise Serre derivative has the Laurent expansion with the exact
`serreCoefficient` coefficient family. -/
theorem hasSum_serreCoefficient_logarithmicMode
    {U : Set ℂ} (hU : IsOpen U) (k : ℂ) (w : ℕ)
    (A : Matrix ι ι ℂ) (n₀ : ℤ) (a : ℤ → Coeff ι)
    (u : ℤ → ℝ) (hu : Summable u)
    (hbound : ∀ n z, z ∈ U → ‖logarithmicMode w A n (a n) z‖ ≤ u n)
    (ha : ∀ j < n₀, a j = 0) (z : UpperHalfPlane) (hz : (z : ℂ) ∈ U)
    (hw : 0 < w) :
    HasSum (fun n : ℤ ↦ logarithmicMode w A n (serreCoefficient w A k n₀ n a) (z : ℂ))
      (componentwiseSerreDerivative k (fun τ ↦ logarithmicSeries w A a (τ : ℂ)) z) := by
  have hm : Summable fun n : ℤ ↦ logarithmicMode w A n (a n) (z : ℂ) :=
    hu.of_norm_bounded fun n ↦ hbound n z hz
  have hD := hasSum_normalizedDeriv_logarithmicSeries hU w A a u hu hbound hz
  have hE := hasSum_E2_smul_logarithmicSeries z w A a hw.ne' hm
  have hEc : HasSum (e2CoefficientMode w A n₀ a (z : ℂ))
      (EisensteinSeries.E2 z • logarithmicSeries w A a (z : ℂ)) := by
    refine HasSum.congr_fun
      (hE.tsum_fiberwise fun p : ℕ × ℤ ↦ p.2 + (w * p.1 : ℕ)) fun n ↦ ?_
    exact (hasSum_shiftedE2ModeTerm_fiber w A n₀ n a hw ha (z : ℂ)).tsum_eq.symm
  have hCoeff := hD.add (hEc.const_smul (-(k : ℂ) / 12))
  have hCoeff' : HasSum
      (fun n : ℤ ↦ logarithmicMode w A n (serreCoefficient w A k n₀ n a) (z : ℂ))
      ((2 * π * Complex.I)⁻¹ • deriv (logarithmicSeries w A a) (z : ℂ) +
        (-(k : ℂ) / 12) •
          (EisensteinSeries.E2 z • logarithmicSeries w A a (z : ℂ))) := by
    refine HasSum.congr_fun hCoeff fun n ↦ ?_
    rw [serreCoefficient_eq_mulVec_add_smul_e2ProductCoefficient]
    simp [e2CoefficientMode, logarithmicMode, Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [componentwiseSerreDerivative_logarithmicSeries_eq_split hU k w A a u hu hbound z hz hw.ne',
    hD.tsum_eq, hE.tsum_eq]
  exact hCoeff'

omit [Fintype ι] in
/-- The exponent matrix is the full shifted generator, scaled by the cusp width. -/
theorem modeExponent_def (w : ℕ) (A : Matrix ι ι ℂ) (n : ℤ) :
    modeExponent w A n = (2 * π * Complex.I) • ((w : ℂ)⁻¹ • (A + (n : ℂ) • 1)) := (rfl)

/-- A logarithmic mode acts by the matrix exponential on its coefficient vector. -/
theorem logarithmicMode_def (w : ℕ) (A : Matrix ι ι ℂ) (n : ℤ) (v : Coeff ι) (z : ℂ) :
    logarithmicMode w A n v z = (NormedSpace.exp (z • modeExponent w A n)).mulVec v := (rfl)

/-- For diagonal exponent data, a logarithmic mode acts independently on each coordinate. -/
theorem logarithmicMode_diagonal_apply (w : ℕ) (r : ι → ℂ) (n : ℤ)
    (v : Coeff ι) (z : ℂ) (i : ι) :
    logarithmicMode w (Matrix.diagonal r) n v z i =
      Complex.exp (2 * π * Complex.I * (((n : ℂ) + r i) / (w : ℂ)) * z) * v i := by
  have hmatrix : z • modeExponent w (Matrix.diagonal r) n =
      Matrix.diagonal fun i ↦ 2 * π * Complex.I * (((n : ℂ) + r i) / (w : ℂ)) * z := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [modeExponent, div_eq_mul_inv]
      ring
    · simp [modeExponent, hij]
  rw [logarithmicMode, hmatrix, Matrix.exp_diagonal]
  simp [Matrix.mulVec_diagonal, Pi.coe_exp, Complex.exp_eq_exp_ℂ]

/-- The zero coefficient vector contributes no mode. -/
@[simp] theorem logarithmicMode_zero (w : ℕ) (A : Matrix ι ι ℂ) (n : ℤ) (z : ℂ) :
    logarithmicMode w A n 0 z = 0 := by simp [logarithmicMode]

/-- Modes preserve sums of coefficient vectors. -/
theorem logarithmicMode_add (w : ℕ) (A : Matrix ι ι ℂ) (n : ℤ) (v v' : Coeff ι) (z : ℂ) :
    logarithmicMode w A n (v + v') z = logarithmicMode w A n v z +
      logarithmicMode w A n v' z := by simp [logarithmicMode, Matrix.mulVec_add]

/-- Modes preserve constant complex scaling of coefficient vectors. -/
theorem logarithmicMode_smul (w : ℕ) (A : Matrix ι ι ℂ) (n : ℤ) (c : ℂ) (v : Coeff ι) (z : ℂ) :
    logarithmicMode w A n (c • v) z = c • logarithmicMode w A n v z := by
  simp [logarithmicMode, Matrix.mulVec_smul]

omit [Fintype ι] in
/-- The Serre factor includes the whole exponent matrix. -/
theorem serreFactor_def (w : ℕ) (A : Matrix ι ι ℂ) (k : ℂ) (n : ℤ) :
    serreFactor w A k n = (((n : ℂ) / (w : ℂ) - k / 12) • 1) + ((w : ℂ)⁻¹ • A) := (rfl)

omit [Fintype ι] in
/-- For diagonal exponent data, the Serre factor is diagonal with the expected scalar entries. -/
theorem serreFactor_diagonal (w : ℕ) (r : ι → ℂ) (k : ℂ) (n : ℤ) :
    serreFactor w (Matrix.diagonal r) k n =
      Matrix.diagonal fun i ↦ ((n : ℂ) + r i) / (w : ℂ) - k / 12 := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [serreFactor, div_eq_mul_inv]
    ring
  · simp [serreFactor, hij]

omit [Fintype ι] [DecidableEq ι] in
/-- The positive-index contribution of E₂ is a finite shifted convolution. -/
theorem e2Convolution_def (w : ℕ) (k : ℂ) (n₀ n : ℤ) (a : ℤ → Coeff ι) :
    e2Convolution w k n₀ n a =
      (2 * k) • ∑ m ∈ convolutionIndices w n₀ n, (σ 1 m : ℂ) • a (n - (w * m : ℕ)) := (rfl)

omit [Fintype ι] [DecidableEq ι] in
/-- The native E₂ product includes its constant term and finite shifted tail. -/
theorem e2ProductCoefficient_def (w : ℕ) (n₀ n : ℤ) (a : ℤ → Coeff ι) :
    e2ProductCoefficient w n₀ n a = a n + ∑ m ∈ convolutionIndices w n₀ n,
      (-24 * (σ 1 m : ℂ)) • a (n - (w * m : ℕ)) := (rfl)

/-- A Serre coefficient is the matrix factor applied to its coefficient
plus the finite E₂ convolution. -/
theorem serreCoefficient_def (w : ℕ) (A : Matrix ι ι ℂ) (k : ℂ) (n₀ n : ℤ)
    (a : ℤ → Coeff ι) :
    serreCoefficient w A k n₀ n a = (serreFactor w A k n).mulVec (a n) +
      e2Convolution w k n₀ n a := (rfl)

/-- For diagonal `A`, each coordinate has multiplier `(n + rᵢ)/w − k/12`,
plus the finite σ₁ convolution with prefactor `2k`. -/
theorem serreCoefficient_diagonal_apply (w : ℕ) (r : ι → ℂ) (k : ℂ) (n₀ n : ℤ)
    (a : ℤ → Coeff ι) (i : ι) :
    serreCoefficient w (Matrix.diagonal r) k n₀ n a i =
      (((n : ℂ) + r i) / (w : ℂ) - k / 12) * a n i +
        (2 * k) * ∑ m ∈ convolutionIndices w n₀ n,
          (σ 1 m : ℂ) * a (n - (w * m : ℕ)) i := by
  simp [serreCoefficient, serreFactor, e2Convolution, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.mulVec_diagonal, Finset.sum_apply, smul_eq_mul, div_eq_mul_inv]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- At one coordinate, the E₂ convolution is independent of a lower cutoff below that
coordinate's actual support. -/
theorem e2Convolution_apply_eq_of_cutoff_le (w : ℕ) (k : ℂ) {n₀' n₀ n : ℤ}
    (a : ℤ → Coeff ι) (i : ι) (hw : 0 < w) (hn₀ : n₀' ≤ n₀)
    (ha : ∀ j < n₀, a j i = 0) :
    e2Convolution w k n₀' n a i = e2Convolution w k n₀ n a i := by
  simp only [e2Convolution, Pi.smul_apply, Finset.sum_apply]
  congr 1
  symm
  apply Finset.sum_subset (convolutionIndices_mono_cutoff w hn₀)
  intro m hm hm'
  rw [ha _ (shifted_lt_cutoff_of_mem_not_mem w hw hm hm')]
  simp

omit [Fintype ι] [DecidableEq ι] in
/-- At one coordinate, the native E₂ product coefficient is independent of a cutoff below
that coordinate's actual support. -/
theorem e2ProductCoefficient_apply_eq_of_cutoff_le (w : ℕ) {n₀' n₀ n : ℤ}
    (a : ℤ → Coeff ι) (i : ι) (hw : 0 < w) (hn₀ : n₀' ≤ n₀)
    (ha : ∀ j < n₀, a j i = 0) :
    e2ProductCoefficient w n₀' n a i = e2ProductCoefficient w n₀ n a i := by
  simp only [e2ProductCoefficient, Pi.add_apply, Pi.smul_apply, Finset.sum_apply]
  congr 1
  symm
  apply Finset.sum_subset (convolutionIndices_mono_cutoff w hn₀)
  intro m hm hm'
  rw [ha _ (shifted_lt_cutoff_of_mem_not_mem w hw hm hm')]
  simp

/-- A diagonal Serre coefficient at one coordinate respects both coordinatewise equality of its
input and replacement by any lower cutoff below that coordinate's actual support. -/
theorem serreCoefficient_diagonal_apply_congr_of_cutoff_le (w : ℕ) (r : ι → ℂ)
    (k : ℂ) {n₀' n₀ n : ℤ} (a' a : ℤ → Coeff ι) (i : ι) (hw : 0 < w)
    (hn₀ : n₀' ≤ n₀) (haa : ∀ j, a' j i = a j i) (ha : ∀ j < n₀, a j i = 0) :
    serreCoefficient w (Matrix.diagonal r) k n₀' n a' i =
      serreCoefficient w (Matrix.diagonal r) k n₀ n a i := by
  rw [serreCoefficient_diagonal_apply, serreCoefficient_diagonal_apply, haa n]
  congr 1
  have hsum : (∑ m ∈ convolutionIndices w n₀ n,
      (σ 1 m : ℂ) * a' (n - (w * m : ℕ)) i) =
      ∑ m ∈ convolutionIndices w n₀ n,
        (σ 1 m : ℂ) * a (n - (w * m : ℕ)) i := by
    apply Finset.sum_congr rfl
    intro m _
    rw [haa]
  rw [← hsum]
  congr 1
  symm
  apply Finset.sum_subset (convolutionIndices_mono_cutoff w hn₀)
  intro m hm hm'
  rw [haa, ha _ (shifted_lt_cutoff_of_mem_not_mem w hw hm hm')]
  simp

/-- At one coordinate and for diagonal exponent data, a Serre coefficient is independent of a
lower cutoff below that coordinate's actual support. -/
theorem serreCoefficient_diagonal_apply_eq_of_cutoff_le (w : ℕ) (r : ι → ℂ)
    (k : ℂ) {n₀' n₀ n : ℤ} (a : ℤ → Coeff ι) (i : ι) (hw : 0 < w)
    (hn₀ : n₀' ≤ n₀) (ha : ∀ j < n₀, a j i = 0) :
    serreCoefficient w (Matrix.diagonal r) k n₀' n a i =
      serreCoefficient w (Matrix.diagonal r) k n₀ n a i :=
  serreCoefficient_diagonal_apply_congr_of_cutoff_le w r k a a i hw hn₀ (fun _ ↦ rfl) ha

/-- For diagonal exponent data, a single coordinate of every iterate retains the original lower
cutoff when that coordinate of the input does. -/
theorem iterateCoefficients_diagonal_apply_eq_zero_of_lt (w : ℕ) (r : ι → ℂ) (k : ℂ)
    (n₀ : ℤ) (a : ℤ → Coeff ι) (i : ι) (ha : ∀ n < n₀, a n i = 0) (j : ℕ)
    {n : ℤ} (hn : n < n₀) : iterateCoefficients w (Matrix.diagonal r) k n₀ a j n i = 0 := by
  induction j generalizing n with
  | zero => exact ha n hn
  | succ j ih =>
      change serreCoefficient w (Matrix.diagonal r) (k + 2 * j) n₀ n
        (iterateCoefficients w (Matrix.diagonal r) k n₀ a j) i = 0
      rw [serreCoefficient_diagonal_apply,
        convolutionIndices_eq_empty_of_lt w hn, ih hn]
      simp

/-- For diagonal exponent data, a coordinate of formal coefficient iteration is independent of a
lower cutoff whenever only that coordinate is known to vanish below the larger cutoff. -/
theorem iterateCoefficients_diagonal_apply_eq_of_cutoff_le (w : ℕ) (r : ι → ℂ) (k : ℂ)
    {n₀' n₀ : ℤ} (a : ℤ → Coeff ι) (i : ι) (hw : 0 < w) (hn₀ : n₀' ≤ n₀)
    (ha : ∀ n < n₀, a n i = 0) (j : ℕ) (n : ℤ) :
    iterateCoefficients w (Matrix.diagonal r) k n₀' a j n i =
      iterateCoefficients w (Matrix.diagonal r) k n₀ a j n i := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
      simp only [iterateCoefficients]
      exact serreCoefficient_diagonal_apply_congr_of_cutoff_le w r (k + 2 * j)
        (iterateCoefficients w (Matrix.diagonal r) k n₀' a j)
        (iterateCoefficients w (Matrix.diagonal r) k n₀ a j) i hw hn₀
        (fun m ↦ ih m)
        (fun m hm ↦ iterateCoefficients_diagonal_apply_eq_zero_of_lt
          w r k n₀ a i ha j hm)

/-- For diagonal exponent data, the leading operator is the coordinatewise product of the
successive Serre factors. -/
theorem leadingOperator_diagonal (w : ℕ) (r : ι → ℂ) (k : ℂ) (n₀ : ℤ) (j : ℕ) :
    leadingOperator w (Matrix.diagonal r) k n₀ j =
      Matrix.diagonal fun i ↦ ∏ t ∈ Finset.range j,
        (((n₀ : ℂ) + r i) / (w : ℂ) - (k + 2 * (t : ℂ)) / 12) := by
  induction j with
  | zero => simp [leadingOperator]
  | succ j ih =>
      rw [leadingOperator, ih, serreFactor_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      rw [Finset.prod_range_succ]
      exact mul_comm _ _

/-- At the lower cutoff and for diagonal exponent data, each iterated coefficient is the
coordinatewise leading-factor product times the original coefficient. -/
theorem iterateCoefficients_at_lower_diagonal_apply (w : ℕ) (r : ι → ℂ) (k : ℂ)
    (n₀ : ℤ) (a : ℤ → Coeff ι) (j : ℕ) (i : ι) :
    iterateCoefficients w (Matrix.diagonal r) k n₀ a j n₀ i =
      (∏ t ∈ Finset.range j,
        (((n₀ : ℂ) + r i) / (w : ℂ) - (k + 2 * (t : ℂ)) / 12)) * a n₀ i := by
  rw [iterateCoefficients_at_lower_eq_mulVec, leadingOperator_diagonal]
  simp [Matrix.mulVec_diagonal]

/-- The zeroth formal coefficient iterate is the original coefficient family. -/
@[simp] theorem iterateCoefficients_zero (w : ℕ) (A : Matrix ι ι ℂ) (k : ℂ) (n₀ : ℤ)
    (a : ℤ → Coeff ι) : iterateCoefficients w A k n₀ a 0 = a := (rfl)

/-- The zeroth leading operator is the identity matrix. -/
@[simp] theorem leadingOperator_zero (w : ℕ) (A : Matrix ι ι ℂ) (k : ℂ) (n₀ : ℤ) :
    leadingOperator w A k n₀ 0 = 1 := (rfl)

/-- The ordered leading product is multiplied on the left by the next step. -/
theorem leadingOperator_succ (w : ℕ) (A : Matrix ι ι ℂ) (k : ℂ) (n₀ : ℤ) (j : ℕ) :
    leadingOperator w A k n₀ (j + 1) =
      serreFactor w A (k + 2 * (j : ℂ)) n₀ * leadingOperator w A k n₀ j := (rfl)

/-- The native Serre derivative is the sum of the convergent coefficient-mode expansion. -/
theorem componentwiseSerreDerivative_logarithmicSeries_eq
    {U : Set ℂ} (hU : IsOpen U) (k : ℂ) (w : ℕ) (A : Matrix ι ι ℂ)
    (n₀ : ℤ) (a : ℤ → Coeff ι) (u : ℤ → ℝ) (hu : Summable u)
    (hbound : ∀ n z, z ∈ U → ‖logarithmicMode w A n (a n) z‖ ≤ u n)
    (ha : ∀ j < n₀, a j = 0) (z : UpperHalfPlane) (hz : (z : ℂ) ∈ U) (hw : 0 < w) :
    componentwiseSerreDerivative k (fun τ ↦ logarithmicSeries w A a (τ : ℂ)) z =
      logarithmicSeries w A (fun n ↦ serreCoefficient w A k n₀ n a) (z : ℂ) := by
  rw [logarithmicSeries_apply]
  exact (hasSum_serreCoefficient_logarithmicMode hU k w A n₀ a u hu hbound ha z hz hw).tsum_eq.symm

end

end TauCeti.LogarithmicSerreCoefficients
