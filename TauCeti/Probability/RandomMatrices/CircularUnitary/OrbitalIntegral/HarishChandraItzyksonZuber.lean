/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Vandermonde
public import TauCeti.Probability.RandomMatrices.CircularUnitary.OrbitalIntegral.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.Exponential.AlternantQuotient
import TauCeti.LinearAlgebra.Matrix.Charpoly.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.Charpoly.Smul
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.LinearAlgebra.Vandermonde
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Reproducing
import TauCeti.Probability.RandomMatrices.CircularUnitary.OrbitalIntegral.Reproducing
import TauCeti.Probability.RandomMatrices.Ginibre.Eigenvalues

/-!
# The Harish-Chandra–Itzykson–Zuber integral

Let `A` and `B` be `n × n` complex matrices with eigenvalues `a₁, …, aₙ` and `b₁, …, bₙ`, listed
with algebraic multiplicity, and write `Δ(a) = ∏_{i<j} (aⱼ - aᵢ)` for the Vandermonde determinant.
The **Harish-Chandra–Itzykson–Zuber formula** evaluates the integral over the unitary group with its
Haar probability measure:

`t^(n(n-1)/2) Δ(a) Δ(b) ∫ exp (t tr (A U B U⋆)) dU = (∏_{k<n} k!) det [exp (t aᵢ bⱼ)]`.

This form holds for all complex matrices and all `t`. When `t ≠ 0` and the eigenvalues of `A` and of
`B` are distinct, dividing gives the integral itself, and for Hermitian `A` and `B` and real `t`
every quantity is real. The integral is continuous in all the data, so it is the continuous
extension of the quotient to repeated eigenvalues and to `t = 0`.

## The proof

Write `I(A, B)` for the integral at `t = 1`. It depends only on the eigenvalues
(`Matrix.unitaryOrbitalIntegral_congr_charpoly`), and it is the reproducing kernel of entire class
functions with respect to the complex Ginibre law
(`TauCeti.Probability.integral_mul_unitaryOrbitalIntegral_ginibreComplex`). Apply this to the entire
class function `S` with `Δ(z) S(Z) = det [exp (aᵢ zⱼ)]`, where the `zⱼ` are the eigenvalues of `Z`
(`Matrix.expAlternantQuotient`). The integrand of

`S(B) = E[S(Z) I(Zᴴ, B)]`

is a class function, so the Ginibre eigenvalue density, proportional to `|Δ(z)|²` with respect to
the law of a standard complex Gaussian vector `z`, turns the right side into

`(∏_{k≤n} k!)⁻¹ E[det [exp (aᵢ zⱼ)] F(conj z)]`, with `F(z) = Δ(z) I(diag z, B)`.

Expand the determinant. The reproducing formula on `ℂⁿ` evaluates the term of the permutation `σ` as
`sign σ · F(a ∘ σ) = F(a)`, since `F` is alternating. So `(∏_{k<n} k!) S(B) = Δ(a) I(A, B)`, and
multiplying by `Δ(b)` gives the formula.

## Main results

* `Matrix.det_vandermonde_mul_det_vandermonde_mul_unitaryOrbitalIntegral`: the formula at `t = 1`.
* `Matrix.pow_mul_det_vandermonde_mul_integral_exp_mul_trace`: the formula with a parameter `t`, for
  all complex matrices, with no division.
* `Matrix.integral_exp_mul_trace_eq_div`: the integral as a quotient, for `t ≠ 0` and distinct
  eigenvalues.
* `Matrix.IsHermitian.integral_exp_mul_trace_eq_div`: the real form for Hermitian matrices.
* `Matrix.tendsto_det_exp_div_det_vandermonde`: the quotient extends continuously to repeated
  eigenvalues and to `t = 0`, with the integral as its value.
* `Matrix.tendsto_det_exp_div_det_vandermonde_zero`: the quotient tends to `1` as `t → 0`, which
  checks the constant `∏_{k<n} k!`.
* `Matrix.integral_exp_mul_trace_fin_two`: the formula for `2 × 2` matrices.

## References

* Harish-Chandra, *Differential operators on a semisimple Lie algebra*, Amer. J. Math. 79 (1957),
  87–120.
* C. Itzykson and J.-B. Zuber, *The planar approximation. II*, J. Math. Phys. 21 (1980), 411–421.
* P. Zinn-Justin and J.-B. Zuber, *On some integrals over the U(N) unitary group and their large N
  limit*, J. Phys. A 36 (2003), 3173–3193.
-/

public section

open Complex Filter Matrix MeasureTheory ProbabilityTheory TauCeti TauCeti.MeasureTheory
open scoped ComplexConjugate Nat Topology

variable {n : ℕ}

namespace TauCeti.Probability

/-! ### Exponential growth -/

/-- The function `F` is at most a multiple of `exp (C ‖z‖)`, for some `C`. -/
private def ExpGrowth (F : (Fin n → ℂ) → ℂ) : Prop :=
  ∃ K C : ℝ, ∀ z, ‖F z‖ ≤ K * Real.exp (C * ‖z‖)

private theorem ExpGrowth.mul {F G : (Fin n → ℂ) → ℂ} (hF : ExpGrowth F) (hG : ExpGrowth G) :
    ExpGrowth fun z ↦ F z * G z := by
  obtain ⟨K, C, hF⟩ := hF
  obtain ⟨L, D, hG⟩ := hG
  refine ⟨K * L, C + D, fun z ↦ ?_⟩
  rw [norm_mul, add_mul, Real.exp_add, mul_mul_mul_comm]
  exact mul_le_mul (hF z) (hG z) (norm_nonneg _) ((norm_nonneg _).trans (hF z))

private theorem ExpGrowth.integrable {F : (Fin n → ℂ) → ℂ} (hF : ExpGrowth F)
    (hc : Continuous F) :
    Integrable F (Measure.pi fun _ : Fin n ↦ properComplexGaussianScalar) :=
  let ⟨_, _, h⟩ := hF
  integrable_pi_properComplexGaussianScalar_of_norm_le hc h

private theorem expGrowth_det {M : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ} {K C : ℝ}
    (h : ∀ z i j, ‖M z i j‖ ≤ K * Real.exp (C * ‖z‖)) : ExpGrowth fun z ↦ (M z).det := by
  refine ⟨n ! * K ^ n, n * C, fun z ↦ ?_⟩
  have := det_le (abv := IsAbsoluteValue.toAbsoluteValue (norm : ℂ → ℝ)) (h z)
  rwa [Fintype.card_fin, nsmul_eq_mul, mul_pow, ← mul_assoc, ← Real.exp_natCast_mul, ← mul_assoc]
    at this

private theorem expGrowth_vandermonde : ExpGrowth fun z : Fin n → ℂ ↦ (vandermonde z).det := by
  refine expGrowth_det (K := n !) (C := 1) fun z i j ↦ ?_
  have h := Real.pow_div_factorial_le_exp ‖z i‖ (norm_nonneg _) j
  rw [div_le_iff₀ (by positivity), mul_comm] at h
  rw [vandermonde_apply, norm_pow, one_mul]
  refine h.trans ?_
  gcongr
  · exact j.isLt.le
  · exact norm_le_pi_norm z i

private theorem expGrowth_det_exp (a : Fin n → ℂ) :
    ExpGrowth fun z ↦ (of fun i j : Fin n ↦ exp (a i * z j)).det := by
  refine expGrowth_det (K := 1) (C := ‖a‖) fun z i j ↦ ?_
  rw [of_apply, one_mul, norm_exp, Real.exp_le_exp]
  refine (re_le_norm _).trans ?_
  rw [norm_mul]
  gcongr
  exacts [norm_le_pi_norm a i, norm_le_pi_norm z j]

private theorem expGrowth_exp_sum (a : Fin n → ℂ) :
    ExpGrowth fun z ↦ exp (∑ i, conj (z i) * a i) := by
  refine ⟨1, ∑ i, ‖a i‖, fun z ↦ ?_⟩
  rw [one_mul, norm_exp, Real.exp_le_exp, Finset.sum_mul]
  refine (re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_))
  rw [norm_mul, norm_conj, mul_comm]
  gcongr
  exact norm_le_pi_norm z i

private theorem expGrowth_unitaryOrbitalIntegral_diagonal (B : Matrix (Fin n) (Fin n) ℂ) :
    ExpGrowth fun z ↦ unitaryOrbitalIntegral (diagonal z) B := by
  obtain ⟨C, hC⟩ := (isCompact_univ (X := unitaryGroup (Fin n) ℂ)).exists_bound_of_continuousOn
    (f := fun U ↦ ∑ i, ‖(U.val * B * star U.val) i i‖) (Continuous.continuousOn (by fun_prop))
  refine ⟨1, C, fun z ↦ ?_⟩
  simp only [unitaryOrbitalIntegral_def]
  refine (norm_integral_le_of_norm_le_const (C := Real.exp (C * ‖z‖))
    (.of_forall fun U ↦ ?_)).trans (by simp)
  have htr : (diagonal z * U.val * B * star U.val).trace =
      ∑ i, z i * (U.val * B * star U.val) i i := by
    simp only [Matrix.mul_assoc, trace, diag_apply, diagonal_mul]
  rw [norm_exp, Real.exp_le_exp, htr]
  calc (∑ i, z i * (U.val * B * star U.val) i i).re
      ≤ ∑ i, ‖(U.val * B * star U.val) i i‖ * ‖z‖ := by
        refine (re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_))
        rw [norm_mul, mul_comm]
        gcongr
        exact norm_le_pi_norm z i
    _ ≤ C * ‖z‖ := by
        rw [← Finset.sum_mul]
        gcongr
        exact (le_abs_self _).trans (hC U (Set.mem_univ U))

/-! ### The alternating function -/

/-- The alternating entire function `z ↦ Δ(z) I(diag z, B)`. -/
private noncomputable def altOrbital (B : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) : ℂ :=
  (vandermonde z).det * unitaryOrbitalIntegral (diagonal z) B

open scoped Matrix.Norms.Elementwise in
private theorem differentiable_det_vandermonde :
    Differentiable ℂ fun z : Fin n → ℂ ↦ (vandermonde z).det := by
  refine differentiable_det.comp (differentiable_pi'' fun i ↦ differentiable_pi'' fun j ↦ ?_)
  simp only [vandermonde_apply]
  fun_prop

private theorem differentiable_altOrbital (B : Matrix (Fin n) (Fin n) ℂ) :
    Differentiable ℂ (altOrbital B) := by
  refine differentiable_det_vandermonde.mul ?_
  simp only [unitaryOrbitalIntegral_comm _ B]
  refine differentiable_unitaryOrbitalIntegral B fun i j ↦ ?_
  simp only [diagonal_apply]
  split_ifs <;> fun_prop

private theorem expGrowth_altOrbital (B : Matrix (Fin n) (Fin n) ℂ) : ExpGrowth (altOrbital B) :=
  expGrowth_vandermonde.mul (expGrowth_unitaryOrbitalIntegral_diagonal B)

private theorem altOrbital_comp_perm (B : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ)
    (σ : Equiv.Perm (Fin n)) : altOrbital B (z ∘ σ) = Equiv.Perm.sign σ * altOrbital B z := by
  have h : (diagonal (z ∘ σ)).charpoly = (diagonal z).charpoly := by
    rw [charpoly_diagonal, charpoly_diagonal]
    exact Equiv.prod_comp σ fun i ↦ Polynomial.X - Polynomial.C (z i)
  rw [altOrbital, altOrbital, det_vandermonde_comp_perm,
    unitaryOrbitalIntegral_congr_charpoly h rfl, mul_assoc]

/-- The reproducing formula on `ℂⁿ`, applied to each term of the determinant. All `n!` terms have
the same value, since `altOrbital B` is alternating. -/
private theorem integral_altOrbital_mul_det (a : Fin n → ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    ∫ w, altOrbital B w * (of fun i j : Fin n ↦ exp (a i * conj (w j))).det
        ∂(Measure.pi fun _ : Fin n ↦ properComplexGaussianScalar) = n ! * altOrbital B a := by
  have hc : Continuous (altOrbital B) := (differentiable_altOrbital B).continuous
  have hdet (w : Fin n → ℂ) :
      altOrbital B w * (of fun i j : Fin n ↦ exp (a i * conj (w j))).det =
        ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
          (altOrbital B w * exp (∑ i, conj (w i) * (a ∘ σ) i)) := by
    simp only [det_apply', of_apply, Finset.mul_sum, exp_sum, Function.comp_apply, mul_comm (a _)]
    exact Finset.sum_congr rfl fun σ _ ↦ mul_left_comm _ _ _
  have hint : Integrable (fun w ↦ altOrbital B (√2 • w))
      (Measure.pi fun _ : Fin n ↦ properComplexGaussianScalar) := by
    obtain ⟨K, C, h⟩ := expGrowth_altOrbital B
    refine ExpGrowth.integrable ⟨K, C * √2, fun w ↦ (h _).trans_eq ?_⟩ (hc.comp (by fun_prop))
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_assoc C]
  have hterm (σ : Equiv.Perm (Fin n)) : Integrable (fun w ↦ (Equiv.Perm.sign σ : ℂ) *
      (altOrbital B w * exp (∑ i, conj (w i) * (a ∘ σ) i)))
      (Measure.pi fun _ : Fin n ↦ properComplexGaussianScalar) :=
    (((expGrowth_altOrbital B).mul (expGrowth_exp_sum (a ∘ σ))).integrable
      (hc.mul (by fun_prop))).const_mul _
  have hσ (σ : Equiv.Perm (Fin n)) :
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * (Equiv.Perm.sign σ : ℤ) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  -- The reproducing formula evaluates each term at a permutation of `a`; the signs cancel.
  have hval (σ : Equiv.Perm (Fin n)) : ∫ w, (Equiv.Perm.sign σ : ℂ) *
      (altOrbital B w * exp (∑ i, conj (w i) * (a ∘ σ) i))
        ∂(Measure.pi fun _ : Fin n ↦ properComplexGaussianScalar) = altOrbital B a := by
    rw [integral_const_mul, integral_mul_cexp_pi_properComplexGaussianScalar
      (differentiable_altOrbital B) hint, altOrbital_comp_perm, ← mul_assoc, hσ, one_mul]
  simp only [hdet]
  rw [integral_finsetSum _ fun σ _ ↦ hterm σ, Finset.sum_congr rfl fun σ _ ↦ hval σ,
    Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-! ### The exponential alternant quotient as an orbital integral -/

/-- The bialternant formula at a diagonal matrix. -/
private theorem det_vandermonde_mul_expAlternantQuotient_diagonal (a z : Fin n → ℂ) :
    (vandermonde z).det * expAlternantQuotient a (diagonal z) =
      (of fun i j : Fin n ↦ exp (a i * z j)).det := by
  rw [det_vandermonde_mul_expAlternantQuotient a (isEigenvalueEnumeration_diagonal z),
    Complex.exp_eq_exp_ℂ]

private theorem differentiable_expAlternantQuotient_of (a : Fin n → ℂ) :
    Differentiable ℂ fun w : Fin n × Fin n → ℂ ↦
      expAlternantQuotient a (of fun i j ↦ w (i, j)) :=
  differentiable_expAlternantQuotient a fun i j ↦ by simp only [of_apply]; fun_prop

private theorem continuous_expAlternantQuotient (a : Fin n → ℂ) :
    Continuous (expAlternantQuotient a) :=
  (differentiable_expAlternantQuotient_of a).continuous.comp
    (f := fun (Z : Matrix (Fin n) (Fin n) ℂ) (p : Fin n × Fin n) ↦ Z p.1 p.2) (by fun_prop)

private theorem conj_det_vandermonde (z : Fin n → ℂ) :
    conj (vandermonde z).det = (vandermonde fun i ↦ conj (z i)).det := by
  simp [det_vandermonde]

private theorem aemeasurable_density (c : ℝ) :
    AEMeasurable (fun z : Fin n → ℂ ↦ c * ‖(vandermonde z).det‖ ^ 2)
      (Measure.pi fun _ : Fin n ↦ properComplexGaussianScalar) :=
  ((differentiable_det_vandermonde.continuous.norm.pow 2).const_mul c).aemeasurable

/-- The exponential alternant quotient of a complex Ginibre matrix is integrable, also after
scaling the matrix by `√2`. -/
private theorem integrable_expAlternantQuotient_sqrt_two_smul (a : Fin n → ℂ) :
    Integrable (fun Z ↦ expAlternantQuotient a (√2 • Z)) (ginibreComplex n n) := by
  have hc : Continuous fun Z : Matrix (Fin n) (Fin n) ℂ ↦ expAlternantQuotient a (√2 • Z) :=
    (continuous_expAlternantQuotient a).comp (f := fun Z ↦ √2 • Z) (by fun_prop)
  have hsmul (Z : Matrix (Fin n) (Fin n) ℂ) : √2 • Z = (√2 : ℂ) • Z :=
    (Complex.coe_smul _ _).symm
  have hid := identDistrib_comp_diagonal_ginibreComplex
    (f := fun Z ↦ expAlternantQuotient a (√2 • Z))
    (fun Z W h ↦ expAlternantQuotient_congr_charpoly a <| by
      rw [hsmul, hsmul, charpoly_smul_congr h]) (hc.comp (by fun_prop)).measurable
  rw [hid.integrable_iff, determinantalEnsemble_ginibreFunction_eq_withDensity_pi,
    integrable_withDensity_ofReal_iff (aemeasurable_density _)
      (.of_forall fun z ↦ by positivity)]
  set c : ℝ := ∏ k ∈ Finset.range (n + 1), (k ! : ℝ)
  -- One factor `Δ(z)` of the density cancels the denominator of the alternant quotient.
  have hz (z : Fin n → ℂ) :
      (c⁻¹ * ‖(vandermonde z).det‖ ^ 2) • expAlternantQuotient a (√2 • diagonal z) =
        ((c : ℂ)⁻¹ * ((√2 : ℂ) ^ n.choose 2)⁻¹) * (conj (vandermonde z).det *
          (of fun i j : Fin n ↦ exp (√2 * a i * z j)).det) := by
    have h := det_vandermonde_mul_expAlternantQuotient_diagonal a fun i ↦ (√2 : ℂ) * z i
    have hd : √2 • diagonal z = diagonal fun i ↦ (√2 : ℂ) * z i :=
      (hsmul _).trans (diagonal_smul _ _).symm
    have h2 : (√2 : ℂ) ^ n.choose 2 ≠ 0 := pow_ne_zero _ (by simp)
    rw [det_vandermonde_const_mul] at h
    simp only [mul_comm (√2 : ℂ) (a _), mul_assoc (a _)]
    rw [hd, ← h, real_smul]
    push_cast
    rw [← conj_mul']
    field_simp
  have hconj : ExpGrowth fun z : Fin n → ℂ ↦ conj (vandermonde z).det := by
    simpa only [ExpGrowth, norm_conj] using expGrowth_vandermonde (n := n)
  simp only [hz]
  refine ((hconj.mul (expGrowth_det_exp fun i ↦ √2 * a i)).integrable ?_).const_mul _
  have := differentiable_det_vandermonde (n := n) |>.continuous
  fun_prop

/-- The standard complex Gaussian vector is invariant under complex conjugation. -/
private theorem integral_comp_conj {F : (Fin n → ℂ) → ℂ} (hF : Continuous F) :
    ∫ z, F (fun i ↦ conj (z i)) ∂(Measure.pi fun _ : Fin n ↦ properComplexGaussianScalar) =
      ∫ z, F z ∂(Measure.pi fun _ : Fin n ↦ properComplexGaussianScalar) := by
  have h := measurePreserving_pi (fun _ : Fin n ↦ properComplexGaussianScalar)
    (fun _ : Fin n ↦ properComplexGaussianScalar)
    fun _ ↦ ⟨by fun_prop, map_conj_properComplexGaussianScalar⟩
  conv_rhs => rw [← h.map_eq]
  exact (integral_map h.aemeasurable hF.aestronglyMeasurable).symm

/-- The exponential alternant quotient at `B` as an integral over the eigenvalues of a complex
Ginibre matrix, evaluated by the reproducing formula on `ℂⁿ`. -/
private theorem expAlternantQuotient_eq_inv_mul (a : Fin n → ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    expAlternantQuotient a B =
      ((∏ k ∈ Finset.range (n + 1), (k ! : ℝ) : ℝ) : ℂ)⁻¹ * (n ! * altOrbital B a) := by
  set c : ℝ := ∏ k ∈ Finset.range (n + 1), (k ! : ℝ) with hc
  have hS := continuous_expAlternantQuotient a
  have hI : Continuous fun Z : Matrix (Fin n) (Fin n) ℂ ↦ unitaryOrbitalIntegral Zᴴ B := by
    fun_prop
  have hid := identDistrib_comp_diagonal_ginibreComplex
    (f := fun Z ↦ expAlternantQuotient a Z * unitaryOrbitalIntegral Zᴴ B)
    (fun Z W h ↦ by
      have h' : Zᴴ.charpoly = Wᴴ.charpoly := by
        rw [charpoly_conjTranspose, charpoly_conjTranspose, h]
      rw [expAlternantQuotient_congr_charpoly a h, unitaryOrbitalIntegral_congr_charpoly h' rfl])
    ((hS.mul hI).comp (by fun_prop)).measurable
  have hconj (z : Fin n → ℂ) : (diagonal z)ᴴ = diagonal fun i ↦ conj (z i) :=
    diagonal_conjTranspose z
  -- The density contributes `|Δ(z)|²`; one factor combines with each function.
  have hz (z : Fin n → ℂ) : (c⁻¹ * ‖(vandermonde z).det‖ ^ 2) •
      (expAlternantQuotient a (diagonal z) * unitaryOrbitalIntegral (diagonal z)ᴴ B) =
        (c : ℂ)⁻¹ * (altOrbital B (fun i ↦ conj (z i)) *
          (of fun i j : Fin n ↦ exp (a i * conj (conj (z j)))).det) := by
    simp only [conj_conj]
    rw [← det_vandermonde_mul_expAlternantQuotient_diagonal, altOrbital, ← conj_det_vandermonde,
      hconj, real_smul]
    push_cast
    rw [← conj_mul']
    ring
  rw [← integral_mul_unitaryOrbitalIntegral_ginibreComplex
    (differentiable_expAlternantQuotient_of a)
    (fun U Z ↦ expAlternantQuotient_congr_charpoly a <| by
      simpa using charpoly_unitary_conj Z (star U))
    (integrable_expAlternantQuotient_sqrt_two_smul a) B, hid.integral_eq,
    determinantalEnsemble_ginibreFunction_eq_withDensity_pi, integral_withDensity_ofReal
      (aemeasurable_density _) (.of_forall fun z ↦ by positivity)]
  simp only [← hc, hz]
  rw [integral_const_mul, integral_comp_conj (F := fun z ↦ altOrbital B z *
    (of fun i j : Fin n ↦ exp (a i * conj (z j))).det)
    ((differentiable_altOrbital B).continuous.mul (by fun_prop)), integral_altOrbital_mul_det]

/-- The exponential alternant quotient at `B` is the alternating function `Δ(a) I(diag a, B)`, up to
the constant `∏_{k<n} k!`. -/
private theorem prod_factorial_mul_expAlternantQuotient (a : Fin n → ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    (∏ k ∈ Finset.range n, (k ! : ℂ)) * expAlternantQuotient a B = altOrbital B a := by
  have h0 : (∏ k ∈ Finset.range n, (k ! : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k _ ↦ Nat.cast_ne_zero.2 k.factorial_ne_zero
  have h1 : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  rw [expAlternantQuotient_eq_inv_mul, Finset.prod_range_succ]
  push_cast
  field_simp

end TauCeti.Probability

namespace Matrix

/-! ### The Harish-Chandra–Itzykson–Zuber formula -/

/-- **The Harish-Chandra–Itzykson–Zuber formula** for the unitary orbital integral
`I(A, B) = ∫ exp (tr (A U B U⋆)) dU` of arbitrary complex matrices: if `a` and `b` enumerate the
eigenvalues of `A` and `B`, then `Δ(a) Δ(b) I(A, B) = (∏_{k<n} k!) det [exp (aᵢ bⱼ)]`. -/
theorem det_vandermonde_mul_det_vandermonde_mul_unitaryOrbitalIntegral
    {A B : Matrix (Fin n) (Fin n) ℂ} {a b : Fin n → ℂ} (ha : A.IsEigenvalueEnumeration a)
    (hb : B.IsEigenvalueEnumeration b) :
    (vandermonde a).det * (vandermonde b).det * unitaryOrbitalIntegral A B =
      (∏ k ∈ Finset.range n, (k ! : ℂ)) * (of fun i j : Fin n ↦ exp (a i * b j)).det := by
  have h := TauCeti.Probability.prod_factorial_mul_expAlternantQuotient a B
  have hS := det_vandermonde_mul_expAlternantQuotient a hb
  rw [← Complex.exp_eq_exp_ℂ] at hS
  rw [← hS, mul_left_comm, h, TauCeti.Probability.altOrbital, unitaryOrbitalIntegral_comm A B,
    unitaryOrbitalIntegral_eq_diagonal_right B ha, unitaryOrbitalIntegral_comm B]
  ring

/-- **The Harish-Chandra–Itzykson–Zuber formula**, without division: if `a` and `b` enumerate the
eigenvalues of the complex matrices `A` and `B`, then
`t^(n(n-1)/2) Δ(a) Δ(b) ∫ exp (t tr (A U B U⋆)) dU = (∏_{k<n} k!) det [exp (t aᵢ bⱼ)]` for every
complex `t`. Both sides vanish when `a` or `b` has a repeated entry. -/
theorem pow_mul_det_vandermonde_mul_integral_exp_mul_trace {A B : Matrix (Fin n) (Fin n) ℂ}
    {a b : Fin n → ℂ} (ha : A.IsEigenvalueEnumeration a) (hb : B.IsEigenvalueEnumeration b)
    (t : ℂ) :
    t ^ n.choose 2 * (vandermonde a).det * (vandermonde b).det *
        ∫ U : unitaryGroup (Fin n) ℂ, exp (t * (A * U.val * B * star U.val).trace)
          ∂haarProb (unitaryGroup (Fin n) ℂ) =
      (∏ k ∈ Finset.range n, (k ! : ℂ)) *
        (of fun i j : Fin n ↦ exp (t * (a i * b j))).det := by
  have h := det_vandermonde_mul_det_vandermonde_mul_unitaryOrbitalIntegral (ha.smul t) hb
  have hΔ : (vandermonde (t • a)).det = t ^ n.choose 2 * (vandermonde a).det :=
    det_vandermonde_const_mul t a
  rw [hΔ] at h
  simpa only [unitaryOrbitalIntegral_smul_left_eq_integral, Pi.smul_apply, smul_eq_mul,
    mul_assoc] using h

/-- **The Harish-Chandra–Itzykson–Zuber integral.** If the complex matrices `A` and `B` have
distinct eigenvalues `a` and `b`, and `t ≠ 0`, then
`∫ exp (t tr (A U B U⋆)) dU = (∏_{k<n} k!) det [exp (t aᵢ bⱼ)] / (t^(n(n-1)/2) Δ(a) Δ(b))`. -/
theorem integral_exp_mul_trace_eq_div {A B : Matrix (Fin n) (Fin n) ℂ}
    {a b : Fin n → ℂ} (ha : A.IsEigenvalueEnumeration a) (hb : B.IsEigenvalueEnumeration b)
    (ha' : Function.Injective a) (hb' : Function.Injective b) {t : ℂ} (ht : t ≠ 0) :
    ∫ U : unitaryGroup (Fin n) ℂ, exp (t * (A * U.val * B * star U.val).trace)
        ∂haarProb (unitaryGroup (Fin n) ℂ) =
      (∏ k ∈ Finset.range n, (k ! : ℂ)) * (of fun i j : Fin n ↦ exp (t * (a i * b j))).det /
        (t ^ n.choose 2 * (vandermonde a).det * (vandermonde b).det) := by
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ht) (det_vandermonde_ne_zero_iff.2 ha'))
    (det_vandermonde_ne_zero_iff.2 hb')), mul_comm]
  exact pow_mul_det_vandermonde_mul_integral_exp_mul_trace ha hb t

/-- **The Harish-Chandra–Itzykson–Zuber integral** of Hermitian matrices `A` and `B` with simple
spectra `a` and `b`, for real `t ≠ 0`:
`∫ exp (t tr (A U B U⋆)) dU = (∏_{k<n} k!) det [exp (t aᵢ bⱼ)] / (t^(n(n-1)/2) Δ(a) Δ(b))`. The
trace is real, so it is written as its real part. -/
theorem IsHermitian.integral_exp_mul_trace_eq_div {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {a b : Fin n → ℝ}
    (ha : A.IsEigenvalueEnumeration fun i ↦ (a i : ℂ))
    (hb : B.IsEigenvalueEnumeration fun i ↦ (b i : ℂ))
    (ha' : Function.Injective a) (hb' : Function.Injective b) {t : ℝ} (ht : t ≠ 0) :
    ∫ U : unitaryGroup (Fin n) ℂ, Real.exp (t * (A * U.val * B * star U.val).trace.re)
        ∂haarProb (unitaryGroup (Fin n) ℂ) =
      (∏ k ∈ Finset.range n, (k ! : ℝ)) * (of fun i j : Fin n ↦ Real.exp (t * (a i * b j))).det /
        (t ^ n.choose 2 * (vandermonde a).det * (vandermonde b).det) := by
  -- The trace is real, being the trace of a product of two Hermitian matrices.
  have htr (U : unitaryGroup (Fin n) ℂ) : ((A * U.val * B * star U.val).trace.re : ℂ) =
      (A * U.val * B * star U.val).trace := by
    rw [← conj_eq_iff_re, starRingEnd_apply, ← trace_conjTranspose]
    simp only [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, hA.eq, hB.eq]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hdet (M : Matrix (Fin n) (Fin n) ℝ) : (M.det : ℂ) = (M.map ofReal).det :=
    ofRealHom.map_det M
  have hvand (d : Fin n → ℝ) : (vandermonde d).map ofReal = vandermonde fun i ↦ (d i : ℂ) := by
    ext i j
    simp [vandermonde_apply]
  have hexp : (of fun i j : Fin n ↦ Real.exp (t * (a i * b j))).map ofReal =
      of fun i j : Fin n ↦ exp (t * ((a i : ℂ) * b j)) := by
    ext i j
    simp
  apply ofReal_injective
  rw [← integral_complex_ofReal]
  push_cast
  simp only [htr, hdet, hvand, hexp]
  exact Matrix.integral_exp_mul_trace_eq_div ha hb (ofReal_injective.comp ha')
    (ofReal_injective.comp hb') (ofReal_ne_zero.2 ht)

/-- **Continuous extension of the Harish-Chandra–Itzykson–Zuber formula.** The quotient
`(∏_{k<n} k!) det [exp (s xᵢ yⱼ)] / (s^(n(n-1)/2) Δ(x) Δ(y))`, defined for `s ≠ 0` and for `x` and
`y` with distinct entries, tends to `∫ exp (t tr (A U B U⋆)) dU` as `(s, x, y) → (t, a, b)`. Here
`a` and `b` enumerate the eigenvalues of `A` and `B`; they may have repetitions, and `t` may be
`0`. -/
theorem tendsto_det_exp_div_det_vandermonde {A B : Matrix (Fin n) (Fin n) ℂ}
    {a b : Fin n → ℂ} (ha : A.IsEigenvalueEnumeration a) (hb : B.IsEigenvalueEnumeration b)
    (t : ℂ) :
    Tendsto (fun p : ℂ × (Fin n → ℂ) × (Fin n → ℂ) ↦
        (∏ k ∈ Finset.range n, (k ! : ℂ)) *
            (of fun i j : Fin n ↦ exp (p.1 * (p.2.1 i * p.2.2 j))).det /
          (p.1 ^ n.choose 2 * (vandermonde p.2.1).det * (vandermonde p.2.2).det))
      (𝓝[{p | p.1 ≠ 0 ∧ Function.Injective p.2.1 ∧ Function.Injective p.2.2}] (t, a, b))
      (𝓝 (∫ U : unitaryGroup (Fin n) ℂ, exp (t * (A * U.val * B * star U.val).trace)
        ∂haarProb (unitaryGroup (Fin n) ℂ))) := by
  have hc : Continuous fun p : ℂ × (Fin n → ℂ) × (Fin n → ℂ) ↦
      unitaryOrbitalIntegral (p.1 • diagonal p.2.1) (diagonal p.2.2) := by fun_prop
  have hlim : ∫ U : unitaryGroup (Fin n) ℂ, exp (t * (A * U.val * B * star U.val).trace)
        ∂haarProb (unitaryGroup (Fin n) ℂ) =
      unitaryOrbitalIntegral (t • diagonal a) (diagonal b) := by
    rw [← unitaryOrbitalIntegral_smul_left_eq_integral]
    refine unitaryOrbitalIntegral_congr_charpoly ?_ ?_
    · refine charpoly_smul_congr ?_ t
      rw [charpoly_diagonal, isEigenvalueEnumeration_iff_charpoly_eq_prod.1 ha]
    · rw [charpoly_diagonal, isEigenvalueEnumeration_iff_charpoly_eq_prod.1 hb]
  rw [hlim]
  refine ((hc.tendsto (t, a, b)).mono_left nhdsWithin_le_nhds).congr'
    (eventually_nhdsWithin_of_forall fun p hp ↦ ?_)
  rw [unitaryOrbitalIntegral_smul_left_eq_integral]
  exact integral_exp_mul_trace_eq_div (isEigenvalueEnumeration_diagonal _)
    (isEigenvalueEnumeration_diagonal _) hp.2.1 hp.2.2 hp.1

/-- For distinct `aᵢ` and distinct `bⱼ`, the Harish-Chandra–Itzykson–Zuber quotient tends to `1`,
the total mass of Haar measure, as `t → 0`. -/
theorem tendsto_det_exp_div_det_vandermonde_zero {a b : Fin n → ℂ}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    Tendsto (fun t : ℂ ↦ (∏ k ∈ Finset.range n, (k ! : ℂ)) *
          (of fun i j : Fin n ↦ exp (t * (a i * b j))).det /
        (t ^ n.choose 2 * (vandermonde a).det * (vandermonde b).det)) (𝓝[≠] 0) (𝓝 1) := by
  have hc : Continuous fun t : ℂ ↦ unitaryOrbitalIntegral (t • diagonal a) (diagonal b) := by
    fun_prop
  have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  rw [zero_smul, unitaryOrbitalIntegral_zero_left] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
  rw [unitaryOrbitalIntegral_smul_left_eq_integral]
  exact integral_exp_mul_trace_eq_div (isEigenvalueEnumeration_diagonal a)
    (isEigenvalueEnumeration_diagonal b) ha hb ht

/-- The Harish-Chandra–Itzykson–Zuber integral of `2 × 2` matrices with distinct eigenvalues. -/
theorem integral_exp_mul_trace_fin_two {A B : Matrix (Fin 2) (Fin 2) ℂ}
    {a b : Fin 2 → ℂ} (ha : A.IsEigenvalueEnumeration a) (hb : B.IsEigenvalueEnumeration b)
    (ha' : a 0 ≠ a 1) (hb' : b 0 ≠ b 1) {t : ℂ} (ht : t ≠ 0) :
    ∫ U : unitaryGroup (Fin 2) ℂ, exp (t * (A * U.val * B * star U.val).trace)
        ∂haarProb (unitaryGroup (Fin 2) ℂ) =
      (exp (t * (a 0 * b 0 + a 1 * b 1)) - exp (t * (a 0 * b 1 + a 1 * b 0))) /
        (t * (a 1 - a 0) * (b 1 - b 0)) := by
  have hinj {c : Fin 2 → ℂ} (hc : c 0 ≠ c 1) : Function.Injective c := by
    simp [Function.Injective, Fin.forall_fin_two, hc, hc.symm]
  rw [integral_exp_mul_trace_eq_div ha hb (hinj ha') (hinj hb') ht]
  simp [det_fin_two, vandermonde_apply, Finset.prod_range_succ, ← exp_add, ← mul_add]

end Matrix
