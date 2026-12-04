/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Resolvent.NormalizedTrace
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Probability.Distributions.Gaussian.ComplexScalar
public import TauCeti.Probability.RandomMatrix.ShiftedMatrix
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Complex.OperatorNorm
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Matrix.Resolvent.Integrable
import TauCeti.Analysis.Matrix.Resolvent.SecondDerivative
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Interpolation
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Product
import TauCeti.Probability.RandomMatrix.CircularLaw.Replacement.AlmostSure

/-!
# Pseudo-variance and the singular-value limits of shifted Gaussian arrays

Let `Y` be an `N × N` array of independent complex Gaussian entries of variance `E |w|² = 1` and
pseudo-variance `E w² = σ`, the law `TauCeti.Probability.complexGaussianScalar 1 σ`, and let `D`
be a deterministic `N × N` matrix. This file shows that the expected normalized resolvent trace
of the Hermitian dilation `[[0, Z], [Zᴴ, 0]]` of `Z = D + Y / √N` differs from the one for
standard proper complex Gaussian entries (`σ = 0`) by at most `4 ‖σ‖ / (N |Im z|³)`, at every
nonreal spectral parameter `z`.

Write `ω = exp (i arg σ / 2)`. In the real coordinates `(x, y)` of the entries `ω (x + y i)`, the
two arrays are centred Gaussian vectors with the diagonal covariances
`diag ((1 + ‖σ‖) / 2, (1 - ‖σ‖) / 2)` and `(1 / 2) I`; the second one is the proper complex
Gaussian array, because that law is invariant under multiplication by `ω`. Gaussian interpolation
(`TauCeti.Probability.abs_integral_sub_integral_multivariateGaussian_le`) bounds the difference of
the expectations by half the supremum of `(‖σ‖ / 2) ∑ⱼ (∂²/∂xⱼ² - ∂²/∂yⱼ²)` applied to the
resolvent trace. In this sum the real and imaginary directions of each entry cancel to leading
order, which gains the factor `1 / N`: this is
`Matrix.IsHermitian.norm_sum_iteratedDeriv_two_trace_inv_add_smul_single_sub_iteratedDeriv_two_le`.

Consequently the limits of these expected traces are the same for every pseudo-variance. With
the concentration of normalized resolvent traces
(`TauCeti.Probability.ae_tendsto_spectralMeasure_fromBlocks_of_hasLaw_of_tendsto_integral_sub`),
the almost-sure weak limits of the spectral measures of these dilations, that is of the
symmetrized singular-value laws of `D + Y / √N`, are the same as well. This removes the hypothesis
`E w² = 0` from the Gaussian identification of the singular-value limits in Girko's
hermitization of the circular law.

## Main results

* `norm_integral_normalizedResolventTrace_fromBlocks_complexGaussianScalar_sub_le`: the bound
  `4 ‖σ‖ / (N |Im z|³)` on the difference of the expected normalized resolvent traces.
* `ae_tendsto_spectralMeasure_fromBlocks_of_hasLaw_complexGaussianScalar_of_ae_tendsto`: an
  almost-sure weak limit of the dilation spectral measures for standard proper complex Gaussian
  arrays is also the almost-sure weak limit for arrays with any pseudo-variance `σ`, `‖σ‖ ≤ 1`.

## References

* C. Bordenave and D. Chafaï, *Around the circular law*, Probab. Surv. 9 (2012), 1–89, §4.5
  (the limit of the singular-value laws of `X / √n - z` depends only on `E |w|²`).
* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018, Lemma 7.2.7
  (Gaussian interpolation).
-/

public section

noncomputable section

open Complex Filter Matrix MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace TauCeti.Probability

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The complex entries `ω (x (inl j) + x (inr j) i)` with real coordinates `x`. -/
private def entries (ω : ℂ) (x : EuclideanSpace ℝ ((n × n) ⊕ (n × n))) : n × n → ℂ :=
  fun j ↦ ω * (x (Sum.inl j) + x (Sum.inr j) * I)

omit [Fintype n] [DecidableEq n] in
private theorem continuous_entries (ω : ℂ) : Continuous (entries (n := n) ω) := by
  unfold entries
  fun_prop

/-- The Hermitian dilation of the entries `ω (x (inl j) + x (inr j) i)` divided by `√N`, as a
real-linear map of the coordinates `x`. -/
private def dilationCLM (ω : ℂ) :
    EuclideanSpace ℝ ((n × n) ⊕ (n × n)) →L[ℝ] Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun x := fromBlocks 0 ((√(Fintype.card n : ℝ))⁻¹ • of fun i j ↦ entries ω x (i, j))
        ((√(Fintype.card n : ℝ))⁻¹ • of fun i j ↦ entries ω x (i, j))ᴴ 0
      map_add' x y := by ext (i | i) (j | j) <;> simp [entries] <;> ring
      map_smul' r x := by ext (i | i) (j | j) <;> simp [entries] <;> ring }

omit [DecidableEq n] in
private theorem dilationCLM_apply (ω : ℂ) (x : EuclideanSpace ℝ ((n × n) ⊕ (n × n))) :
    dilationCLM ω x = fromBlocks 0 ((√(Fintype.card n : ℝ))⁻¹ • of fun i j ↦ entries ω x (i, j))
      ((√(Fintype.card n : ℝ))⁻¹ • of fun i j ↦ entries ω x (i, j))ᴴ 0 := by
  simp [dilationCLM]

omit [DecidableEq n] in
/-- The dilation of the shifted array is the dilation of the shift plus the linear part. -/
private theorem fromBlocks_addInvSqrtCardSmulEntries_entries (D : Matrix n n ℂ) (ω : ℂ)
    (x : EuclideanSpace ℝ ((n × n) ⊕ (n × n))) :
    fromBlocks 0 (D.addInvSqrtCardSmulEntries (entries ω x))
        (D.addInvSqrtCardSmulEntries (entries ω x))ᴴ 0 =
      fromBlocks 0 D Dᴴ 0 + dilationCLM ω x := by
  rw [dilationCLM_apply, fromBlocks_add, addInvSqrtCardSmulEntries_def, conjTranspose_add,
    add_zero]

/-- The direction of the real coordinate of the entry `j`. -/
private theorem dilationCLM_single_inl (ω : ℂ) (j : n × n) :
    dilationCLM ω (EuclideanSpace.single (Sum.inl j) 1) =
      single (Sum.inl j.1) (Sum.inr j.2) ((√(Fintype.card n : ℝ))⁻¹ * ω) +
        (single (Sum.inl j.1) (Sum.inr j.2) ((√(Fintype.card n : ℝ))⁻¹ * ω))ᴴ := by
  rw [dilationCLM_apply]
  ext (a | a) (b | b) <;>
    simp [entries, single_apply, Prod.ext_iff, eq_comm, ite_and] <;> split_ifs <;> simp

/-- The direction of the imaginary coordinate of the entry `j`. -/
private theorem dilationCLM_single_inr (ω : ℂ) (j : n × n) :
    dilationCLM ω (EuclideanSpace.single (Sum.inr j) 1) =
      single (Sum.inl j.1) (Sum.inr j.2) (I * ((√(Fintype.card n : ℝ))⁻¹ * ω)) +
        (single (Sum.inl j.1) (Sum.inr j.2) (I * ((√(Fintype.card n : ℝ))⁻¹ * ω)))ᴴ := by
  rw [dilationCLM_apply]
  ext (a | a) (b | b) <;>
    simp [entries, single_apply, Prod.ext_iff, eq_comm, ite_and] <;> split_ifs <;> simp <;> ring

/-- Independent entries `ω (x + y i)`, for independent centred real Gaussians `x` and `y` of
variances `a` and `b`, form the image of a Gaussian vector with diagonal covariance under the
real coordinates of the entries. -/
private theorem pi_map_prod_gaussianReal_eq_map_multivariateGaussian (a b : ℝ≥0) (ω : ℂ) :
    Measure.pi (fun _ : n × n ↦ ((gaussianReal 0 a).prod (gaussianReal 0 b)).map
        fun p ↦ ω * (p.1 + p.2 * I)) =
      (multivariateGaussian 0 (Matrix.diagonal fun i : (n × n) ⊕ (n × n) ↦
        ((Sum.elim (fun _ ↦ a) (fun _ ↦ b) i : ℝ≥0) : ℝ))).map (entries ω) := by
  rw [multivariateGaussian_diagonal_eq_map_pi,
    Measure.map_map (continuous_entries ω).measurable (by fun_prop)]
  -- Split the coordinates into real and imaginary parts, then pair them entry by entry.
  have hcomp : entries ω ∘ WithLp.toLp 2 =
      (fun q : n × n → ℝ × ℝ ↦ fun j ↦ ω * ((q j).1 + (q j).2 * I)) ∘
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (n × n)).symm ∘
          MeasurableEquiv.sumPiEquivProdPi (fun _ : (n × n) ⊕ (n × n) ↦ ℝ) := by
    funext y j
    simp [entries, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow,
      MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop), (measurePreserving_sumPiEquivProdPi _).map_eq]
  simp only [Sum.elim_inl, Sum.elim_inr, PiLp.zero_apply]
  rw [(measurePreserving_arrowProdEquivProdArrow ℝ ℝ (n × n)
    (fun _ ↦ gaussianReal 0 a) (fun _ ↦ gaussianReal 0 b)).symm.map_eq]
  exact (Measure.pi_map_pi (f := fun _ (p : ℝ × ℝ) ↦ ω * (p.1 + p.2 * I))
    fun _ ↦ by fun_prop).symm

/-- Independent complex Gaussian entries of variance `1` and pseudo-variance `σ`, `‖σ‖ ≤ 1`, are
the entries `ω (x + y i)`, `ω = exp (i arg σ / 2)`, of a centred Gaussian vector with the diagonal
covariance `diag ((1 + ‖σ‖) / 2, (1 - ‖σ‖) / 2)`. -/
private theorem pi_complexGaussianScalar_eq_map (σ : ℂ) :
    Measure.pi (fun _ : n × n ↦ complexGaussianScalar 1 σ) =
      (multivariateGaussian 0 (Matrix.diagonal fun i : (n × n) ⊕ (n × n) ↦
        ((Sum.elim (fun _ ↦ ((1 + ‖σ‖) / 2).toNNReal) (fun _ ↦ ((1 - ‖σ‖) / 2).toNNReal) i :
          ℝ≥0) : ℝ))).map (entries (exp ((arg σ / 2 : ℝ) * I))) := by
  rw [← pi_map_prod_gaussianReal_eq_map_multivariateGaussian]
  simp [complexGaussianScalar_def]

/-- Independent standard proper complex Gaussian entries are the entries `ω (x + y i)` of a
centred Gaussian vector with covariance `(1 / 2) I`, for every unit complex number `ω`. -/
private theorem pi_properComplexGaussianScalar_eq_map {ω : ℂ} (hω : ‖ω‖ = 1) :
    Measure.pi (fun _ : n × n ↦ properComplexGaussianScalar) =
      (multivariateGaussian 0 (Matrix.diagonal fun i : (n × n) ⊕ (n × n) ↦
        ((Sum.elim (fun _ ↦ ((1 + ‖(0 : ℂ)‖) / 2).toNNReal)
          (fun _ ↦ ((1 - ‖(0 : ℂ)‖) / 2).toNNReal) i : ℝ≥0) : ℝ))).map (entries ω) := by
  have hrot : entries ω = (fun w ↦ (ω • (1 : Matrix (n × n) (n × n) ℂ)) *ᵥ w) ∘ entries 1 := by
    funext x j
    simp [entries, Matrix.smul_mulVec]
  have hL : (ω • (1 : Matrix (n × n) (n × n) ℂ)) * (ω • (1 : Matrix (n × n) (n × n) ℂ))ᴴ = 1 := by
    rw [conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, Matrix.one_mul, star_def,
      mul_conj, normSq_eq_norm_sq, hω]
    simp
  rw [hrot, ← Measure.map_map (by fun_prop) (continuous_entries 1).measurable,
    ← pi_map_prod_gaussianReal_eq_map_multivariateGaussian,
    ← map_mulVec_pi_properComplexGaussianScalar_of_mul_conjTranspose_eq_one _ hL]
  congr 2
  funext _
  rw [← complexGaussianScalar_one_zero, complexGaussianScalar_def]
  simp

/-- A diagonal second derivative of a real-linear functional of the resolvent trace along the
Hermitian family `A₀ + dilationCLM ω y` is the second derivative along the coordinate line. -/
private theorem iteratedFDeriv_two_comp_trace_apply_self (L : ℂ →L[ℝ] ℝ) {ω : ℂ}
    {A₀ : Matrix (n ⊕ n) (n ⊕ n) ℂ} (hA : ∀ x, (A₀ + dilationCLM ω x).IsHermitian) {z : ℂ}
    (hz : z.im ≠ 0) (x e : EuclideanSpace ℝ ((n × n) ⊕ (n × n))) :
    iteratedFDeriv ℝ 2 (L ∘ fun y ↦ (A₀ + dilationCLM ω y - z • 1)⁻¹.trace) x ![e, e] =
      L (iteratedDeriv 2
        (fun t : ℝ ↦ (A₀ + dilationCLM ω x + t • dilationCLM ω e - z • 1)⁻¹.trace) 0) := by
  set tr := fun y ↦ (A₀ + dilationCLM ω y - z • 1)⁻¹.trace
  have htr : ContDiff ℝ 2 tr := contDiff_trace_inv_add_sub_smul_one fun x ↦
    (hA x).isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz)
  have hfun : (tr ∘ fun t : ℝ ↦ x + t • e) =
      fun t ↦ (A₀ + dilationCLM ω x + t • dilationCLM ω e - z • 1)⁻¹.trace := by
    funext t
    simp only [tr, Function.comp_apply, map_add, map_smul, add_assoc]
  have h := iteratedDeriv_two_comp (f := tr) (γ := fun t : ℝ ↦ x + t • e) (t := 0)
    (by simpa using htr.contDiffAt) (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  simp only [hfun, iteratedDeriv_two_const_add_smul, deriv_const_add_smul, zero_smul, add_zero,
    Pi.zero_apply, map_zero] at h
  rw [L.iteratedFDeriv_comp_left htr.contDiffAt le_rfl, h]
  simp [iteratedFDeriv_two_apply]

/-- The pseudo-variance part of the interpolation derivative: summed over the entries, the
second derivatives of a real-linear functional of the normalized resolvent trace along the real
coordinates minus those along the imaginary coordinates are of order `1 / N`. -/
private theorem abs_sum_sub_mul_iteratedFDeriv_two_le (L : ℂ →L[ℝ] ℝ) {ω : ℂ} (hω : ‖ω‖ = 1)
    {A₀ : Matrix (n ⊕ n) (n ⊕ n) ℂ} (hA : ∀ x, (A₀ + dilationCLM ω x).IsHermitian) {σ : ℂ}
    (hσ : ‖σ‖ ≤ 1) {z : ℂ} (hz : z.im ≠ 0) (x : EuclideanSpace ℝ ((n × n) ⊕ (n × n))) :
    |∑ i, ∑ j, ((diagonal fun i : (n × n) ⊕ (n × n) ↦
        ((Sum.elim (fun _ ↦ ((1 + ‖σ‖) / 2).toNNReal) (fun _ ↦ ((1 - ‖σ‖) / 2).toNNReal) i :
          ℝ≥0) : ℝ)) i j - (diagonal fun i : (n × n) ⊕ (n × n) ↦
        ((Sum.elim (fun _ ↦ ((1 + ‖(0 : ℂ)‖) / 2).toNNReal)
          (fun _ ↦ ((1 - ‖(0 : ℂ)‖) / 2).toNNReal) i : ℝ≥0) : ℝ)) i j) *
        iteratedFDeriv ℝ 2 (L.comp (ContinuousLinearMap.mul ℝ ℂ (Fintype.card (n ⊕ n) : ℂ)⁻¹) ∘
          fun y ↦ (A₀ + dilationCLM ω y - z • 1)⁻¹.trace) x
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤
      ‖L‖ * (4 * ‖σ‖ / (Fintype.card n * |z.im| ^ 3)) := by
  set κ : ℂ := (Fintype.card (n ⊕ n) : ℂ)⁻¹
  have hline := iteratedFDeriv_two_comp_trace_apply_self
    (L.comp (ContinuousLinearMap.mul ℝ ℂ κ)) hA hz x
  have h₁ : (((1 + ‖σ‖) / 2).toNNReal : ℝ) = (1 + ‖σ‖) / 2 := Real.coe_toNNReal _ (by positivity)
  have h₂ : (((1 - ‖σ‖) / 2).toNNReal : ℝ) = (1 - ‖σ‖) / 2 := Real.coe_toNNReal _ (by linarith)
  have h₀ : (((1 + ‖(0 : ℂ)‖) / 2).toNNReal : ℝ) = 1 / 2 := by norm_num
  have h₀' : (((1 - ‖(0 : ℂ)‖) / 2).toNNReal : ℝ) = 1 / 2 := by norm_num
  simp_rw [diagonal_apply, ite_sub_ite, sub_self, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, h₁, h₂, h₀, h₀',
    hline, dilationCLM_single_inl, dilationCLM_single_inr, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mul_apply']
  set A := A₀ + dilationCLM ω x
  set c : ℂ := (√(Fintype.card n : ℝ))⁻¹ * ω
  set K : ℝ := (Fintype.card (n ⊕ n) : ℝ) with hKdef
  -- The entries `(i, j)` sit at the positions `(inl i, inr j)` of the dilation.
  have hinj : Set.InjOn (fun j : n × n ↦ ((Sum.inl j.1, Sum.inr j.2) : (n ⊕ n) × (n ⊕ n)))
      (Finset.univ : Finset (n × n)) := fun a _ b _ h ↦ by simpa [Prod.ext_iff] using h
  have hcancel :=
    (hA x).norm_sum_iteratedDeriv_two_trace_inv_add_smul_single_sub_iteratedDeriv_two_le c
      (Finset.univ.image fun j : n × n ↦ (Sum.inl j.1, Sum.inr j.2)) hz
  simp only [Finset.sum_image hinj] at hcancel
  have hc : ‖c‖ ^ 2 = (Fintype.card n : ℝ)⁻¹ := by
    simp [c, hω, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hK : K⁻¹ * K ≤ 1 := by
    rcases eq_or_ne K 0 with h | h <;> simp [h]
  calc _ = |‖σ‖ / 2 * L (κ * ∑ j : n × n,
        (iteratedDeriv 2 (fun t : ℝ ↦ (A + t • (single (Sum.inl j.1) (Sum.inr j.2) c +
            (single (Sum.inl j.1) (Sum.inr j.2) c)ᴴ) - z • 1)⁻¹.trace) 0 -
          iteratedDeriv 2 (fun t : ℝ ↦ (A + t • (single (Sum.inl j.1) (Sum.inr j.2) (I * c) +
            (single (Sum.inl j.1) (Sum.inr j.2) (I * c))ᴴ) - z • 1)⁻¹.trace) 0))| := by
        rw [← Finset.sum_add_distrib]
        simp only [Finset.mul_sum, map_sum, mul_sub, map_sub]
        exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by ring)
    _ ≤ ‖σ‖ / 2 * (‖L‖ * (‖κ‖ * (8 * ‖c‖ ^ 2 * K * |z.im|⁻¹ ^ 3))) := by
        rw [abs_mul, abs_of_nonneg (by positivity), ← Real.norm_eq_abs]
        gcongr
        refine (L.le_opNorm _).trans ?_
        rw [norm_mul]
        gcongr
    _ = ‖L‖ * (4 * ‖σ‖ / (Fintype.card n * |z.im| ^ 3)) * (K⁻¹ * K) := by
        rw [hc, norm_inv, Complex.norm_natCast, ← hKdef]
        simp only [div_eq_mul_inv, mul_inv, inv_pow]
        ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hK

/-- Gaussian interpolation for one real-linear functional `L` of the expected normalized
resolvent traces. -/
private theorem abs_integral_comp_complexGaussianScalar_sub_le (L : ℂ →L[ℝ] ℝ)
    (D : Matrix n n ℂ) {σ : ℂ} (hσ : ‖σ‖ ≤ 1) {z : ℂ} (hz : z.im ≠ 0) :
    |∫ y, L ((fromBlocks 0 (D.addInvSqrtCardSmulEntries y)
          (D.addInvSqrtCardSmulEntries y)ᴴ 0).normalizedResolventTrace z)
          ∂Measure.pi (fun _ ↦ complexGaussianScalar 1 σ) -
        ∫ y, L ((fromBlocks 0 (D.addInvSqrtCardSmulEntries y)
          (D.addInvSqrtCardSmulEntries y)ᴴ 0).normalizedResolventTrace z)
          ∂Measure.pi (fun _ ↦ properComplexGaussianScalar)| ≤
      ‖L‖ * (4 * ‖σ‖ / (Fintype.card n * |z.im| ^ 3)) / 2 := by
  have hz' : RCLike.im z ≠ 0 := by simpa using hz
  set ω := exp ((arg σ / 2 : ℝ) * I)
  have hω : ‖ω‖ = 1 := norm_exp_ofReal_mul_I _
  set Λ := dilationCLM (n := n) ω
  set A₀ : Matrix (n ⊕ n) (n ⊕ n) ℂ := fromBlocks 0 D Dᴴ 0
  have hA (x) : (A₀ + Λ x).IsHermitian := by
    rw [← fromBlocks_addInvSqrtCardSmulEntries_entries]
    exact IsHermitian.fromBlocks isHermitian_zero rfl isHermitian_zero
  let tr (x : EuclideanSpace ℝ ((n × n) ⊕ (n × n))) : ℂ := (A₀ + Λ x - z • 1)⁻¹.trace
  have htr : ContDiff ℝ 2 tr :=
    contDiff_trace_inv_add_sub_smul_one fun x ↦ (hA x).isUnit_sub_smul_one_of_im_ne_zero hz'
  let κ : ℂ := (Fintype.card (n ⊕ n) : ℂ)⁻¹
  let L' : ℂ →L[ℝ] ℝ := L.comp (ContinuousLinearMap.mul ℝ ℂ κ)
  have hf : Continuous fun y ↦ L ((fromBlocks 0 (D.addInvSqrtCardSmulEntries y)
      (D.addInvSqrtCardSmulEntries y)ᴴ 0).normalizedResolventTrace z) := by
    have hZ := continuous_addInvSqrtCardSmulEntries D
    exact L.continuous.comp ((continuous_const.matrix_fromBlocks hZ hZ.matrix_conjTranspose
      continuous_const).matrix_normalizedResolventTrace_of_isHermitian
        (fun _ ↦ IsHermitian.fromBlocks isHermitian_zero rfl isHermitian_zero) hz')
  -- Both laws are images of diagonal Gaussians under `entries ω`.
  have hint {S : Matrix ((n × n) ⊕ (n × n)) ((n × n) ⊕ (n × n)) ℝ} :
      ∫ y, L ((fromBlocks 0 (D.addInvSqrtCardSmulEntries y)
          (D.addInvSqrtCardSmulEntries y)ᴴ 0).normalizedResolventTrace z)
          ∂(multivariateGaussian 0 S).map (entries ω) =
        ∫ x, (L' ∘ tr) x ∂multivariateGaussian 0 S := by
    rw [integral_map (continuous_entries ω).aemeasurable hf.aestronglyMeasurable]
    congr 1
    funext x
    simp [tr, L', κ, normalizedResolventTrace_def, fromBlocks_addInvSqrtCardSmulEntries_entries,
      A₀, Λ]
  rw [pi_complexGaussianScalar_eq_map σ, pi_properComplexGaussianScalar_eq_map hω, hint, hint]
  refine abs_integral_sub_integral_multivariateGaussian_le 0
    (PosSemidef.diagonal fun _ ↦ NNReal.coe_nonneg _)
    (PosSemidef.diagonal fun _ ↦ NNReal.coe_nonneg _) (L'.contDiff.comp htr)
    ⟨_, fun x ↦ (L'.norm_iteratedFDeriv_comp_left htr.contDiffAt le_rfl).trans
      (mul_le_mul_of_nonneg_left
        (IsHermitian.norm_iteratedFDeriv_two_trace_inv_add_sub_smul_one_le (hA x) hz')
        (norm_nonneg _))⟩ (abs_sum_sub_mul_iteratedFDeriv_two_le L hω hA hσ hz)

/-- **Pseudo-variance does not change expected dilation resolvent traces.** Let `D` be an
`N × N` complex matrix and let the entries of an `N × N` array be independent complex Gaussians
of variance `1` and pseudo-variance `σ`, `‖σ‖ ≤ 1`. Shift the array divided by `√N` by `D`, as in
`Matrix.addInvSqrtCardSmulEntries`. At a nonreal `z`, the expected normalized resolvent trace of
the Hermitian dilation differs from the one for standard proper complex Gaussian entries by at
most `4 ‖σ‖ / (N |Im z|³)`. -/
theorem norm_integral_normalizedResolventTrace_fromBlocks_complexGaussianScalar_sub_le
    (D : Matrix n n ℂ) {σ : ℂ} (hσ : ‖σ‖ ≤ 1) {z : ℂ} (hz : z.im ≠ 0) :
    ‖∫ y, (fromBlocks 0 (D.addInvSqrtCardSmulEntries y)
          (D.addInvSqrtCardSmulEntries y)ᴴ 0).normalizedResolventTrace z
          ∂Measure.pi (fun _ ↦ complexGaussianScalar 1 σ) -
        ∫ y, (fromBlocks 0 (D.addInvSqrtCardSmulEntries y)
          (D.addInvSqrtCardSmulEntries y)ᴴ 0).normalizedResolventTrace z
          ∂Measure.pi (fun _ ↦ properComplexGaussianScalar)‖ ≤
      4 * ‖σ‖ / (Fintype.card n * |z.im| ^ 3) := by
  have hz' : RCLike.im z ≠ 0 := by simpa using hz
  have hZ := continuous_addInvSqrtCardSmulEntries D
  have hc : Continuous fun y ↦ fromBlocks 0 (D.addInvSqrtCardSmulEntries y)
      (D.addInvSqrtCardSmulEntries y)ᴴ 0 :=
    continuous_const.matrix_fromBlocks hZ hZ.matrix_conjTranspose continuous_const
  have hH (y : n × n → ℂ) : (fromBlocks 0 (D.addInvSqrtCardSmulEntries y)
      (D.addInvSqrtCardSmulEntries y)ᴴ 0).IsHermitian :=
    IsHermitian.fromBlocks isHermitian_zero rfl isHermitian_zero
  have hi₁ := hc.integrable_normalizedResolventTrace
    (ρ := Measure.pi fun _ ↦ complexGaussianScalar 1 σ) hH hz'
  have hi₂ := hc.integrable_normalizedResolventTrace
    (ρ := Measure.pi fun _ ↦ properComplexGaussianScalar) hH hz'
  have hre := abs_integral_comp_complexGaussianScalar_sub_le reCLM D hσ hz
  have him := abs_integral_comp_complexGaussianScalar_sub_le imCLM D hσ hz
  rw [reCLM.integral_comp_comm hi₁, reCLM.integral_comp_comm hi₂, ← map_sub, reCLM_apply,
    reCLM_norm, one_mul] at hre
  rw [imCLM.integral_comp_comm hi₁, imCLM.integral_comp_comm hi₂, ← map_sub, imCLM_apply,
    imCLM_norm, one_mul] at him
  linarith [norm_le_abs_re_add_abs_im (∫ y, (fromBlocks 0 (D.addInvSqrtCardSmulEntries y)
          (D.addInvSqrtCardSmulEntries y)ᴴ 0).normalizedResolventTrace z
          ∂Measure.pi (fun _ ↦ complexGaussianScalar 1 σ) -
        ∫ y, (fromBlocks 0 (D.addInvSqrtCardSmulEntries y)
          (D.addInvSqrtCardSmulEntries y)ᴴ 0).normalizedResolventTrace z
          ∂Measure.pi (fun _ ↦ properComplexGaussianScalar))]

/-- **Almost-sure limits do not depend on the pseudo-variance.** Almost-sure weak convergence of
the spectral measures of shifted Hermitian dilations transfers from arrays of standard proper
complex Gaussian entries to arrays of complex Gaussian entries of variance `1` and any
pseudo-variance `σ`, `‖σ‖ ≤ 1`. For each array of size `k + 1`, the i.i.d. entries are multiplied
by `1 / √(k + 1)` before adding the shared deterministic shift. The arrays may be realized on
different spaces, with arbitrary coupling across dimensions. The limiting probability measure is
deterministic. -/
theorem ae_tendsto_spectralMeasure_fromBlocks_of_hasLaw_complexGaussianScalar_of_ae_tendsto
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {σ : ℂ} (hσ : ‖σ‖ ≤ 1) {X : (k : ℕ) → Ω → (Fin (k + 1) × Fin (k + 1) → ℂ)}
    {Y : (k : ℕ) → Ω' → (Fin (k + 1) × Fin (k + 1) → ℂ)}
    (hX : ∀ k, HasLaw (X k) (Measure.pi fun _ ↦ complexGaussianScalar 1 σ) P)
    (hY : ∀ k, HasLaw (Y k) (Measure.pi fun _ ↦ properComplexGaussianScalar) Q)
    (D : ∀ k, Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) {ρ : ProbabilityMeasure ℝ} :
    let Z (k : ℕ) := (D k).addInvSqrtCardSmulEntries
    let L (k : ℕ) x := (fromBlocks 0 (Z k x) (Z k x)ᴴ 0).spectralMeasure
      (IsHermitian.fromBlocks isHermitian_zero rfl isHermitian_zero)
    (∀ᵐ ω' ∂Q, Tendsto (fun k ↦ L k (Y k ω')) atTop (𝓝 ρ)) →
      ∀ᵐ ω ∂P, Tendsto (fun k ↦ L k (X k ω)) atTop (𝓝 ρ) := by
  intro _ _
  refine ae_tendsto_spectralMeasure_fromBlocks_of_hasLaw_of_tendsto_integral_sub hX hY D
    fun z hz ↦ ?_
  have hz' : RCLike.im z ≠ 0 := by simpa using hz.ne'
  have hc (k : ℕ) : Continuous fun x ↦ (fromBlocks 0 ((D k).addInvSqrtCardSmulEntries x)
      ((D k).addInvSqrtCardSmulEntries x)ᴴ 0).normalizedResolventTrace z := by
    have hZ := continuous_addInvSqrtCardSmulEntries (D k)
    exact (continuous_const.matrix_fromBlocks hZ hZ.matrix_conjTranspose
      continuous_const).matrix_normalizedResolventTrace_of_isHermitian
        (fun _ ↦ IsHermitian.fromBlocks isHermitian_zero rfl isHermitian_zero) hz'
  have hx (k : ℕ) :
      ∫ ω, (fromBlocks 0 ((D k).addInvSqrtCardSmulEntries (X k ω))
        ((D k).addInvSqrtCardSmulEntries (X k ω))ᴴ 0).normalizedResolventTrace z ∂P =
        ∫ x, (fromBlocks 0 ((D k).addInvSqrtCardSmulEntries x)
          ((D k).addInvSqrtCardSmulEntries x)ᴴ 0).normalizedResolventTrace z
          ∂Measure.pi fun _ ↦ complexGaussianScalar 1 σ :=
    (hX k).integral_comp (hc k).aestronglyMeasurable
  have hy (k : ℕ) :
      ∫ ω, (fromBlocks 0 ((D k).addInvSqrtCardSmulEntries (Y k ω))
        ((D k).addInvSqrtCardSmulEntries (Y k ω))ᴴ 0).normalizedResolventTrace z ∂Q =
        ∫ x, (fromBlocks 0 ((D k).addInvSqrtCardSmulEntries x)
          ((D k).addInvSqrtCardSmulEntries x)ᴴ 0).normalizedResolventTrace z
          ∂Measure.pi fun _ ↦ properComplexGaussianScalar :=
    (hY k).integral_comp (hc k).aestronglyMeasurable
  simp only [hx, hy]
  refine squeeze_zero_norm (fun k ↦
    norm_integral_normalizedResolventTrace_fromBlocks_complexGaussianScalar_sub_le (D k) hσ
      hz.ne') ?_
  have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (4 * ‖σ‖ / |z.im| ^ 3)
  rw [mul_zero] at h
  refine h.congr fun k ↦ ?_
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  field_simp

end TauCeti.Probability
