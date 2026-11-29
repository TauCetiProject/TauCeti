/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrices.Ginibre.Basic
public import TauCeti.Analysis.Matrix.Trace.Normalized
import TauCeti.Analysis.Matrix.Resolvent.Derivative
import TauCeti.Analysis.Matrix.Resolvent.DilationTrace
import TauCeti.Analysis.Matrix.Resolvent.Integrable
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Data.Matrix.Basis
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Poincare

/-!
# Integration by parts for the shifted complex Ginibre resolvent

For a shifted complex Gaussian matrix, integration by parts expresses the expected product
of the Gaussian part of the Hermitian dilation and its resolvent through the diagonal block
traces. Gaussian Poincaré controls the fluctuation of the normalized resolvent trace.
For a scalar shift in positive dimension, each sample's normalized resolvent trace at `iη` is
the Stieltjes transform of its symmetrized empirical singular-value law at `iη`. The imaginary
part of the expected trace satisfies an explicit cubic residual bound.

## References

* Anderson, Guionnet and Zeitouni, *An Introduction to Random Matrices*, Cambridge University
  Press, 2010, Lemma 2.4.5 (Gaussian integration by parts).
* Bordenave and Chafaï, *Around the circular law*, Probab. Surv. 9 (2012), 1–89, §4.5,
  proof of Corollary 4.10 (the Stieltjes transform of the symmetrized singular-value law
  and its cubic equation).
-/

public section

noncomputable section

open Complex MeasureTheory Matrix ProbabilityTheory
open scoped ComplexConjugate Matrix.Norms.L2Operator NNReal ProbabilityTheory

attribute [local instance] Matrix.l2OpNormedAlgebraReal

namespace TauCeti.Probability

private abbrev Entry (n : ℕ) := Fin n × Fin n
private abbrev RealEntry (n : ℕ) := Entry n ⊕ Entry n
private abbrev DilationIndex (n : ℕ) := Fin n ⊕ Fin n

private def ginibreResolvent {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (a : ℝ) (w : ℂ)
    (G : Matrix (Fin n) (Fin n) ℂ) : Matrix (DilationIndex n) (DilationIndex n) ℂ :=
  (fromBlocks 0 (D + a • G) (D + a • G)ᴴ 0 - w • 1)⁻¹

private theorem continuous_ginibreResolvent {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ)
    (a : ℝ) {w : ℂ} (hw : w.im ≠ 0) : Continuous (ginibreResolvent D a w) := by
  unfold ginibreResolvent
  exact Continuous.matrix_inv_sub_smul_one (by fun_prop)
    (fun _ ↦ isHermitian_zero.fromBlocks rfl isHermitian_zero) (by simpa using hw)

private theorem norm_ginibreResolvent_le {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ)
    (a : ℝ) {w : ℂ} (hw : w.im ≠ 0) (G : Matrix (Fin n) (Fin n) ℂ) :
    ‖ginibreResolvent D a w G‖ ≤ |w.im|⁻¹ := by
  simpa only [ginibreResolvent, RCLike.im_eq_complex_im] using
    (isHermitian_zero.fromBlocks (B := D + a • G) rfl isHermitian_zero)
      |>.l2_opNorm_inv_sub_smul_one_le (z := w) (by simpa using hw)

private theorem integrable_ginibreResolvent {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (a : ℝ)
    {w : ℂ} (hw : w.im ≠ 0) : Integrable (ginibreResolvent D a w) (ginibreComplex n n) :=
  Continuous.integrable_inv_sub_smul_one (H := fun G ↦ fromBlocks 0 (D + a • G) (D + a • G)ᴴ 0)
    (by fun_prop) (fun _ ↦ isHermitian_zero.fromBlocks rfl isHermitian_zero) (by simpa using hw)

private theorem norm_ginibreResolvent_apply_le {n : ℕ}
    (D : Matrix (Fin n) (Fin n) ℂ) (a : ℝ) {w : ℂ} (hw : w.im ≠ 0)
    (G : Matrix (Fin n) (Fin n) ℂ) (i j : DilationIndex n) :
    ‖ginibreResolvent D a w G i j‖ ≤ |w.im|⁻¹ :=
  ((ginibreResolvent D a w G).norm_apply_le_l2_opNorm i j).trans
    (norm_ginibreResolvent_le D a hw G)

private theorem im_ofReal_mul_I_ne_zero {η : ℝ} (hη : η ≠ 0) : ((η : ℂ) * I).im ≠ 0 := by
  simpa only [mul_I_im, ofReal_re] using hη

private theorem norm_ginibreResolvent_le_of_pos {n : ℕ}
    (D : Matrix (Fin n) (Fin n) ℂ) (a : ℝ) {η : ℝ} (hη : 0 < η)
    (G : Matrix (Fin n) (Fin n) ℂ) : ‖ginibreResolvent D a ((η : ℂ) * I) G‖ ≤ η⁻¹ := by
  simpa only [mul_I_im, ofReal_re, abs_of_pos hη] using
    norm_ginibreResolvent_le D a (im_ofReal_mul_I_ne_zero hη.ne') G

private def rawGinibre {n : ℕ} (x : RealEntry n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ (x (.inl (i, j)) : ℂ) + (x (.inr (i, j)) : ℂ) * I

private theorem continuous_rawGinibre (n : ℕ) : Continuous (@rawGinibre n) := by
  apply continuous_matrix
  intro i j
  simp only [rawGinibre, Matrix.of_apply]
  fun_prop

private def dilationLinear (n : ℕ) :
    (RealEntry n → ℝ) →L[ℝ] Matrix (DilationIndex n) (DilationIndex n) ℂ :=
  hermitianDilationCLM.comp <| LinearMap.toContinuousLinearMap
    { toFun := rawGinibre
      map_add' := by
        intro x y
        ext i j
        simp [rawGinibre, Pi.add_apply, add_mul, add_add_add_comm]
      map_smul' := by
        intro c x
        ext i j
        simp [rawGinibre, Pi.smul_apply, Complex.real_smul, mul_assoc] }

private theorem dilationLinear_apply {n : ℕ} (x : RealEntry n → ℝ) :
    dilationLinear n x = fromBlocks 0 (rawGinibre x) (rawGinibre x)ᴴ 0 := by
  simp only [dilationLinear, ContinuousLinearMap.comp_apply, hermitianDilationCLM_apply]
  rfl

private theorem dilationLinear_single_inl {n : ℕ} (i j : Fin n) :
    dilationLinear n (Pi.single (Sum.inl (i, j)) 1) =
      single (.inl i) (.inr j) 1 + single (.inr j) (.inl i) 1 := by
  classical
  ext (u | u) (v | v) <;>
    simp [dilationLinear_apply, rawGinibre, Matrix.single_apply, Pi.single_apply, Prod.ext_iff,
      and_comm] <;> split_ifs <;> simp_all [eq_comm]

private theorem dilationLinear_single_inr {n : ℕ} (i j : Fin n) :
    dilationLinear n (Pi.single (Sum.inr (i, j)) 1) =
      single (.inl i) (.inr j) I + single (.inr j) (.inl i) (-I) := by
  classical
  ext (u | u) (v | v) <;>
    simp [dilationLinear_apply, rawGinibre, Matrix.single_apply, Pi.single_apply, Prod.ext_iff,
      and_comm] <;> split_ifs <;> simp_all [eq_comm]

private abbrev coordinatesGaussian (n : ℕ) : Measure (RealEntry n → ℝ) :=
  Measure.pi fun _ ↦ gaussianReal 0 1

private def resolvent {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (a : ℝ) (w : ℂ)
    (x : RealEntry n → ℝ) : Matrix (DilationIndex n) (DilationIndex n) ℂ :=
  (fromBlocks 0 D Dᴴ 0 + a • dilationLinear n x - w • 1)⁻¹

private theorem dilation_add_real_smul {n : ℕ} (D G : Matrix (Fin n) (Fin n) ℂ) (a : ℝ) :
    fromBlocks 0 D Dᴴ 0 + a • fromBlocks 0 G Gᴴ 0 =
      fromBlocks 0 (D + a • G) (D + a • G)ᴴ 0 := by
  simp only [← hermitianDilationCLM_apply, map_add, map_smul]

private theorem resolvent_eq_ginibreResolvent {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ)
    (a : ℝ) (w : ℂ) (x : RealEntry n → ℝ) :
    resolvent D a w x = ginibreResolvent D a w (rawGinibre x) := by
  unfold resolvent ginibreResolvent
  rw [dilationLinear_apply, dilation_add_real_smul]

private theorem isHermitian_shiftedDilation {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ)
    (a : ℝ) (x : RealEntry n → ℝ) : (fromBlocks 0 D Dᴴ 0 + a • dilationLinear n x).IsHermitian := by
  rw [dilationLinear_apply]
  exact (isHermitian_zero.fromBlocks rfl isHermitian_zero).add
    ((isHermitian_zero.fromBlocks rfl isHermitian_zero).smul (by simp [IsSelfAdjoint]))

private theorem continuous_resolvent {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (a : ℝ)
    {w : ℂ} (hw : w.im ≠ 0) : Continuous (resolvent D a w) := by
  have h : resolvent D a w = ginibreResolvent D a w ∘ rawGinibre :=
    funext (resolvent_eq_ginibreResolvent D a w)
  rw [h]
  exact (continuous_ginibreResolvent D a hw).comp (continuous_rawGinibre n)

private theorem norm_resolvent_le {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (a : ℝ)
    {w : ℂ} (hw : w.im ≠ 0) (x : RealEntry n → ℝ) : ‖resolvent D a w x‖ ≤ |w.im|⁻¹ := by
  rw [resolvent_eq_ginibreResolvent]
  exact norm_ginibreResolvent_le D a hw (rawGinibre x)

private theorem norm_resolvent_apply_le {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (a : ℝ)
    {w : ℂ} (hw : w.im ≠ 0) (x : RealEntry n → ℝ) (i j : DilationIndex n) :
    ‖resolvent D a w x i j‖ ≤ |w.im|⁻¹ := by
  rw [resolvent_eq_ginibreResolvent]
  exact norm_ginibreResolvent_apply_le D a hw (rawGinibre x) i j

private theorem hasFDerivAt_shiftedDilation {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (a : ℝ)
    (x : RealEntry n → ℝ) :
    HasFDerivAt (fun y ↦ fromBlocks 0 D Dᴴ 0 + a • dilationLinear n y) (a • dilationLinear n) x :=
  ((a • dilationLinear n).hasFDerivAt (x := x)).const_add (fromBlocks 0 D Dᴴ 0)

private theorem hasFDerivAt_resolvent {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (a : ℝ)
    {w : ℂ} (hw : w.im ≠ 0) (x : RealEntry n → ℝ) :
    HasFDerivAt (resolvent D a w)
      (-(ContinuousLinearMap.mulLeftRight ℝ _ (resolvent D a w x) (resolvent D a w x) ∘L
        (a • dilationLinear n))) x :=
  (hasFDerivAt_shiftedDilation D a x).matrix_inv_sub_smul_one
    ((isHermitian_shiftedDilation D a x).isUnit_sub_smul_one_of_im_ne_zero (z := w) hw)

private theorem hasFDerivAt_resolvent_apply {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (a : ℝ)
    {w : ℂ} (hw : w.im ≠ 0) (x : RealEntry n → ℝ) (k l : DilationIndex n) :
    HasFDerivAt (fun y ↦ resolvent D a w y k l)
      ((entryLinearMap ℝ ℂ k l).toContinuousLinearMap ∘L
        (-(ContinuousLinearMap.mulLeftRight ℝ _ (resolvent D a w x) (resolvent D a w x) ∘L
          (a • dilationLinear n)))) x :=
  (hasFDerivAt_shiftedDilation D a x).matrix_inv_sub_smul_one_apply
    ((isHermitian_shiftedDilation D a x).isUnit_sub_smul_one_of_im_ne_zero (z := w) hw) k l

private theorem integrable_apply_mul_resolvent {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ)
    (a : ℝ) {w : ℂ} (hw : w.im ≠ 0) (p : RealEntry n) (k l : DilationIndex n) :
    Integrable (fun x ↦ (x p : ℂ) * resolvent D a w x k l) (coordinatesGaussian n) := by
  have hcoord : Integrable (fun x : RealEntry n → ℝ ↦ |x p|) (coordinatesGaussian n) :=
    (measurePreserving_eval (fun _ : RealEntry n ↦ gaussianReal 0 1) p)
      |>.integrable_comp_of_integrable (integrable_abs_gaussianReal 0 1)
  refine (hcoord.const_mul |w.im|⁻¹).mono' ?_ (ae_of_all _ fun x ↦ ?_)
  · have hR := continuous_resolvent D a hw
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_resolvent_apply_le D a hw x k l) (abs_nonneg _)

private theorem integral_apply_mul_resolvent {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (a : ℝ)
    {w : ℂ} (hw : w.im ≠ 0) (p : RealEntry n) (k l : DilationIndex n) :
    (∫ x, (x p : ℂ) * resolvent D a w x k l ∂coordinatesGaussian n) =
      ∫ x, -(resolvent D a w x * (a • dilationLinear n (Pi.single p 1)) *
        resolvent D a w x) k l ∂coordinatesGaussian n := by
  let R := resolvent D a w
  let B := a • dilationLinear n (Pi.single p 1)
  have hR := continuous_resolvent D a hw
  have hint : Integrable (fun x ↦ -(R x * B * R x) k l) (coordinatesGaussian n) := by
    refine Integrable.of_bound (by fun_prop) (|w.im|⁻¹ * ‖B‖ * |w.im|⁻¹) (ae_of_all _ fun x ↦ ?_)
    rw [norm_neg]
    exact ((R x * B * R x).norm_apply_le_l2_opNorm k l).trans
      ((norm_mul_le _ _).trans (mul_le_mul
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
          (norm_resolvent_le D a hw x) (norm_nonneg _))) (norm_resolvent_le D a hw x)
        (norm_nonneg _) (by positivity)))
  have hRdiff (x) := hasFDerivAt_resolvent_apply D a hw x k l
  have hderiv (x) : lineDeriv ℝ (fun y ↦ resolvent D a w y k l) x (Pi.single p 1) =
      -(R x * B * R x) k l := by
    rw [(hRdiff x).differentiableAt.lineDeriv_eq_fderiv, (hRdiff x).fderiv]
    simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.mulLeftRight_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.entryLinearMap_apply,
      Matrix.neg_apply, smul_apply, R, B]
  have h := integral_apply_sub_smul_eq_smul_integral_lineDeriv_pi_gaussianReal
    (fun _ ↦ 0) (fun _ ↦ 1) p (fun x ↦ (hRdiff x).differentiableAt.lineDifferentiableAt)
    (by simpa only [sub_zero, Complex.real_smul] using
      integrable_apply_mul_resolvent D a hw p k l)
    (by simpa only [hderiv] using hint)
  simpa only [hderiv, R, B, sub_zero, Complex.real_smul, NNReal.coe_one, one_smul] using h

private theorem integral_rawGinibre_mul_resolvent {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ)
    (a : ℝ) {w : ℂ} (hw : w.im ≠ 0) (i j : Fin n) (k l : DilationIndex n) :
    let R := resolvent D a w
    let P := coordinatesGaussian n
    (∫ x, rawGinibre x i j * R x k l ∂P) =
      -(2 * (a : ℂ)) * ∫ x, R x k (.inr j) * R x (.inl i) l ∂P ∧
    (∫ x, conj (rawGinibre x i j) * R x k l ∂P) =
      -(2 * (a : ℂ)) * ∫ x, R x k (.inl i) * R x (.inr j) l ∂P := by
  intro R P
  let p : RealEntry n := .inl (i, j)
  let q : RealEntry n := .inr (i, j)
  let U x := R x k (.inl i) * R x (.inr j) l
  let V x := R x k (.inr j) * R x (.inl i) l
  have hc : Continuous fun x ↦ fromBlocks 0 D Dᴴ 0 + a • dilationLinear n x := by fun_prop
  have hr := hc.integrable_inv_sub_smul_one_apply_mul_apply (ρ := P)
    (isHermitian_shiftedDilation D a) (z := w) (by simpa using hw)
  have hU : Integrable U P := hr _ _ _ _
  have hV : Integrable V P := hr _ _ _ _
  have h₁ : (∫ x, (x p : ℂ) * R x k l ∂P) =
      -(a : ℂ) * ((∫ x, U x ∂P) + ∫ x, V x ∂P) := by
    rw [← integral_add hU hV, ← integral_const_mul]
    refine (integral_apply_mul_resolvent D a hw p k l).trans (integral_congr_ae (.of_forall ?_))
    intro x
    simp only [p, dilationLinear_single_inl, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
      Matrix.add_mul, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, U, V, R]
    simp only [mul_single_one_mul_apply]
    ring
  have h₂ : (∫ x, (x q : ℂ) * R x k l ∂P) =
      -(a : ℂ) * I * ((∫ x, U x ∂P) - ∫ x, V x ∂P) := by
    rw [← integral_sub hU hV, ← integral_const_mul]
    refine (integral_apply_mul_resolvent D a hw q k l).trans (integral_congr_ae (.of_forall ?_))
    intro x
    dsimp only [q]
    rw [dilationLinear_single_inr, single_eq_smul_single_one _ _ I,
      single_eq_smul_single_one _ _ (-I)]
    simp only [Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Matrix.smul_apply,
      Complex.real_smul, smul_eq_mul, U, V, R, mul_single_one_mul_apply]
    ring
  have hp := integrable_apply_mul_resolvent D a hw p k l
  have hq := integrable_apply_mul_resolvent D a hw q k l
  constructor
  · calc
      _ = (∫ x, (x p : ℂ) * R x k l ∂P) + I * ∫ x, (x q : ℂ) * R x k l ∂P := by
        rw [← integral_const_mul, ← integral_add hp (hq.const_mul I)]
        exact integral_congr_ae (.of_forall fun x ↦ by simp only [rawGinibre, of_apply, p, q]; ring)
      _ = _ := by
        rw [h₁, h₂]
        linear_combination (a : ℂ) * ((∫ x, V x ∂P) - ∫ x, U x ∂P) *
          (congrArg (· + 1) I_mul_I)
  · calc
      _ = (∫ x, (x p : ℂ) * R x k l ∂P) - I * ∫ x, (x q : ℂ) * R x k l ∂P := by
        rw [← integral_const_mul, ← integral_sub hp (hq.const_mul I)]
        exact integral_congr_ae (.of_forall fun x ↦ by simp [rawGinibre, p, q]; ring)
      _ = _ := by
        rw [h₁, h₂]
        linear_combination (a : ℂ) * ((∫ x, U x ∂P) - ∫ x, V x ∂P) *
          (congrArg (· + 1) I_mul_I)

private theorem ginibreComplexOfCoordinates_eq_smul_rawGinibre {n : ℕ} (x : RealEntry n → ℝ) :
    ginibreComplexOfCoordinates x = (Real.sqrt 2)⁻¹ • rawGinibre x := by
  ext i j
  simp only [ginibreComplexOfCoordinates_apply, Matrix.smul_apply, rawGinibre, of_apply]

private theorem two_mul_sq_mul_inv_sqrt_two (a : ℝ) :
    2 * (a * (Real.sqrt 2)⁻¹) ^ 2 = a ^ 2 := by
  rw [mul_comm a, Real.inv_sqrt_mul_sq (by norm_num : 0 ≤ (2 : ℝ))]
  ring

private theorem resolvent_ginibreComplexOfCoordinates {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ)
    (a : ℝ) (w : ℂ) (x : RealEntry n → ℝ) :
    ginibreResolvent D a w (ginibreComplexOfCoordinates x) =
      resolvent D (a * (Real.sqrt 2)⁻¹) w x := by
  rw [resolvent_eq_ginibreResolvent]
  simp only [ginibreResolvent, ginibreComplexOfCoordinates_eq_smul_rawGinibre,
    smul_smul]

/-- Gaussian integration by parts for the entries of the Hermitian dilation resolvent. For a
standard complex Ginibre draw `G`, let `R` be the resolvent of the dilation of `D + a • G`.
In an expectation against an entry of `R`, an entry of `a • G` differentiates in the conjugate
entry direction and vice versa. The corresponding variance is `a²`. -/
theorem integral_ginibreComplex_smul_mul_dilationResolvent {n : ℕ}
    (D : Matrix (Fin n) (Fin n) ℂ) (a : ℝ) {w : ℂ} (hw : w.im ≠ 0) (i j : Fin n)
    (k l : Fin n ⊕ Fin n) :
    let P := ginibreComplex n n
    let R (G : Matrix (Fin n) (Fin n) ℂ) :=
      (fromBlocks 0 (D + a • G) (D + a • G)ᴴ 0 - w • 1)⁻¹
    (∫ G, (a • G) i j * R G k l ∂P) =
      -((a : ℂ) ^ 2) * ∫ G, R G k (.inr j) * R G (.inl i) l ∂P ∧
    (∫ G, conj ((a • G) i j) * R G k l ∂P) =
      -((a : ℂ) ^ 2) * ∫ G, R G k (.inl i) * R G (.inr j) l ∂P := by
  let P₀ := coordinatesGaussian n
  let f : (RealEntry n → ℝ) → Matrix (Fin n) (Fin n) ℂ := ginibreComplexOfCoordinates
  intro P R
  have hR : Continuous R := continuous_ginibreResolvent D a hw
  have hmap : MeasurePreserving f P₀ P := measurePreserving_ginibreComplexOfCoordinates n n
  let b := a * (Real.sqrt 2)⁻¹
  have hc : (2 : ℂ) * (b : ℂ) * (b : ℂ) = (a : ℂ) ^ 2 := by
    rw [mul_assoc, ← sq]
    exact_mod_cast two_mul_sq_mul_inv_sqrt_two a
  obtain ⟨h₁, h₂⟩ := integral_rawGinibre_mul_resolvent D b hw i j k l
  have hcomp (G : RealEntry n → ℝ) : R (f G) = resolvent D b w G :=
    resolvent_ginibreComplexOfCoordinates D a w G
  have hscale (G : RealEntry n → ℝ) : (a • f G) i j = (b : ℂ) * rawGinibre G i j := by
    simp [f, ginibreComplexOfCoordinates_eq_smul_rawGinibre, b, Matrix.smul_apply,
      Complex.real_smul, mul_assoc]
  have htransfer {g : Matrix (Fin n) (Fin n) ℂ → ℂ} (hg : Continuous g) :
      (∫ G, g G ∂P) = ∫ x, g (f x) ∂P₀ :=
    (hmap.hasLaw.integral_comp hg.aestronglyMeasurable).symm
  constructor <;> rw [htransfer (by fun_prop), htransfer (by fun_prop)] <;>
    simp only [hcomp, hscale, map_mul, conj_ofReal, mul_assoc, integral_const_mul, P₀, h₁, h₂] <;>
    rw [← mul_assoc, mul_neg, ← mul_assoc (b : ℂ) 2, mul_comm (b : ℂ) 2, hc]

private theorem integral_dilationNoise_mul_ginibreResolvent_apply {n : ℕ}
    (D : Matrix (Fin n) (Fin n) ℂ) (a : ℝ) {w : ℂ} (hw : w.im ≠ 0)
    (i k : DilationIndex n) :
    let P := ginibreComplex n n
    let R := ginibreResolvent D a w
    (∫ G, (fromBlocks 0 (a • G) (a • G)ᴴ 0 * R G) i k ∂P) =
      -((a : ℂ) ^ 2) * ∫ G, (R G).toBlocks₁₁.trace * R G i k ∂P := by
  intro P R
  have hc : Continuous R := continuous_ginibreResolvent D a hw
  have hm (i j : DilationIndex n) : AEStronglyMeasurable (fun G ↦ R G i j) P := by fun_prop
  have hb (G : Matrix (Fin n) (Fin n) ℂ) (i j : DilationIndex n) :
      ‖R G i j‖ ≤ |w.im|⁻¹ := norm_ginibreResolvent_apply_le D a hw G i j
  have hint (i j : Fin n) : Integrable (fun G ↦ (a • G) i j) P := by
    simpa [Matrix.smul_apply, Complex.real_smul] using
      (integrable_ginibreComplex_entry_pow_mul_conj_pow i j 1 0).const_mul (a : ℂ)
  have hint' (i j : Fin n) : Integrable (fun G ↦ conj ((a • G) i j)) P := by
    simpa [Matrix.smul_apply, Complex.real_smul] using
      (integrable_ginibreComplex_entry_pow_mul_conj_pow i j 0 1).const_mul (a : ℂ)
  have hH : Continuous fun G ↦ fromBlocks 0 (D + a • G) (D + a • G)ᴴ 0 := by fun_prop
  have hr (i j k l : DilationIndex n) : Integrable (fun G ↦ R G i j * R G k l) P :=
    hH.integrable_inv_sub_smul_one_apply_mul_apply
      (fun _ ↦ isHermitian_zero.fromBlocks rfl isHermitian_zero) (by simpa using hw) i j k l
  cases i with
  | inl i =>
    calc
      _ = ∑ j, ∫ G, (a • G) i j * R G (.inr j) k ∂P := by
        simpa [Matrix.mul_apply, Fintype.sum_sum_type] using
          integral_finsetSum Finset.univ (fun j _ ↦
            (hint i j).mul_bdd (hm (.inr j) k) (.of_forall fun G ↦ hb G (.inr j) k))
      _ = ∑ j, -((a : ℂ) ^ 2) *
          ∫ G, R G (.inr j) (.inr j) * R G (.inl i) k ∂P := by
        exact Finset.sum_congr rfl fun j _ ↦
          (integral_ginibreComplex_smul_mul_dilationResolvent D a hw i j (.inr j) k).1
      _ = _ := by
        rw [← Finset.mul_sum, ← integral_finsetSum _ (fun j _ ↦ hr _ _ _ _)]
        congr 1
        refine integral_congr_ae (.of_forall fun G ↦ ?_)
        dsimp only
        have htrace : (R G).toBlocks₁₁.trace = (R G).toBlocks₂₂.trace :=
          trace_toBlocks₁₁_inv_fromBlocks_zero_sub_smul_one_eq _ _ w
        rw [htrace]
        simp only [trace, diag, toBlocks₂₂, of_apply, Finset.sum_mul, R]
  | inr i =>
    calc
      _ = ∑ j, ∫ G, conj ((a • G) j i) * R G (.inl j) k ∂P := by
        simpa [Matrix.mul_apply, Fintype.sum_sum_type, ← starRingEnd_apply] using
          integral_finsetSum Finset.univ (fun j _ ↦
            (hint' j i).mul_bdd (hm (.inl j) k) (.of_forall fun G ↦ hb G (.inl j) k))
      _ = ∑ j, -((a : ℂ) ^ 2) *
          ∫ G, R G (.inl j) (.inl j) * R G (.inr i) k ∂P := by
        exact Finset.sum_congr rfl fun j _ ↦
          (integral_ginibreComplex_smul_mul_dilationResolvent D a hw j i (.inl j) k).2
      _ = _ := by
        rw [← Finset.mul_sum, ← integral_finsetSum _ (fun j _ ↦ hr _ _ _ _)]
        simp only [trace, diag, toBlocks₁₁, of_apply, Finset.sum_mul, R, P]

/-- The expected resolvent of a shifted complex Ginibre dilation satisfies a matrix equation
whose right-hand side is the identity plus `a ^ 2` times the expectation of the resolvent
weighted by its upper-left block trace. The shift matrix `D` and entry scale `a` are arbitrary,
and the spectral parameter is nonreal. -/
theorem mul_integral_ginibreComplex_dilationResolvent_eq {n : ℕ}
    (D : Matrix (Fin n) (Fin n) ℂ) (a : ℝ) {w : ℂ} (hw : w.im ≠ 0) :
    let P := ginibreComplex n n
    let R (G : Matrix (Fin n) (Fin n) ℂ) :=
      (fromBlocks 0 (D + a • G) (D + a • G)ᴴ 0 - w • 1)⁻¹
    (fromBlocks 0 D Dᴴ 0 - w • 1) * (∫ G, R G ∂P) =
      1 + (a : ℂ) ^ 2 • ∫ G, (R G).toBlocks₁₁.trace • R G ∂P := by
  intro P R
  let S := fromBlocks 0 D Dᴴ 0 - w • 1
  let N (G : Matrix (Fin n) (Fin n) ℂ) := fromBlocks 0 (a • G) (a • G)ᴴ 0
  let C (G : Matrix (Fin n) (Fin n) ℂ) := (R G).toBlocks₁₁.trace • R G
  have hc : Continuous R := continuous_ginibreResolvent D a hw
  have hint : Integrable R P := integrable_ginibreResolvent D a hw
  let L := ContinuousLinearMap.mul ℝ (Matrix (DilationIndex n) (DilationIndex n) ℂ) S
  have hnoise (G : Matrix (Fin n) (Fin n) ℂ) : N G * R G = 1 - S * R G := by
    have hu := (isHermitian_zero.fromBlocks (B := D + a • G) rfl isHermitian_zero)
      |>.isUnit_sub_smul_one_of_im_ne_zero (z := w) (by simpa using hw)
    have h := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu)
    apply eq_sub_of_add_eq
    rw [← add_mul]
    have hscale : N G = a • fromBlocks 0 G Gᴴ 0 := by
      simp only [N, ← hermitianDilationCLM_apply, map_smul]
    have hshift : N G + S = fromBlocks 0 (D + a • G) (D + a • G)ᴴ 0 - w • 1 := by
      dsimp only [S]
      rw [hscale, ← add_sub_assoc, add_comm (a • fromBlocks 0 G Gᴴ 0), dilation_add_real_smul]
    rw [hshift]
    exact h
  have hN : Integrable (fun G ↦ N G * R G) P :=
    ((integrable_const 1).sub (L.integrable_comp hint)).congr (.of_forall fun G ↦ (hnoise G).symm)
  have hC : Integrable C P := by
    have hcont : Continuous fun G ↦ (R G).toBlocks₁₁.trace := by
      simp only [trace, diag, toBlocks₁₁, of_apply]
      fun_prop
    refine Integrable.of_bound (hcont.smul hc).aestronglyMeasurable
      (Fintype.card (Fin n) * |w.im|⁻¹ ^ 2) (.of_forall fun G ↦ ?_)
    have ht : ‖(R G).toBlocks₁₁.trace‖ ≤ Fintype.card (Fin n) * |w.im|⁻¹ := by
      refine (norm_trace_le_card_mul_l2_opNorm _).trans ?_
      gcongr
      exact (l2_opNorm_submatrix_le _ Sum.inl_injective Sum.inl_injective).trans
        (norm_ginibreResolvent_le D a hw G)
    dsimp only [C]
    rw [norm_smul, sq, ← mul_assoc]
    exact mul_le_mul ht (norm_ginibreResolvent_le D a hw G) (norm_nonneg _) (by positivity)
  have hsum : (∫ G, N G * R G ∂P) = -((a : ℂ) ^ 2) • ∫ G, C G ∂P := by
    ext i k
    let e := (entryLinearMap ℝ ℂ i k).toContinuousLinearMap
    have hNe := e.integral_comp_comm hN
    have hCe := e.integral_comp_comm hC
    simp only [e, LinearMap.coe_toContinuousLinearMap', entryLinearMap_apply] at hNe hCe
    rw [Matrix.smul_apply, smul_eq_mul, ← hNe, ← hCe]
    exact integral_dilationNoise_mul_ginibreResolvent_apply D a hw i k
  rw [← sub_neg_eq_add, ← neg_smul, ← hsum]
  calc
    _ = ∫ G, S * R G ∂P := (L.integral_comp_comm hint).symm
    _ = ∫ G, 1 - N G * R G ∂P := integral_congr_ae
      (.of_forall fun G ↦ by simp only [hnoise, sub_sub_cancel])
    _ = _ := by rw [integral_sub (integrable_const _) hN, integral_const, probReal_univ, one_smul]

section Fluctuations

private theorem integrable_normalizedTrace_ginibreResolvent {n : ℕ}
    (D : Matrix (Fin n) (Fin n) ℂ) (a : ℝ) {w : ℂ} (hw : w.im ≠ 0) :
    Integrable (fun G ↦ normalizedTraceCLM (ginibreResolvent D a w G)) (ginibreComplex n n) :=
  (@normalizedTraceCLM (DilationIndex n) ℂ _ _).integrable_comp
    (integrable_ginibreResolvent D a hw)

private theorem contDiff_resolvent {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (a : ℝ)
    {w : ℂ} (hw : w.im ≠ 0) : ContDiff ℝ 1 (resolvent D a w) := by
  unfold resolvent
  exact ContDiff.matrix_inv_sub_smul_one
    (A := fun y ↦ fromBlocks 0 D Dᴴ 0 + a • dilationLinear n y) (by fun_prop)
    (fun x ↦ (isHermitian_shiftedDilation D a x).isUnit_sub_smul_one_of_im_ne_zero hw)

private theorem fderiv_im_normalizedDilationTrace_resolvent {n : ℕ}
    (D : Matrix (Fin n) (Fin n) ℂ) (a : ℝ) {w : ℂ} (hw : w.im ≠ 0) (x y : RealEntry n → ℝ) :
    let R := resolvent D a w
    fderiv ℝ (fun z ↦ (normalizedTraceCLM (R z)).im) x y =
      (normalizedTraceCLM (-(R x * (a • dilationLinear n y) * R x))).im := by
  intro R
  let L := imCLM ∘L (@normalizedTraceCLM (DilationIndex n) ℂ _ _).restrictScalars ℝ
  have h := L.hasFDerivAt.comp x (hasFDerivAt_resolvent D a hw x)
  have heq : (fun z ↦ (normalizedTraceCLM (R z)).im) = L ∘ R := by
    funext z
    simp only [Function.comp_apply, L, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', imCLM_apply]
  rw [heq, h.fderiv]
  simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    neg_apply, ContinuousLinearMap.mulLeftRight_apply, smul_apply, imCLM_apply, R]

private theorem norm_trace_resolvent_mul_dilationLinear_single_mul_le {n : ℕ}
    (D : Matrix (Fin n) (Fin n) ℂ) (a : ℝ) {w : ℂ} (hw : w.im ≠ 0) (x : RealEntry n → ℝ)
    (p : RealEntry n) :
    let R := resolvent D a w x
    ‖(R * (a • dilationLinear n (Pi.single p 1)) * R).trace‖ ≤ 2 * |a| * |w.im|⁻¹ ^ 2 := by
  intro R
  have hsingle (i j : DilationIndex n) (c : ℂ) (hc : ‖c‖ = 1) :
      ‖(R * single i j c * R).trace‖ ≤ |w.im|⁻¹ ^ 2 := by
    rw [trace_mul_cycle, trace_mul_comm (R * R), trace_single_mul, smul_eq_mul, norm_mul, hc,
      one_mul, sq]
    exact ((R * R).norm_apply_le_l2_opNorm j i).trans ((norm_mul_le _ _).trans
      (mul_le_mul (norm_resolvent_le D a hw x) (norm_resolvent_le D a hw x)
        (norm_nonneg _) (by positivity)))
  have hadd (i j : DilationIndex n) (c d : ℂ) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) :
      ‖(R * (single i j c + single j i d) * R).trace‖ ≤ 2 * |w.im|⁻¹ ^ 2 := by
    rw [Matrix.mul_add, Matrix.add_mul, trace_add, two_mul]
    exact (norm_add_le _ _).trans (add_le_add (hsingle i j c hc) (hsingle j i d hd))
  rw [Matrix.mul_smul, smul_mul_assoc, trace_smul, norm_smul, Real.norm_eq_abs,
    mul_comm (2 : ℝ) |a|, mul_assoc |a| 2]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rcases p with ⟨i, j⟩ | ⟨i, j⟩
  · rw [dilationLinear_single_inl]
    exact hadd (.inl i) (.inr j) 1 1 (by simp) (by simp)
  · rw [dilationLinear_single_inr]
    exact hadd (.inl i) (.inr j) I (-I) (by simp) (by simp)

private theorem abs_fderiv_im_normalizedDilationTrace_resolvent_le {n : ℕ}
    (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (a : ℝ) {w : ℂ} (hw : w.im ≠ 0)
    (x : RealEntry (n + 1) → ℝ) (p : RealEntry (n + 1)) :
    |fderiv ℝ (fun y ↦ (normalizedTraceCLM (resolvent D a w y)).im) x (Pi.single p 1)| ≤
      |a| * |w.im|⁻¹ ^ 2 / (n + 1) := by
  rw [fderiv_im_normalizedDilationTrace_resolvent D a hw]
  refine (abs_im_le_norm _).trans ?_
  rw [normalizedTraceCLM_apply, trace_neg, norm_mul, norm_neg, norm_inv,
    Complex.norm_natCast, Fintype.card_sum, Fintype.card_fin, Nat.cast_add,
    Nat.cast_succ, ← two_mul]
  have h := norm_trace_resolvent_mul_dilationLinear_single_mul_le D a hw x p
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private theorem variance_im_normalizedDilationTrace_resolvent_le {n : ℕ}
    (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (a : ℝ) {w : ℂ} (hw : w.im ≠ 0) :
    variance (fun x ↦ (normalizedTraceCLM (resolvent D a w x)).im)
      (coordinatesGaussian (n + 1)) ≤ 2 * a ^ 2 * |w.im|⁻¹ ^ 4 := by
  let f x := (normalizedTraceCLM (resolvent D a w x)).im
  let C := |a| * |w.im|⁻¹ ^ 2 / ((n : ℝ) + 1)
  have hf : ContDiff ℝ 1 f :=
    (imCLM ∘L (@normalizedTraceCLM (DilationIndex (n + 1)) ℂ _ _).restrictScalars ℝ).contDiff.comp
      (contDiff_resolvent D a hw)
  have hB (x) : |f x| ≤ |w.im|⁻¹ := by
    refine (abs_im_le_norm _).trans ?_
    exact (norm_normalizedTraceCLM_apply_le _).trans (norm_resolvent_le D a hw x)
  have hC (x p) : |fderiv ℝ f x (Pi.single p 1)| ≤ C :=
    abs_fderiv_im_normalizedDilationTrace_resolvent_le D a hw x p
  calc
    _ ≤ ∑ p : RealEntry (n + 1), ∫ x, fderiv ℝ f x (Pi.single p 1) ^ 2
        ∂coordinatesGaussian (n + 1) := variance_le_sum_integral_fderiv_sq_pi hf ⟨_, hB⟩ ⟨C, hC⟩
    _ ≤ ∑ _ : RealEntry (n + 1), C ^ 2 := by
      refine Finset.sum_le_sum fun p _ ↦ ?_
      refine (Real.le_norm_self _).trans ?_
      have h (x) : ‖fderiv ℝ f x (Pi.single p 1) ^ 2‖ ≤ C ^ 2 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq.mpr ((hC x p).trans (le_abs_self _))
      simpa using norm_integral_le_of_norm_le_const
        (μ := coordinatesGaussian (n + 1)) (.of_forall h)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_succ, C]
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      rw [div_pow, mul_pow, sq_abs]
      field_simp
      ring

/-- The variance of the imaginary part of the normalized dilation resolvent trace under the
complex Ginibre law is bounded by `a ^ 2 / |w.im| ^ 4` for arbitrary deterministic shift
`D` and noise scale `a`. -/
theorem variance_im_normalizedTrace_ginibreComplex_dilationResolvent_le {n : ℕ}
    (D : Matrix (Fin n) (Fin n) ℂ) (a : ℝ) {w : ℂ} (hw : w.im ≠ 0) :
    let R (G : Matrix (Fin n) (Fin n) ℂ) :=
      (fromBlocks 0 (D + a • G) (D + a • G)ᴴ 0 - w • 1)⁻¹
    variance (fun G ↦ (normalizedTraceCLM (R G)).im) (ginibreComplex n n) ≤
      a ^ 2 * |w.im|⁻¹ ^ 4 := by
  cases n with
  | zero =>
    simp only [normalizedTraceCLM_apply, Fintype.card_sum, Fintype.card_fin, add_zero,
      Nat.cast_zero, _root_.inv_zero, zero_mul, Complex.zero_im, ← Pi.zero_def, variance_zero]
    positivity
  | succ n =>
    have hR := continuous_ginibreResolvent D a hw
    have hcont : Continuous fun G ↦ (normalizedTraceCLM (ginibreResolvent D a w G)).im :=
      continuous_im.comp (normalizedTraceCLM.continuous.comp hR)
    have hmap := measurePreserving_ginibreComplexOfCoordinates (n + 1) (n + 1)
    have hv : variance (fun G ↦ (normalizedTraceCLM (ginibreResolvent D a w G)).im)
        (ginibreComplex (n + 1) (n + 1)) ≤ a ^ 2 * |w.im|⁻¹ ^ 4 := by
      rw [← hmap.map_eq, variance_map hcont.measurable.aemeasurable hmap.measurable.aemeasurable]
      simp only [Function.comp_def, resolvent_ginibreComplexOfCoordinates]
      refine (variance_im_normalizedDilationTrace_resolvent_le D _ hw).trans_eq ?_
      rw [two_mul_sq_mul_inv_sqrt_two]
    exact hv

/-- At height `η > 0`, the expected absolute deviation of the normalized dilation
resolvent trace from its mean under the complex Ginibre law is at most `|a| / η ^ 2`. -/
theorem integral_norm_centered_normalizedTrace_ginibreComplex_dilationResolvent_le {n : ℕ}
    (D : Matrix (Fin n) (Fin n) ℂ) (a : ℝ) {η : ℝ} (hη : 0 < η) :
    let P := ginibreComplex n n
    let R (G : Matrix (Fin n) (Fin n) ℂ) :=
      (fromBlocks 0 (D + a • G) (D + a • G)ᴴ 0 - ((η : ℂ) * I) • 1)⁻¹
    let t G := normalizedTraceCLM (R G)
    let m := ∫ G, t G ∂P
    (∫ G, ‖t G - m‖ ∂P) ≤ |a| * η⁻¹ ^ 2 := by
  intro P R t m
  let f G := (t G).im
  have hw : ((η : ℂ) * I).im ≠ 0 := im_ofReal_mul_I_ne_zero hη.ne'
  have ht : Continuous t :=
    normalizedTraceCLM.continuous.comp (continuous_ginibreResolvent D a hw)
  have hf : Continuous f := continuous_im.comp ht
  have hb (G) : ‖t G‖ ≤ η⁻¹ :=
    (norm_normalizedTraceCLM_apply_le (R G)).trans (norm_ginibreResolvent_le_of_pos D a hη G)
  have ht_int : Integrable t P := integrable_normalizedTrace_ginibreResolvent D a hw
  have hm_re : m.re = 0 :=
    re_integral_normalizedTraceCLM_inv_fromBlocks_zero_conjTranspose_sub_smul_one
      (fun G ↦ D + a • G) η P
  have hm_im : m.im = ∫ G, f G ∂P := by
    simpa only [imCLM_apply] using (imCLM.integral_comp_comm ht_int).symm
  have heq (G) : ‖t G - m‖ ^ 2 = (f G - ∫ Y, f Y ∂P) ^ 2 := by
    have hz : (t G - m).re = 0 := by
      rw [sub_re, hm_re, sub_zero]
      exact re_normalizedTraceCLM_inv_fromBlocks_zero_conjTranspose_sub_smul_one (D + a • G) η
    rw [← Complex.abs_im_eq_norm.mpr hz, sq_abs, sub_im, hm_im]
  have hL : MemLp f 2 P := MemLp.of_bound hf.aestronglyMeasurable η⁻¹
    (.of_forall fun G ↦ (abs_im_le_norm _).trans (hb G))
  have hsq : Integrable (fun G ↦ ‖t G - m‖ ^ 2) P :=
    ((hL.sub (memLp_const _)).integrable_sq).congr (.of_forall fun G ↦ (heq G).symm)
  have hv : (∫ G, ‖t G - m‖ ^ 2 ∂P) ≤ a ^ 2 * η⁻¹ ^ 4 := by
    have he : (∫ G, ‖t G - m‖ ^ 2 ∂P) = variance f P := by
      rw [variance_eq_integral hf.measurable.aemeasurable]
      exact integral_congr_ae (.of_forall heq)
    rw [he]
    simpa only [f, t, P, mul_I_im, ofReal_re, abs_of_pos hη] using
      variance_im_normalizedTrace_ginibreComplex_dilationResolvent_le D a hw
  calc
    _ ≤ √(∫ G, ‖t G - m‖ ^ 2 ∂P) := by
      have hh := hsq.integral_norm_pow_le_sqrt_integral_norm_pow_two_mul (k := 1) (by simp [P])
      simpa only [pow_one] using hh
    _ ≤ √(a ^ 2 * η⁻¹ ^ 4) := Real.sqrt_le_sqrt hv
    _ = _ := by
      have hh : a ^ 2 * η⁻¹ ^ 4 = (a * η⁻¹ ^ 2) ^ 2 := by ring
      rw [hh, Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg η⁻¹)]

/-- At height `η > 0`, the Euclidean operator norm of the expectation of the product of the
centered normalized trace and the sample dilation resolvent is at most `|a| / η ^ 3` under the
complex Ginibre law. -/
theorem norm_integral_centered_normalizedTrace_smul_ginibreComplex_dilationResolvent_le {n : ℕ}
    (D : Matrix (Fin n) (Fin n) ℂ) (a : ℝ) {η : ℝ} (hη : 0 < η) :
    let P := ginibreComplex n n
    let R (G : Matrix (Fin n) (Fin n) ℂ) :=
      (fromBlocks 0 (D + a • G) (D + a • G)ᴴ 0 - ((η : ℂ) * I) • 1)⁻¹
    let t G := normalizedTraceCLM (R G)
    let m := ∫ G, t G ∂P
    ‖∫ G, (t G - m) • R G ∂P‖ ≤ |a| * η⁻¹ ^ 3 := by
  intro P R t m
  have hw : ((η : ℂ) * I).im ≠ 0 := im_ofReal_mul_I_ne_zero hη.ne'
  have hb (G) : ‖R G‖ ≤ η⁻¹ := norm_ginibreResolvent_le_of_pos D a hη G
  have hti : Integrable t P := integrable_normalizedTrace_ginibreResolvent D a hw
  calc
    _ ≤ ∫ G, η⁻¹ * ‖t G - m‖ ∂P := by
      refine norm_integral_le_of_norm_le ((hti.sub (integrable_const _)).norm.const_mul _)
        (.of_forall fun G ↦ ?_)
      rw [norm_smul, mul_comm η⁻¹]
      exact mul_le_mul_of_nonneg_left (hb G) (norm_nonneg _)
    _ ≤ η⁻¹ * (|a| * η⁻¹ ^ 2) := by
      rw [integral_const_mul]
      have h := integral_norm_centered_normalizedTrace_ginibreComplex_dilationResolvent_le D a hη
      exact mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

end Fluctuations

section SelfConsistency

private theorem mul_integral_normalized_ginibreResolvent_eq {n : ℕ}
    (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) {w : ℂ} (hw : w.im ≠ 0) :
    let P := ginibreComplex (n + 1) (n + 1)
    let R := ginibreResolvent D (Real.sqrt (n + 1))⁻¹ w
    let t G := normalizedTraceCLM (R G)
    let m := ∫ G, t G ∂P
    (fromBlocks 0 D Dᴴ 0 - (w + m) • 1) * (∫ G, R G ∂P) =
      1 + ∫ G, (t G - m) • R G ∂P := by
  intro P R t m
  let H := fromBlocks 0 D Dᴴ 0
  let a := (Real.sqrt ((n : ℝ) + 1))⁻¹
  have hr : Continuous R := continuous_ginibreResolvent D a hw
  have hb (G) : ‖R G‖ ≤ |w.im|⁻¹ := norm_ginibreResolvent_le D a hw G
  have hint : Integrable R P := integrable_ginibreResolvent D a hw
  have htR : Integrable (fun G ↦ t G • R G) P := by
    have hc := (normalizedTraceCLM.continuous.comp hr).smul hr
    refine Integrable.of_bound hc.aestronglyMeasurable (|w.im|⁻¹ ^ 2) (.of_forall fun G ↦ ?_)
    rw [norm_smul, sq]
    have ht (G) : ‖t G‖ ≤ |w.im|⁻¹ :=
      (norm_normalizedTraceCLM_apply_le (R G)).trans (hb G)
    exact mul_le_mul (ht G) (hb G) (norm_nonneg _) (by positivity)
  have ha : (a : ℂ) ^ 2 = ((n + 1 : ℕ) : ℂ)⁻¹ := by
    have ha' : a ^ 2 = (((n + 1 : ℕ) : ℝ))⁻¹ := by
      simp only [a, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) + 1), Nat.cast_succ]
    simpa only [Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_natCast] using
      congrArg Complex.ofReal ha'
  have htrace (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
      t G = ((n + 1 : ℕ) : ℂ)⁻¹ * (R G).toBlocks₁₁.trace := by
    dsimp only [t, R, ginibreResolvent]
    rw [normalizedTraceCLM_inv_fromBlocks_zero_sub_smul_one_eq,
      normalizedTraceCLM_apply, Fintype.card_fin]
  have hmain : (H - w • 1) * (∫ G, R G ∂P) = 1 + ∫ G, t G • R G ∂P := by
    have h := mul_integral_ginibreComplex_dilationResolvent_eq D a hw
    calc
      _ = 1 + (a : ℂ) ^ 2 • ∫ G, (R G).toBlocks₁₁.trace • R G ∂P := h
      _ = _ := by simp only [← integral_smul, ha, htrace, smul_smul]
  have hcenter : (∫ G, (t G - m) • R G ∂P) = (∫ G, t G • R G ∂P) - m • ∫ G, R G ∂P := by
    have hmR : Integrable (fun G ↦ m • R G) P := hint.smul m
    simp only [sub_smul]
    rw [integral_sub htR hmR, integral_smul]
  rw [add_smul, ← sub_sub, sub_mul, smul_mul_assoc, Matrix.one_mul, hmain, hcenter, add_sub_assoc]

private theorem mean_normalizedDilationTrace_ginibreResolvent {n : ℕ}
    (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (a : ℝ) {η : ℝ} (hη : 0 < η) :
    let P := ginibreComplex (n + 1) (n + 1)
    let R := ginibreResolvent D a ((η : ℂ) * I)
    let m := ∫ G, normalizedTraceCLM (R G) ∂P
    m.re = 0 ∧ 0 < m.im ∧ ‖m‖ ≤ η⁻¹ := by
  intro P R m
  let w := (η : ℂ) * I
  let t G := normalizedTraceCLM (R G)
  have hRb (G) : ‖R G‖ ≤ η⁻¹ := norm_ginibreResolvent_le_of_pos D a hη G
  have hm : ‖m‖ ≤ η⁻¹ := by
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := P) (f := t) (.of_forall fun G ↦
        (norm_normalizedTraceCLM_apply_le (R G)).trans (hRb G))
  have hpos : 0 < m.im :=
    Continuous.im_integral_normalizedTraceCLM_inv_sub_smul_one_pos (ρ := P)
      (H := fun G ↦ fromBlocks 0 (D + a • G) (D + a • G)ᴴ 0) (by fun_prop)
      (fun _ ↦ isHermitian_zero.fromBlocks rfl isHermitian_zero) (z := w) (by simpa [w] using hη)
  have hre : m.re = 0 :=
    re_integral_normalizedTraceCLM_inv_fromBlocks_zero_conjTranspose_sub_smul_one
      (fun G ↦ D + a • G) η P
  exact ⟨hre, hpos, hm⟩

private theorem norm_mean_normalizedDilationTrace_polynomial_le (n : ℕ) (z : ℂ) {η : ℝ}
    (hη : 0 < η) :
    let D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := -(z • 1)
    let a := (Real.sqrt (n + 1))⁻¹
    let w := (η : ℂ) * I
    let R := ginibreResolvent D a w
    let P := ginibreComplex (n + 1) (n + 1)
    let m := ∫ G, normalizedTraceCLM (R G) ∂P
    let c := w + m
    ‖(((‖z‖ ^ 2 : ℝ) : ℂ) - c ^ 2) * m - c‖ ≤
      (‖z‖ + η + η⁻¹) * a * η⁻¹ ^ 3 := by
  intro D a w R P m c
  let H := fromBlocks 0 D Dᴴ 0
  let t G := normalizedTraceCLM (R G)
  let M := ∫ G, R G ∂P
  let E := ∫ G, (t G - m) • R G ∂P
  have hw : w.im ≠ 0 := im_ofReal_mul_I_ne_zero hη.ne'
  have hRi : Integrable R P := integrable_ginibreResolvent D a hw
  have hm : ‖m‖ ≤ η⁻¹ := (mean_normalizedDilationTrace_ginibreResolvent D a hη).2.2
  have hM : normalizedTraceCLM M = m := (normalizedTraceCLM.integral_comp_comm hRi).symm
  have heq : (H - c • 1) * M = 1 + E := mul_integral_normalized_ginibreResolvent_eq D hw
  have he := norm_integral_centered_normalizedTrace_smul_ginibreComplex_dilationResolvent_le D a hη
  have ha : |a| = a := abs_of_nonneg (by positivity)
  have hpoly : (((‖z‖ ^ 2 : ℝ) : ℂ) - c ^ 2) * normalizedTraceCLM M - c =
      normalizedTraceCLM ((H + c • 1) * E) := by
    simpa only [H, D, neg_smul, norm_neg, RCLike.ofReal_eq_complex_ofReal] using
      normalizedTraceCLM_fromBlocks_zero_smul_one_polynomial (-z) c M E
        (by simpa only [neg_smul] using heq)
  rw [← hM, hpoly]
  refine (norm_normalizedTraceCLM_apply_le _).trans ((norm_mul_le _ _).trans ?_)
  rw [mul_assoc]
  apply mul_le_mul _ (he.trans_eq (by rw [ha])) (norm_nonneg _) (by positivity)
  refine (norm_add_le _ _).trans ?_
  have hc_le : ‖c‖ ≤ η + η⁻¹ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ hm)
    simp [w, abs_of_pos hη]
  calc
    _ ≤ ‖z‖ + ‖c‖ := add_le_add (by
      simpa only [H, D, neg_smul, norm_neg] using
        l2_opNorm_fromBlocks_zero_smul_one_conjTranspose_le (Fin (n + 1)) (-z)) (by
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) l2_opNorm_one_le)
    _ ≤ _ := by rw [add_assoc]; gcongr

/-- For `η > 0`, let `u` be the imaginary part of the expected normalized dilation resolvent
trace at `iη`. For each draw `G`, that trace is the Stieltjes transform at `iη` of the symmetrized
empirical singular-value law of `G / √(n+1) - z • 1`. Then `u` is positive and the
residual in `u * ((η + u)^2 + ‖z‖^2) = η + u` has an explicit bound of order
`1 / √(n+1)` at fixed `η` and `z`. -/
theorem abs_ginibreComplex_shifted_resolvent_cubic_sub_le (n : ℕ) (z : ℂ) {η : ℝ} (hη : 0 < η) :
    let X (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :=
      (Real.sqrt (n + 1))⁻¹ • G - z • 1
    let R G := (fromBlocks 0 (X G) (X G)ᴴ 0 - ((η : ℂ) * I) • 1)⁻¹
    let u := (∫ G, normalizedTraceCLM (R G) ∂ginibreComplex (n + 1) (n + 1)).im
    0 < u ∧ u ≤ η⁻¹ ∧
      |u * ((η + u) ^ 2 + ‖z‖ ^ 2) - (η + u)| ≤
        (‖z‖ + η + η⁻¹) * (Real.sqrt (n + 1))⁻¹ * η⁻¹ ^ 3 := by
  intro X R u
  let D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := -(z • 1)
  let a := (Real.sqrt ((n : ℝ) + 1))⁻¹
  let w := (η : ℂ) * I
  let P := ginibreComplex (n + 1) (n + 1)
  let t G := normalizedTraceCLM (ginibreResolvent D a w G)
  let m := ∫ G, t G ∂P
  let c := w + m
  have hp : m.re = 0 ∧ 0 < m.im ∧ ‖m‖ ≤ η⁻¹ :=
    mean_normalizedDilationTrace_ginibreResolvent D a hη
  obtain ⟨hre, hpos, hm⟩ := hp
  have hmi : m = (m.im : ℂ) * I := by
    apply Complex.ext <;> simp [hre]
  have hc : c = ((η + m.im : ℝ) : ℂ) * I := by
    simp only [c, w, Complex.ofReal_add, add_mul]
    rw [← hmi]
  have hbound : ‖(((‖z‖ ^ 2 : ℝ) : ℂ) - c ^ 2) * m - c‖ ≤
      (‖z‖ + η + η⁻¹) * a * η⁻¹ ^ 3 := norm_mean_normalizedDilationTrace_polynomial_le n z hη
  have hpoly : (((‖z‖ ^ 2 : ℝ) : ℂ) - c ^ 2) * m - c =
      ((m.im * ((η + m.im) ^ 2 + ‖z‖ ^ 2) - (η + m.im) : ℝ) : ℂ) * I := by
    have hi : ((m.im : ℂ) * I).im = m.im := by simp
    rw [hc]
    conv_lhs => rw [hmi]
    simp only [mul_pow, I_sq, hi, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_add, Complex.ofReal_pow]
    ring
  rw [hpoly, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at hbound
  have htdef : ∀ G, t G = normalizedTraceCLM (R G) := by
    intro G
    have hshift : D + a • G = X G := by
      simp only [D, X, a, sub_eq_add_neg, add_comm]
    simp only [t, ginibreResolvent, R, hshift, w]
  have hu : u = m.im := by
    apply congrArg Complex.im
    exact integral_congr_ae (.of_forall fun G ↦ (htdef G).symm)
  rw [hu]
  exact ⟨hpos, (le_abs_self _).trans ((abs_im_le_norm m).trans hm), hbound⟩

end SelfConsistency

end TauCeti.Probability
