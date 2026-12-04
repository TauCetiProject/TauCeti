/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrices.Ginibre.Basic
public import TauCeti.Analysis.Matrix.Resolvent.NormalizedTrace
import TauCeti.Analysis.Matrix.Resolvent.Derivative
import TauCeti.Analysis.Matrix.Resolvent.DilationTrace
import TauCeti.Analysis.Matrix.Resolvent.HermitianDilation
import TauCeti.Analysis.Matrix.Resolvent.Integrable
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Data.Matrix.Basis
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Poincare

/-!
# Integration by parts for the shifted complex Ginibre resolvent

For a shifted complex Gaussian matrix, integration by parts expresses the expected product
of the Gaussian part of the Hermitian dilation and its resolvent through the diagonal block
traces. Gaussian Poincaré controls the fluctuation of the normalized resolvent trace.
For a scalar shift in positive dimension, the imaginary part of the expected normalized
resolvent trace at `iη` satisfies an explicit cubic residual bound. This bound is motivated by
the Stieltjes-transform approach to symmetrized singular values in Bordenave and Chafaï, §4.5.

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
  (fromBlocks 0 (D + a • G)ᴴ (D + a • G) 0 - w • 1)⁻¹

private theorem isHermitian_ginibreDilation {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ)
    (a : ℝ) (G : Matrix (Fin n) (Fin n) ℂ) :
    (fromBlocks 0 (D + a • G)ᴴ (D + a • G) 0).IsHermitian := by
  simpa only [hermitianDilationCLM_apply] using isHermitian_hermitianDilationCLM (D + a • G)

private theorem continuous_ginibreDilation {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (a : ℝ) :
    Continuous (fun G ↦ fromBlocks 0 (D + a • G)ᴴ (D + a • G) 0) := by fun_prop

private theorem continuous_ginibreResolvent {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ)
    (a : ℝ) {w : ℂ} (hw : w.im ≠ 0) : Continuous (ginibreResolvent D a w) := by
  unfold ginibreResolvent
  exact (continuous_ginibreDilation D a).matrix_inv_sub_smul_one
    (isHermitian_ginibreDilation D a) (by simpa using hw)

private theorem norm_ginibreResolvent_le {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ)
    (a : ℝ) {w : ℂ} (hw : w.im ≠ 0) (G : Matrix (Fin n) (Fin n) ℂ) :
    ‖ginibreResolvent D a w G‖ ≤ |w.im|⁻¹ := by
  simpa only [ginibreResolvent, RCLike.im_eq_complex_im] using
    (isHermitian_ginibreDilation D a G)
      |>.l2_opNorm_inv_sub_smul_one_le (z := w) (by simpa using hw)

private theorem integrable_ginibreResolvent {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (a : ℝ)
    {w : ℂ} (hw : w.im ≠ 0) : Integrable (ginibreResolvent D a w) (ginibreComplex n n) :=
  (continuous_ginibreDilation D a).integrable_inv_sub_smul_one
    (isHermitian_ginibreDilation D a) (by simpa using hw)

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
  Real.sqrt 2 • ginibreComplexOfCoordinates x

private theorem rawGinibre_apply {n : ℕ} (x : RealEntry n → ℝ) (i j : Fin n) :
    rawGinibre x i j = (x (.inl (i, j)) : ℂ) + (x (.inr (i, j)) : ℂ) * I := by
  rw [rawGinibre, Matrix.smul_apply, ginibreComplexOfCoordinates_apply, smul_smul,
    mul_inv_cancel₀ (by positivity : Real.sqrt 2 ≠ 0), one_smul]

private theorem ginibreComplexOfCoordinates_eq_smul_rawGinibre {n : ℕ} (x : RealEntry n → ℝ) :
    ginibreComplexOfCoordinates x = (Real.sqrt 2)⁻¹ • rawGinibre x := by
  rw [rawGinibre, smul_smul, inv_mul_cancel₀ (by positivity : Real.sqrt 2 ≠ 0), one_smul]

private def dilationLinear (n : ℕ) :
    (RealEntry n → ℝ) →L[ℝ] Matrix (DilationIndex n) (DilationIndex n) ℂ :=
  hermitianDilationCLM.comp <| LinearMap.toContinuousLinearMap
    { toFun := rawGinibre
      map_add' := by
        intro x y
        ext i j
        simp [rawGinibre_apply, Pi.add_apply, add_mul, add_add_add_comm]
      map_smul' := by
        intro c x
        ext i j
        simp [rawGinibre_apply, Pi.smul_apply, Complex.real_smul, mul_assoc] }

private theorem dilationLinear_apply {n : ℕ} (x : RealEntry n → ℝ) :
    dilationLinear n x = fromBlocks 0 (rawGinibre x)ᴴ (rawGinibre x) 0 := by
  simp only [dilationLinear, ContinuousLinearMap.comp_apply, hermitianDilationCLM_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]

private theorem rawGinibre_single_inl {n : ℕ} (i j : Fin n) :
    rawGinibre (Pi.single (Sum.inl (i, j)) 1) = single i j 1 := by
  ext u v
  by_cases h : i = u ∧ j = v <;>
    simp [rawGinibre_apply, Prod.ext_iff, eq_comm, h]

private theorem rawGinibre_single_inr {n : ℕ} (i j : Fin n) :
    rawGinibre (Pi.single (Sum.inr (i, j)) 1) = single i j I := by
  ext u v
  by_cases h : i = u ∧ j = v <;>
    simp [rawGinibre_apply, Prod.ext_iff, eq_comm, h]

private theorem dilationLinear_single_inl {n : ℕ} (i j : Fin n) :
    dilationLinear n (Pi.single (Sum.inl (i, j)) 1) =
      single (.inr i) (.inl j) 1 + single (.inl j) (.inr i) 1 := by
  ext (u | u) (v | v) <;>
    simp [dilationLinear_apply, rawGinibre_single_inl, conjTranspose_single, Matrix.single_apply]

private theorem dilationLinear_single_inr {n : ℕ} (i j : Fin n) :
    dilationLinear n (Pi.single (Sum.inr (i, j)) 1) =
      single (.inr i) (.inl j) I + single (.inl j) (.inr i) (-I) := by
  ext (u | u) (v | v) <;>
    simp [dilationLinear_apply, rawGinibre_single_inr, conjTranspose_single, Matrix.single_apply]

private abbrev coordinatesGaussian (n : ℕ) : Measure (RealEntry n → ℝ) :=
  Measure.pi fun _ ↦ gaussianReal 0 1

private abbrev resolvent {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (a : ℝ) (w : ℂ) :=
  ginibreResolvent D a w ∘ rawGinibre

private theorem dilation_add_real_smul {n : ℕ} (D G : Matrix (Fin n) (Fin n) ℂ) (a : ℝ) :
    fromBlocks 0 Dᴴ D 0 + a • fromBlocks 0 Gᴴ G 0 =
      fromBlocks 0 (D + a • G)ᴴ (D + a • G) 0 := by
  simp only [← hermitianDilationCLM_apply, map_add, map_smul]

private theorem resolvent_eq_inv_shiftedDilation {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ)
    (a : ℝ) (w : ℂ) :
    resolvent D a w = fun x ↦ (fromBlocks 0 Dᴴ D 0 + a • dilationLinear n x - w • 1)⁻¹ := by
  funext x
  simp only [resolvent, Function.comp_apply, ginibreResolvent]
  rw [dilationLinear_apply, dilation_add_real_smul]

private theorem isHermitian_shiftedDilation {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ)
    (a : ℝ) (x : RealEntry n → ℝ) : (fromBlocks 0 Dᴴ D 0 + a • dilationLinear n x).IsHermitian := by
  rw [dilationLinear_apply, dilation_add_real_smul]
  exact isHermitian_ginibreDilation D a (rawGinibre x)

private theorem hasFDerivAt_shiftedDilation {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (a : ℝ)
    (x : RealEntry n → ℝ) :
    HasFDerivAt (fun y ↦ fromBlocks 0 Dᴴ D 0 + a • dilationLinear n y) (a • dilationLinear n) x :=
  ((a • dilationLinear n).hasFDerivAt (x := x)).const_add (fromBlocks 0 Dᴴ D 0)

private theorem hasFDerivAt_resolvent {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (a : ℝ)
    {w : ℂ} (hw : w.im ≠ 0) (x : RealEntry n → ℝ) :
    HasFDerivAt (resolvent D a w)
      (-(ContinuousLinearMap.mulLeftRight ℝ _ (resolvent D a w x) (resolvent D a w x) ∘L
        (a • dilationLinear n))) x := by
  rw [resolvent_eq_inv_shiftedDilation]
  exact (hasFDerivAt_shiftedDilation D a x).matrix_inv_sub_smul_one
    ((isHermitian_shiftedDilation D a x).isUnit_sub_smul_one_of_im_ne_zero (z := w) hw)

private theorem hasFDerivAt_resolvent_apply {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (a : ℝ)
    {w : ℂ} (hw : w.im ≠ 0) (x : RealEntry n → ℝ) (k l : DilationIndex n) :
    HasFDerivAt (fun y ↦ resolvent D a w y k l)
      ((entryLinearMap ℝ ℂ k l).toContinuousLinearMap ∘L
        (-(ContinuousLinearMap.mulLeftRight ℝ _ (resolvent D a w x) (resolvent D a w x) ∘L
          (a • dilationLinear n)))) x := by
  rw [resolvent_eq_inv_shiftedDilation]
  exact (hasFDerivAt_shiftedDilation D a x).matrix_inv_sub_smul_one_apply
    ((isHermitian_shiftedDilation D a x).isUnit_sub_smul_one_of_im_ne_zero (z := w) hw) k l

private theorem integrable_apply_mul_resolvent {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ)
    (a : ℝ) {w : ℂ} (hw : w.im ≠ 0) (p : RealEntry n) (k l : DilationIndex n) :
    Integrable (fun x ↦ (x p : ℂ) * resolvent D a w x k l) (coordinatesGaussian n) := by
  have hcoord : Integrable (fun x : RealEntry n → ℝ ↦ |x p|) (coordinatesGaussian n) :=
    (measurePreserving_eval (fun _ : RealEntry n ↦ gaussianReal 0 1) p)
      |>.integrable_comp_of_integrable (integrable_abs_gaussianReal 0 1)
  refine (hcoord.const_mul |w.im|⁻¹).mono' ?_ (ae_of_all _ fun x ↦ ?_)
  · have hR : Continuous (resolvent D a w) := (continuous_ginibreResolvent D a hw).comp
      (continuous_ginibreComplexOfCoordinates.const_smul (Real.sqrt 2))
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (norm_ginibreResolvent_apply_le D a hw (rawGinibre x) k l) (abs_nonneg _)

private theorem integral_apply_mul_resolvent {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (a : ℝ)
    {w : ℂ} (hw : w.im ≠ 0) (p : RealEntry n) (k l : DilationIndex n) :
    (∫ x, (x p : ℂ) * resolvent D a w x k l ∂coordinatesGaussian n) =
      ∫ x, -(resolvent D a w x * (a • dilationLinear n (Pi.single p 1)) *
        resolvent D a w x) k l ∂coordinatesGaussian n := by
  let R := resolvent D a w
  let B := a • dilationLinear n (Pi.single p 1)
  have hR : Continuous R := (continuous_ginibreResolvent D a hw).comp
    (continuous_ginibreComplexOfCoordinates.const_smul (Real.sqrt 2))
  have hint : Integrable (fun x ↦ -(R x * B * R x) k l) (coordinatesGaussian n) := by
    refine Integrable.of_bound (by fun_prop) (|w.im|⁻¹ * ‖B‖ * |w.im|⁻¹) (ae_of_all _ fun x ↦ ?_)
    rw [norm_neg]
    have hb := norm_ginibreResolvent_le D a hw (rawGinibre x)
    exact ((R x * B * R x).norm_apply_le_l2_opNorm k l).trans
      ((norm_mul_le _ _).trans (mul_le_mul
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) hb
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
      -(2 * (a : ℂ)) * ∫ x, R x k (.inl j) * R x (.inr i) l ∂P ∧
    (∫ x, conj (rawGinibre x i j) * R x k l ∂P) =
      -(2 * (a : ℂ)) * ∫ x, R x k (.inr i) * R x (.inl j) l ∂P := by
  intro R P
  let p : RealEntry n := .inl (i, j)
  let q : RealEntry n := .inr (i, j)
  let U x := R x k (.inr i) * R x (.inl j) l
  let V x := R x k (.inl j) * R x (.inr i) l
  have hc : Continuous fun x ↦ fromBlocks 0 Dᴴ D 0 + a • dilationLinear n x := by fun_prop
  have hr := hc.integrable_inv_sub_smul_one_apply_mul_apply (ρ := P)
    (isHermitian_shiftedDilation D a) (z := w) (by simpa using hw)
  simp_rw [← congrFun (resolvent_eq_inv_shiftedDilation D a w)] at hr
  have hU : Integrable U P := hr k (.inr i) (.inl j) l
  have hV : Integrable V P := hr k (.inl j) (.inr i) l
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
  have hint r := integrable_apply_mul_resolvent D a hw r k l
  constructor
  · calc
      _ = (∫ x, (x p : ℂ) * R x k l ∂P) + I * ∫ x, (x q : ℂ) * R x k l ∂P := by
        rw [← integral_const_mul, ← integral_add (hint p) ((hint q).const_mul I)]
        exact integral_congr_ae (.of_forall fun x ↦ by simp only [rawGinibre_apply, p, q]; ring)
      _ = _ := by
        rw [h₁, h₂]
        linear_combination (a : ℂ) * ((∫ x, V x ∂P) - ∫ x, U x ∂P) *
          (congrArg (· + 1) I_mul_I)
  · calc
      _ = (∫ x, (x p : ℂ) * R x k l ∂P) - I * ∫ x, (x q : ℂ) * R x k l ∂P := by
        rw [← integral_const_mul, ← integral_sub (hint p) ((hint q).const_mul I)]
        exact integral_congr_ae (.of_forall fun x ↦ by simp [rawGinibre_apply, p, q, R]; ring)
      _ = _ := by
        rw [h₁, h₂]
        linear_combination (a : ℂ) * ((∫ x, U x ∂P) - ∫ x, V x ∂P) *
          (congrArg (· + 1) I_mul_I)

private theorem two_mul_sq_mul_inv_sqrt_two (a : ℝ) :
    2 * (a * (Real.sqrt 2)⁻¹) ^ 2 = a ^ 2 := by
  rw [mul_comm a, Real.inv_sqrt_mul_sq (by norm_num : 0 ≤ (2 : ℝ))]
  ring

private theorem resolvent_ginibreComplexOfCoordinates {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ)
    (a : ℝ) (w : ℂ) (x : RealEntry n → ℝ) :
    ginibreResolvent D a w (ginibreComplexOfCoordinates x) =
      resolvent D (a * (Real.sqrt 2)⁻¹) w x := by
  simp only [resolvent, Function.comp_apply, ginibreResolvent,
    ginibreComplexOfCoordinates_eq_smul_rawGinibre x, smul_smul]

/-- Gaussian integration by parts for the entries of the Hermitian dilation resolvent. For a
standard complex Ginibre draw `G`, let `R` be the resolvent of the dilation of `D + a • G`.
In an expectation against an entry of `R`, an entry of `a • G` differentiates in the conjugate
entry direction and vice versa. The corresponding variance is `a²`. -/
theorem integral_ginibreComplex_smul_mul_dilationResolvent {n : ℕ}
    (D : Matrix (Fin n) (Fin n) ℂ) (a : ℝ) {w : ℂ} (hw : w.im ≠ 0) (i j : Fin n)
    (k l : Fin n ⊕ Fin n) :
    let P := ginibreComplex n n
    let R (G : Matrix (Fin n) (Fin n) ℂ) :=
      (fromBlocks 0 (D + a • G)ᴴ (D + a • G) 0 - w • 1)⁻¹
    (∫ G, (a • G) i j * R G k l ∂P) =
      -((a : ℂ) ^ 2) * ∫ G, R G k (.inl j) * R G (.inr i) l ∂P ∧
    (∫ G, conj ((a • G) i j) * R G k l ∂P) =
      -((a : ℂ) ^ 2) * ∫ G, R G k (.inr i) * R G (.inl j) l ∂P := by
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
  constructor
  · rw [htransfer (by fun_prop), htransfer (by fun_prop)]
    simp only [hcomp, hscale, mul_assoc, integral_const_mul, P₀]
    rw [h₁, ← hc]
    ring
  · rw [htransfer (by fun_prop), htransfer (by fun_prop)]
    simp only [hcomp, hscale, map_mul, conj_ofReal, mul_assoc, integral_const_mul, P₀]
    rw [h₂, ← hc]
    ring

private theorem integral_dilationNoise_mul_ginibreResolvent_apply {n : ℕ}
    (D : Matrix (Fin n) (Fin n) ℂ) (a : ℝ) {w : ℂ} (hw : w.im ≠ 0)
    (i k : DilationIndex n) :
    let P := ginibreComplex n n
    let R := ginibreResolvent D a w
    (∫ G, (fromBlocks 0 (a • G)ᴴ (a • G) 0 * R G) i k ∂P) =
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
  have hH := continuous_ginibreDilation D a
  have hr (i j k l : DilationIndex n) : Integrable (fun G ↦ R G i j * R G k l) P :=
    hH.integrable_inv_sub_smul_one_apply_mul_apply
      (isHermitian_ginibreDilation D a) (by simpa using hw) i j k l
  cases i with
  | inl i =>
    calc
      _ = ∑ j, ∫ G, conj ((a • G) j i) * R G (.inr j) k ∂P := by
        simpa [Matrix.mul_apply, Fintype.sum_sum_type, ← starRingEnd_apply] using
          integral_finsetSum Finset.univ (fun j _ ↦
            (hint' j i).mul_bdd (hm (.inr j) k) (.of_forall fun G ↦ hb G (.inr j) k))
      _ = ∑ j, -((a : ℂ) ^ 2) *
          ∫ G, R G (.inr j) (.inr j) * R G (.inl i) k ∂P := by
        exact Finset.sum_congr rfl fun j _ ↦
          (integral_ginibreComplex_smul_mul_dilationResolvent D a hw j i (.inr j) k).2
      _ = _ := by
        rw [← Finset.mul_sum, ← integral_finsetSum _ (fun j _ ↦ hr _ _ _ _)]
        congr 1
        refine integral_congr_ae (.of_forall fun G ↦ ?_)
        dsimp only
        have htrace : (R G).toBlocks₁₁.trace = (R G).toBlocks₂₂.trace :=
          trace_toBlocks₁₁_inv_fromBlocks_zero_sub_smul_one_eq _ _ w
        rw [htrace]
        simp only [Matrix.trace, diag_apply, toBlocks₂₂_eq_submatrix, submatrix_apply,
          Finset.sum_mul]
  | inr i =>
    calc
      _ = ∑ j, ∫ G, (a • G) i j * R G (.inl j) k ∂P := by
        simpa [Matrix.mul_apply, Fintype.sum_sum_type] using
          integral_finsetSum Finset.univ (fun j _ ↦
            (hint i j).mul_bdd (hm (.inl j) k) (.of_forall fun G ↦ hb G (.inl j) k))
      _ = ∑ j, -((a : ℂ) ^ 2) *
          ∫ G, R G (.inl j) (.inl j) * R G (.inr i) k ∂P := by
        exact Finset.sum_congr rfl fun j _ ↦
          (integral_ginibreComplex_smul_mul_dilationResolvent D a hw i j (.inl j) k).1
      _ = _ := by
        rw [← Finset.mul_sum, ← integral_finsetSum _ (fun j _ ↦ hr _ _ _ _)]
        simp only [Matrix.trace, diag_apply, toBlocks₁₁_eq_submatrix, submatrix_apply,
          Finset.sum_mul]

/-- The expected resolvent of a shifted complex Ginibre dilation satisfies a matrix equation
whose right-hand side is the identity plus `a ^ 2` times the expectation of the resolvent
weighted by its upper-left block trace. The shift matrix `D` and entry scale `a` are arbitrary,
and the spectral parameter is nonreal. -/
theorem mul_integral_ginibreComplex_dilationResolvent_eq {n : ℕ}
    (D : Matrix (Fin n) (Fin n) ℂ) (a : ℝ) {w : ℂ} (hw : w.im ≠ 0) :
    let P := ginibreComplex n n
    let R (G : Matrix (Fin n) (Fin n) ℂ) :=
      (fromBlocks 0 (D + a • G)ᴴ (D + a • G) 0 - w • 1)⁻¹
    (fromBlocks 0 Dᴴ D 0 - w • 1) * (∫ G, R G ∂P) =
      1 + (a : ℂ) ^ 2 • ∫ G, (R G).toBlocks₁₁.trace • R G ∂P := by
  intro P R
  let S := fromBlocks 0 Dᴴ D 0 - w • 1
  let N (G : Matrix (Fin n) (Fin n) ℂ) := fromBlocks 0 (a • G)ᴴ (a • G) 0
  let C (G : Matrix (Fin n) (Fin n) ℂ) := (R G).toBlocks₁₁.trace • R G
  have hint : Integrable R P := integrable_ginibreResolvent D a hw
  let L := ContinuousLinearMap.mul ℝ (Matrix (DilationIndex n) (DilationIndex n) ℂ) S
  have hnoise (G : Matrix (Fin n) (Fin n) ℂ) : N G * R G = 1 - S * R G := by
    have hu := (isHermitian_ginibreDilation D a G)
      |>.isUnit_sub_smul_one_of_im_ne_zero (z := w) (by simpa using hw)
    have h := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu)
    apply eq_sub_of_add_eq
    rw [← add_mul]
    have hscale : N G = a • fromBlocks 0 Gᴴ G 0 := by
      simp only [N, ← hermitianDilationCLM_apply, map_smul]
    have hshift : N G + S = fromBlocks 0 (D + a • G)ᴴ (D + a • G) 0 - w • 1 := by
      dsimp only [S]
      rw [hscale, ← add_sub_assoc, add_comm (a • fromBlocks 0 Gᴴ G 0), dilation_add_real_smul]
    rw [hshift]
    exact h
  have hN : Integrable (fun G ↦ N G * R G) P :=
    ((integrable_const 1).sub (L.integrable_comp hint)).congr (.of_forall fun G ↦ (hnoise G).symm)
  have hC : Integrable C P := by
    have ht : Integrable (fun G ↦ normalizedTraceCLM (R G) • R G) P := by
      simpa only [normalizedResolventTrace_eq_normalizedTraceCLM] using
        (continuous_ginibreDilation D a).integrable_normalizedResolventTrace_smul_inv_sub_smul_one
          (isHermitian_ginibreDilation D a) hw
    refine (ht.fun_smul (n : ℂ)).congr (.of_forall fun G ↦ ?_)
    have htrace : normalizedTraceCLM (R G) = normalizedTraceCLM (R G).toBlocks₁₁ := by
      simpa only [normalizedResolventTrace_eq_normalizedTraceCLM] using
        normalizedResolventTrace_fromBlocks_zero_eq_normalizedTraceCLM_toBlocks₁₁
          (D + a • G)ᴴ (D + a • G) w
    simp only [C, htrace, normalizedTraceCLM_apply, Fintype.card_fin, smul_smul]
    by_cases hn : n = 0
    · subst n
      simp [trace_eq_zero_of_isEmpty]
    · rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hn)]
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

private theorem contDiff_resolvent {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (a : ℝ)
    {w : ℂ} (hw : w.im ≠ 0) : ContDiff ℝ 1 (resolvent D a w) := by
  rw [resolvent_eq_inv_shiftedDilation]
  exact ContDiff.matrix_inv_sub_smul_one
    (A := fun y ↦ fromBlocks 0 Dᴴ D 0 + a • dilationLinear n y) (by fun_prop)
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
  have hR := norm_ginibreResolvent_le D a hw (rawGinibre x)
  have hsingle (i j : DilationIndex n) (c : ℂ) (hc : ‖c‖ = 1) :
      ‖(R * single i j c * R).trace‖ ≤ |w.im|⁻¹ ^ 2 := by
    rw [trace_mul_cycle, trace_mul_comm (R * R), trace_single_mul, smul_eq_mul, norm_mul, hc,
      one_mul, sq]
    exact ((R * R).norm_apply_le_l2_opNorm j i).trans ((norm_mul_le _ _).trans
      (mul_le_mul hR hR (norm_nonneg _) (by positivity)))
  have hadd (i j : DilationIndex n) (c d : ℂ) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) :
      ‖(R * (single i j c + single j i d) * R).trace‖ ≤ 2 * |w.im|⁻¹ ^ 2 := by
    rw [Matrix.mul_add, Matrix.add_mul, trace_add, two_mul]
    exact (norm_add_le _ _).trans (add_le_add (hsingle i j c hc) (hsingle j i d hd))
  rw [Matrix.mul_smul, smul_mul_assoc, trace_smul, norm_smul, Real.norm_eq_abs,
    mul_comm (2 : ℝ) |a|, mul_assoc |a| 2]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rcases p with ⟨i, j⟩ | ⟨i, j⟩
  · rw [dilationLinear_single_inl]
    exact hadd (.inr i) (.inl j) 1 1 (by simp) (by simp)
  · rw [dilationLinear_single_inr]
    exact hadd (.inr i) (.inl j) I (-I) (by simp) (by simp)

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
    exact (norm_normalizedTraceCLM_apply_le _).trans
      (norm_ginibreResolvent_le D a hw (rawGinibre x))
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
theorem variance_im_normalizedResolventTrace_ginibreComplex_le {n : ℕ}
    (D : Matrix (Fin n) (Fin n) ℂ) (a : ℝ) {w : ℂ} (hw : w.im ≠ 0) :
    let H (G : Matrix (Fin n) (Fin n) ℂ) := fromBlocks 0 (D + a • G)ᴴ (D + a • G) 0
    variance (fun G ↦ ((H G).normalizedResolventTrace w).im) (ginibreComplex n n) ≤
      a ^ 2 * |w.im|⁻¹ ^ 4 := by
  simp only [normalizedResolventTrace_eq_normalizedTraceCLM]
  cases n with
  | zero =>
    simp only [normalizedTraceCLM_apply, Fintype.card_sum, Fintype.card_fin, add_zero,
      Nat.cast_zero, _root_.inv_zero, zero_mul, Complex.zero_im, ← Pi.zero_def, variance_zero]
    positivity
  | succ n =>
    have htrace (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
        normalizedTraceCLM (fromBlocks 0 (D + a • G)ᴴ (D + a • G) 0 - w • 1)⁻¹ =
          normalizedTraceCLM (ginibreResolvent D a w G) := by
      simp only [ginibreResolvent]
    have hR := continuous_ginibreResolvent D a hw
    have hcont : Continuous fun G ↦ (normalizedTraceCLM (ginibreResolvent D a w G)).im :=
      continuous_im.comp (normalizedTraceCLM.continuous.comp hR)
    have hmap := measurePreserving_ginibreComplexOfCoordinates (n + 1) (n + 1)
    simp only [htrace]
    rw [← hmap.map_eq,
      variance_map hcont.measurable.aemeasurable hmap.measurable.aemeasurable]
    simp only [Function.comp_def, resolvent_ginibreComplexOfCoordinates]
    refine (variance_im_normalizedDilationTrace_resolvent_le D _ hw).trans_eq ?_
    rw [two_mul_sq_mul_inv_sqrt_two]

/-- At height `η > 0`, the expected absolute deviation of the normalized dilation
resolvent trace from its mean under the complex Ginibre law is at most `|a| / η ^ 2`. -/
theorem integral_norm_centered_normalizedResolventTrace_ginibreComplex_le {n : ℕ}
    (D : Matrix (Fin n) (Fin n) ℂ) (a : ℝ) {η : ℝ} (hη : 0 < η) :
    let P := ginibreComplex n n
    let H (G : Matrix (Fin n) (Fin n) ℂ) := fromBlocks 0 (D + a • G)ᴴ (D + a • G) 0
    let t G := (H G).normalizedResolventTrace ((η : ℂ) * I)
    let m := ∫ G, t G ∂P
    (∫ G, ‖t G - m‖ ∂P) ≤ |a| * η⁻¹ ^ 2 := by
  intro P H t m
  let f G := (t G).im
  have hw : ((η : ℂ) * I).im ≠ 0 := im_ofReal_mul_I_ne_zero hη.ne'
  have ht : Continuous t :=
    (continuous_ginibreDilation D a).matrix_normalizedResolventTrace_of_isHermitian
      (isHermitian_ginibreDilation D a) hw
  have hf : Continuous f := continuous_im.comp ht
  have hb (G) : ‖t G‖ ≤ η⁻¹ := by
    dsimp only [t, H]
    rw [normalizedResolventTrace_eq_normalizedTraceCLM]
    exact (norm_normalizedTraceCLM_apply_le _).trans (norm_ginibreResolvent_le_of_pos D a hη G)
  have ht_int : Integrable t P :=
    (continuous_ginibreDilation D a).integrable_normalizedResolventTrace
      (isHermitian_ginibreDilation D a) hw
  have hm_re : m.re = 0 :=
    re_integral_normalizedResolventTrace_fromBlocks_zero_conjTranspose (fun G ↦ D + a • G) η P
  have hm_im : m.im = ∫ G, f G ∂P := by
    simpa only [imCLM_apply] using (imCLM.integral_comp_comm ht_int).symm
  have heq (G) : ‖t G - m‖ ^ 2 = (f G - ∫ Y, f Y ∂P) ^ 2 := by
    have hz : (t G - m).re = 0 := by
      rw [sub_re, hm_re, sub_zero]
      exact re_normalizedResolventTrace_fromBlocks_zero_conjTranspose (D + a • G) η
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
    simpa only [f, t, H, P, mul_I_im, ofReal_re, abs_of_pos hη] using
      variance_im_normalizedResolventTrace_ginibreComplex_le D a hw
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
theorem norm_integral_centered_normalizedResolventTrace_smul_ginibreComplex_dilationResolvent_le
    {n : ℕ}
    (D : Matrix (Fin n) (Fin n) ℂ) (a : ℝ) {η : ℝ} (hη : 0 < η) :
    let P := ginibreComplex n n
    let H (G : Matrix (Fin n) (Fin n) ℂ) := fromBlocks 0 (D + a • G)ᴴ (D + a • G) 0
    let R G := (H G - ((η : ℂ) * I) • 1)⁻¹
    let t G := (H G).normalizedResolventTrace ((η : ℂ) * I)
    let m := ∫ G, t G ∂P
    ‖∫ G, (t G - m) • R G ∂P‖ ≤ |a| * η⁻¹ ^ 3 := by
  intro P H R t m
  have hw : ((η : ℂ) * I).im ≠ 0 := im_ofReal_mul_I_ne_zero hη.ne'
  have hb (G) : ‖R G‖ ≤ η⁻¹ := norm_ginibreResolvent_le_of_pos D a hη G
  have hti : Integrable t P :=
    (continuous_ginibreDilation D a).integrable_normalizedResolventTrace
      (isHermitian_ginibreDilation D a) hw
  calc
    _ ≤ ∫ G, η⁻¹ * ‖t G - m‖ ∂P := by
      refine norm_integral_le_of_norm_le ((hti.sub (integrable_const _)).norm.const_mul _)
        (.of_forall fun G ↦ ?_)
      rw [norm_smul, mul_comm η⁻¹]
      exact mul_le_mul_of_nonneg_left (hb G) (norm_nonneg _)
    _ ≤ η⁻¹ * (|a| * η⁻¹ ^ 2) := by
      rw [integral_const_mul]
      have h := integral_norm_centered_normalizedResolventTrace_ginibreComplex_le D a hη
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
    (fromBlocks 0 Dᴴ D 0 - (w + m) • 1) * (∫ G, R G ∂P) =
      1 + ∫ G, (t G - m) • R G ∂P := by
  intro P R t m
  let H := fromBlocks 0 Dᴴ D 0
  let a := (Real.sqrt ((n : ℝ) + 1))⁻¹
  have hint : Integrable R P := integrable_ginibreResolvent D a hw
  have htR : Integrable (fun G ↦ t G • R G) P := by
    simpa only [t, R, ginibreResolvent, normalizedResolventTrace_eq_normalizedTraceCLM] using
      (continuous_ginibreDilation D a).integrable_normalizedResolventTrace_smul_inv_sub_smul_one
        (isHermitian_ginibreDilation D a) hw
  have ha : (a : ℂ) ^ 2 = ((n + 1 : ℕ) : ℂ)⁻¹ := by
    have ha' : a ^ 2 = (((n + 1 : ℕ) : ℝ))⁻¹ := by
      simp only [a, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) + 1), Nat.cast_succ]
    simpa only [Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_natCast] using
      congrArg Complex.ofReal ha'
  have htrace (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
      t G = ((n + 1 : ℕ) : ℂ)⁻¹ * (R G).toBlocks₁₁.trace := by
    dsimp only [t, R, ginibreResolvent]
    rw [← normalizedResolventTrace_eq_normalizedTraceCLM,
      normalizedResolventTrace_fromBlocks_zero_eq_normalizedTraceCLM_toBlocks₁₁,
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
  have hpos : 0 < m.im := by
    simpa only [m, R, ginibreResolvent, normalizedResolventTrace_eq_normalizedTraceCLM] using
      (continuous_ginibreDilation D a).im_integral_normalizedResolventTrace_pos (ρ := P)
        (isHermitian_ginibreDilation D a) (z := w) (by simpa [w] using hη)
  have hre : m.re = 0 := by
    simpa only [m, R, w, ginibreResolvent, normalizedResolventTrace_eq_normalizedTraceCLM] using
      re_integral_normalizedResolventTrace_fromBlocks_zero_conjTranspose (fun G ↦ D + a • G) η P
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
  let H := fromBlocks 0 Dᴴ D 0
  let t G := normalizedTraceCLM (R G)
  let M := ∫ G, R G ∂P
  let E := ∫ G, (t G - m) • R G ∂P
  have hw : w.im ≠ 0 := im_ofReal_mul_I_ne_zero hη.ne'
  have hRi : Integrable R P := integrable_ginibreResolvent D a hw
  have hm : ‖m‖ ≤ η⁻¹ := (mean_normalizedDilationTrace_ginibreResolvent D a hη).2.2
  have hM : normalizedTraceCLM M = m := (normalizedTraceCLM.integral_comp_comm hRi).symm
  have heq : (H - c • 1) * M = 1 + E := mul_integral_normalized_ginibreResolvent_eq D hw
  have he : ‖E‖ ≤ |a| * η⁻¹ ^ 3 := by
    simpa only [E, t, m, R, w, P, ginibreResolvent,
      normalizedResolventTrace_eq_normalizedTraceCLM] using
      norm_integral_centered_normalizedResolventTrace_smul_ginibreComplex_dilationResolvent_le
        D a hη
  have ha : |a| = a := abs_of_nonneg (by positivity)
  have hpoly : (((‖z‖ ^ 2 : ℝ) : ℂ) - c ^ 2) * normalizedTraceCLM M - c =
      normalizedTraceCLM ((H + c • 1) * E) := by
    simpa only [H, D, neg_smul, norm_neg, RCLike.ofReal_eq_complex_ofReal] using
      mul_normalizedTraceCLM_sub_eq_of_fromBlocks_zero_conjTranspose_smul_one (-z) c M E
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
      dsimp only [H, D]
      rw [l2_opNorm_fromBlocks_zero_conjTranspose, norm_neg, norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) l2_opNorm_one_le) (by
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) l2_opNorm_one_le)
    _ ≤ _ := by rw [add_assoc]; gcongr

/-- For `η > 0`, let `u` be the imaginary part of the expected normalized dilation resolvent
trace at `iη` for `G / √(n+1) - z • 1`. Then `u` is positive and the residual in
`u * ((η + u)^2 + ‖z‖^2) = η + u` has an explicit bound of order `1 / √(n+1)` at fixed
`η` and `z`. The motivation is the samplewise Stieltjes-transform interpretation for
symmetrized singular values in Bordenave and Chafaï, §4.5. -/
theorem ginibreComplex_normalizedResolventTrace_im_pos_and_le_and_abs_cubic_sub_le
    (n : ℕ) (z : ℂ) {η : ℝ} (hη : 0 < η) :
    let X (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :=
      (Real.sqrt (n + 1))⁻¹ • G - z • 1
    let H G := fromBlocks 0 (X G)ᴴ (X G) 0
    let u := (∫ G, (H G).normalizedResolventTrace ((η : ℂ) * I) ∂ginibreComplex (n + 1) (n + 1)).im
    0 < u ∧ u ≤ η⁻¹ ∧
      |u * ((η + u) ^ 2 + ‖z‖ ^ 2) - (η + u)| ≤
        (‖z‖ + η + η⁻¹) * (Real.sqrt (n + 1))⁻¹ * η⁻¹ ^ 3 := by
  intro X H u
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
  have htdef : ∀ G, t G = (H G).normalizedResolventTrace w := by
    intro G
    have hshift : D + a • G = X G := by
      simp only [D, X, a, sub_eq_add_neg, add_comm]
    simp only [t, ginibreResolvent, H, hshift, normalizedResolventTrace_eq_normalizedTraceCLM]
  have hu : u = m.im := by
    apply congrArg Complex.im
    exact integral_congr_ae (.of_forall fun G ↦ (htdef G).symm)
  rw [hu]
  exact ⟨hpos, (le_abs_self _).trans ((abs_im_le_norm m).trans hm), hbound⟩

end SelfConsistency

end TauCeti.Probability
