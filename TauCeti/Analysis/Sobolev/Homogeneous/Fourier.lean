/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Homogeneous.H1.Basic
public import TauCeti.Analysis.Distribution.TestFunction.Schwartz
public import TauCeti.Analysis.Fourier.RieszDerivative.L2
public import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.NormRpow
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-!
# Fourier characterization of the complex homogeneous Sobolev space

On a nontrivial Euclidean space the weighted Fourier transform
`f ↦ (ξ ↦ 2π ‖ξ‖ • 𝓕 f ξ)` identifies the completion in the gradient norm with all of
`L²`. The key to surjectivity is that the weight vanishes only on a null set. Orthogonality
to the weighted transforms of Schwartz functions therefore forces an `L²` function to vanish.

In dimension greater than two the reciprocal weight is locally square integrable. This
allows us to recover a locally integrable Fourier representative and identify it with the
distributional transform of the critical Sobolev embedding. The Fourier coordinates also
let one transport unitary multipliers on `L²` to the energy space.

## Main results

In the namespace `TauCeti.HomogeneousH1`:

* `sqrtNegLaplacianFourierEquiv` is the weighted Fourier isometry. It agrees with the
  classical transform with weight `2π ‖ξ‖` on the dense image of `ofSchwartzMapL`.
* `fourier_sobolevEmbeddingL_apply` and `norm_sq_eq_integral_fourierRep` identify the transform
  and express the squared gradient norm as a Fourier integral.
* `mem_range_sobolevEmbeddingL_iff_exists_fourier` characterizes membership by this transform.
* `invSqrtNegLaplacian` implements `D⁻¹ : L² ≃ \dot H^1` for `D = √(-Δ)`. Its relation to the Riesz
  derivative yields `exists_sobolevEmbeddingL_ae_eq_iff_memSobolev`, the identity
  `\dot H^1 ∩ L² = H¹`, with equality of homogeneous norms (`eNorm_eq_eHomogeneousSobolevNorm`).
-/

public section

noncomputable section

open FourierTransform MeasureTheory Module TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace LineDeriv Real SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace TauCeti.HomogeneousH1

/-- Plancherel identifies the gradient norm on complex test functions with the `L²` norm
of their weighted Fourier transform. -/
theorem norm_sqrtNegLaplacianFourierToLp_toSchwartzMapCLM (φ : 𝓓((⊤ : Opens E), ℂ)) :
    ‖SchwartzMap.sqrtNegLaplacianFourierToLp (TestFunction.toSchwartzMapCLM ℂ φ)‖ =
      ‖ofTestFunctionₗ E φ‖ := by
  let b := stdOrthonormalBasis ℝ E
  let f := TestFunction.toSchwartzMapCLM ℂ φ
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    SchwartzMap.norm_sqrtNegLaplacianFourierToLp_sq _ b, norm_sq_eq_integral]
  have h (i) := Lp.norm_sq_eq_integral_of_ae_eq ((∂_{b i} f).coeFn_toLp two_ne_zero volume)
  dsimp [f] at h
  simp_rw [h]
  rw [← integral_finsetSum _ fun i _ ↦
    ((∂_{b i} f).memLp 2 two_ne_zero volume).norm.integrable_sq]
  apply integral_congr_ae
  filter_upwards [gradient_ofTestFunctionₗ_ae φ] with x hx
  rw [hx, WithLp.complexification_norm_sq_eq]
  simp only [← b.sum_sq_inner_left, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd := (φ.contDiff.differentiable (by simp) x).hasFDerivAt
  have hre := (Complex.reCLM.comp_hasFDerivAt hd).fderiv
  have him := (Complex.imCLM.comp_hasFDerivAt hd).fderiv
  simp only [Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply] at hre him
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv, TestFunction.coe_toSchwartzMapCLM,
    Complex.sq_norm, Complex.normSq_apply, inner_gradient_left, hre, him,
    ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]
  ring

variable [Nontrivial E]

variable (E) in
/-- The isometric identification of the homogeneous energy space with `L²` by the
weighted Fourier transform `f ↦ 2π ‖·‖ • 𝓕 f`. -/
def sqrtNegLaplacianFourierEquiv :
    HomogeneousH1 E ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure E) :=
  (LinearEquiv.refl ℂ 𝓓((⊤ : Opens E), ℂ)).extendOfIsometry (ofTestFunctionₗ E)
    (SchwartzMap.sqrtNegLaplacianFourierToLp.comp (TestFunction.toSchwartzMapCLM ℂ).toLinearMap)
    denseRange_ofTestFunctionₗ
    (SchwartzMap.denseRange_sqrtNegLaplacianFourierToLp.comp
      (SchwartzMap.dense_hasCompactSupport.mono fun f hf ↦
        ⟨f.toTestFunction hf (by simp), f.toSchwartzMapCLM_toTestFunction hf _⟩)
      SchwartzMap.continuous_sqrtNegLaplacianFourierToLp)
    norm_sqrtNegLaplacianFourierToLp_toSchwartzMapCLM

@[simp]
theorem sqrtNegLaplacianFourierEquiv_ofTestFunctionₗ (φ : 𝓓((⊤ : Opens E), ℂ)) :
    sqrtNegLaplacianFourierEquiv E (ofTestFunctionₗ E φ) =
      SchwartzMap.sqrtNegLaplacianFourierToLp (TestFunction.toSchwartzMapCLM ℂ φ) :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ φ

/-- The natural inclusion of complex Schwartz functions into the energy space. -/
def ofSchwartzMapL : 𝓢(E, ℂ) →L[ℂ] HomogeneousH1 E :=
  (sqrtNegLaplacianFourierEquiv E).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    ⟨SchwartzMap.sqrtNegLaplacianFourierToLp, SchwartzMap.continuous_sqrtNegLaplacianFourierToLp⟩

@[simp]
theorem sqrtNegLaplacianFourierEquiv_ofSchwartzMapL (φ : 𝓢(E, ℂ)) :
    sqrtNegLaplacianFourierEquiv E (ofSchwartzMapL φ) =
      SchwartzMap.sqrtNegLaplacianFourierToLp φ :=
  (sqrtNegLaplacianFourierEquiv E).apply_symm_apply _

@[simp]
theorem ofSchwartzMapL_toSchwartzMapCLM (φ : 𝓓((⊤ : Opens E), ℂ)) :
    ofSchwartzMapL (TestFunction.toSchwartzMapCLM ℂ φ) = ofTestFunctionₗ E φ := by
  apply (sqrtNegLaplacianFourierEquiv E).injective
  rw [sqrtNegLaplacianFourierEquiv_ofSchwartzMapL, sqrtNegLaplacianFourierEquiv_ofTestFunctionₗ]

/-- Schwartz functions are dense in the gradient norm. -/
theorem denseRange_ofSchwartzMapL :
    DenseRange (ofSchwartzMapL : 𝓢(E, ℂ) →L[ℂ] HomogeneousH1 E) :=
  denseRange_ofTestFunctionₗ.mono <| Set.range_subset_iff.mpr fun φ ↦
    ⟨_, ofSchwartzMapL_toSchwartzMapCLM φ⟩

variable {q : ℝ≥0∞}

/-- The critical Sobolev embedding takes a Schwartz function to its usual `L^q` class. -/
@[simp]
theorem sobolevEmbeddingL_ofSchwartzMapL (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (φ : 𝓢(E, ℂ)) :
    letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    sobolevEmbeddingL hexp (ofSchwartzMapL φ) = φ.toLp q volume := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  refine Dense.induction SchwartzMap.dense_hasCompactSupport ?_
    (isClosed_eq ((sobolevEmbeddingL hexp).continuous.comp ofSchwartzMapL.continuous)
      SchwartzMap.continuous_toLp) φ
  intro f hf
  let ψ := f.toTestFunction (Ω := ⊤) hf (by simp)
  have hψ : TestFunction.toSchwartzMapCLM ℂ ψ = f := f.toSchwartzMapCLM_toTestFunction hf _
  rw [← hψ, ofSchwartzMapL_toSchwartzMapCLM, sobolevEmbeddingL_ofTestFunctionₗ hq]
  apply Lp.ext
  refine (TestFunction.coeFn_ambientToLp ψ).trans ?_
  simpa only [TestFunction.coe_toSchwartzMapCLM] using
    ((TestFunction.toSchwartzMapCLM ℂ ψ).coeFn_toLp
      (zero_lt_one.trans_le (one_le_of_inv_add_eq_inv hexp)).ne' volume).symm

/-- A representative of the Fourier transform of an energy-space element, obtained by
dividing its weighted transform by `2π ‖ξ‖`. Its value at zero is immaterial. -/
def fourierRep (f : HomogeneousH1 E) (ξ : E) : ℂ :=
  (sqrtNegLaplacianSymbol ξ)⁻¹ • sqrtNegLaplacianFourierEquiv E f ξ

theorem fourierRep_apply (f : HomogeneousH1 E) (ξ : E) :
    fourierRep f ξ = (sqrtNegLaplacianSymbol ξ)⁻¹ • sqrtNegLaplacianFourierEquiv E f ξ :=
  (rfl)

/-- Recover the weighted transform from the Fourier representative almost everywhere. -/
theorem coeFn_sqrtNegLaplacianFourierEquiv (f : HomogeneousH1 E) :
    sqrtNegLaplacianFourierEquiv E f =ᵐ[volume]
      fun ξ ↦ sqrtNegLaplacianSymbol ξ • fourierRep f ξ := by
  filter_upwards [ae_sqrtNegLaplacianSymbol_ne_zero (E := E)] with ξ hξ
  rw [fourierRep_apply, smul_inv_smul₀ hξ]

/-- The Fourier formula for the squared energy norm. -/
theorem norm_sq_eq_integral_fourierRep (f : HomogeneousH1 E) :
    ‖f‖ ^ 2 = ∫ ξ, (2 * π * ‖ξ‖) ^ 2 * ‖fourierRep f ξ‖ ^ 2 := by
  simpa only [LinearIsometryEquiv.norm_map, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    sqrtNegLaplacianSymbol_apply] using
    Lp.norm_sq_eq_integral_of_ae_eq (coeFn_sqrtNegLaplacianFourierEquiv f)

/-- In dimensions above two the inverse weight is locally square integrable, so the
Fourier representative is locally integrable. -/
theorem locallyIntegrable_fourierRep (hd : 2 < finrank ℝ E) (f : HomogeneousH1 E) :
    LocallyIntegrable (fourierRep f) volume := by
  refine locallyIntegrable_iff.2 fun K hK ↦ ?_
  have hw : MemLp (fun ξ : E ↦ (sqrtNegLaplacianSymbol ξ)⁻¹) 2 (volume.restrict K) := by
    simp only [sqrtNegLaplacianSymbol_apply, mul_inv]
    exact (hK.isBounded.memLp_norm_inv_restrict (by exact_mod_cast hd)).const_mul _
  exact memLp_one_iff_integrable.mp
    (hw.smul ((Lp.memLp (sqrtNegLaplacianFourierEquiv E f)).restrict K))

/-- Equality of Fourier representatives can be tested after multiplication by the weight. -/
theorem fourierRep_ae_eq_iff (f : HomogeneousH1 E) (g : E → ℂ) :
    fourierRep f =ᵐ[volume] g ↔
      sqrtNegLaplacianFourierEquiv E f =ᵐ[volume] fun ξ ↦ sqrtNegLaplacianSymbol ξ • g ξ := by
  constructor
  · intro h
    exact (coeFn_sqrtNegLaplacianFourierEquiv f).trans
      (h.mono fun ξ hξ ↦ congrArg (sqrtNegLaplacianSymbol ξ • ·) hξ)
  · intro h
    filter_upwards [h, ae_sqrtNegLaplacianSymbol_ne_zero (E := E)] with ξ hξ hne
    rw [fourierRep_apply, hξ, inv_smul_smul₀ hne]

/-- On Schwartz functions the representative agrees with the ordinary transform. -/
theorem fourierRep_ofSchwartzMapL (φ : 𝓢(E, ℂ)) :
    fourierRep (ofSchwartzMapL φ) =ᵐ[volume] (𝓕 φ : 𝓢(E, ℂ)) := by
  rw [fourierRep_ae_eq_iff, sqrtNegLaplacianFourierEquiv_ofSchwartzMapL]
  exact φ.coeFn_sqrtNegLaplacianFourierToLp

/-- The inclusion of Schwartz functions is injective even in dimensions one and two,
where the critical Sobolev embedding is unavailable. -/
theorem ofSchwartzMapL_injective :
    Function.Injective (ofSchwartzMapL : 𝓢(E, ℂ) →L[ℂ] HomogeneousH1 E) := by
  intro φ ψ h
  have he := (fourierRep_ofSchwartzMapL φ).symm
  rw [h] at he
  apply (fourierEquiv ℂ 𝓢(E, ℂ)).injective
  exact DFunLike.coe_injective ((Continuous.ae_eq_iff_eq volume (𝓕 φ).continuous
    (𝓕 ψ).continuous).mp (he.trans (fourierRep_ofSchwartzMapL ψ)))

private theorem exists_inner_fourierRep (hd : 2 < finrank ℝ E) (ψ : 𝓢(E, ℂ)) :
    ∃ g : Lp ℂ 2 (volume : Measure E), ∀ f : HomogeneousH1 E,
      (fun ξ ↦ ⟪g ξ, sqrtNegLaplacianFourierEquiv E f ξ⟫_ℂ) =ᵐ[volume]
        fun ξ ↦ ψ ξ • fourierRep f ξ := by
  have hw : MemLp (fun ξ ↦ (sqrtNegLaplacianSymbol ξ)⁻¹ • ψ ξ) 2 volume := by
    have hd' : (2 : ℝ) < finrank ℝ E := by exact_mod_cast hd
    have h := (𝓕⁻ ψ).memLp_rieszDeriv_symbol_smul_fourier (s := -1) (by linarith)
    simpa only [fourier_fourierInv_eq, Real.rpow_neg_one, sqrtNegLaplacianSymbol_apply] using h
  refine ⟨hw.star.toLp _, fun f ↦ ?_⟩
  filter_upwards [hw.star.coeFn_toLp] with ξ hξ
  rw [hξ]
  simp only [Pi.star_apply, RCLike.inner_apply, starRingEnd_apply, star_star, fourierRep_apply,
    Complex.real_smul, smul_eq_mul]
  ring

/-- The Fourier representative pairs absolutely integrably with every Schwartz function. -/
theorem integrable_smul_fourierRep (hd : 2 < finrank ℝ E) (f : HomogeneousH1 E)
    (ψ : 𝓢(E, ℂ)) : Integrable (fun ξ ↦ ψ ξ • fourierRep f ξ) volume := by
  obtain ⟨g, hg⟩ := exists_inner_fourierRep hd ψ
  exact (L2.integrable_inner (𝕜 := ℂ) g _).congr (hg f)

/-- Pairing the Fourier representative with a Schwartz function is continuous
in the gradient norm. -/
theorem continuous_integral_smul_fourierRep (hd : 2 < finrank ℝ E) (ψ : 𝓢(E, ℂ)) :
    Continuous fun f : HomogeneousH1 E ↦ ∫ ξ, ψ ξ • fourierRep f ξ := by
  obtain ⟨g, hg⟩ := exists_inner_fourierRep hd ψ
  have h : Continuous fun f ↦ ⟪g, sqrtNegLaplacianFourierEquiv E f⟫_ℂ :=
    continuous_const.inner (sqrtNegLaplacianFourierEquiv E).continuous
  refine h.congr fun f ↦ ?_
  rw [L2.inner_def]
  exact integral_congr_ae (hg f)

/-- The distributional Fourier transform of the Sobolev realization is represented by
`fourierRep f`. In particular the Fourier formula for the norm uses the actual transform
of the `L^q` function. -/
theorem fourier_sobolevEmbeddingL_apply (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (f : HomogeneousH1 E) (ψ : 𝓢(E, ℂ)) :
    letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    𝓕 (sobolevEmbeddingL hexp f : 𝓢'(E, ℂ)) ψ = ∫ ξ, ψ ξ • fourierRep f ξ := by
  have hd := two_lt_of_inv_add_inv_eq_inv_two hq hexp
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  have hc : Continuous fun u : HomogeneousH1 E ↦ 𝓕 (sobolevEmbeddingL hexp u : 𝓢'(E, ℂ)) ψ := by
    simp_rw [TemperedDistribution.fourier_apply, ← Lp.toTemperedDistributionCLM_apply]
    exact ((Lp.toTemperedDistributionCLM ℂ volume q).continuous.comp
      (sobolevEmbeddingL hexp).continuous).eval_const (𝓕 ψ)
  refine Dense.induction denseRange_ofSchwartzMapL ?_
    (isClosed_eq hc (continuous_integral_smul_fourierRep hd ψ)) f
  rintro _ ⟨φ, rfl⟩
  rw [sobolevEmbeddingL_ofSchwartzMapL hq, Lp.fourier_toTemperedDistribution_apply _
    φ.integrable (φ.coeFn_toLp (zero_lt_one.trans_le (one_le_of_inv_add_eq_inv hexp)).ne' volume),
    ← SchwartzMap.fourier_coe]
  exact integral_congr_ae ((fourierRep_ofSchwartzMapL φ).symm.mono fun ξ hξ ↦ congrArg (ψ ξ • ·) hξ)

omit [Nontrivial E] in
/-- **Fourier characterization of the homogeneous energy space.** An `L^q` function at the
critical exponent lies in the Sobolev image exactly when its distributional Fourier transform
is represented by a locally integrable function whose product with `2π ‖ξ‖` is in `L²`. -/
theorem mem_range_sobolevEmbeddingL_iff_exists_fourier (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (F : Lp ℂ q (volume : Measure E)) :
    letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    F ∈ Set.range (sobolevEmbeddingL hexp) ↔
      ∃ g : E → ℂ, LocallyIntegrable g volume ∧
        MemLp (fun ξ ↦ sqrtNegLaplacianSymbol ξ • g ξ) 2 volume ∧
        ∀ ψ : 𝓢(E, ℂ), 𝓕 (F : 𝓢'(E, ℂ)) ψ = ∫ ξ, ψ ξ • g ξ := by
  have hd := two_lt_of_inv_add_inv_eq_inv_two hq hexp
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  let _ := nontrivial_of_inv_add_inv_eq_inv two_ne_zero hexp
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨fourierRep f, locallyIntegrable_fourierRep hd f,
      (Lp.memLp _).ae_eq (coeFn_sqrtNegLaplacianFourierEquiv f),
      fourier_sobolevEmbeddingL_apply hq hexp f⟩
  · rintro ⟨g, -, hw, hg⟩
    let f := (sqrtNegLaplacianFourierEquiv E).symm (hw.toLp _)
    have hf : fourierRep f =ᵐ[volume] g := by
      rw [fourierRep_ae_eq_iff, LinearIsometryEquiv.apply_symm_apply]
      exact hw.coeFn_toLp
    refine ⟨f, Lp.toTemperedDistribution_injective ?_⟩
    apply (fourierEquiv ℂ 𝓢'(E, ℂ)).injective
    ext ψ
    rw [fourierEquiv_apply, fourierEquiv_apply, hg, fourier_sobolevEmbeddingL_apply hq hexp]
    exact integral_congr_ae (hf.mono fun ξ hξ ↦ congrArg (ψ ξ • ·) hξ)

/-- The Sobolev realization of `f` equals the `L²` function `F` almost everywhere if and only if
`fourierRep f` equals the Plancherel transform `𝓕 F` almost everywhere. -/
theorem sobolevEmbeddingL_ae_eq_iff_fourierRep (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (f : HomogeneousH1 E)
    (F : Lp ℂ 2 (volume : Measure E)) :
    sobolevEmbeddingL hexp f =ᵐ[volume] F ↔ fourierRep f =ᵐ[volume] (𝓕 F : Lp ℂ 2 volume) := by
  have hd := two_lt_of_inv_add_inv_eq_inv_two hq hexp
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  rw [← Lp.toTemperedDistribution_eq_toTemperedDistribution_iff,
    ← (fourierEquiv ℂ 𝓢'(E, ℂ)).injective.eq_iff, fourierEquiv_apply, fourierEquiv_apply,
    Lp.fourier_toTemperedDistribution_eq]
  constructor
  · intro h
    refine (Lp.ae_eq_of_toTemperedDistribution_apply_eq _
      (locallyIntegrable_fourierRep hd f) ?_).symm
    intro ψ
    rw [← h, fourier_sobolevEmbeddingL_apply hq hexp]
  · intro h
    ext ψ
    rw [fourier_sobolevEmbeddingL_apply hq hexp, Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (h.mono fun ξ hξ ↦ congrArg (ψ ξ • ·) hξ)

/-- The inverse square root of the negative Laplacian as an isometry from `L²` onto the
homogeneous energy space. In Fourier variables it divides by `2π ‖ξ‖`. -/
def invSqrtNegLaplacian : Lp ℂ 2 (volume : Measure E) ≃ₗᵢ[ℂ] HomogeneousH1 E :=
  (Lp.fourierTransformₗᵢ E ℂ).trans (sqrtNegLaplacianFourierEquiv E).symm

@[simp]
theorem sqrtNegLaplacianFourierEquiv_invSqrtNegLaplacian (g : Lp ℂ 2 (volume : Measure E)) :
    sqrtNegLaplacianFourierEquiv E (invSqrtNegLaplacian g) = 𝓕 g :=
  (sqrtNegLaplacianFourierEquiv E).apply_symm_apply _

@[simp]
theorem fourier_invSqrtNegLaplacian_symm (f : HomogeneousH1 E) :
    𝓕 (invSqrtNegLaplacian.symm f) = sqrtNegLaplacianFourierEquiv E f := by
  rw [← sqrtNegLaplacianFourierEquiv_invSqrtNegLaplacian, LinearIsometryEquiv.apply_symm_apply]

/-- On `L²` data the inverse isometry realizes the inverse of the order-one Riesz derivative
with its full Sobolev domain. -/
theorem sobolevEmbeddingL_invSqrtNegLaplacian_ae_eq_iff (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (g F : Lp ℂ 2 (volume : Measure E)) :
    sobolevEmbeddingL hexp (invSqrtNegLaplacian g) =ᵐ[volume] F ↔ Lp.IsRieszDerivOf F 1 g := by
  rw [sobolevEmbeddingL_ae_eq_iff_fourierRep hq, fourierRep_ae_eq_iff,
    sqrtNegLaplacianFourierEquiv_invSqrtNegLaplacian, Lp.isRieszDerivOf_iff]
  simp only [Real.rpow_one, sqrtNegLaplacianSymbol_apply]

omit [Nontrivial E] in
/-- **`\dot H^1 ∩ L² = H¹`** at the critical Sobolev exponent. -/
theorem exists_sobolevEmbeddingL_ae_eq_iff_memSobolev (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (F : Lp ℂ 2 (volume : Measure E)) :
    (∃ f, sobolevEmbeddingL hexp f =ᵐ[volume] F) ↔
      TemperedDistribution.MemSobolev 1 2 (F : 𝓢'(E, ℂ)) := by
  let _ := nontrivial_of_inv_add_inv_eq_inv two_ne_zero hexp
  rw [← Lp.exists_isRieszDerivOf_iff_memSobolev F zero_le_one,
    (invSqrtNegLaplacian (E := E)).surjective.exists]
  exact exists_congr fun g ↦ sobolevEmbeddingL_invSqrtNegLaplacian_ae_eq_iff hq hexp g F

omit [Nontrivial E] in
/-- On the intersection with `L²` the energy norm equals the order-one homogeneous Sobolev
seminorm. Squaring gives the kinetic energy integral by
`MeasureTheory.Lp.eHomogeneousSobolevNorm_sq_eq_lintegral`. -/
theorem eNorm_eq_eHomogeneousSobolevNorm (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) {f : HomogeneousH1 E}
    {F : Lp ℂ 2 (volume : Measure E)} (h : sobolevEmbeddingL hexp f =ᵐ[volume] F) :
    ‖f‖ₑ = Lp.eHomogeneousSobolevNorm F 1 := by
  let _ := nontrivial_of_inv_add_inv_eq_inv two_ne_zero hexp
  obtain ⟨g, rfl⟩ := invSqrtNegLaplacian.surjective f
  rw [← ofReal_norm, LinearIsometryEquiv.norm_map, ofReal_norm]
  exact ((sobolevEmbeddingL_invSqrtNegLaplacian_ae_eq_iff hq hexp g F).mp h).eNorm_eq

end TauCeti.HomogeneousH1
