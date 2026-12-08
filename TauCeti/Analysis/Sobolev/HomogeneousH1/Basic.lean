/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.D1p0.Basic
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure
public import TauCeti.MeasureTheory.Function.Lp.Complexification
import TauCeti.Analysis.Sobolev.D1p0.Range
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# The complex homogeneous Sobolev space `\dot H^1(E)`

For a Euclidean space `E` of dimension `d ≥ 3` with Lebesgue measure, the homogeneous space
`\dot H^1(E)` consists of the complex functions `f = u + i v` in `L^{2*}(E; ℂ)`, `2* = 2d/(d - 2)`,
whose real and imaginary parts `u` and `v` lie in the real space `D^{1,2}_0(E)` of
`TauCeti.Analysis.Sobolev.D1p0.Basic`, normed by `‖∇f‖₂ = (‖∇u‖₂² + ‖∇v‖₂²)^{1/2}`. It is the
natural space of finite kinetic energy for complex waves on `E`: the energy-critical Schrödinger
and wave equations are invariant under its symmetries, and in dimensions `3` and `4` their ground
state `W(x) = (1 + |x|²/(d(d - 2)))^{-(d - 2)/2}` lies in `\dot H^1(E)` but not in `L²(E)`.

The space is built as the `L²` complexification of the real Hilbert space `D^{1,2}_0(E)`,
`TauCeti.HomogeneousH1 E = WithLp 2 (Complexification (D1p0 volume ⊤ 2))`: an element is a pair
of real elements, its real and imaginary parts. This makes `\dot H^1(E)` a complex Hilbert space
outright, with the complex inner product `⟪f, g⟫ = ∫ ⟪∇f, ∇g⟫` of the complex gradients
(`TauCeti.HomogeneousH1.inner_eq_integral`). The real Sobolev embedding of each part, read through
`L^{2*}(E; ℂ) ≅ L^{2*}(E; ℝ) ⊕ i L^{2*}(E; ℝ)` (`MeasureTheory.Lp.complexificationEquiv`), gives
the complex Sobolev embedding
`TauCeti.HomogeneousH1.sobolevEmbeddingL : \dot H^1(E) →L[ℂ] L^{2*}(E; ℂ)`, `u + i v ↦ u + i v`.
It is injective, so `\dot H^1(E)` is a space of functions, and its range is the set of
`f ∈ L^{2*}(E; ℂ)` whose real and imaginary parts lie in the range of the real embedding, that
is, have weak gradients in `L²` (`TauCeti.HomogeneousH1.mem_range_sobolevEmbeddingL_iff` and
`TauCeti.HomogeneousH1.mem_range_sobolevEmbeddingL_iff_hasWeakFDerivOn`).

The statements are for any Sobolev exponent pair `1/q + 1/d = 1/2` with `q ≠ ∞`, the hypotheses of
the real embedding; on a Euclidean space they force `d ≥ 3` and `q = 2*`.

## Main declarations

* `TauCeti.HomogeneousH1`: the complex Hilbert space `\dot H^1(E)`.
* `TauCeti.HomogeneousH1.gradient`: the complex gradient `∇f = ∇u + i ∇v` of `f = u + i v`, with
  `TauCeti.HomogeneousH1.inner_eq_integral` and `TauCeti.HomogeneousH1.norm_sq_eq_integral`.
* `TauCeti.HomogeneousH1.ofTestFunctionₗ`: the complex test functions inside `\dot H^1(E)`, a dense
  subspace (`TauCeti.HomogeneousH1.denseRange_ofTestFunctionₗ`).
* `TauCeti.HomogeneousH1.sobolevEmbeddingL`: the Sobolev embedding `\dot H^1(E) → L^{2*}(E; ℂ)`,
  with
  `TauCeti.HomogeneousH1.norm_sobolevEmbeddingL_le` (`‖f‖_{2*} ≤ √2 C ‖∇f‖₂` with the constant `C`
  of the real embedding), `TauCeti.HomogeneousH1.sobolevEmbeddingL_injective` and
  `TauCeti.HomogeneousH1.sobolevEmbeddingL_ofTestFunctionₗ` (it is the identity on test
  functions).

## References

* E. H. Lieb and M. Loss, *Analysis*, 2nd ed., Graduate Studies in Mathematics 14, AMS (2001),
  Sections 7.1, 8.2 and 8.3, for the space `D¹(ℝⁿ)` of complex functions vanishing at infinity with
  square-integrable gradient, its Hilbert space structure, and Sobolev's inequality on it.
* C. E. Kenig and F. Merle, *Global well-posedness, scattering and blow-up for the
  energy-critical, focusing, non-linear Schrödinger equation in the radial case*, Invent. Math.
  166 (2006), 645–675, for `\dot H^1(ℝ^d)` as the energy space of the energy-critical equation.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Module TopologicalSpace WithLp
open scoped ENNReal InnerProductSpace Distributions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- **The complex homogeneous Sobolev space `\dot H^1(E)`**: the complex functions `u + i v` whose
real and imaginary parts `u` and `v` lie in the real homogeneous space `D^{1,2}_0(E)`, normed by
`‖∇f‖₂ = (‖∇u‖₂² + ‖∇v‖₂²)^{1/2}`. It is the `L²` complexification of `D^{1,2}_0(E)`, a complex
Hilbert space for `⟪f, g⟫ = ∫ ⟪∇f, ∇g⟫`; for `dim E ≥ 3` the function an element represents is its
image under `TauCeti.HomogeneousH1.sobolevEmbeddingL`. -/
abbrev HomogeneousH1 : Type _ :=
  WithLp 2 (Complexification (D1p0 (volume : Measure E) (⊤ : Opens E) 2))

namespace HomogeneousH1

/-! ### The gradient and the inner product -/

/-- The **complex gradient** `∇f = ∇u + i ∇v` of `f = u + i v ∈ \dot H^1(E)`, with values in the
complexification of `E`; it is defined almost everywhere. -/
def gradient (f : HomogeneousH1 E) (x : E) : WithLp 2 (Complexification E) :=
  toLp 2 ⟨(f.ofLp.re : Lp E 2 (volume.restrict ((⊤ : Opens E) : Set E))) x,
    (f.ofLp.im : Lp E 2 (volume.restrict ((⊤ : Opens E) : Set E))) x⟩

/-- The real part of the complex gradient is the gradient of the real part. -/
@[simp]
theorem ofLp_gradient_re (f : HomogeneousH1 E) (x : E) :
    (gradient f x).ofLp.re = (f.ofLp.re : Lp E 2 (volume.restrict ((⊤ : Opens E) : Set E))) x :=
  (rfl)

/-- The imaginary part of the complex gradient is the gradient of the imaginary part. -/
@[simp]
theorem ofLp_gradient_im (f : HomogeneousH1 E) (x : E) :
    (gradient f x).ofLp.im = (f.ofLp.im : Lp E 2 (volume.restrict ((⊤ : Opens E) : Set E))) x :=
  (rfl)

/-- The pointwise inner product of two `L²` gradient fields is integrable. -/
private theorem integrable_inner_coe (u v : D1p0 (volume : Measure E) (⊤ : Opens E) 2) :
    Integrable (fun x ↦ ⟪(u : Lp E 2 (volume.restrict ((⊤ : Opens E) : Set E))) x,
      (v : Lp E 2 (volume.restrict ((⊤ : Opens E) : Set E))) x⟫_ℝ) volume :=
  (L2.integrable_inner (𝕜 := ℝ) _ _).mono_measure (Measure.restrict_coe_opens_top _).ge

/-- The inner product of `D^{1,2}_0(E)` as an integral for Lebesgue measure. -/
private theorem inner_coe_eq_integral (u v : D1p0 (volume : Measure E) (⊤ : Opens E) 2) :
    ⟪u, v⟫_ℝ = ∫ x, ⟪(u : Lp E 2 (volume.restrict ((⊤ : Opens E) : Set E))) x,
      (v : Lp E 2 (volume.restrict ((⊤ : Opens E) : Set E))) x⟫_ℝ := by
  rw [D1p0.inner_def]
  simp only [Opens.coe_top, Measure.restrict_univ]

/-- The pointwise complex inner product `⟪∇f, ∇g⟫` of two complex gradients is integrable. -/
theorem integrable_inner_gradient (f g : HomogeneousH1 E) :
    Integrable (fun x ↦ ⟪gradient f x, gradient g x⟫_ℂ) volume := by
  refine Integrable.re_im_iff.1 ⟨?_, ?_⟩
  · refine ((integrable_inner_coe f.ofLp.re g.ofLp.re).add
      (integrable_inner_coe f.ofLp.im g.ofLp.im)).congr (.of_forall fun x ↦ ?_)
    simp [gradient]
  · refine ((integrable_inner_coe f.ofLp.re g.ofLp.im).sub
      (integrable_inner_coe f.ofLp.im g.ofLp.re)).congr (.of_forall fun x ↦ ?_)
    simp [gradient]

/-- **The inner product of `\dot H^1(E)`** is `⟪f, g⟫ = ∫ ⟪∇f, ∇g⟫`, the integral of the complex
inner product of the complex gradients. -/
theorem inner_eq_integral (f g : HomogeneousH1 E) :
    ⟪f, g⟫_ℂ = ∫ x, ⟪gradient f x, gradient g x⟫_ℂ := by
  have hre := integral_re (integrable_inner_gradient f g)
  have him := integral_im (integrable_inner_gradient f g)
  simp only [RCLike.re_to_complex, RCLike.im_to_complex] at hre him
  apply Complex.ext
  · rw [← hre, complexification_re_inner, inner_coe_eq_integral, inner_coe_eq_integral,
      ← integral_add (integrable_inner_coe _ _) (integrable_inner_coe _ _)]
    simp
  · rw [← him, complexification_im_inner, inner_coe_eq_integral, inner_coe_eq_integral,
      ← integral_sub (integrable_inner_coe _ _) (integrable_inner_coe _ _)]
    simp

/-- **The norm of `\dot H^1(E)`** is `‖∇f‖₂`: `‖f‖² = ∫ ‖∇f‖²`. -/
theorem norm_sq_eq_integral (f : HomogeneousH1 E) :
    ‖f‖ ^ 2 = ∫ x, ‖gradient f x‖ ^ 2 := by
  simp_rw [@norm_sq_eq_re_inner ℂ, inner_eq_integral]
  exact (integral_re (integrable_inner_gradient f f)).symm

/-! ### Test functions -/

/-- The real part `Re φ` of a complex test function. -/
private def reTest : 𝓓((⊤ : Opens E), ℂ) →ₗ[ℝ] 𝓓((⊤ : Opens E), ℝ) :=
  (TestFunction.postcompCLM (𝕜 := ℝ) (RCLike.reCLM (K := ℂ))).toLinearMap

/-- The imaginary part `Im φ` of a complex test function. -/
private def imTest : 𝓓((⊤ : Opens E), ℂ) →ₗ[ℝ] 𝓓((⊤ : Opens E), ℝ) :=
  (TestFunction.postcompCLM (𝕜 := ℝ) (RCLike.imCLM (K := ℂ))).toLinearMap

/-- A real test function as a complex one. -/
private def ofRealTest : 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] 𝓓((⊤ : Opens E), ℂ) :=
  (TestFunction.postcompCLM (𝕜 := ℝ) (RCLike.ofRealCLM (K := ℂ))).toLinearMap

variable (E) in
/-- **The complex test functions inside `\dot H^1(E)`**: the complex-linear map sending
`φ ∈ C_c^∞(E; ℂ)` to the element with real part `Re φ` and imaginary part `Im φ`. Its range is dense
(`TauCeti.HomogeneousH1.denseRange_ofTestFunctionₗ`), and the Sobolev embedding sends it back to
`φ` (`TauCeti.HomogeneousH1.sobolevEmbeddingL_ofTestFunctionₗ`). -/
def ofTestFunctionₗ : 𝓓((⊤ : Opens E), ℂ) →ₗ[ℂ] HomogeneousH1 E where
  toFun φ := toLp 2 ⟨D1p0.ofTestFunctionₗ volume ⊤ 2 (reTest φ),
    D1p0.ofTestFunctionₗ volume ⊤ 2 (imTest φ)⟩
  map_add' φ ψ := by
    apply ofLp_injective 2
    ext <;> simp
  map_smul' c φ := by
    have hre : reTest (c • φ) = c.re • reTest φ - c.im • imTest φ := by
      ext x
      simp [reTest, imTest]
    have him : imTest (c • φ) = c.im • reTest φ + c.re • imTest φ := by
      ext x
      simp [reTest, imTest, add_comm]
    apply ofLp_injective 2
    ext <;> simp [hre, him]

/-- The real part of the image of a test function `φ` records the gradient of `Re φ`. -/
@[simp]
theorem ofLp_ofTestFunctionₗ_re (φ : 𝓓((⊤ : Opens E), ℂ)) :
    (ofTestFunctionₗ E φ).ofLp.re =
      D1p0.ofTestFunctionₗ volume ⊤ 2 (TestFunction.postcompCLM (𝕜 := ℝ) RCLike.reCLM φ) :=
  (rfl)

/-- The imaginary part of the image of a test function `φ` records the gradient of `Im φ`. -/
@[simp]
theorem ofLp_ofTestFunctionₗ_im (φ : 𝓓((⊤ : Opens E), ℂ)) :
    (ofTestFunctionₗ E φ).ofLp.im =
      D1p0.ofTestFunctionₗ volume ⊤ 2 (TestFunction.postcompCLM (𝕜 := ℝ) RCLike.imCLM φ) :=
  (rfl)

/-- **The complex test functions are dense in `\dot H^1(E)`.** -/
theorem denseRange_ofTestFunctionₗ : DenseRange (ofTestFunctionₗ E) := by
  have hdense := (Submodule.dense_complexifyL2_iff
    (LinearMap.range (D1p0.ofTestFunctionₗ (volume : Measure E) ⊤ 2))).2
    (D1p0.denseRange_ofTestFunctionₗ (mu := (volume : Measure E)) (Omega := ⊤))
  refine hdense.mono ?_
  intro f hf
  obtain ⟨⟨φ, hφ⟩, ⟨ψ, hψ⟩⟩ := (Submodule.mem_complexifyL2 _ f).1 hf
  refine ⟨ofRealTest φ + Complex.I • ofRealTest ψ, ?_⟩
  have hre : reTest (ofRealTest φ + Complex.I • ofRealTest ψ) = φ := by
    ext x
    simp [reTest, ofRealTest]
  have him : imTest (ofRealTest φ + Complex.I • ofRealTest ψ) = ψ := by
    ext x
    simp [imTest, ofRealTest]
  apply ofLp_injective 2
  refine Complexification.ext ?_ ?_
  · simpa [ofTestFunctionₗ, hre] using hφ
  · simpa [ofTestFunctionₗ, him] using hψ

/-! ### The Sobolev embedding -/

variable {q : ℝ≥0∞}

/-- The real Sobolev embedding of `D^{1,2}_0(E)` into `L^q(E)` for Lebesgue measure on the whole
space, rather than for its restriction to `E`. -/
private def realSobolevEmbeddingL (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) :
    letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    D1p0 (volume : Measure E) (⊤ : Opens E) 2 →L[ℝ] Lp ℝ q (volume : Measure E) :=
  letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top (volume : Measure E))).toLinearIsometry
    |>.toContinuousLinearMap.comp (D1p0.sobolevEmbeddingL hexp)

/-- Passing from the restricted measure to Lebesgue measure does not move the representative. -/
private theorem coe_realSobolevEmbeddingL (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)
    (u : D1p0 (volume : Measure E) (⊤ : Opens E) 2) :
    ⇑(realSobolevEmbeddingL hexp u) = ⇑(D1p0.sobolevEmbeddingL hexp u) := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  exact funext fun x ↦ coeFn_castLpₗᵢ _ _ x

/-- Passing from the restricted measure to Lebesgue measure does not change the norm. -/
private theorem norm_realSobolevEmbeddingL (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)
    (u : D1p0 (volume : Measure E) (⊤ : Opens E) 2) :
    ‖realSobolevEmbeddingL hexp u‖ = ‖D1p0.sobolevEmbeddingL hexp u‖ := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  exact LinearIsometryEquiv.norm_map _ _

/-- The real Sobolev embedding on the whole space is injective. -/
private theorem realSobolevEmbeddingL_injective (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) :
    Function.Injective (realSobolevEmbeddingL (E := E) hexp) := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  exact (LinearIsometryEquiv.injective _).comp (D1p0.sobolevEmbeddingL_injective hq hexp)

/-- **The Sobolev embedding `\dot H^1(E) → L^q(E; ℂ)`**, for `1/q + 1/d = 1/2`: it sends `u + i v`
to the complex function `u + i v`, where `u` and `v` are read in `L^q` through the real Sobolev
embedding `TauCeti.D1p0.sobolevEmbeddingL`. The results about it assume `q ≠ ∞`, which with the
exponent relation means `d ≥ 3` and `q = 2d/(d - 2)`. -/
def sobolevEmbeddingL (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) :
    letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    HomogeneousH1 E →L[ℂ] Lp ℂ q (volume : Measure E) :=
  letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  (Lp.complexificationEquiv q (volume : Measure E)).toContinuousLinearMap.comp
    (realSobolevEmbeddingL hexp).complexifyL2

/-- The Sobolev embedding applies the real one to both parts and reads the result through
`MeasureTheory.Lp.complexificationEquiv`. -/
private theorem sobolevEmbeddingL_eq (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)
    (f : HomogeneousH1 E) :
    letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    sobolevEmbeddingL hexp f =
      Lp.complexificationEquiv q (volume : Measure E)
        ((realSobolevEmbeddingL hexp).complexifyL2 f) :=
  (rfl)

/-- The real part of the image of `f = u + i v` under the Sobolev embedding is the image of `u`
under the real Sobolev embedding. -/
@[simp]
theorem coe_reCLM_compLp_sobolevEmbeddingL (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)
    (f : HomogeneousH1 E) :
    ⇑((RCLike.reCLM (K := ℂ)).compLp (sobolevEmbeddingL hexp f)) =
      ⇑(D1p0.sobolevEmbeddingL hexp f.ofLp.re) := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  rw [← coe_realSobolevEmbeddingL hexp, sobolevEmbeddingL_eq, Lp.reCLM_compLp_complexificationEquiv,
    ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_re]

/-- The imaginary part of the image of `f = u + i v` under the Sobolev embedding is the image of
`v` under the real Sobolev embedding. -/
@[simp]
theorem coe_imCLM_compLp_sobolevEmbeddingL (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)
    (f : HomogeneousH1 E) :
    ⇑((RCLike.imCLM (K := ℂ)).compLp (sobolevEmbeddingL hexp f)) =
      ⇑(D1p0.sobolevEmbeddingL hexp f.ofLp.im) := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  rw [← coe_realSobolevEmbeddingL hexp, sobolevEmbeddingL_eq, Lp.imCLM_compLp_complexificationEquiv,
    ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_im]

/-- The image of `f = u + i v` under the Sobolev embedding is the function `x ↦ u x + i v x`. -/
theorem coeFn_sobolevEmbeddingL (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)
    (f : HomogeneousH1 E) :
    sobolevEmbeddingL hexp f =ᵐ[volume] fun x ↦
      (D1p0.sobolevEmbeddingL hexp f.ofLp.re x : ℂ) +
        Complex.I * D1p0.sobolevEmbeddingL hexp f.ofLp.im x := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  filter_upwards [Lp.coeFn_complexificationEquiv ((realSobolevEmbeddingL hexp).complexifyL2 f)]
    with x hx
  rw [sobolevEmbeddingL_eq, hx,
    ContinuousLinearMap.ofLp_complexifyL2_apply]
  simp only [ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im,
    coe_realSobolevEmbeddingL]

/-- **The Sobolev inequality on `\dot H^1(E)`**: `‖f‖_q ≤ √2 C ‖∇f‖₂`, with the constant
`C = MeasureTheory.SNormLESNormFDerivOfEqConst ℝ volume 2` of the real Sobolev embedding, which
depends only on `E`. -/
theorem norm_sobolevEmbeddingL_le (hq : q ≠ ∞) (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)
    (f : HomogeneousH1 E) :
    ‖sobolevEmbeddingL hexp f‖ ≤
      √2 * SNormLESNormFDerivOfEqConst ℝ (volume : Measure E) 2 * ‖f‖ := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  -- The complexified real embedding has the bound of the real one, part by part.
  have hT : ‖(realSobolevEmbeddingL hexp).complexifyL2 f‖ ≤
      SNormLESNormFDerivOfEqConst ℝ (volume : Measure E) 2 * ‖f‖ := by
    have hb (u : D1p0 (volume : Measure E) (⊤ : Opens E) 2) :
        ‖realSobolevEmbeddingL hexp u‖ ^ 2 ≤
          (SNormLESNormFDerivOfEqConst ℝ (volume : Measure E) 2 : ℝ) ^ 2 * ‖u‖ ^ 2 := by
      rw [norm_realSobolevEmbeddingL, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (D1p0.norm_sobolevEmbeddingL_le hq hexp u) 2
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, complexification_norm_sq_eq,
      complexification_norm_sq_eq, mul_add, ContinuousLinearMap.ofLp_complexifyL2_apply,
      ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im]
    exact add_le_add (hb _) (hb _)
  calc ‖sobolevEmbeddingL hexp f‖
      ≤ √2 * ‖(realSobolevEmbeddingL hexp).complexifyL2 f‖ :=
        Lp.norm_complexificationEquiv_le _
    _ ≤ √2 * (SNormLESNormFDerivOfEqConst ℝ (volume : Measure E) 2 * ‖f‖) := by gcongr
    _ = _ := by ring

/-- **The Sobolev embedding of `\dot H^1(E)` is injective**: an element of `\dot H^1(E)` is
determined by the `L^q` function it represents. -/
theorem sobolevEmbeddingL_injective (hq : q ≠ ∞) (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) :
    Function.Injective (sobolevEmbeddingL (E := E) hexp) := by
  intro f g h
  have hre := congrArg (fun F ↦ ⇑((RCLike.reCLM (K := ℂ)).compLp F)) h
  have him := congrArg (fun F ↦ ⇑((RCLike.imCLM (K := ℂ)).compLp F)) h
  simp only [coe_reCLM_compLp_sobolevEmbeddingL, coe_imCLM_compLp_sobolevEmbeddingL,
    ← coe_realSobolevEmbeddingL hexp] at hre him
  apply ofLp_injective 2
  refine Complexification.ext ?_ ?_
  · exact realSobolevEmbeddingL_injective hq hexp (Lp.ext (.of_forall (congrFun hre)))
  · exact realSobolevEmbeddingL_injective hq hexp (Lp.ext (.of_forall (congrFun him)))

/-- **The Sobolev embedding is the identity on test functions**: it sends the image of a complex
test function `φ` back to `φ`. -/
theorem sobolevEmbeddingL_ofTestFunctionₗ (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (φ : 𝓓((⊤ : Opens E), ℂ)) :
    sobolevEmbeddingL hexp (ofTestFunctionₗ E φ) =ᵐ[volume] φ := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  filter_upwards [coeFn_sobolevEmbeddingL hexp (ofTestFunctionₗ E φ),
    Measure.ae_le_ae_restrict_coe_opens_top (testFunctionLp_apply_ae (mu := (volume : Measure E)) q
      (TestFunction.postcompCLM (𝕜 := ℝ) RCLike.reCLM φ)),
    Measure.ae_le_ae_restrict_coe_opens_top (testFunctionLp_apply_ae (mu := (volume : Measure E)) q
      (TestFunction.postcompCLM (𝕜 := ℝ) RCLike.imCLM φ))] with x hx hre him
  rw [hx, ofLp_ofTestFunctionₗ_re, ofLp_ofTestFunctionₗ_im,
    D1p0.sobolevEmbeddingL_ofTestFunctionₗ hq, D1p0.sobolevEmbeddingL_ofTestFunctionₗ hq, hre, him]
  simp [mul_comm Complex.I]

/-- **`\dot H^1(E)` inside `L^q(E; ℂ)`**: a function `F ∈ L^q(E; ℂ)` lies in the range of the
Sobolev embedding exactly when its real and imaginary parts lie in the range of the real Sobolev
embedding of `D^{1,2}_0(E)`. -/
theorem mem_range_sobolevEmbeddingL_iff (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)
    (F : Lp ℂ q (volume : Measure E)) :
    F ∈ Set.range (sobolevEmbeddingL hexp) ↔
      (∃ u : D1p0 (volume : Measure E) ⊤ 2,
        ⇑(D1p0.sobolevEmbeddingL hexp u) = ⇑((RCLike.reCLM (K := ℂ)).compLp F)) ∧
        ∃ v : D1p0 (volume : Measure E) ⊤ 2,
          ⇑(D1p0.sobolevEmbeddingL hexp v) = ⇑((RCLike.imCLM (K := ℂ)).compLp F) := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨⟨f.ofLp.re, (coe_reCLM_compLp_sobolevEmbeddingL hexp f).symm⟩,
      ⟨f.ofLp.im, (coe_imCLM_compLp_sobolevEmbeddingL hexp f).symm⟩⟩
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    refine ⟨toLp 2 ⟨u, v⟩, ?_⟩
    rw [← (Lp.complexificationEquiv q (volume : Measure E)).apply_symm_apply F,
      Lp.complexificationEquiv_symm_apply, sobolevEmbeddingL_eq]
    congr 1
    apply ofLp_injective 2
    refine Complexification.ext ?_ ?_
    · rw [ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_re]
      exact Lp.ext (.of_forall (congrFun ((coe_realSobolevEmbeddingL hexp u).trans hu)))
    · rw [ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_im]
      exact Lp.ext (.of_forall (congrFun ((coe_realSobolevEmbeddingL hexp v).trans hv)))

/-- **`\dot H^1(E)` is the space of `L^q` functions with `L²` weak gradients**: for `q ≠ ∞`, a
function `F ∈ L^q(E; ℂ)` lies in the range of the Sobolev embedding exactly when its real and
imaginary parts have weak gradients in `L²(E; E)`. -/
theorem mem_range_sobolevEmbeddingL_iff_hasWeakFDerivOn (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (F : Lp ℂ q (volume : Measure E)) :
    F ∈ Set.range (sobolevEmbeddingL hexp) ↔
      (∃ g : E → E, MemLp g 2 volume ∧ HasWeakFDerivOn volume ⊤
        ((RCLike.reCLM (K := ℂ)).compLp F) fun x ↦ innerSL ℝ (g x)) ∧
      ∃ g : E → E, MemLp g 2 volume ∧ HasWeakFDerivOn volume ⊤
        ((RCLike.imCLM (K := ℂ)).compLp F) fun x ↦ innerSL ℝ (g x) := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  have hrestr := Measure.restrict_coe_opens_top (volume : Measure E)
  have key (G : Lp ℝ q (volume : Measure E)) :
      (∃ u : D1p0 (volume : Measure E) ⊤ 2, ⇑(D1p0.sobolevEmbeddingL hexp u) = ⇑G) ↔
        ∃ g : E → E, MemLp g 2 volume ∧ HasWeakFDerivOn volume ⊤ G fun x ↦ innerSL ℝ (g x) := by
    let G' := castLpₗᵢ (𝕜 := ℝ) hrestr.symm G
    have hG' : ⇑G' = ⇑G := funext fun x ↦ coeFn_castLpₗᵢ _ _ x
    rw [← hG', ← D1p0.mem_range_sobolevEmbeddingL_iff hq hexp G']
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, Lp.ext (.of_forall (congrFun hu))⟩,
      fun ⟨u, hu⟩ ↦ ⟨u, by rw [hu]⟩⟩
  rw [mem_range_sobolevEmbeddingL_iff, key, key]

end HomogeneousH1

end TauCeti
