/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import TauCeti.Analysis.Fourier.Archimedean.SelfDual
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Fourier.Archimedean.RealCoordinates
import TauCeti.Analysis.Fourier.WeilIndex.Distribution
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.LinearAlgebra.QuadraticForm.Isometry
import TauCeti.LinearAlgebra.QuadraticForm.Radical
import TauCeti.LinearAlgebra.QuadraticForm.Transfer.Complex
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The Weil index of a complex quadratic form

Let `Q` be a quadratic form on `ℂ^ι` whose full polar form `B_Q` has Gram matrix `A`. Take the
standard character `ψ_ℂ (z) = exp (2πi Tr_{ℂ/ℝ} z)` of `ℂ` (`TauCeti.complexTraceChar`) and the
product `dz` of its self-dual measures, which are twice Lebesgue measure on `ℂ`
(`LinearMap.BilinForm.complexSelfDualMeasure_mul`). The normalized absolute value of `ℂ` is
`|a|² = a conj a`, so its square root on `det A` is `|det A|`. The **Weil index** is

`γ(Q) = |det A| lim_{ε → 0⁺} ∫ ψ_ℂ (Q z) exp (-π ε |z|²) dz`

(`QuadraticForm.complexWeilIndex`), as for the real index `Real.weilIndex`. When `B_Q` is
nondegenerate the limit exists and the index is always `1`
(`QuadraticForm.complexWeilIndex_eq_one`). Weil's characterization holds: the transform of the
distribution `ψ_ℂ ∘ Q` for the positive kernel `ψ_ℂ (z · w)` is `γ(Q) |det A|⁻¹ ψ_ℂ (-Q (A⁻¹ w))`
(`QuadraticForm.integral_mul_fourierIntegral_eq_complexWeilIndex_mul`).

Any other nontrivial continuous character of `ℂ` is `z ↦ ψ_ℂ (c z)` for some `c ≠ 0`
(`TauCeti.existsUnique_eq_mulShift_complexTraceChar`), and `ψ_ℂ (c Q z)` is `ψ_ℂ ∘ (c Q)`, so other
characters are covered by scaling the form, as for the real index.

Both results come from the real ones. In the coordinates `Re z, Im z`, `ψ_ℂ ∘ Q` is `𝐞 ∘ R` for the
real quadratic form `R = 2 Re ∘ Q` in `2n` variables. Multiplication by `i` turns `R` into `-R`, so
`R` has signature `(n, n)` and real Weil index `1`. Its Gram matrix sends `y` to `2 conj (A y)`, so
its determinant has absolute value `(2 ^ n |det A|) ^ 2`. The dot products are related by
`2 Re (w · z) = (2 conj w) · z`, so the substitution `v = 2 conj w` turns the real Fourier transform
into the complex one.

## Main definitions

* `QuadraticForm.complexWeilIndex Q`: the Weil index `γ(Q)` of a complex quadratic form.

## Main results

* `QuadraticForm.tendsto_integral_complexTraceChar_mul`: the damped Gauss integrals of a
  nondegenerate form converge, to `|det A|⁻¹`.
* `QuadraticForm.complexWeilIndex_eq_one`: `γ(Q) = 1` for nondegenerate `B_Q`.
* `QuadraticForm.complexWeilIndex_of_isEmpty`: in dimension zero, `γ(Q) = 1`.
* `QuadraticForm.complexWeilIndex_eq_zero_of_not_nondegenerate`: for degenerate `B_Q`, `γ(Q)` is
  the junk value `0`.
* `QuadraticForm.complexWeilIndex_eq_of_equivalent`: equivalent forms have equal Weil index.
* `QuadraticForm.integral_mul_fourierIntegral_eq_complexWeilIndex_mul`: the Fourier transform of the
  distribution `ψ_ℂ ∘ Q` is `γ(Q) |det A|⁻¹ ψ_ℂ (-Q (A⁻¹ w))`.
* `QuadraticForm.eq_complexWeilIndex_of_forall_integral_mul_fourierIntegral_eq`: `γ(Q)` is the only
  scalar for which this holds.

## References

* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), 143–211,
  I.§14, Théorème 2, and II.§§24–28.
-/

public section

open Complex MeasureTheory Filter Topology Matrix QuadraticMap TauCeti
open scoped Real FourierTransform ENNReal

namespace QuadraticForm

variable {ι : Type*} [Fintype ι]

/-! ### The real form underlying a complex quadratic form -/

omit [Fintype ι] in
/-- `ψ_ℂ ∘ Q` is `𝐞` of the trace transfer in real coordinates. -/
private theorem fourierChar_realTraceTransfer (Q : QuadraticForm ℂ (ι → ℂ)) (z : ι → ℂ) :
    𝐞 (Q.realTraceTransfer (complexToRealPi ι z)) = complexTraceChar (Q z) := by
  rw [realTraceTransfer_complexToRealPi, complexTraceChar_apply]

/-- The sum of the squares of the real coordinates of `z` is `|z|²`. -/
private theorem sum_complexToRealPi_sq (z : ι → ℂ) :
    ∑ i, (complexToRealPi ι z i : ℂ) ^ 2 = ∑ i, (‖z i‖ : ℂ) ^ 2 := by
  have hnorm := congrArg (· ^ 2) (norm_complexToRealEuclidean ι z)
  simp only [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ofLp_complexToRealEuclidean] at hnorm
  exact_mod_cast hnorm

variable [DecidableEq ι]

/-- The trace transfer has signature `(n, n)`, so its real Weil index is `1`. -/
private theorem weilIndex_realTraceTransfer {Q : QuadraticForm ℂ (ι → ℂ)}
    (hQ : (polarBilin Q).Nondegenerate) : Real.weilIndex Q.realTraceTransfer = 1 := by
  rw [Real.weilIndex_eq_exp_sigPos_sub_sigNeg
    (nondegenerate_polarBilin_realTraceTransfer_iff.mpr hQ), sigNeg_realTraceTransfer]
  simp

/-! ### The Weil index -/

/-- The **Weil index** `γ(Q) = |det A| lim_{ε → 0⁺} ∫ ψ_ℂ (Q z) exp (-π ε |z|²) dz` of a quadratic
form `Q` on `ℂ^ι` for the standard character `ψ_ℂ (z) = exp (2πi Tr_{ℂ/ℝ} z)`, where `A` is the
Gram matrix of the full polar form of `Q`, `|z|² = ∑ i, ‖z i‖ ^ 2` and `dz` is the product of twice
the Lebesgue measures, which are the self-dual measures of `ψ_ℂ`. The factor `|det A|` is the
square root of the normalized absolute value `|det A| ^ 2` of `ℂ`.

The limit is taken with `limUnder`. It exists for every `Q` with nondegenerate polar form
(`QuadraticForm.tendsto_integral_complexTraceChar_mul`); for a degenerate polar form `det A = 0` and
the value is the junk value `0` (`QuadraticForm.complexWeilIndex_eq_zero_of_not_nondegenerate`). -/
noncomputable def complexWeilIndex (Q : QuadraticForm ℂ (ι → ℂ)) : ℂ :=
  (‖(LinearMap.BilinForm.toMatrix' (polarBilin Q)).det‖ : ℂ) *
    limUnder (𝓝[>] (0 : ℝ)) fun ε : ℝ ↦
      ∫ z : ι → ℂ, (complexTraceChar (Q z) : ℂ) * cexp (-(π * ε) * ∑ i, (‖z i‖ : ℂ) ^ 2)
        ∂Measure.pi fun _ ↦ (2 : ℝ≥0∞) • volume

/-- Unfolding `QuadraticForm.complexWeilIndex`. -/
theorem complexWeilIndex_def (Q : QuadraticForm ℂ (ι → ℂ)) :
    complexWeilIndex Q =
      (‖(LinearMap.BilinForm.toMatrix' (polarBilin Q)).det‖ : ℂ) *
        limUnder (𝓝[>] (0 : ℝ)) fun ε : ℝ ↦
          ∫ z : ι → ℂ, (complexTraceChar (Q z) : ℂ) * cexp (-(π * ε) * ∑ i, (‖z i‖ : ℂ) ^ 2)
            ∂Measure.pi fun _ ↦ (2 : ℝ≥0∞) • volume :=
  (rfl)

/-- **The damped Gauss integrals of a nondegenerate complex form converge**, to `|det A|⁻¹`. -/
theorem tendsto_integral_complexTraceChar_mul {Q : QuadraticForm ℂ (ι → ℂ)}
    (hQ : (polarBilin Q).Nondegenerate) :
    Tendsto (fun ε : ℝ ↦
        ∫ z : ι → ℂ, (complexTraceChar (Q z) : ℂ) * cexp (-(π * ε) * ∑ i, (‖z i‖ : ℂ) ^ 2)
          ∂Measure.pi fun _ ↦ (2 : ℝ≥0∞) • volume)
      (𝓝[>] 0)
      (𝓝 (‖(LinearMap.BilinForm.toMatrix' (polarBilin Q)).det‖ : ℂ)⁻¹) := by
  have h := (Real.tendsto_integral_fourierChar_mul
    (nondegenerate_polarBilin_realTraceTransfer_iff.mpr hQ)).const_mul ((2 : ℂ) ^ Fintype.card ι)
  rw [weilIndex_realTraceTransfer hQ, sqrt_abs_det_toMatrix'_realTraceTransfer] at h
  convert h using 2 with ε
  · rw [pi_two_smul_volume_complex, integral_smul_nnreal_measure,
      ← (volume_preserving_complexToRealPi (ι := ι)).integral_comp
        (complexToRealPi ι).toHomeomorph.measurableEmbedding]
    simp only [NNReal.smul_def, NNReal.coe_pow, NNReal.coe_ofNat, Complex.real_smul]
    push_cast
    congr 2 with z
    rw [fourierChar_realTraceTransfer, sum_complexToRealPi_sq]
  · push_cast
    field_simp

/-- **The complex Weil index is `1`** for every quadratic form on `ℂ^ι` with nondegenerate polar
form. -/
theorem complexWeilIndex_eq_one {Q : QuadraticForm ℂ (ι → ℂ)}
    (hQ : (polarBilin Q).Nondegenerate) : complexWeilIndex Q = 1 := by
  rw [complexWeilIndex_def, (tendsto_integral_complexTraceChar_mul hQ).limUnder_eq, mul_inv_cancel₀]
  exact_mod_cast norm_ne_zero_iff.mpr
    (LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero.mp hQ)

/-- In dimension zero the Weil index is `1`. -/
@[simp]
theorem complexWeilIndex_of_isEmpty [IsEmpty ι] (Q : QuadraticForm ℂ (ι → ℂ)) :
    complexWeilIndex Q = 1 :=
  complexWeilIndex_eq_one (LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero.mpr
    (by simp [det_isEmpty]))

/-- If the polar form of `Q` is degenerate, the Weil index is the junk value `0`, because the
factor `|det A|` vanishes. -/
theorem complexWeilIndex_eq_zero_of_not_nondegenerate {Q : QuadraticForm ℂ (ι → ℂ)}
    (hQ : ¬(polarBilin Q).Nondegenerate) : complexWeilIndex Q = 0 := by
  have hdet := not_not.mp (mt LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero.mpr hQ)
  simp [complexWeilIndex_def, hdet]

/-- Equivalent complex quadratic forms have equal Weil index. -/
theorem complexWeilIndex_eq_of_equivalent {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Q : QuadraticForm ℂ (ι → ℂ)} {Q' : QuadraticForm ℂ (κ → ℂ)} (h : Q.Equivalent Q') :
    complexWeilIndex Q = complexWeilIndex Q' := by
  have hnd := h.some.nondegenerate_polarBilin_iff
  by_cases hQ : (polarBilin Q).Nondegenerate
  · rw [complexWeilIndex_eq_one hQ, complexWeilIndex_eq_one (hnd.mp hQ)]
  · rw [complexWeilIndex_eq_zero_of_not_nondegenerate hQ,
      complexWeilIndex_eq_zero_of_not_nondegenerate (mt hnd.mpr hQ)]

/-! ### The Fourier transform -/

/-- **The Fourier transform of the distribution `ψ_ℂ ∘ Q`.** For a quadratic form `Q` on `ℂ^ι`
whose polar form has nondegenerate Gram matrix `A`, the product `dz` of twice the Lebesgue measures,
and a function `f` whose transform for the positive kernel, `f^ (z) = ∫ ψ_ℂ (z · w) f w dw`, is
integrable, `∫ ψ_ℂ (Q z) f^ (z) dz = γ(Q) |det A|⁻¹ ∫ ψ_ℂ (-Q (A⁻¹ w)) f w dw`. -/
theorem integral_mul_fourierIntegral_eq_complexWeilIndex_mul {Q : QuadraticForm ℂ (ι → ℂ)}
    (hQ : (polarBilin Q).Nondegenerate) {f : (ι → ℂ) → ℂ}
    (hf : Integrable (VectorFourier.fourierIntegral complexTraceChar⁻¹
      (Measure.pi fun _ ↦ (2 : ℝ≥0∞) • volume) (dotProductBilin ℂ ℂ) f)
      (Measure.pi fun _ ↦ (2 : ℝ≥0∞) • volume)) :
    ∫ z, (complexTraceChar (Q z) : ℂ) * VectorFourier.fourierIntegral complexTraceChar⁻¹
        (Measure.pi fun _ ↦ (2 : ℝ≥0∞) • volume) (dotProductBilin ℂ ℂ) f z
        ∂(Measure.pi fun _ ↦ (2 : ℝ≥0∞) • volume) =
      complexWeilIndex Q *
        (‖(LinearMap.BilinForm.toMatrix' (polarBilin Q)).det‖ : ℂ)⁻¹ *
        ∫ w, (complexTraceChar
          (-Q ((LinearMap.BilinForm.toMatrix' (polarBilin Q))⁻¹ *ᵥ w)) : ℂ) * f w
          ∂(Measure.pi fun _ ↦ (2 : ℝ≥0∞) • volume) := by
  set μ : Measure (ι → ℂ) := Measure.pi fun _ ↦ (2 : ℝ≥0∞) • volume
  set A := LinearMap.BilinForm.toMatrix' (polarBilin Q)
  set B := LinearMap.BilinForm.toMatrix' (polarBilin Q.realTraceTransfer)
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr
    (LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero.mp hQ)
  have hB : IsUnit B.det := isUnit_iff_ne_zero.mpr
    (LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero.mp
      (nondegenerate_polarBilin_realTraceTransfer_iff.mpr hQ))
  -- The function `h (2 conj w) = f w` on `ℝ^(2n)`, whose real transform is `2 ^ n f^`.
  let h : (ι ⊕ ι → ℝ) → ℂ := fun v ↦ f (star ((complexToRealPi ι).symm ((2 : ℝ)⁻¹ • v)))
  have hh (w : ι → ℂ) : h ((2 : ℝ) • complexToRealPi ι (star w)) = f w := by
    simp only [h, inv_smul_smul₀ (two_ne_zero' ℝ), ContinuousLinearEquiv.symm_apply_apply,
      star_star]
  have hF := fourierIntegral_complexToRealPi h
  simp only [hh] at hF
  have hinv (w : ι → ℂ) : B⁻¹ *ᵥ ((2 : ℝ) • complexToRealPi ι (star w)) =
      complexToRealPi ι (A⁻¹ *ᵥ w) := by
    have := toMatrix'_realTraceTransfer_mulVec Q (A⁻¹ *ᵥ w)
    rw [mulVec_nonsing_inv_mulVec hA] at this
    rw [← this, nonsing_inv_mulVec_mulVec hB]
  have hμ : μ = (2 : NNReal) ^ Fintype.card ι • volume := pi_two_smul_volume_complex
  have hvol {G : (ι → ℂ) → ℂ} (hG : Integrable G μ) : Integrable G := by
    rw [hμ, ENNReal.smul_def] at hG
    exact (integrable_smul_measure (by simp) ENNReal.coe_ne_top).mp hG
  have he := (complexToRealPi ι).toHomeomorph.measurableEmbedding
  have key := Real.integral_mul_fourierIntegral_eq_weilIndex_mul
    (nondegenerate_polarBilin_realTraceTransfer_iff.mpr hQ) (f := h) (by
      rw [← (volume_preserving_complexToRealPi (ι := ι)).integrable_comp_emb he]
      refine Integrable.congr ?_ (Eventually.of_forall fun z ↦ (hF z).symm)
      exact (hvol hf).smul ((2 : ℝ) ^ Fintype.card ι))
  rw [weilIndex_realTraceTransfer hQ, sqrt_abs_det_toMatrix'_realTraceTransfer,
    ← (volume_preserving_complexToRealPi (ι := ι)).integral_comp he,
    integral_eq_two_pow_smul_integral_complexToRealPi_star] at key
  simp only [hF, hh, B, hinv, AddChar.map_neg_eq_inv,
    fourierChar_realTraceTransfer] at key
  have hint (G : (ι → ℂ) → ℂ) : ∫ z, G z ∂μ = (2 : ℂ) ^ Fintype.card ι * ∫ z, G z := by
    rw [hμ, integral_smul_nnreal_measure]
    simp [NNReal.smul_def]
  -- `key` is the claim multiplied by `2 ^ n`, up to `|det B|^{1/2} = 2 ^ n |det A|`.
  simp only [Complex.real_smul, mul_left_comm _ (((2 : ℝ) ^ Fintype.card ι : ℝ) : ℂ),
    integral_const_mul] at key
  rw [complexWeilIndex_eq_one hQ, hint]
  simp only [AddChar.map_neg_eq_inv, ofReal_pow, ofReal_ofNat, ofReal_mul, Circle.coe_inv] at key ⊢
  rw [key, one_mul, one_mul, mul_inv, mul_assoc,
    mul_inv_cancel_left₀ (pow_ne_zero _ (two_ne_zero' ℂ))]

/-! ### Uniqueness of the scalar -/

omit [DecidableEq ι] in
/-- The Fourier transform on `ℂ^n` of the Gaussian `exp (-π ε |w|²)` is integrable. -/
private theorem integrable_fourierIntegral_gaussian {ε : ℝ} (hε : 0 < ε) :
    Integrable (VectorFourier.fourierIntegral complexTraceChar⁻¹
      (Measure.pi fun _ : ι ↦ (2 : ℝ≥0∞) • volume) (dotProductBilin ℂ ℂ)
      fun w ↦ cexp (-(π * ε) * ∑ i, (‖w i‖ : ℂ) ^ 2))
      (Measure.pi fun _ ↦ (2 : ℝ≥0∞) • volume) := by
  -- In real coordinates the transform is that of `h`, which is again a Gaussian.
  let b : ℂ := (π * ε / 4 : ℝ)
  have hb : 0 < b.re := by simp only [b, ofReal_re]; positivity
  have hb' : 0 < (π ^ 2 / b).re := by
    have : π ^ 2 / b = ((π ^ 2 / (π * ε / 4) : ℝ) : ℂ) := by simp [b]
    rw [this, ofReal_re]; positivity
  let h : (ι ⊕ ι → ℝ) → ℂ := fun v ↦ cexp (-b * ∑ i, (v i : ℂ) ^ 2)
  have hh (w : ι → ℂ) : h ((2 : ℝ) • complexToRealPi ι (star w)) =
      cexp (-(π * ε) * ∑ i, (‖w i‖ : ℂ) ^ 2) := by
    have := sum_complexToRealPi_sq (star w)
    simp only [Pi.star_apply, norm_star] at this
    simp only [h, b, Pi.smul_apply, smul_eq_mul, ofReal_mul, mul_pow, ← Finset.mul_sum, this]
    congr 1
    push_cast
    ring
  have hreal (u : ι ⊕ ι → ℝ) :
      VectorFourier.fourierIntegral 𝐞⁻¹ volume (dotProductBilin ℝ ℝ) h u =
        (π / b) ^ (Fintype.card (ι ⊕ ι) / 2 : ℂ) * cexp (-(π ^ 2 / b) * ∑ i, (u i : ℂ) ^ 2) := by
    have := GaussianFourier.integral_cexp_neg_mul_sum_add hb fun i ↦ 2 * π * I * u i
    rw [VectorFourier.fourierIntegral]
    convert this using 2 with v
    · ext v
      simp only [h, dotProductBilin_apply_apply, AddChar.inv_apply, neg_neg, Circle.smul_def,
        Real.fourierChar_apply, smul_eq_mul, ← Complex.exp_add, dotProduct]
      congr 1
      push_cast
      rw [Finset.mul_sum, Finset.sum_mul, add_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    · congr 1
      simp only [mul_pow, I_sq, ← Finset.mul_sum]
      ring
  have hF := fourierIntegral_complexToRealPi h
  simp only [hh, hreal] at hF
  have hG := (volume_preserving_complexToRealPi (ι := ι)).integrable_comp_of_integrable
    ((GaussianFourier.integrable_cexp_neg_mul_sum_add (ι := ι ⊕ ι) hb' 0).const_mul
      ((π / b) ^ (Fintype.card (ι ⊕ ι) / 2 : ℂ)))
  suffices hvol : Integrable (VectorFourier.fourierIntegral complexTraceChar⁻¹
      (Measure.pi fun _ : ι ↦ (2 : ℝ≥0∞) • volume) (dotProductBilin ℂ ℂ)
      fun w ↦ cexp (-(π * ε) * ∑ i, (‖w i‖ : ℂ) ^ 2)) by
    convert hvol.smul_measure_nnreal (c := 2 ^ Fintype.card ι) using 1
    exact pi_two_smul_volume_complex
  refine (hG.smul ((2 : ℝ) ^ Fintype.card ι)⁻¹).congr (Eventually.of_forall fun z ↦ ?_)
  simp only [Pi.smul_apply, Function.comp_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    add_zero, hF]
  exact inv_smul_smul₀ (by positivity) _

/-- **The Fourier transform identity characterizes the Weil index.** If the polar form of `Q` is
nondegenerate and `c` satisfies the identity of
`QuadraticForm.integral_mul_fourierIntegral_eq_complexWeilIndex_mul` for every `f` with integrable
transform, then `c = γ(Q)`. -/
theorem eq_complexWeilIndex_of_forall_integral_mul_fourierIntegral_eq
    {Q : QuadraticForm ℂ (ι → ℂ)} (hQ : (polarBilin Q).Nondegenerate) {c : ℂ}
    (hc : ∀ f : (ι → ℂ) → ℂ,
      Integrable (VectorFourier.fourierIntegral complexTraceChar⁻¹
        (Measure.pi fun _ ↦ (2 : ℝ≥0∞) • volume) (dotProductBilin ℂ ℂ) f)
        (Measure.pi fun _ ↦ (2 : ℝ≥0∞) • volume) →
      ∫ z, (complexTraceChar (Q z) : ℂ) * VectorFourier.fourierIntegral complexTraceChar⁻¹
          (Measure.pi fun _ ↦ (2 : ℝ≥0∞) • volume) (dotProductBilin ℂ ℂ) f z
          ∂(Measure.pi fun _ ↦ (2 : ℝ≥0∞) • volume) =
        c * (‖(LinearMap.BilinForm.toMatrix' (polarBilin Q)).det‖ : ℂ)⁻¹ *
          ∫ w, (complexTraceChar
            (-Q ((LinearMap.BilinForm.toMatrix' (polarBilin Q))⁻¹ *ᵥ w)) : ℂ) * f w
            ∂(Measure.pi fun _ ↦ (2 : ℝ≥0∞) • volume)) :
    c = complexWeilIndex Q := by
  set A := LinearMap.BilinForm.toMatrix' (polarBilin Q)
  have hA : A.det ≠ 0 := LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero.mp hQ
  -- For a Gaussian `f` the right-hand integral is a damped Gauss integral of `-Q ∘ A⁻¹`, whose
  -- limit is nonzero.
  let e : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) := A⁻¹.toLinearEquiv (Pi.basisFun ℂ ι)
    (isUnit_nonsing_inv_det A (isUnit_iff_ne_zero.mpr hA))
  have he (w : ι → ℂ) : e w = A⁻¹ *ᵥ w := by simp [e, toLinearEquiv, toLin_eq_toLin']
  have hneg : (polarBilin (-Q)).Nondegenerate := by
    rwa [nondegenerate_polar_iff, nondegenerate_neg, ← nondegenerate_polar_iff]
  have hQ' := (isometryEquivOfCompLinearEquiv (-Q) e).nondegenerate_polarBilin_iff.mp hneg
  have hlim := tendsto_integral_complexTraceChar_mul hQ'
  obtain ⟨ε, hne, hε⟩ := ((hlim.eventually_ne (inv_ne_zero (ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr (LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero.mp
      hQ'))))).and self_mem_nhdsWithin).exists
  simp only [QuadraticMap.comp_apply, LinearEquiv.coe_toLinearMap, he, neg_apply] at hne
  have hf := integrable_fourierIntegral_gaussian (ι := ι) hε
  have h := (hc _ hf).symm.trans (integral_mul_fourierIntegral_eq_complexWeilIndex_mul hQ hf)
  exact mul_right_cancel₀ (inv_ne_zero (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hA)))
    (mul_right_cancel₀ hne h)

end QuadraticForm
