/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import TauCeti.Analysis.Fourier.Archimedean.SelfDual
import TauCeti.Analysis.Complex.Euclidean.Matrix
import TauCeti.Analysis.Fourier.WeilIndex.Distribution
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.QuadraticForm.Isometry
import TauCeti.LinearAlgebra.QuadraticForm.Matrix
import TauCeti.LinearAlgebra.QuadraticForm.Signature
import TauCeti.LinearAlgebra.QuadraticForm.Transfer.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The Weil index of a complex quadratic form

Let `Q` be a quadratic form on `ℂ^ι` whose full polar form `B_Q` has Gram matrix `A`. Take the
standard character `ψ_ℂ (z) = exp (2πi Tr_{ℂ/ℝ} z)` of `ℂ` (`TauCeti.complexTraceChar`) and the
product `dz` of its self-dual measures, which are twice Lebesgue measure on `ℂ`
(`LinearMap.BilinForm.complexSelfDualMeasure_mul`). The normalized absolute value of `ℂ` is
`|a|² = a conj a`, so its square root on `det A` is `|det A|`. The **Weil index** is

`γ(Q) = |det A| lim_{ε → 0⁺} ∫ ψ_ℂ (Q z) exp (-π ε |z|²) dz`

(`Complex.weilIndex`), as for the real index `Real.weilIndex`. When `B_Q` is nondegenerate the limit
exists and the index is always `1` (`Complex.weilIndex_eq_one`). Weil's characterization holds: the
transform of the distribution `ψ_ℂ ∘ Q` for the positive kernel `ψ_ℂ (z · w)` is
`γ(Q) |det A|⁻¹ ψ_ℂ (-Q (A⁻¹ w))` (`Complex.integral_mul_fourierIntegral_eq_weilIndex_mul`).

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

* `Complex.weilIndex Q`: the Weil index `γ(Q)` of a complex quadratic form.

## Main results

* `Complex.tendsto_integral_complexTraceChar_mul`: the damped Gauss integrals of a nondegenerate
  form converge, to `|det A|⁻¹`.
* `Complex.weilIndex_eq_one`: `γ(Q) = 1` for nondegenerate `B_Q`.
* `Complex.weilIndex_of_isEmpty`: in dimension zero, `γ(Q) = 1`.
* `Complex.weilIndex_eq_zero_of_not_nondegenerate`: for degenerate `B_Q`, `γ(Q)` is the junk value
  `0`.
* `Complex.weilIndex_eq_of_equivalent`: equivalent forms have equal Weil index.
* `Complex.integral_mul_fourierIntegral_eq_weilIndex_mul`: the Fourier transform of the distribution
  `ψ_ℂ ∘ Q` is `γ(Q) |det A|⁻¹ ψ_ℂ (-Q (A⁻¹ w))`.

## References

* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), 143–211,
  I.§14, Théorème 2, and II.§§24–28.
-/

public section

open MeasureTheory Filter Topology Matrix TauCeti
open scoped Real FourierTransform ENNReal

namespace Complex

variable {ι : Type*} [Fintype ι]

/-! ### The real form underlying a complex quadratic form -/

/-- The real quadratic form `Tr_{ℂ/ℝ} ∘ Q = 2 Re ∘ Q` in real and imaginary coordinates. -/
private noncomputable def traceForm (Q : QuadraticForm ℂ (ι → ℂ)) :
    QuadraticForm ℝ (ι ⊕ ι → ℝ) :=
  (Q.traceTransfer ℝ).comp (complexToRealPi ι).symm.toLinearMap

omit [Fintype ι] in
/-- The trace form at the coordinates of `z` is `2 Re (Q z)`. -/
private theorem traceForm_complexToRealPi (Q : QuadraticForm ℂ (ι → ℂ)) (z : ι → ℂ) :
    traceForm Q (complexToRealPi ι z) = 2 * (Q z).re := by
  simp [traceForm, Algebra.trace_complex_apply]

omit [Fintype ι] in
/-- `ψ_ℂ ∘ Q` is `𝐞` of the trace form. -/
private theorem fourierChar_traceForm (Q : QuadraticForm ℂ (ι → ℂ)) (z : ι → ℂ) :
    𝐞 (traceForm Q (complexToRealPi ι z)) = complexTraceChar (Q z) := by
  rw [traceForm_complexToRealPi, complexTraceChar_apply]

/-- The dot product in real coordinates is the real part of the Hermitian pairing. -/
private theorem complexToRealPi_dotProduct (z w : ι → ℂ) :
    complexToRealPi ι z ⬝ᵥ complexToRealPi ι w = (star z ⬝ᵥ w).re := by
  simp [dotProduct, Fintype.sum_sum_type, Complex.mul_re, Finset.sum_add_distrib]

omit [Fintype ι] in
/-- Multiplication by `i` negates the trace form, so its two indices of inertia agree. -/
private theorem sigNeg_traceForm (Q : QuadraticForm ℂ (ι → ℂ)) :
    sigNeg (traceForm Q) = sigPos (traceForm Q) := by
  let m : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) := LinearEquiv.smulOfNeZero ℂ (ι → ℂ) I I_ne_zero
  let e := (complexToRealPi ι).toLinearEquiv
  refine QuadraticForm.sigNeg_eq_sigPos_of_comp_eq_neg _
    ((e.symm.trans (m.restrictScalars ℝ)).trans e) fun v ↦ ?_
  obtain ⟨z, rfl⟩ := e.surjective v
  have h1 : ((e.symm.trans (m.restrictScalars ℝ)).trans e) (e z) =
      complexToRealPi ι (I • z) := by simp [e, m]
  have h2 : e z = complexToRealPi ι z := by simp [e]
  rw [h1, h2, traceForm_complexToRealPi, traceForm_complexToRealPi, QuadraticMap.map_smul]
  simp

variable [DecidableEq ι]

/-- The Gram matrix `B` of the polar form of the trace form satisfies `B (y) = 2 conj (A y)`, for
`A` the Gram matrix of the polar form of `Q`. -/
private theorem toMatrix'_traceForm_mulVec (Q : QuadraticForm ℂ (ι → ℂ)) (y : ι → ℂ) :
    LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin (traceForm Q)) *ᵥ complexToRealPi ι y =
      (2 : ℝ) • complexToRealPi ι
        (star (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q) *ᵥ y)) := by
  refine dotProduct_eq _ _ fun x ↦ ?_
  obtain ⟨z, rfl⟩ := (complexToRealPi ι).surjective x
  rw [dotProduct_comm, ← QuadraticMap.polar_eq_dotProduct_toMatrix'_mulVec, smul_dotProduct,
    complexToRealPi_dotProduct, star_star, dotProduct_comm _ z,
    ← QuadraticMap.polar_eq_dotProduct_toMatrix'_mulVec]
  simp only [QuadraticMap.polar, ← map_add, traceForm_complexToRealPi, sub_re, smul_eq_mul]
  ring

/-- The Gram matrix of the trace form is twice the realification of that of `Q`, with the signs of
the imaginary rows reversed. -/
private theorem toMatrix'_traceForm (Q : QuadraticForm ℂ (ι → ℂ)) :
    LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin (traceForm Q)) =
      (2 : ℝ) • (fromBlocks 1 0 0 (-1) *
        (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).realify) := by
  refine Matrix.mulVec_injective (funext fun x ↦ ?_)
  obtain ⟨y, rfl⟩ := (complexToRealPi ι).surjective x
  rw [toMatrix'_traceForm_mulVec, smul_mulVec, ← mulVec_mulVec, ← complexToRealPi_mulVec,
    fromBlocks_mulVec]
  congr 1
  ext (i | i) <;> simp [neg_mulVec]

/-- `|det B|^{1/2} = 2 ^ n |det A|` for the Gram matrices `B` of the trace form and `A` of `Q`. -/
private theorem sqrt_abs_det_traceForm (Q : QuadraticForm ℂ (ι → ℂ)) :
    √|(LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin (traceForm Q))).det| =
      2 ^ Fintype.card ι * ‖(LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det‖ := by
  have hJ : |(fromBlocks 1 0 0 (-1) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).det| = 1 := by
    simp [det_fromBlocks_zero₂₁, det_neg]
  rw [toMatrix'_traceForm, det_smul, det_mul, det_realify, abs_mul, abs_mul, hJ, one_mul,
    Fintype.card_sum]
  rw [show |(2 : ℝ) ^ (Fintype.card ι + Fintype.card ι)| *
      |RCLike.normSq (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det| =
      (2 ^ Fintype.card ι *
        ‖(LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det‖) ^ 2 by
    rw [RCLike.normSq_eq_def', abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    ring]
  exact Real.sqrt_sq (by positivity)

omit [Fintype ι] [DecidableEq ι] in
/-- The trace form of a nondegenerate form is nondegenerate. -/
private theorem nondegenerate_traceForm [Finite ι] {Q : QuadraticForm ℂ (ι → ℂ)}
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) :
    (QuadraticMap.polarBilin (traceForm Q)).Nondegenerate := by
  classical
  have := Fintype.ofFinite ι
  refine LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero.mpr fun h ↦ ?_
  have h' := sqrt_abs_det_traceForm Q
  rw [h, abs_zero, Real.sqrt_zero, eq_comm, mul_eq_zero, norm_eq_zero] at h'
  exact h'.elim (by positivity) (LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero.mp hQ)

/-- The trace form has signature `(n, n)`, so its real Weil index is `1`. -/
private theorem weilIndex_traceForm {Q : QuadraticForm ℂ (ι → ℂ)}
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) : Real.weilIndex (traceForm Q) = 1 := by
  rw [Real.weilIndex_eq_exp_sigPos_sub_sigNeg (nondegenerate_traceForm hQ), sigNeg_traceForm]
  simp

/-! ### The Weil index -/

/-- The **Weil index** `γ(Q) = |det A| lim_{ε → 0⁺} ∫ ψ_ℂ (Q z) exp (-π ε |z|²) dz` of a quadratic
form `Q` on `ℂ^ι` for the standard character `ψ_ℂ (z) = exp (2πi Tr_{ℂ/ℝ} z)`, where `A` is the
Gram matrix of the full polar form of `Q`, `|z|² = ∑ i, ‖z i‖ ^ 2` and `dz` is the product of twice
the Lebesgue measures, which are the self-dual measures of `ψ_ℂ`. The factor `|det A|` is the
square root of the normalized absolute value `|det A| ^ 2` of `ℂ`.

The limit is taken with `limUnder`. It exists for every `Q` with nondegenerate polar form
(`Complex.tendsto_integral_complexTraceChar_mul`); for a degenerate polar form `det A = 0` and the
value is the junk value `0` (`Complex.weilIndex_eq_zero_of_not_nondegenerate`). -/
noncomputable def weilIndex (Q : QuadraticForm ℂ (ι → ℂ)) : ℂ :=
  (‖(LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det‖ : ℂ) *
    limUnder (𝓝[>] (0 : ℝ)) fun ε : ℝ ↦
      ∫ z : ι → ℂ, (complexTraceChar (Q z) : ℂ) * cexp (-(π * ε) * ∑ i, (‖z i‖ : ℂ) ^ 2)
        ∂Measure.pi fun _ ↦ (2 : ℝ≥0∞) • volume

/-- Unfolding `Complex.weilIndex`. -/
theorem weilIndex_def (Q : QuadraticForm ℂ (ι → ℂ)) :
    weilIndex Q =
      (‖(LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det‖ : ℂ) *
        limUnder (𝓝[>] (0 : ℝ)) fun ε : ℝ ↦
          ∫ z : ι → ℂ, (complexTraceChar (Q z) : ℂ) * cexp (-(π * ε) * ∑ i, (‖z i‖ : ℂ) ^ 2)
            ∂Measure.pi fun _ ↦ (2 : ℝ≥0∞) • volume :=
  (rfl)

omit [DecidableEq ι] in
/-- The product of twice the Lebesgue measures is `2 ^ n` times Lebesgue measure on `ℂ^n`. -/
private theorem pi_two_smul_volume :
    (Measure.pi fun _ : ι ↦ (2 : ℝ≥0∞) • (volume : Measure ℂ)) =
      (2 : NNReal) ^ Fintype.card ι • (volume : Measure (ι → ℂ)) := by
  have h : (fun _ : ι ↦ (2 : ℝ≥0∞) • (volume : Measure ℂ)) = fun _ ↦ (2 : NNReal) • volume := by
    ext; simp [ENNReal.smul_def]
  rw [h, Measure.pi_smul, Finset.prod_const, Finset.card_univ, volume_pi]

/-- **The damped Gauss integrals of a nondegenerate complex form converge**, to `|det A|⁻¹`. -/
theorem tendsto_integral_complexTraceChar_mul {Q : QuadraticForm ℂ (ι → ℂ)}
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) :
    Tendsto (fun ε : ℝ ↦
        ∫ z : ι → ℂ, (complexTraceChar (Q z) : ℂ) * cexp (-(π * ε) * ∑ i, (‖z i‖ : ℂ) ^ 2)
          ∂Measure.pi fun _ ↦ (2 : ℝ≥0∞) • volume)
      (𝓝[>] 0)
      (𝓝 (‖(LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det‖ : ℂ)⁻¹) := by
  have h := (Real.tendsto_integral_fourierChar_mul (nondegenerate_traceForm hQ)).const_mul
    ((2 : ℂ) ^ Fintype.card ι)
  rw [weilIndex_traceForm hQ, sqrt_abs_det_traceForm] at h
  convert h using 2 with ε
  · rw [pi_two_smul_volume, integral_smul_nnreal_measure,
      ← (volume_preserving_complexToRealPi (ι := ι)).integral_comp
        (complexToRealPi ι).toHomeomorph.measurableEmbedding]
    simp only [NNReal.smul_def, NNReal.coe_pow, NNReal.coe_ofNat, Complex.real_smul]
    push_cast
    congr 2 with z
    rw [fourierChar_traceForm]
    congr 3
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← ofReal_pow, ← normSq_eq_norm_sq, normSq_apply]
    simp [sq]
  · push_cast
    field_simp

/-- **The complex Weil index is `1`** for every quadratic form on `ℂ^ι` with nondegenerate polar
form. -/
theorem weilIndex_eq_one {Q : QuadraticForm ℂ (ι → ℂ)}
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) : weilIndex Q = 1 := by
  rw [weilIndex_def, (tendsto_integral_complexTraceChar_mul hQ).limUnder_eq, mul_inv_cancel₀]
  exact_mod_cast norm_ne_zero_iff.mpr
    (LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero.mp hQ)

/-- In dimension zero the Weil index is `1`. -/
@[simp]
theorem weilIndex_of_isEmpty [IsEmpty ι] (Q : QuadraticForm ℂ (ι → ℂ)) : weilIndex Q = 1 :=
  weilIndex_eq_one (LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero.mpr
    (by simp [det_isEmpty]))

/-- If the polar form of `Q` is degenerate, the Weil index is the junk value `0`, because the
factor `|det A|` vanishes. -/
theorem weilIndex_eq_zero_of_not_nondegenerate {Q : QuadraticForm ℂ (ι → ℂ)}
    (hQ : ¬(QuadraticMap.polarBilin Q).Nondegenerate) : weilIndex Q = 0 := by
  have hdet := not_not.mp (mt LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero.mpr hQ)
  simp [weilIndex_def, hdet]

/-- Equivalent complex quadratic forms have equal Weil index. -/
theorem weilIndex_eq_of_equivalent {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Q : QuadraticForm ℂ (ι → ℂ)} {Q' : QuadraticForm ℂ (κ → ℂ)} (h : Q.Equivalent Q') :
    weilIndex Q = weilIndex Q' := by
  have hnd := h.some.nondegenerate_polarBilin_iff
  by_cases hQ : (QuadraticMap.polarBilin Q).Nondegenerate
  · rw [weilIndex_eq_one hQ, weilIndex_eq_one (hnd.mp hQ)]
  · rw [weilIndex_eq_zero_of_not_nondegenerate hQ,
      weilIndex_eq_zero_of_not_nondegenerate (mt hnd.mpr hQ)]

/-! ### The Fourier transform -/

omit [DecidableEq ι] in
/-- Integration over `ℝ^(2n)` in the coordinates `v = 2 conj w` of `ℂ^n`. -/
private theorem integral_comp_two_smul_star {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (ι ⊕ ι → ℝ) → E) :
    ∫ v, g v = (2 : ℝ) ^ Fintype.card ι •
      ∫ w : ι → ℂ, g ((2 : ℝ) • complexToRealPi ι (star w))
        ∂Measure.pi fun _ ↦ (2 : ℝ≥0∞) • volume := by
  have hstar : MeasurePreserving (star : (ι → ℂ) → ι → ℂ) := by
    have hconj : (star : (ι → ℂ) → ι → ℂ) = fun w i ↦ conjLIE (w i) := by
      ext w i
      simp
    rw [hconj]
    exact volume_preserving_pi fun _ ↦ conjLIE.measurePreserving
  have h1 := Measure.integral_comp_smul (volume : Measure (ι ⊕ ι → ℝ)) g 2
  rw [← (volume_preserving_complexToRealPi (ι := ι)).integral_comp
      (complexToRealPi ι).toHomeomorph.measurableEmbedding,
    ← hstar.integral_comp (MeasurableEquiv.ofInvolutive star star_involutive
      continuous_star.measurable).measurableEmbedding] at h1
  rw [pi_two_smul_volume, integral_smul_nnreal_measure, h1]
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, NNReal.smul_def, smul_smul,
    NNReal.coe_pow, NNReal.coe_ofNat]
  rw [abs_of_pos (by positivity), pow_add, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_smul]

omit [DecidableEq ι] in
/-- If `h (2 conj w) = f w`, then the real Fourier transform of `h` is `2 ^ n` times the complex one
of `f`. -/
private theorem fourierIntegral_complexToRealPi {f : (ι → ℂ) → ℂ} {h : (ι ⊕ ι → ℝ) → ℂ}
    (hh : ∀ w, h ((2 : ℝ) • complexToRealPi ι (star w)) = f w) (z : ι → ℂ) :
    VectorFourier.fourierIntegral 𝐞⁻¹ volume (dotProductBilin ℝ ℝ) h (complexToRealPi ι z) =
      (2 : ℝ) ^ Fintype.card ι • VectorFourier.fourierIntegral complexTraceChar⁻¹
        (Measure.pi fun _ ↦ (2 : ℝ≥0∞) • volume) (dotProductBilin ℂ ℂ) f z := by
  rw [VectorFourier.fourierIntegral, integral_comp_two_smul_star, VectorFourier.fourierIntegral]
  congr 2 with w
  rw [hh]
  congr 1
  simp only [dotProductBilin_apply_apply, smul_dotProduct, complexToRealPi_dotProduct, star_star,
    AddChar.inv_apply, neg_neg, complexTraceChar_apply, smul_eq_mul]

/-- **The Fourier transform of the distribution `ψ_ℂ ∘ Q`.** For a quadratic form `Q` on `ℂ^ι`
whose polar form has nondegenerate Gram matrix `A`, the product `dz` of twice the Lebesgue measures,
and a function `f` whose transform for the positive kernel, `f^ (z) = ∫ ψ_ℂ (z · w) f w dw`, is
integrable, `∫ ψ_ℂ (Q z) f^ (z) dz = γ(Q) |det A|⁻¹ ∫ ψ_ℂ (-Q (A⁻¹ w)) f w dw`. -/
theorem integral_mul_fourierIntegral_eq_weilIndex_mul {Q : QuadraticForm ℂ (ι → ℂ)}
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) {f : (ι → ℂ) → ℂ}
    (hf : Integrable (VectorFourier.fourierIntegral complexTraceChar⁻¹
      (Measure.pi fun _ ↦ (2 : ℝ≥0∞) • volume) (dotProductBilin ℂ ℂ) f)
      (Measure.pi fun _ ↦ (2 : ℝ≥0∞) • volume)) :
    ∫ z, (complexTraceChar (Q z) : ℂ) * VectorFourier.fourierIntegral complexTraceChar⁻¹
        (Measure.pi fun _ ↦ (2 : ℝ≥0∞) • volume) (dotProductBilin ℂ ℂ) f z
        ∂(Measure.pi fun _ ↦ (2 : ℝ≥0∞) • volume) =
      weilIndex Q *
        (‖(LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det‖ : ℂ)⁻¹ *
        ∫ w, (complexTraceChar
          (-Q ((LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q))⁻¹ *ᵥ w)) : ℂ) * f w
          ∂(Measure.pi fun _ ↦ (2 : ℝ≥0∞) • volume) := by
  set μ : Measure (ι → ℂ) := Measure.pi fun _ ↦ (2 : ℝ≥0∞) • volume
  set A := LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)
  set B := LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin (traceForm Q))
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr
    (LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero.mp hQ)
  have hB : IsUnit B.det := isUnit_iff_ne_zero.mpr
    (LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero.mp (nondegenerate_traceForm hQ))
  -- The function `h (2 conj w) = f w` on `ℝ^(2n)`, whose real transform is `2 ^ n f^`.
  let h : (ι ⊕ ι → ℝ) → ℂ := fun v ↦ f (star ((complexToRealPi ι).symm ((2 : ℝ)⁻¹ • v)))
  have hh (w : ι → ℂ) : h ((2 : ℝ) • complexToRealPi ι (star w)) = f w := by
    simp only [h, smul_smul, inv_mul_cancel₀ (two_ne_zero' ℝ), one_smul,
      ContinuousLinearEquiv.symm_apply_apply, star_star]
  have hF := fourierIntegral_complexToRealPi hh
  have hinv (w : ι → ℂ) : B⁻¹ *ᵥ ((2 : ℝ) • complexToRealPi ι (star w)) =
      complexToRealPi ι (A⁻¹ *ᵥ w) := by
    have := toMatrix'_traceForm_mulVec Q (A⁻¹ *ᵥ w)
    rw [mulVec_mulVec, mul_nonsing_inv _ hA, one_mulVec] at this
    rw [← this, mulVec_mulVec, nonsing_inv_mul _ hB, one_mulVec]
  have hμ : μ = (2 : NNReal) ^ Fintype.card ι • volume := pi_two_smul_volume
  have hvol {G : (ι → ℂ) → ℂ} (hG : Integrable G μ) : Integrable G := by
    rw [hμ, ENNReal.smul_def] at hG
    exact (integrable_smul_measure (by simp) ENNReal.coe_ne_top).mp hG
  have he := (complexToRealPi ι).toHomeomorph.measurableEmbedding
  have key := Real.integral_mul_fourierIntegral_eq_weilIndex_mul (nondegenerate_traceForm hQ)
    (f := h) (by
      rw [← (volume_preserving_complexToRealPi (ι := ι)).integrable_comp_emb he]
      refine Integrable.congr ?_ (Eventually.of_forall fun z ↦ (hF z).symm)
      exact (hvol hf).smul ((2 : ℝ) ^ Fintype.card ι))
  rw [weilIndex_traceForm hQ, sqrt_abs_det_traceForm,
    ← (volume_preserving_complexToRealPi (ι := ι)).integral_comp he,
    integral_comp_two_smul_star] at key
  simp only [hF, hh, B, hinv, AddChar.map_neg_eq_inv,
    fourierChar_traceForm] at key
  have hint (G : (ι → ℂ) → ℂ) : ∫ z, G z ∂μ = (2 : ℂ) ^ Fintype.card ι * ∫ z, G z := by
    rw [hμ, integral_smul_nnreal_measure]
    simp [NNReal.smul_def]
  -- `key` is the claim multiplied by `2 ^ n`, up to `|det B|^{1/2} = 2 ^ n |det A|`.
  simp only [Complex.real_smul, mul_left_comm _ (((2 : ℝ) ^ Fintype.card ι : ℝ) : ℂ),
    integral_const_mul] at key
  rw [weilIndex_eq_one hQ, hint]
  simp only [AddChar.map_neg_eq_inv, ofReal_pow, ofReal_ofNat, ofReal_mul, Circle.coe_inv] at key ⊢
  rw [key, one_mul, one_mul, mul_inv, mul_assoc,
    mul_inv_cancel_left₀ (pow_ne_zero _ (two_ne_zero' ℂ))]

end Complex
