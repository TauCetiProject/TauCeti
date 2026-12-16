/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlternatingForm.Complex
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Complex
public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Measure
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Green
import TauCeti.Geometry.Manifold.Riemannian.FormMetric

/-!
# The codifferential is the formal adjoint of `d` for the Hermitian pairing

On an oriented boundaryless Riemannian manifold `M` of dimension `m = k + 1 + l`, the
codifferential `d*` of real-valued forms is the formal adjoint of the exterior derivative for the
`L²` pairing against the Riemannian volume measure:

`∫ ⟨dα, β⟩ d(vol_g) = ∫ ⟨α, d*β⟩ d(vol_g)`

for smooth forms `α` of degree `k` and `β` of degree `k + 1`, one of them compactly supported
(`TauCeti.SmoothForm.integral_inner_mextDeriv_eq_inner_codifferential`). This is the identity
`TauCeti.SmoothForm.integralTopForm_inner_mextDeriv_eq_inner_codifferential` for the oriented
integral, read through `∫_M f vol = ∫ f d(vol_g)`
(`TauCeti.integralTopForm_smul_riemannianVolumeForm`).

For complex-valued forms the natural pairing is the integral of the pointwise Hermitian Gram
product `h` (`TauCeti.complexAlternatingFormInner`), conjugate-linear in its first argument. Through
real and imaginary parts it is `h(a + i b, c + i e) = ⟨a, c⟩ + ⟨b, e⟩ + i (⟨a, e⟩ - ⟨b, c⟩)`
(`TauCeti.SmoothForm.complexAlternatingFormInner_val_eq_mapCoeff`), and the complex codifferential
(`TauCeti.SmoothForm.complexCodifferential`) acts on real and imaginary parts separately. So the
codifferential of complex-valued forms is the formal adjoint of `d` for the Hermitian `L²` pairing:

`∫ h(dα, β) d(vol_g) = ∫ h(α, d*β) d(vol_g)`

(`TauCeti.SmoothForm.integral_complexAlternatingFormInner_mextDeriv_eq_complexCodifferential`).
This is the pairing in which, on a Hermitian manifold, the formal adjoint of `∂bar` is the
component of `d*` of the right type, because forms of different types are orthogonal for `h`
(`ContinuousAlternatingMap.IsOfType.complexAlternatingFormInner_eq_zero`).

## Main results

* `TauCeti.SmoothForm.integral_inner_mextDeriv_eq_inner_codifferential`: `d*` is the formal
  adjoint of `d` for the `L²` pairing of real-valued forms against the Riemannian measure.
* `TauCeti.SmoothForm.complexAlternatingFormInner_val_eq_mapCoeff`: the Hermitian Gram product of
  complex-valued smooth forms through their real and imaginary parts.
* `TauCeti.SmoothForm.integral_complexAlternatingFormInner_mextDeriv_eq_complexCodifferential`:
  `d*` is the formal adjoint of `d` for the Hermitian `L²` pairing of complex-valued forms.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VI, §5 (the Hermitian
  `L²` pairing of complex-valued forms and the formal adjoints of `d`, `∂` and `∂bar`).
* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), §6.1–6.2.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped Manifold ContDiff

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {m k l : ℕ}

/-! ### The Hermitian Gram product through real and imaginary parts -/

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- **The Hermitian Gram product of complex-valued smooth forms through real and imaginary
parts**: at every point, `h(a + i b, c + i e) = ⟨a, c⟩ + ⟨b, e⟩ + i (⟨a, e⟩ - ⟨b, c⟩)`, for the real
parts `a`, `c` and the imaginary parts `b`, `e` of `φ` and `ψ`. -/
theorem complexAlternatingFormInner_val_eq_mapCoeff (φ ψ : SmoothForm I M ℂ k) (x : M) :
    complexAlternatingFormInner (TangentSpace I x) k (φ.val x) (ψ.val x) =
      ((alternatingFormInner (TangentSpace I x) k ((mapCoeff Complex.reCLM φ).val x)
            ((mapCoeff Complex.reCLM ψ).val x) +
          alternatingFormInner (TangentSpace I x) k ((mapCoeff Complex.imCLM φ).val x)
            ((mapCoeff Complex.imCLM ψ).val x) : ℝ) : ℂ) +
        ((alternatingFormInner (TangentSpace I x) k ((mapCoeff Complex.reCLM φ).val x)
            ((mapCoeff Complex.imCLM ψ).val x) -
          alternatingFormInner (TangentSpace I x) k ((mapCoeff Complex.imCLM φ).val x)
            ((mapCoeff Complex.reCLM ψ).val x) : ℝ) : ℂ) * Complex.I := by
  have hL (L : ℂ →L[ℝ] ℝ) (χ : SmoothForm I M ℂ k) :
      (mapCoeff L χ).val x = L.compContinuousAlternatingMap (χ.val x) :=
    ContinuousAlternatingMap.ext fun v ↦ by simp
  simp only [hL]
  exact complexAlternatingFormInner_eq (φ.val x) (ψ.val x)

/-- The integral of `↑(f₁ + f₂) + ↑(f₃ - f₄) i` for integrable real functions: the shape in which
both sides of the complex formal-adjoint identity are written through real and imaginary parts. -/
private theorem integral_ofReal_add_ofReal_mul_I {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f₁ f₂ f₃ f₄ : X → ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    ∫ x, (((f₁ x + f₂ x : ℝ) : ℂ) + ((f₃ x - f₄ x : ℝ) : ℂ) * Complex.I) ∂μ =
      (((∫ x, f₁ x ∂μ) + ∫ x, f₂ x ∂μ : ℝ) : ℂ) +
        (((∫ x, f₃ x ∂μ) - ∫ x, f₄ x ∂μ : ℝ) : ℂ) * Complex.I := by
  rw [integral_add (h₁.add h₂).ofReal ((h₃.sub h₄).ofReal.mul_const _), integral_mul_const,
    integral_complex_ofReal, integral_complex_ofReal, integral_add h₁ h₂, integral_sub h₃ h₄]

/-! ### Formal adjointness for the Riemannian measure -/

section Integral

variable [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M]
  [SigmaCompactSpace M]

/-- The Riemannian volume measure needs only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceHermitianAdjoint :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := 1) (F := E) (V := fun x : M ↦ TangentSpace I x)

omit [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M]
  [SigmaCompactSpace M] in
/-- The pointwise inner product of two smooth forms, one of them compactly supported, is a
continuous compactly supported function. -/
private theorem continuous_and_hasCompactSupport_alternatingFormInner {j : ℕ}
    {φ ψ : SmoothForm I M ℝ j}
    (h : φ ∈ compactlySupportedForms I M j ∨ ψ ∈ compactlySupportedForms I M j) :
    Continuous (fun x ↦ alternatingFormInner (TangentSpace I x) j (φ.val x) (ψ.val x)) ∧
      HasCompactSupport
        (fun x ↦ alternatingFormInner (TangentSpace I x) j (φ.val x) (ψ.val x)) := by
  -- `contMDiff_alternatingFormInner` asks for `C^(∞ + 1)` charts.
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  refine ⟨(φ.isSmoothForm.contMDiff_alternatingFormInner ψ.isSmoothForm).continuous, ?_⟩
  rcases h with hφ | hψ
  · exact hasCompactSupport_of_compactlySupportedForms ⟨φ, hφ⟩ fun x (hx : φ.val x = 0) ↦ by
      simp [hx]
  · exact hasCompactSupport_of_compactlySupportedForms ⟨ψ, hψ⟩ fun x (hx : ψ.val x = 0) ↦ by
      simp [hx]

omit [BoundarylessManifold I M] [T2Space M] in
/-- The pointwise inner product of two smooth forms, one of them compactly supported, is
integrable for the Riemannian volume measure. -/
private theorem integrable_alternatingFormInner {j : ℕ} {φ ψ : SmoothForm I M ℝ j}
    (h : φ ∈ compactlySupportedForms I M j ∨ ψ ∈ compactlySupportedForms I M j) :
    Integrable (fun x ↦ alternatingFormInner (TangentSpace I x) j (φ.val x) (ψ.val x))
      (riemannianVolume I M) :=
  (continuous_and_hasCompactSupport_alternatingFormInner h).1.integrable_of_hasCompactSupport
    (continuous_and_hasCompactSupport_alternatingFormInner h).2

/-- **The codifferential is the formal adjoint of the exterior derivative for the Riemannian
measure**: on an oriented boundaryless Riemannian manifold,
`∫ ⟨dα, β⟩ d(vol_g) = ∫ ⟨α, d*β⟩ d(vol_g)` for smooth forms `α` of degree `k` and `β` of degree
`k + 1`, one of them compactly supported, where `⟨·, ·⟩` is the pointwise inner product of forms
and `vol_g` the Riemannian volume measure. -/
theorem integral_inner_mextDeriv_eq_inner_codifferential (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) (α : SmoothForm I M ℝ k) (β : SmoothForm I M ℝ (k + 1))
    (h : α ∈ compactlySupportedForms I M k ∨ β ∈ compactlySupportedForms I M (k + 1)) :
    ∫ x, alternatingFormInner (TangentSpace I x) (k + 1) ((mextDerivₗ I k α).val x) (β.val x)
        ∂riemannianVolume I M =
      ∫ x, alternatingFormInner (TangentSpace I x) k (α.val x)
        ((codifferential o hkl β).val x) ∂riemannianVolume I M := by
  have hl := continuous_and_hasCompactSupport_alternatingFormInner
    (h.imp_left (mextDerivₗ_mem_compactlySupportedForms I))
  have hr := continuous_and_hasCompactSupport_alternatingFormInner
    (h.imp_right (codifferential_mem_compactlySupportedForms o hkl))
  rw [← integralTopForm_smul_riemannianVolumeForm o hl.1 hl.2,
    ← integralTopForm_smul_riemannianVolumeForm o hr.1 hr.2]
  exact integralTopForm_inner_mextDeriv_eq_inner_codifferential o hkl α β h

/-- **The codifferential of complex-valued forms is the formal adjoint of the exterior derivative
for the Hermitian pairing**: on an oriented boundaryless Riemannian manifold,
`∫ h(dα, β) d(vol_g) = ∫ h(α, d*β) d(vol_g)` for complex-valued smooth forms `α` of degree `k` and
`β` of degree `k + 1`, one of them compactly supported, where `h` is the pointwise Hermitian Gram
product of complex-valued forms, conjugate-linear in its first argument, and `vol_g` the
Riemannian volume measure. -/
theorem integral_complexAlternatingFormInner_mextDeriv_eq_complexCodifferential
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) (α : SmoothForm I M ℂ k)
    (β : SmoothForm I M ℂ (k + 1))
    (h : IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℂ) α.val) ∨
      IsCompact (_root_.tsupport (α := E [⋀^Fin (k + 1)]→L[ℝ] ℂ) β.val)) :
    ∫ x, complexAlternatingFormInner (TangentSpace I x) (k + 1) ((mextDerivₗ I k α).val x)
        (β.val x) ∂riemannianVolume I M =
      ∫ x, complexAlternatingFormInner (TangentSpace I x) k (α.val x)
        ((complexCodifferential o hkl β).val x) ∂riemannianVolume I M := by
  -- Write `α = a + i b` and `β = c + i e`; then `dα = da + i db` and `d*β = d*c + i d*e`, and each
  -- side is a combination of four real pairings, which agree by the real formal adjointness.
  set a := mapCoeff Complex.reCLM α
  set b := mapCoeff Complex.imCLM α
  set c := mapCoeff Complex.reCLM β
  set e := mapCoeff Complex.imCLM β
  -- Real and imaginary parts of a compactly supported form are compactly supported.
  have mapCoeff_mem {j : ℕ} (L : ℂ →L[ℝ] ℝ) {φ : SmoothForm I M ℂ j}
      (hφ : IsCompact (_root_.tsupport (α := E [⋀^Fin j]→L[ℝ] ℂ) φ.val)) :
      mapCoeff L φ ∈ compactlySupportedForms I M j :=
    (mem_compactlySupportedForms I).2 <| hφ.of_isClosed_subset (_root_.isClosed_tsupport _) <|
      closure_mono fun x hx (h0 : φ.val x = 0) ↦ hx <| ContinuousAlternatingMap.ext fun v ↦ by
        -- Both zeros are zero forms on the model space, evaluated at a tuple of tangent vectors.
        rw [coe_mapCoeff, RoughForm.mapCoeff_apply, h0]
        exact map_zero L
  have hab : (a ∈ compactlySupportedForms I M k ∧ b ∈ compactlySupportedForms I M k) ∨
      (c ∈ compactlySupportedForms I M (k + 1) ∧ e ∈ compactlySupportedForms I M (k + 1)) :=
    h.imp (fun hα ↦ ⟨mapCoeff_mem _ hα, mapCoeff_mem _ hα⟩)
      fun hβ ↦ ⟨mapCoeff_mem _ hβ, mapCoeff_mem _ hβ⟩
  -- The four pairs of real forms, each with one compactly supported member.
  have hac : a ∈ compactlySupportedForms I M k ∨ c ∈ compactlySupportedForms I M (k + 1) :=
    hab.imp And.left And.left
  have hbe : b ∈ compactlySupportedForms I M k ∨ e ∈ compactlySupportedForms I M (k + 1) :=
    hab.imp And.right And.right
  have hae : a ∈ compactlySupportedForms I M k ∨ e ∈ compactlySupportedForms I M (k + 1) :=
    hab.imp And.left And.right
  have hbc : b ∈ compactlySupportedForms I M k ∨ c ∈ compactlySupportedForms I M (k + 1) :=
    hab.imp And.right And.left
  have hl {φ : SmoothForm I M ℝ k} {ψ : SmoothForm I M ℝ (k + 1)}
      (hφψ : φ ∈ compactlySupportedForms I M k ∨ ψ ∈ compactlySupportedForms I M (k + 1)) :=
    integrable_alternatingFormInner (hφψ.imp_left (mextDerivₗ_mem_compactlySupportedForms I))
  have hr {φ : SmoothForm I M ℝ k} {ψ : SmoothForm I M ℝ (k + 1)}
      (hφψ : φ ∈ compactlySupportedForms I M k ∨ ψ ∈ compactlySupportedForms I M (k + 1)) :=
    integrable_alternatingFormInner
      (hφψ.imp_right (codifferential_mem_compactlySupportedForms o hkl))
  simp_rw [complexAlternatingFormInner_val_eq_mapCoeff, ← mextDerivₗ_mapCoeff,
    mapCoeff_reCLM_complexCodifferential, mapCoeff_imCLM_complexCodifferential]
  rw [integral_ofReal_add_ofReal_mul_I (hl hac) (hl hbe) (hl hae) (hl hbc),
    integral_ofReal_add_ofReal_mul_I (hr hac) (hr hbe) (hr hae) (hr hbc),
    integral_inner_mextDeriv_eq_inner_codifferential o hkl a c hac,
    integral_inner_mextDeriv_eq_inner_codifferential o hkl b e hbe,
    integral_inner_mextDeriv_eq_inner_codifferential o hkl a e hae,
    integral_inner_mextDeriv_eq_inner_codifferential o hkl b c hbc]

end Integral

end TauCeti.SmoothForm
