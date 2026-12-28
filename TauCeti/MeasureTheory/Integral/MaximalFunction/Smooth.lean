/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction.RadialKernel
import TauCeti.Analysis.Convolution.Dilation
import TauCeti.Analysis.Convolution.RightArgument
import TauCeti.Topology.Instances.RealVectorSpace
-- Proof-only: the nontangential bound for dilated kernels with a radially decreasing majorant.
import TauCeti.MeasureTheory.Integral.MaximalFunction.Nontangential

/-!
# The smooth maximal function

For `φ : E → 𝕜` on a real vector space `E` of dimension `n = Module.finrank ℝ E` with measure `μ`,
the **smooth maximal function** of `f : E → F` is `M_φ f(x) = ⨆ t > 0, ‖(φ_t ⋆ f) x‖ₑ`, where
`φ_t(y) = (t ^ n)⁻¹ • φ (t⁻¹ • y)`.

## Main declarations

* `TauCeti.smoothMaximalFunction`: the smooth maximal function `M_φ f`.
* `TauCeti.smoothMaximalFunction_le_lintegral_mul_maximalFunction`: radial majorant bound by the
  centred Hardy–Littlewood maximal function.
* `TauCeti.smoothMaximalFunction_inv_pow_finrank_smul_comp_inv_smul`:
  `L¹`-dilation equivariance.
* `TauCeti.nontangentialSmoothMaximalFunction`: the nontangential smooth maximal function
  `M^*_{α, φ} f` of aperture `α`.
* `TauCeti.smoothMaximalFunction_le_nontangentialSmoothMaximalFunction`: comparison bound
  `M_φ f ≤ M^*_{α, φ} f` for `0 < α`.
* `TauCeti.nontangentialSmoothMaximalFunction_inv_pow_finrank_smul_comp_inv_smul`:
  `L¹`-dilation equivariance of the nontangential smooth maximal function.
* `TauCeti.nontangentialSmoothMaximalFunction_le_lintegral_mul_maximalFunction`: radial
  majorant bound for `M^*_{α, φ} f` by the centred Hardy–Littlewood maximal function, with
  constant `∫⁻ z, ρ (max (‖z‖ - α) 0)`.

## References

* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Springer GTM 250, 2014, §2.1.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter III.
-/

public section

open MeasureTheory Module Set ContinuousLinearMap
open scoped ENNReal Convolution

namespace TauCeti

section Basic

variable {E 𝕜 F : Type*} [MeasurableSpace E] [AddCommGroup E] [Module ℝ E]
  [NontriviallyNormedField 𝕜] [NormedSpace ℝ 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedSpace ℝ F]

/-- The smooth maximal function of `f` with respect to `φ` and `μ`: `⨆ t > 0, ‖(φ_t ⋆ f) x‖ₑ`. -/
noncomputable def smoothMaximalFunction (μ : Measure E) (φ : E → 𝕜) (f : E → F) (x : E) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : 0 < t), ‖((fun y => (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • y)) ⋆[lsmul 𝕜 𝕜, μ] f) x‖ₑ

/-- Unfolding lemma for `TauCeti.smoothMaximalFunction`. -/
theorem smoothMaximalFunction_def (μ : Measure E) (φ : E → 𝕜) (f : E → F) (x : E) :
    smoothMaximalFunction μ φ f x = ⨆ (t : ℝ) (_ : 0 < t),
      ‖((fun y => (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • y)) ⋆[lsmul 𝕜 𝕜, μ] f) x‖ₑ := (rfl)

/-- At every scale `t > 0`, the extended norm of the dilated convolution is bounded by
`smoothMaximalFunction μ φ f x`. -/
theorem eNorm_convolution_le_smoothMaximalFunction (μ : Measure E) (φ : E → 𝕜) (f : E → F)
    (x : E) {t : ℝ} (ht : 0 < t) :
    ‖((fun y => (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • y)) ⋆[lsmul 𝕜 𝕜, μ] f) x‖ₑ ≤
      smoothMaximalFunction μ φ f x := le_iSup₂_of_le t ht le_rfl

/-- To bound `smoothMaximalFunction μ φ f x`, bound the extended norm of the dilated convolution
at every `t > 0`. -/
theorem smoothMaximalFunction_le {μ : Measure E} {φ : E → 𝕜} {f : E → F} {x : E} {a : ℝ≥0∞}
    (h : ∀ t : ℝ, 0 < t →
      ‖((fun y => (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • y)) ⋆[lsmul 𝕜 𝕜, μ] f) x‖ₑ ≤ a) :
    smoothMaximalFunction μ φ f x ≤ a := iSup₂_le h

/-- `smoothMaximalFunction μ φ f x` exceeds `a` iff the extended norm of the dilated convolution
exceeds `a` at some `t > 0`. -/
theorem lt_smoothMaximalFunction_iff {μ : Measure E} {φ : E → 𝕜} {f : E → F} {x : E} {a : ℝ≥0∞} :
    a < smoothMaximalFunction μ φ f x ↔ ∃ t : ℝ, 0 < t ∧
      a < ‖((fun y => (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • y)) ⋆[lsmul 𝕜 𝕜, μ] f) x‖ₑ := by
  simp only [smoothMaximalFunction, lt_iSup_iff, exists_prop]

/-- The smooth maximal function of the zero map is zero. -/
@[simp] theorem smoothMaximalFunction_zero (μ : Measure E) (φ : E → 𝕜) (x : E) :
    smoothMaximalFunction μ φ (0 : E → F) x = 0 := by simp [smoothMaximalFunction]

/-- Negating `f` leaves its smooth maximal function unchanged. -/
@[simp] theorem smoothMaximalFunction_neg (μ : Measure E) (φ : E → 𝕜) (f : E → F) (x : E) :
    smoothMaximalFunction μ φ (-f) x = smoothMaximalFunction μ φ f x :=
  iSup_congr fun _ => iSup_congr fun _ => by rw [convolution_neg, Pi.neg_apply, eNorm_neg]

/-- Scalar multiplication pulls out of `smoothMaximalFunction` as `‖c‖ₑ`. -/
@[simp] theorem smoothMaximalFunction_const_smul (μ : Measure E) (φ : E → 𝕜) (c : 𝕜) (f : E → F)
    (x : E) : smoothMaximalFunction μ φ (c • f) x = ‖c‖ₑ * smoothMaximalFunction μ φ f x := by
  simp only [smoothMaximalFunction, ENNReal.mul_iSup]
  exact iSup_congr fun _ => iSup_congr fun _ => eNorm_convolution_smul (lsmul 𝕜 𝕜) μ _ c f x

/-- Scalars pull out of the kernel of a dilated convolution as `‖c‖ₑ`. -/
private theorem eNorm_convolution_const_smul_left (μ : Measure E) (c : 𝕜)
    (φ : E → 𝕜) (f : E → F) (t : ℝ) (y : E) :
    ‖((fun z => (t ^ finrank ℝ E)⁻¹ • (c • φ) (t⁻¹ • z)) ⋆[lsmul 𝕜 𝕜, μ] f) y‖ₑ =
      ‖c‖ₑ * ‖((fun z => (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • z)) ⋆[lsmul 𝕜 𝕜, μ] f) y‖ₑ := by
  have : SMulCommClass ℝ 𝕜 F := (ContinuousConstSMul.smulCommClass_real 𝕜 F).symm
  have : SMulCommClass ℝ 𝕜 𝕜 := (ContinuousConstSMul.smulCommClass_real 𝕜 𝕜).symm
  have h : (fun z => (t ^ finrank ℝ E)⁻¹ • (c • φ) (t⁻¹ • z)) =
      c • fun z => (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • z) := funext fun z => smul_comm _ c _
  rw [h, smul_convolution, Pi.smul_apply, eNorm_smul]

/-- Scalar multiplication of the kernel pulls out of `smoothMaximalFunction` as `‖c‖ₑ`. -/
@[simp] theorem smoothMaximalFunction_const_smul_left (μ : Measure E) (c : 𝕜) (φ : E → 𝕜)
    (f : E → F) (x : E) :
    smoothMaximalFunction μ (c • φ) f x = ‖c‖ₑ * smoothMaximalFunction μ φ f x := by
  simp only [smoothMaximalFunction, ENNReal.mul_iSup]
  exact iSup_congr fun t => iSup_congr fun _ => eNorm_convolution_const_smul_left μ c φ f t x

/-- The smooth maximal function is subadditive whenever the dilated convolutions of `f` exist
at `x` for every `t > 0`. -/
theorem smoothMaximalFunction_add_le {μ : Measure E} {φ : E → 𝕜} {f g : E → F} {x : E}
    (hf : ∀ t : ℝ, 0 < t →
      ConvolutionExistsAt (fun y => (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • y)) f x (lsmul 𝕜 𝕜) μ) :
    smoothMaximalFunction μ φ (f + g) x ≤
      smoothMaximalFunction μ φ f x + smoothMaximalFunction μ φ g x :=
  smoothMaximalFunction_le fun t ht =>
    (eNorm_convolution_add_le (hf t ht)).trans <| add_le_add
      (eNorm_convolution_le_smoothMaximalFunction μ φ f x ht)
      (eNorm_convolution_le_smoothMaximalFunction μ φ g x ht)

/-- A.e.-equal functions have equal smooth maximal functions under left- and neg-invariant `μ`. -/
theorem smoothMaximalFunction_congr_ae {μ : Measure E} [MeasurableAdd E] [MeasurableNeg E]
    [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {φ : E → 𝕜} {f g : E → F} (h : f =ᵐ[μ] g) (x : E) :
    smoothMaximalFunction μ φ f x = smoothMaximalFunction μ φ g x :=
  iSup_congr fun _ => iSup_congr fun _ => by rw [convolution_congr_ae_right h]

end Basic

section Haar

variable {E 𝕜 F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NontriviallyNormedField 𝕜] [NormedSpace ℝ 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedSpace ℝ F]

/-- **Radial majorant bound:** if `ρ` is antitone on `[0, ∞)` and `‖φ y‖ₑ ≤ ρ ‖y‖` a.e., then
`smoothMaximalFunction μ φ f x ≤ (∫⁻ y, ρ ‖y‖ ∂μ) * maximalFunction μ f x` for a.e.-measurable
`‖f ·‖ₑ`, obtained by taking the supremum over `t > 0` in
`TauCeti.eNorm_convolution_dilation_le_lintegral_mul_maximalFunction`. -/
theorem smoothMaximalFunction_le_lintegral_mul_maximalFunction {φ : E → 𝕜}
    {ρ : ℝ → ℝ≥0∞} (hρ : AntitoneOn ρ (Ici 0)) (hφ : ∀ᵐ y ∂μ, ‖φ y‖ₑ ≤ ρ ‖y‖) {f : E → F}
    (hf : AEMeasurable (fun y => ‖f y‖ₑ) μ) (x : E) :
    smoothMaximalFunction μ φ f x ≤ (∫⁻ y, ρ ‖y‖ ∂μ) * maximalFunction μ f x :=
  iSup₂_le fun _ ht =>
    eNorm_convolution_dilation_le_lintegral_mul_maximalFunction hρ hφ hf x ht

/-- **`L¹`-dilation equivariance:** `M_φ (f_s) x = (s ^ n)⁻¹ * M_φ f (s⁻¹ • x)` for `s > 0`. -/
theorem smoothMaximalFunction_inv_pow_finrank_smul_comp_inv_smul (φ : E → 𝕜) (f : E → F) {s : ℝ}
    (hs : 0 < s) (x : E) :
    smoothMaximalFunction μ φ (fun y => (s ^ finrank ℝ E)⁻¹ • f (s⁻¹ • y)) x =
      ENNReal.ofReal (s ^ finrank ℝ E)⁻¹ * smoothMaximalFunction μ φ f (s⁻¹ • x) := by
  simp only [smoothMaximalFunction, ENNReal.mul_iSup]
  refine le_antisymm (iSup₂_le fun t ht => ?_) (iSup₂_le fun r hr => ?_)
  · rw [convolution_inv_pow_finrank_smul_comp_inv_smul φ f hs t x, eNorm_smul,
      Real.eNorm_eq_ofReal (by positivity)]
    exact le_iSup₂_of_le (t / s) (div_pos ht hs) le_rfl
  · refine le_iSup₂_of_le (s * r) (mul_pos hs hr) ?_
    rw [convolution_inv_pow_finrank_smul_comp_inv_smul φ f hs (s * r) x,
      mul_div_cancel_left₀ r hs.ne', eNorm_smul, Real.eNorm_eq_ofReal (by positivity)]

end Haar

section Nontangential

variable {E 𝕜 F : Type*} [MeasurableSpace E] [AddCommGroup E] [Module ℝ E] [Dist E]
  [NontriviallyNormedField 𝕜] [NormedSpace ℝ 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedSpace ℝ F]

/-- The **nontangential smooth maximal function** of aperture `α` for `φ : E → 𝕜`:
`M^*_{α, φ} f x = ⨆ t > 0, ⨆ dist y x < α * t, ‖(φ_t ⋆ f) y‖ₑ`. -/
noncomputable def nontangentialSmoothMaximalFunction (μ : Measure E) (α : ℝ) (φ : E → 𝕜)
    (f : E → F) (x : E) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : 0 < t) (y : E) (_ : dist y x < α * t),
    ‖((fun z => (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • z)) ⋆[lsmul 𝕜 𝕜, μ] f) y‖ₑ

/-- Unfolding lemma for `TauCeti.nontangentialSmoothMaximalFunction`. -/
theorem nontangentialSmoothMaximalFunction_def (μ : Measure E) (α : ℝ) (φ : E → 𝕜) (f : E → F)
    (x : E) :
    nontangentialSmoothMaximalFunction μ α φ f x =
      ⨆ (t : ℝ) (_ : 0 < t) (y : E) (_ : dist y x < α * t),
        ‖((fun z => (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • z)) ⋆[lsmul 𝕜 𝕜, μ] f) y‖ₑ := (rfl)

/-- For `0 < t` and `dist y x < α * t`, the extended norm of the dilated convolution at `y` is
bounded by `nontangentialSmoothMaximalFunction μ α φ f x`. -/
theorem eNorm_convolution_le_nontangentialSmoothMaximalFunction (μ : Measure E) {α : ℝ}
    (φ : E → 𝕜) (f : E → F) {t : ℝ} (ht : 0 < t) {x y : E} (hy : dist y x < α * t) :
    ‖((fun z => (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • z)) ⋆[lsmul 𝕜 𝕜, μ] f) y‖ₑ ≤
      nontangentialSmoothMaximalFunction μ α φ f x :=
  le_iSup₂_of_le t ht (le_iSup₂_of_le y hy le_rfl)

/-- Upper-bound characterization of `nontangentialSmoothMaximalFunction`. -/
theorem nontangentialSmoothMaximalFunction_le_iff {μ : Measure E} {α : ℝ} {φ : E → 𝕜}
    {f : E → F} {x : E} {C : ℝ≥0∞} :
    nontangentialSmoothMaximalFunction μ α φ f x ≤ C ↔
      ∀ t : ℝ, 0 < t → ∀ y : E, dist y x < α * t →
        ‖((fun z => (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • z)) ⋆[lsmul 𝕜 𝕜, μ] f) y‖ₑ ≤ C := by
  simp only [nontangentialSmoothMaximalFunction_def, iSup_le_iff]

/-- Strict lower-bound witness characterization of `nontangentialSmoothMaximalFunction`. -/
theorem lt_nontangentialSmoothMaximalFunction_iff {μ : Measure E} {α : ℝ} {φ : E → 𝕜}
    {f : E → F} {x : E} {a : ℝ≥0∞} :
    a < nontangentialSmoothMaximalFunction μ α φ f x ↔
      ∃ t : ℝ, 0 < t ∧ ∃ y : E, dist y x < α * t ∧
        a < ‖((fun z => (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • z)) ⋆[lsmul 𝕜 𝕜, μ] f) y‖ₑ := by
  simp only [nontangentialSmoothMaximalFunction_def, lt_iSup_iff, exists_prop]

/-- Monotonicity of `nontangentialSmoothMaximalFunction` in the aperture `α`. -/
@[gcongr]
theorem nontangentialSmoothMaximalFunction_mono {μ : Measure E} {α β : ℝ} (hαβ : α ≤ β)
    (φ : E → 𝕜) (f : E → F) (x : E) :
    nontangentialSmoothMaximalFunction μ α φ f x ≤
      nontangentialSmoothMaximalFunction μ β φ f x :=
  nontangentialSmoothMaximalFunction_le_iff.2 fun _ ht _ hy =>
    eNorm_convolution_le_nontangentialSmoothMaximalFunction μ φ f ht
      (hy.trans_le (mul_le_mul_of_nonneg_right hαβ ht.le))

/-- The nontangential smooth maximal function of the zero map is zero. -/
@[simp]
theorem nontangentialSmoothMaximalFunction_zero (μ : Measure E) (α : ℝ) (φ : E → 𝕜) (x : E) :
    nontangentialSmoothMaximalFunction μ α φ (0 : E → F) x = 0 := by
  simp [nontangentialSmoothMaximalFunction_def]

/-- Negating `f` leaves its nontangential smooth maximal function unchanged. -/
@[simp]
theorem nontangentialSmoothMaximalFunction_neg (μ : Measure E) (α : ℝ) (φ : E → 𝕜)
    (f : E → F) (x : E) :
    nontangentialSmoothMaximalFunction μ α φ (-f) x =
      nontangentialSmoothMaximalFunction μ α φ f x :=
  iSup_congr fun _ => iSup_congr fun _ => iSup_congr fun y => iSup_congr fun _ =>
    by rw [convolution_neg, Pi.neg_apply, eNorm_neg]

/-- Scalar multiplication pulls out of `nontangentialSmoothMaximalFunction` as `‖c‖ₑ`. -/
@[simp]
theorem nontangentialSmoothMaximalFunction_const_smul (μ : Measure E) (α : ℝ) (φ : E → 𝕜)
    (c : 𝕜) (f : E → F) (x : E) :
    nontangentialSmoothMaximalFunction μ α φ (c • f) x =
      ‖c‖ₑ * nontangentialSmoothMaximalFunction μ α φ f x := by
  simp only [nontangentialSmoothMaximalFunction_def, ENNReal.mul_iSup]
  exact iSup_congr fun _ => iSup_congr fun _ => iSup_congr fun y => iSup_congr fun _ =>
    eNorm_convolution_smul (lsmul 𝕜 𝕜) μ _ c f y

/-- Scalar multiplication of the kernel pulls out of `nontangentialSmoothMaximalFunction` as
`‖c‖ₑ`. -/
@[simp]
theorem nontangentialSmoothMaximalFunction_const_smul_left (μ : Measure E) (α : ℝ) (c : 𝕜)
    (φ : E → 𝕜) (f : E → F) (x : E) :
    nontangentialSmoothMaximalFunction μ α (c • φ) f x =
      ‖c‖ₑ * nontangentialSmoothMaximalFunction μ α φ f x := by
  simp only [nontangentialSmoothMaximalFunction_def, ENNReal.mul_iSup]
  exact iSup_congr fun t => iSup_congr fun _ => iSup_congr fun y => iSup_congr fun _ =>
    eNorm_convolution_const_smul_left μ c φ f t y

/-- The nontangential smooth maximal function is subadditive whenever the dilated convolutions of
`f` exist at every `(t, y)` with `0 < t` and `dist y x < α * t`. -/
theorem nontangentialSmoothMaximalFunction_add_le {μ : Measure E} {α : ℝ} {φ : E → 𝕜}
    {f g : E → F} {x : E}
    (hf : ∀ t : ℝ, 0 < t → ∀ y : E, dist y x < α * t →
      ConvolutionExistsAt (fun z => (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • z)) f y (lsmul 𝕜 𝕜) μ) :
    nontangentialSmoothMaximalFunction μ α φ (f + g) x ≤
      nontangentialSmoothMaximalFunction μ α φ f x +
        nontangentialSmoothMaximalFunction μ α φ g x :=
  nontangentialSmoothMaximalFunction_le_iff.2 fun t ht y hy =>
    (eNorm_convolution_add_le (hf t ht y hy)).trans <| add_le_add
      (eNorm_convolution_le_nontangentialSmoothMaximalFunction μ φ f ht hy)
      (eNorm_convolution_le_nontangentialSmoothMaximalFunction μ φ g ht hy)

/-- A.e.-equal functions have equal nontangential smooth maximal functions under left- and
neg-invariant `μ`. -/
theorem nontangentialSmoothMaximalFunction_congr_ae {μ : Measure E} [MeasurableAdd E]
    [MeasurableNeg E] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {α : ℝ} {φ : E → 𝕜}
    {f g : E → F} (h : f =ᵐ[μ] g) (x : E) :
    nontangentialSmoothMaximalFunction μ α φ f x =
      nontangentialSmoothMaximalFunction μ α φ g x :=
  iSup_congr fun _ => iSup_congr fun _ => iSup_congr fun y => iSup_congr fun _ =>
    by rw [convolution_congr_ae_right h]

end Nontangential

section NontangentialComparison

variable {E 𝕜 F : Type*} [MeasurableSpace E] [AddCommGroup E] [Module ℝ E] [PseudoMetricSpace E]
  [NontriviallyNormedField 𝕜] [NormedSpace ℝ 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedSpace ℝ F]

/-- For every positive aperture `α`, the smooth maximal function is bounded by the
nontangential smooth maximal function. -/
theorem smoothMaximalFunction_le_nontangentialSmoothMaximalFunction (μ : Measure E) {α : ℝ}
    (hα : 0 < α) (φ : E → 𝕜) (f : E → F) (x : E) :
    smoothMaximalFunction μ φ f x ≤ nontangentialSmoothMaximalFunction μ α φ f x :=
  smoothMaximalFunction_le fun _ ht =>
    eNorm_convolution_le_nontangentialSmoothMaximalFunction μ φ f ht
      (by simpa using mul_pos hα ht)

end NontangentialComparison

section NontangentialHaar

variable {E 𝕜 F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NontriviallyNormedField 𝕜] [NormedSpace ℝ 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedSpace ℝ F]

/-- **`L¹`-dilation equivariance** of the nontangential smooth maximal function:
`M^*_{α, φ} (f_s) x = (s ^ n)⁻¹ * M^*_{α, φ} f (s⁻¹ • x)` for `s > 0` and every aperture `α`. -/
theorem nontangentialSmoothMaximalFunction_inv_pow_finrank_smul_comp_inv_smul (α : ℝ) (φ : E → 𝕜)
    (f : E → F) {s : ℝ} (hs : 0 < s) (x : E) :
    nontangentialSmoothMaximalFunction μ α φ (fun y => (s ^ finrank ℝ E)⁻¹ • f (s⁻¹ • y)) x =
      ENNReal.ofReal (s ^ finrank ℝ E)⁻¹ *
        nontangentialSmoothMaximalFunction μ α φ f (s⁻¹ • x) := by
  have hdist (y : E) : dist (s⁻¹ • y) (s⁻¹ • x) = s⁻¹ * dist y x := by
    rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.2 hs.le)]
  refine le_antisymm (nontangentialSmoothMaximalFunction_le_iff.2 fun t ht y hy => ?_) ?_
  · rw [convolution_inv_pow_finrank_smul_comp_inv_smul φ f hs t y, eNorm_smul,
      Real.eNorm_eq_ofReal (by positivity)]
    gcongr
    refine eNorm_convolution_le_nontangentialSmoothMaximalFunction μ φ f (div_pos ht hs) ?_
    rw [hdist, inv_mul_eq_div, ← mul_div_assoc]
    gcongr
  · simp only [nontangentialSmoothMaximalFunction_def μ α φ f, ENNReal.mul_iSup]
    refine iSup₂_le fun r hr => iSup₂_le fun z hz => ?_
    have hy : dist (s • z) x < α * (s * r) := by
      rw [← inv_smul_smul₀ hs.ne' z, hdist, inv_mul_lt_iff₀ hs] at hz
      exact hz.trans_eq (mul_left_comm _ _ _)
    refine le_trans (le_of_eq ?_)
      (eNorm_convolution_le_nontangentialSmoothMaximalFunction μ φ _ (mul_pos hs hr) hy)
    rw [convolution_inv_pow_finrank_smul_comp_inv_smul φ f hs (s * r) (s • z),
      mul_div_cancel_left₀ r hs.ne', inv_smul_smul₀ hs.ne', eNorm_smul,
      Real.eNorm_eq_ofReal (by positivity)]

/-- **Nontangential radial majorant bound:** if `ρ` is antitone on `[0, ∞)` and
`‖φ y‖ₑ ≤ ρ ‖y‖` almost everywhere, then `nontangentialSmoothMaximalFunction μ α φ f x ≤
(∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ) * maximalFunction μ f x` for `‖f ·‖ₑ` almost everywhere
measurable. -/
theorem nontangentialSmoothMaximalFunction_le_lintegral_mul_maximalFunction {α : ℝ} {φ : E → 𝕜}
    {ρ : ℝ → ℝ≥0∞} (hρ : AntitoneOn ρ (Ici 0)) (hφ : ∀ᵐ y ∂μ, ‖φ y‖ₑ ≤ ρ ‖y‖) {f : E → F}
    (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) (x : E) :
    nontangentialSmoothMaximalFunction μ α φ f x ≤
      (∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ) * maximalFunction μ f x := by
  refine nontangentialSmoothMaximalFunction_le_iff.2 fun t ht y hy ↦ ?_
  rw [convolution_def]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  simpa only [lsmul_apply, eNorm_smul] using
    lintegral_eNorm_dilation_mul_le_lintegral_mul_maximalFunction_of_dist_le hρ hφ hf ht hy.le

end NontangentialHaar

end TauCeti
