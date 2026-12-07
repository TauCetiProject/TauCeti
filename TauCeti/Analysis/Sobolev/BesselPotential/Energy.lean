/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Conjugation
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Sobolev.BesselPotential.FourierWeight
import TauCeti.Analysis.Sobolev.Homogeneous
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution

/-!
# Smoothed Bessel kernels and the `Hˢ` energy of real fields

Let `E` be a finite-dimensional real inner product space with Lebesgue measure and `s` real. The
**`Hˢ` energy** of a real square-integrable field `f : E → X`, with values in a real Hilbert space
`X`, is

`‖f‖²_{Hˢ} = ∫ (1 + ‖ξ‖²)^s ‖f̂(ξ)‖² dξ`

(`TauCeti.besselEnergy`), computed through the complexification of `f` as in
`TauCeti.Analysis.Sobolev.Homogeneous`. It is an extended real, infinite when `f ∉ Hˢ`, and it is
the square of the norm of Mathlib's Bessel-potential space `Hˢ` with symbol `(1 + ‖ξ‖²)^{s/2}`.

The weights `(1 + ‖ξ‖²)^s` are approximated from below by the bounded weights `φₙ(ξ)²` with

`φₙ(ξ) = (1 + ‖ξ‖²)^{s/2} exp(-‖ξ‖² / (n + 1))`.

Since `φₙ` is a real, even Schwartz function, its inverse Fourier transform is a real, even,
integrable kernel `kₙ` (`TauCeti.gaussBesselKernel`), and by Plancherel's theorem
convolution with `kₙ` on `L²` has

`‖kₙ ⋆ f‖₂² = ∫ φₙ(ξ)² ‖f̂(ξ)‖² dξ`

(`TauCeti.ofReal_norm_convolutionLp_gaussBesselKernel_sq`). These norms increase with `n`
and their supremum is `‖f‖²_{Hˢ}`
(`TauCeti.iSup_ofReal_norm_convolutionLp_gaussBesselKernel_sq`). So an estimate for `‖kₙ ⋆ f‖₂`,
a finite quantity, uniform in `n`, is an estimate in `Hˢ`. This is how `Hˢ` energy estimates
for evolution equations are derived from `L²` energy equalities, since convolution with an
integrable kernel preserves weak solutions.

The file also records the elementary facts about the energies: `‖f‖²_{H⁰} = ‖f‖₂²`, monotonicity
in `s`, the interpolation inequality `‖f‖⁴_{H^{(s+t)/2}} ≤ ‖f‖²_{Hˢ} ‖f‖²_{Hᵗ}`, and
`‖f‖²_{H^{s+1}} = ‖f‖²_{Hˢ} + (2π)⁻² ∑ᵢ ‖∂ᵢ f‖²_{Hˢ}` for a field with an `L²` gradient.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Real Filter
open scoped ENNReal NNReal FourierTransform SchwartzMap ComplexConjugate Topology LineDeriv
  RealInnerProductSpace

section Symbol

variable {E : Type*} [NormedAddCommGroup E]

/-! ### The symbols and the kernels -/

/-- The symbol `φₙ(ξ) = (1 + ‖ξ‖²)^{s/2} exp(-‖ξ‖² / (n + 1))` of the smoothed Bessel kernel. -/
def gaussBesselSymbol (s : ℝ) (n : ℕ) (ξ : E) : ℝ :=
  (1 + ‖ξ‖ ^ 2) ^ (s / 2) * exp (-(‖ξ‖ ^ 2 / (n + 1)))

theorem gaussBesselSymbol_nonneg (s : ℝ) (n : ℕ) (ξ : E) :
    0 ≤ gaussBesselSymbol s n ξ := by
  unfold gaussBesselSymbol
  positivity

/-- The symbol is even. -/
theorem gaussBesselSymbol_neg (s : ℝ) (n : ℕ) (ξ : E) :
    gaussBesselSymbol s n (-ξ) = gaussBesselSymbol s n ξ := by
  simp only [gaussBesselSymbol, norm_neg]

/-- The squared symbols are at most the weight `(1 + ‖ξ‖²)^s`. -/
theorem gaussBesselSymbol_sq_le (s : ℝ) (n : ℕ) (ξ : E) :
    gaussBesselSymbol s n ξ ^ 2 ≤ (1 + ‖ξ‖ ^ 2) ^ s := by
  have h₀ : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ (s / 2) := by positivity
  have h₁ : exp (-(‖ξ‖ ^ 2 / (n + 1))) ≤ 1 := exp_le_one_iff.2 (by
    have : 0 ≤ ‖ξ‖ ^ 2 / (n + 1) := by positivity
    linarith)
  calc gaussBesselSymbol s n ξ ^ 2
      ≤ ((1 + ‖ξ‖ ^ 2) ^ (s / 2)) ^ 2 := by
        rw [gaussBesselSymbol]
        gcongr
        exact mul_le_of_le_one_right h₀ h₁
    _ = (1 + ‖ξ‖ ^ 2) ^ s := by
        rw [← rpow_natCast, ← rpow_mul (by positivity)]
        norm_num

/-- The symbols are continuous. -/
@[fun_prop]
theorem continuous_gaussBesselSymbol (s : ℝ) (n : ℕ) :
    Continuous (gaussBesselSymbol (E := E) s n) := by
  unfold gaussBesselSymbol
  exact (Continuous.rpow_const (f := fun ξ : E ↦ 1 + ‖ξ‖ ^ 2) (by fun_prop)
    fun ξ ↦ Or.inl (by positivity)).mul (by fun_prop)

/-- The symbols increase with `n`. -/
theorem gaussBesselSymbol_mono (s : ℝ) (ξ : E) :
    Monotone fun n : ℕ ↦ gaussBesselSymbol s n ξ := by
  intro m n hmn
  simp only [gaussBesselSymbol]
  gcongr

/-- The squared symbols tend to the weight `(1 + ‖ξ‖²)^s`. -/
theorem tendsto_gaussBesselSymbol_sq (s : ℝ) (ξ : E) :
    Tendsto (fun n : ℕ ↦ gaussBesselSymbol s n ξ ^ 2) atTop (𝓝 ((1 + ‖ξ‖ ^ 2) ^ s)) := by
  have h : Tendsto (fun n : ℕ ↦ ‖ξ‖ ^ 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have h₁ := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (‖ξ‖ ^ 2)
    rw [mul_zero] at h₁
    exact h₁.congr fun n ↦ by ring
  have h₃ : Tendsto (fun n : ℕ ↦ -(‖ξ‖ ^ 2 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using h.neg
  have h₂ := ((continuous_exp.tendsto 0).comp h₃).const_mul ((1 + ‖ξ‖ ^ 2) ^ (s / 2))
  simp only [exp_zero, mul_one] at h₂
  have hlim : ((1 + ‖ξ‖ ^ 2) ^ (s / 2)) ^ 2 = (1 + ‖ξ‖ ^ 2) ^ s := by
    rw [← rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ (s / 2)) 2, ← rpow_mul (by positivity)]
    norm_num
  rw [← hlim]
  exact (h₂.pow 2).congr fun n ↦ rfl

end Symbol

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem re_inv_add_one_pos (n : ℕ) : 0 < ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ).re := by
  rw [Complex.ofReal_re]
  positivity

/-- The symbol `φₙ` as a Schwartz function. -/
def gaussBesselSchwartz (s : ℝ) (n : ℕ) : 𝓢(E, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
    (SchwartzMap.gaussian (re_inv_add_one_pos n))

theorem gaussBesselSchwartz_apply (s : ℝ) (n : ℕ) (ξ : E) :
    gaussBesselSchwartz s n ξ = (gaussBesselSymbol s n ξ : ℂ) := by
  have hg : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  rw [gaussBesselSchwartz, SchwartzMap.smulLeftCLM_apply_apply hg,
    SchwartzMap.gaussian_apply, gaussBesselSymbol, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_exp]
  congr 2
  push_cast
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The **smoothed Bessel kernel** `kₙ = 𝓕⁻¹ φₙ`, with
`φₙ(ξ) = (1 + ‖ξ‖²)^{s/2} exp(-‖ξ‖² / (n + 1))`.
It is real valued (`TauCeti.ofReal_gaussBesselKernel`). -/
def gaussBesselKernel (s : ℝ) (n : ℕ) (x : E) : ℝ :=
  ((𝓕⁻ (gaussBesselSchwartz (E := E) s n) : 𝓢(E, ℂ)) x).re

/-- The inverse Fourier transform of `φₙ` equals its Fourier transform, since `φₙ` is even. -/
private theorem fourierInv_gaussBesselSchwartz (s : ℝ) (n : ℕ) :
    𝓕⁻ (gaussBesselSchwartz (E := E) s n : E → ℂ) =
      𝓕 (gaussBesselSchwartz (E := E) s n : E → ℂ) := by
  rw [Real.fourierInv_eq_fourier_comp_neg]
  congr 1
  funext ξ
  rw [gaussBesselSchwartz_apply, gaussBesselSchwartz_apply, gaussBesselSymbol_neg]

/-- The smoothed Bessel kernel is the inverse Fourier transform of `φₙ`, which is real. -/
theorem ofReal_gaussBesselKernel (s : ℝ) (n : ℕ) (x : E) :
    (gaussBesselKernel s n x : ℂ) = (𝓕⁻ (gaussBesselSchwartz (E := E) s n) : 𝓢(E, ℂ)) x := by
  set φ := gaussBesselSchwartz (E := E) s n
  have hc : SchwartzMap.conjCLM φ = φ := by
    ext ξ
    rw [SchwartzMap.conjCLM_apply, gaussBesselSchwartz_apply, Complex.conj_ofReal]
  have h : conj ((𝓕⁻ φ : 𝓢(E, ℂ)) x) = (𝓕⁻ φ : 𝓢(E, ℂ)) x := by
    rw [← SchwartzMap.fourier_conjCLM_apply, hc, SchwartzMap.fourier_coe,
      SchwartzMap.fourierInv_coe, fourierInv_gaussBesselSchwartz]
  exact Complex.conj_eq_iff_re.1 h

theorem integrable_gaussBesselKernel (s : ℝ) (n : ℕ) :
    Integrable (gaussBesselKernel (E := E) s n) :=
  by
  have h := (𝓕⁻ (gaussBesselSchwartz (E := E) s n) : 𝓢(E, ℂ)).integrable (μ := volume)
    |>.re
  simp only [RCLike.re_to_complex] at h
  exact h

/-- The smoothed Bessel kernel is even. -/
theorem gaussBesselKernel_neg (s : ℝ) (n : ℕ) (x : E) :
    gaussBesselKernel s n (-x) = gaussBesselKernel s n x := by
  have h : (𝓕⁻ (gaussBesselSchwartz (E := E) s n) : 𝓢(E, ℂ)) (-x) =
      (𝓕⁻ (gaussBesselSchwartz (E := E) s n) : 𝓢(E, ℂ)) x := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, neg_neg,
      ← fourierInv_gaussBesselSchwartz]
  simp only [gaussBesselKernel, h]

/-- The Fourier transform of the smoothed Bessel kernel is `φₙ`. -/
theorem fourier_gaussBesselKernel (s : ℝ) (n : ℕ) :
    𝓕 (fun x : E ↦ (gaussBesselKernel s n x : ℂ)) =
      fun ξ : E ↦ (gaussBesselSymbol s n ξ : ℂ) := by
  have h : (fun x : E ↦ (gaussBesselKernel s n x : ℂ)) =
      ⇑(𝓕⁻ (gaussBesselSchwartz (E := E) s n) : 𝓢(E, ℂ)) :=
    funext (ofReal_gaussBesselKernel s n)
  rw [h, ← SchwartzMap.fourier_coe, FourierInvPair.fourier_fourierInv_eq]
  exact funext (gaussBesselSchwartz_apply s n)

/-! ### The `Hˢ` energy of real fields -/

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

variable (E X) in
/-- The complexification of real `L²` fields, `f ↦ f + 0 i`. -/
abbrev complexificationLp : Lp X 2 (volume : Measure E) →ₗᵢ[ℝ]
    Lp (WithLp 2 (Complexification X)) 2 (volume : Measure E) :=
  (WithLp.complexificationOfRealₗᵢ X).compLpₗᵢ 2 volume

omit [CompleteSpace X] in
/-- The complexification of real `L²` fields is the postcomposition with the complexification
map. -/
theorem complexificationLp_eq_compLp (f : Lp X 2 (volume : Measure E)) :
    complexificationLp E X f =
      (WithLp.complexificationOfRealₗᵢ X).toContinuousLinearMap.compLp f :=
  Lp.ext (((WithLp.complexificationOfRealₗᵢ X).coeFn_compLpₗᵢ f).trans
    ((WithLp.complexificationOfRealₗᵢ X).toContinuousLinearMap.coeFn_compLp' f).symm)

/-- The **`Hˢ` energy** `‖f‖²_{Hˢ} = ∫ (1 + ‖ξ‖²)^s ‖f̂(ξ)‖² dξ` of a real field `f ∈ L²`, computed
through its complexification. It is infinite when `f ∉ Hˢ`. -/
def besselEnergy (s : ℝ) (f : Lp X 2 (volume : Measure E)) : ℝ≥0∞ :=
  ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
    ‖(𝓕 (complexificationLp E X f) : Lp (WithLp 2 (Complexification X)) 2
      (volume : Measure E)) ξ‖ₑ ^ 2

theorem besselEnergy_def (s : ℝ) (f : Lp X 2 (volume : Measure E)) :
    besselEnergy s f = ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
      ‖(𝓕 (complexificationLp E X f) : Lp (WithLp 2 (Complexification X)) 2
        (volume : Measure E)) ξ‖ₑ ^ 2 :=
  (rfl)

/-- **Plancherel** in the form `‖f‖² = ∫ ‖f̂‖²`, as extended reals. -/
private theorem enorm_sq_eq_lintegral_fourier {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (f : Lp F 2 (volume : Measure E)) :
    ‖f‖ₑ ^ 2 = ∫⁻ ξ, ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
  simpa using Lp.eHomogeneousSobolevNorm_sq le_rfl f

/-- The `H⁰` energy is the squared `L²` norm. -/
theorem besselEnergy_zero (f : Lp X 2 (volume : Measure E)) : besselEnergy 0 f = ‖f‖ₑ ^ 2 := by
  rw [besselEnergy_def, ← LinearIsometry.eNorm_map (complexificationLp E X) f,
    enorm_sq_eq_lintegral_fourier]
  simp

/-- The energies increase with the order. -/
theorem besselEnergy_mono {s t : ℝ} (hst : s ≤ t) (f : Lp X 2 (volume : Measure E)) :
    besselEnergy s f ≤ besselEnergy t f := by
  refine lintegral_mono fun ξ ↦ ?_
  gcongr
  exact le_add_of_nonneg_right (by positivity)

/-- The complexification commutes with convolution. -/
private theorem complexificationLp_convolutionLp (k : E → ℝ) (f : Lp X 2 (volume : Measure E)) :
    complexificationLp E X (convolutionLp (p := 2) ENNReal.ofNat_ne_top k volume f) =
      convolutionLp (p := 2) ENNReal.ofNat_ne_top k volume (complexificationLp E X f) := by
  rw [complexificationLp_eq_compLp, complexificationLp_eq_compLp]
  exact compLpL_convolutionLp ENNReal.ofNat_ne_top k _ f

/-- **Plancherel for the smoothed Bessel kernels**: `‖kₙ ⋆ f‖₂² = ∫ φₙ(ξ)² ‖f̂(ξ)‖² dξ`. -/
theorem ofReal_norm_convolutionLp_gaussBesselKernel_sq (s : ℝ) (n : ℕ)
    (f : Lp X 2 (volume : Measure E)) :
    ENNReal.ofReal
        (‖convolutionLp (p := 2) ENNReal.ofNat_ne_top (gaussBesselKernel s n) volume f‖ ^ 2) =
      ∫⁻ ξ, ENNReal.ofReal (gaussBesselSymbol s n ξ ^ 2) *
        ‖(𝓕 (complexificationLp E X f) : Lp (WithLp 2 (Complexification X)) 2
          (volume : Measure E)) ξ‖ₑ ^ 2 := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    ← LinearIsometry.eNorm_map (complexificationLp E X), complexificationLp_convolutionLp,
    enorm_sq_eq_lintegral_fourier]
  refine lintegral_congr_ae ?_
  filter_upwards [coeFn_fourier_convolutionLp (integrable_gaussBesselKernel (E := E) s n)
    (complexificationLp E X f)] with ξ hξ
  rw [hξ, fourier_gaussBesselKernel, eNorm_smul, mul_pow, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (gaussBesselSymbol_nonneg s n ξ), ENNReal.ofReal_pow
      (gaussBesselSymbol_nonneg s n ξ)]

/-- The squared norms `‖kₙ ⋆ f‖₂²` are at most the `Hˢ` energy. -/
theorem ofReal_norm_convolutionLp_gaussBesselKernel_sq_le (s : ℝ) (n : ℕ)
    (f : Lp X 2 (volume : Measure E)) :
    ENNReal.ofReal
        (‖convolutionLp (p := 2) ENNReal.ofNat_ne_top (gaussBesselKernel s n) volume f‖ ^ 2) ≤
      besselEnergy s f := by
  rw [ofReal_norm_convolutionLp_gaussBesselKernel_sq]
  exact lintegral_mono fun ξ ↦ by gcongr; exact gaussBesselSymbol_sq_le s n ξ

/-- The squared norms `‖kₙ ⋆ f‖₂²` increase with `n`. -/
theorem monotone_ofReal_norm_convolutionLp_gaussBesselKernel_sq (s : ℝ)
    (f : Lp X 2 (volume : Measure E)) :
    Monotone fun n : ℕ ↦ ENNReal.ofReal
      (‖convolutionLp (p := 2) ENNReal.ofNat_ne_top (gaussBesselKernel s n) volume f‖ ^ 2) := by
  intro m n hmn
  simp only [ofReal_norm_convolutionLp_gaussBesselKernel_sq]
  refine lintegral_mono fun ξ ↦ ?_
  gcongr
  · exact gaussBesselSymbol_nonneg s m ξ
  · exact gaussBesselSymbol_mono s ξ hmn

/-- **The `Hˢ` energy is the supremum of the squared norms `‖kₙ ⋆ f‖₂²`.** -/
theorem iSup_ofReal_norm_convolutionLp_gaussBesselKernel_sq (s : ℝ)
    (f : Lp X 2 (volume : Measure E)) :
    ⨆ n : ℕ, ENNReal.ofReal
        (‖convolutionLp (p := 2) ENNReal.ofNat_ne_top (gaussBesselKernel s n) volume f‖ ^ 2) =
      besselEnergy s f := by
  simp only [ofReal_norm_convolutionLp_gaussBesselKernel_sq]
  rw [← lintegral_iSup' (fun n ↦ by fun_prop) (.of_forall fun ξ m n hmn ↦ by
    dsimp only
    gcongr
    · exact gaussBesselSymbol_nonneg s m ξ
    · exact gaussBesselSymbol_mono s ξ hmn)]
  refine lintegral_congr fun ξ ↦ ?_
  rw [← ENNReal.iSup_mul]
  congr 1
  refine tendsto_nhds_unique (tendsto_atTop_iSup fun m n hmn ↦ ?_)
    ((ENNReal.continuous_ofReal.tendsto _).comp (tendsto_gaussBesselSymbol_sq s ξ))
  gcongr
  · exact gaussBesselSymbol_nonneg s m ξ
  · exact gaussBesselSymbol_mono s ξ hmn

/-! ### The energies along the Sobolev scale -/

/-- The partial derivatives of a real field with an `L²` gradient on the Fourier side:
`∑ᵢ ‖(∂ᵢ f)^(ξ)‖² = (2π‖ξ‖)² ‖f̂(ξ)‖²` for an orthonormal basis `(bᵢ)`, with `∂ᵢ f = D bᵢ`. -/
private theorem sum_enorm_fourier_complexificationLp_apply_sq_ae_eq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {f : Lp X 2 (volume : Measure E)}
    {D : Lp (E →L[ℝ] X) 2 (volume : Measure E)} (hD : HasWeakFDerivOn volume ⊤ f D) :
    (fun ξ ↦ ∑ i, ‖(𝓕 (complexificationLp E X ((ContinuousLinearMap.apply ℝ X (b i)).compLp D)) :
        Lp (WithLp 2 (Complexification X)) 2 (volume : Measure E)) ξ‖ₑ ^ 2) =ᵐ[volume]
      fun ξ ↦ ENNReal.ofReal ((2 * π * ‖ξ‖) ^ 2) *
        ‖(𝓕 (complexificationLp E X f) : Lp (WithLp 2 (Complexification X)) 2
          (volume : Measure E)) ξ‖ₑ ^ 2 := by
  set L : X →L[ℝ] WithLp 2 (Complexification X) :=
    (WithLp.complexificationOfRealₗᵢ X).toContinuousLinearMap
  have hd (i : ι) : ∂_{b i} (Lp.toTemperedDistribution (complexificationLp E X f)) =
      Lp.toTemperedDistribution
        (complexificationLp E X ((ContinuousLinearMap.apply ℝ X (b i)).compLp D)) := by
    rw [complexificationLp_eq_compLp, complexificationLp_eq_compLp,
      hD.lineDerivOp_toTemperedDistribution_compLp_eq (Lp.memLp D) L (b i)]
    congr 1
    refine Lp.ext ?_
    filter_upwards [(L.comp (ContinuousLinearMap.apply ℝ X (b i))).coeFn_compLp'
        ((Lp.memLp D).toLp D), (Lp.memLp D).coeFn_toLp,
      L.coeFn_compLp' ((ContinuousLinearMap.apply ℝ X (b i)).compLp D),
      (ContinuousLinearMap.apply ℝ X (b i)).coeFn_compLp' D] with x h₁ h₂ h₃ h₄
    rw [h₁, h₃, ContinuousLinearMap.comp_apply, h₂, h₄]
  have hv := Lp.fourier_toTemperedDistribution_eq (complexificationLp E X f)
  have hpt (i : ι) : (fun ξ ↦ ‖(𝓕 (complexificationLp E X
      ((ContinuousLinearMap.apply ℝ X (b i)).compLp D)) :
        Lp (WithLp 2 (Complexification X)) 2 (volume : Measure E)) ξ‖ₑ ^ 2) =ᵐ[volume]
      fun ξ ↦ ENNReal.ofReal ((2 * π) ^ 2 * ⟪ξ, b i⟫ ^ 2) *
        ‖(𝓕 (complexificationLp E X f) : Lp (WithLp 2 (Complexification X)) 2
          (volume : Measure E)) ξ‖ₑ ^ 2 := by
    filter_upwards [Lp.fourier_ae_eq_of_lineDerivOp_eq hv (hd i)] with ξ hξ
    rw [hξ, eNorm_smul, mul_pow, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    congr 2
    simp [Complex.norm_real, mul_pow, abs_of_pos pi_pos]
  filter_upwards [ae_all_iff.2 hpt] with ξ hξ
  simp_rw [hξ]
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity, ← Finset.mul_sum,
    b.sum_sq_inner_left, mul_pow]
  congr 2
  ring

/-- **One derivative more.** For a real field with an `L²` gradient `D` and an orthonormal basis
`(bᵢ)`, `‖f‖²_{H^{s+1}} = ‖f‖²_{Hˢ} + (2π)⁻² ∑ᵢ ‖∂ᵢ f‖²_{Hˢ}`, with `∂ᵢ f = D bᵢ`. -/
theorem besselEnergy_add_one {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (s : ℝ)
    {f : Lp X 2 (volume : Measure E)} {D : Lp (E →L[ℝ] X) 2 (volume : Measure E)}
    (hD : HasWeakFDerivOn volume ⊤ f D) :
    besselEnergy (s + 1) f = besselEnergy s f + ENNReal.ofReal ((2 * π) ^ 2)⁻¹ *
      ∑ i, besselEnergy s ((ContinuousLinearMap.apply ℝ X (b i)).compLp D) := by
  have hsum : ∑ i, besselEnergy s ((ContinuousLinearMap.apply ℝ X (b i)).compLp D) =
      ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s * (2 * π * ‖ξ‖) ^ 2) *
        ‖(𝓕 (complexificationLp E X f) : Lp (WithLp 2 (Complexification X)) 2
          (volume : Measure E)) ξ‖ₑ ^ 2 := by
    simp only [besselEnergy_def]
    rw [← lintegral_finsetSum' _ fun i _ ↦ by fun_prop]
    refine lintegral_congr_ae ?_
    filter_upwards [sum_enorm_fourier_complexificationLp_apply_sq_ae_eq b hD] with ξ hξ
    rw [← Finset.mul_sum, hξ, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  rw [hsum, besselEnergy_def, besselEnergy_def, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left' (by fun_prop)]
  refine lintegral_congr fun ξ ↦ ?_
  rw [← mul_assoc, ← add_mul, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), rpow_add (by positivity), rpow_one]
  congr 2
  field_simp

/-- **Interpolation.** `‖f‖⁴_{H^{(s+t)/2}} ≤ ‖f‖²_{Hˢ} ‖f‖²_{Hᵗ}`, by the Cauchy–Schwarz
inequality on the Fourier side. -/
theorem besselEnergy_midpoint_sq_le (s t : ℝ) (f : Lp X 2 (volume : Measure E)) :
    besselEnergy ((s + t) / 2) f ^ 2 ≤ besselEnergy s f * besselEnergy t f := by
  set e : E → ℝ≥0∞ := fun ξ ↦ ‖(𝓕 (complexificationLp E X f) :
    Lp (WithLp 2 (Complexification X)) 2 (volume : Measure E)) ξ‖ₑ
  have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hsq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hAB (ξ : E) : (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * e ξ ^ 2) ^ (1 / 2 : ℝ) *
      (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ t) * e ξ ^ 2) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((s + t) / 2)) * e ξ ^ 2 := by
    have hw : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
    have he : (e ξ ^ 2) ^ (1 / 2 : ℝ) = e ξ := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rw [ENNReal.mul_rpow_of_nonneg _ _ h12, ENNReal.mul_rpow_of_nonneg _ _ h12, he,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) h12,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) h12, ← rpow_mul hw.le, ← rpow_mul hw.le,
      mul_mul_mul_comm, ← ENNReal.ofReal_mul (by positivity), ← rpow_add hw, ← pow_two]
    have hst : s * (1 / 2) + t * (1 / 2) = (s + t) / 2 := by ring
    rw [hst]
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := volume)
    (f := fun ξ ↦ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * e ξ ^ 2)
    (g := fun ξ ↦ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ t) * e ξ ^ 2) (by fun_prop) (by fun_prop)
    h12 h12 (by norm_num)
  simp_rw [hAB] at h
  calc besselEnergy ((s + t) / 2) f ^ 2
      ≤ (besselEnergy s f ^ (1 / 2 : ℝ) * besselEnergy t f ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h 2
    _ = besselEnergy s f * besselEnergy t f := by rw [mul_pow, hsq, hsq]

/-! ### Mathlib's `Hˢ` -/

section Complex

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **Plancherel's formula for an `L²` function in `Hˢ`**, `s ≥ 0`: its squared norm in Mathlib's
Bessel-potential space is `∫ (1 + ‖ξ‖²)^s ‖ĝ(ξ)‖² dξ`. -/
theorem ofReal_norm_toBesselPotentialSpace_sq {s : ℝ} (hs : 0 ≤ s)
    {g : Lp F 2 (volume : Measure E)} (hg : TemperedDistribution.MemSobolev s 2 (g : 𝓢'(E, F))) :
    ENNReal.ofReal (‖hg.toBesselPotentialSpace‖ ^ 2) =
      ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
        ‖(𝓕 g : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
  set u := hg.toBesselPotentialSpace
  have hu : BesselPotentialSpace.inclusionLp hs u = g :=
    (BesselPotentialSpace.inclusionLp_eq_iff hs).2 hg.toBesselPotentialSpace_toDistr.symm
  rw [BesselPotentialSpace.norm_sq_eq_integral_one_add_norm_sq_rpow_mul_norm_fourierFun_sq,
    ofReal_integral_eq_lintegral_ofReal
      (BesselPotentialSpace.integrable_one_add_norm_sq_rpow_mul_norm_fourierFun_sq u)
      (.of_forall fun ξ ↦ by positivity)]
  refine lintegral_congr_ae ?_
  filter_upwards [BesselPotentialSpace.coeFn_fourier_inclusionLp hs u] with ξ hξ
  rw [hu] at hξ
  rw [← hξ, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

end Complex

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `(2π‖ξ‖)^{2s} ≤ (2π)^{2s} (1 + ‖ξ‖²)^s` for `s ≥ 0`. -/
private theorem two_pi_mul_norm_rpow_sq_le {s : ℝ} (hs : 0 ≤ s) (ξ : E) :
    ((2 * π * ‖ξ‖) ^ s) ^ 2 ≤ ((2 * π) ^ s) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ s := by
  rw [mul_rpow (by positivity) (norm_nonneg _), mul_pow]
  gcongr
  calc (‖ξ‖ ^ s) ^ 2 = (‖ξ‖ ^ 2) ^ s := by
        rw [← rpow_natCast, ← rpow_mul (norm_nonneg _), mul_comm, rpow_mul (norm_nonneg _)]
        norm_cast
    _ ≤ (1 + ‖ξ‖ ^ 2) ^ s := rpow_le_rpow (by positivity) (by linarith) hs

/-- For `s ≥ 0`, the `Hˢ` energy of a real field is the squared norm of its complexification in
Mathlib's Bessel-potential space. -/
theorem besselEnergy_eq_ofReal_norm_sq {s : ℝ} (hs : 0 ≤ s) {f : Lp X 2 (volume : Measure E)}
    (hf : TemperedDistribution.MemSobolev s 2 ((complexificationLp E X f :
      Lp (WithLp 2 (Complexification X)) 2 (volume : Measure E)) :
        𝓢'(E, WithLp 2 (Complexification X)))) :
    besselEnergy s f = ENNReal.ofReal (‖hf.toBesselPotentialSpace‖ ^ 2) :=
  (ofReal_norm_toBesselPotentialSpace_sq hs hf).symm

/-- **`Hˢ` and the energy.** For `s ≥ 0`, a real field `f ∈ L²` lies in `Hˢ`, that is, its
complexification does, if and only if its `Hˢ` energy is finite. -/
theorem besselEnergy_ne_top_iff {s : ℝ} (hs : 0 ≤ s) (f : Lp X 2 (volume : Measure E)) :
    besselEnergy s f ≠ ∞ ↔ TemperedDistribution.MemSobolev s 2 ((complexificationLp E X f :
      Lp (WithLp 2 (Complexification X)) 2 (volume : Measure E)) :
        𝓢'(E, WithLp 2 (Complexification X))) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← Lp.eHomogeneousSobolevNorm_ne_top_iff_memSobolev hs]
    have hle : Lp.eHomogeneousSobolevNorm (complexificationLp E X f) s ^ 2 ≤
        ENNReal.ofReal (((2 * π) ^ s) ^ 2) * besselEnergy s f := by
      rw [Lp.eHomogeneousSobolevNorm_sq_eq_lintegral, besselEnergy_def,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun ξ ↦ ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      gcongr
      exact two_pi_mul_norm_rpow_sq_le hs ξ
    intro htop
    rw [htop, ENNReal.top_pow two_ne_zero, top_le_iff] at hle
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h hle
  · rw [besselEnergy_eq_ofReal_norm_sq hs h]
    exact ENNReal.ofReal_ne_top

end TauCeti
