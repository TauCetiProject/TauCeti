/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.Sobolev
public import TauCeti.Analysis.Fourier.Laplacian.Symbol
public import TauCeti.Analysis.Fourier.LpSpace
public import TauCeti.MeasureTheory.Function.Lp.Translation
public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.MeasureTheory.Function.Lp.LinearIsometry
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.FourierCharDeriv
import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.HilbertSchmidt

/-!
# Homogeneous Sobolev seminorms of `L²` functions

For a function `f ∈ L²(E; F)` on a finite-dimensional real inner product space `E`, with values in
a complex Hilbert space `F`, and a real `s`, the homogeneous Sobolev seminorm is

`|f|_{\dot H^s} = ‖ ‖2πξ‖ˢ 𝓕 f ‖_{L²}`,

where `𝓕` is Mathlib's Fourier transform on `L²`, normalized by `𝓕 f(ξ) = ∫ e^{-2πi⟪x, ξ⟫} f(x) dx`.
In this normalization the derivative `∂ₘ` has symbol `2πi⟪ξ, m⟫`, so the factor `2π` makes
`|f|_{\dot H^1}` the `L²` norm of the gradient of `f`. The seminorm is recorded as an extended
nonnegative real, `MeasureTheory.Lp.eHomogeneousSobolevNorm f s`, which is infinite exactly when
`‖2πξ‖ˢ 𝓕 f` is not square integrable; no homogeneous Sobolev space is formed. These seminorms
measure the size of initial data in scale-invariant form: under `f ↦ f(λ ·)` the seminorm
`|f|_{\dot H^s}` scales by `λ^{s - d/2}`, so for the Navier–Stokes equations in dimension three the
critical one is `|u₀|_{\dot H^{1/2}}`.

## Main declarations

* `MeasureTheory.Lp.eHomogeneousSobolevNorm f s`: the seminorm `|f|_{\dot H^s}`.
* `MeasureTheory.Lp.eHomogeneousSobolevNorm_zero_left`,
  `MeasureTheory.Lp.eHomogeneousSobolevNorm_smul`,
  `MeasureTheory.Lp.eHomogeneousSobolevNorm_add_le`:
  `f ↦ |f|_{\dot H^s}` vanishes at zero, is absolutely homogeneous and satisfies the triangle
  inequality.
* `MeasureTheory.Lp.eHomogeneousSobolevNorm_sq`: for `s ≥ 0`,
  `|f|²_{\dot H^s} = ∫ (2π‖ξ‖)^{2s} ‖𝓕 f(ξ)‖² dξ`.
* `MeasureTheory.Lp.eHomogeneousSobolevNorm_ne_top_iff_memSobolev`: for `s ≥ 0`, `|f|_{\dot H^s}` is
  finite if and only if `f` is in the Bessel-potential space `Hˢ`.
* `MeasureTheory.Lp.eHomogeneousSobolevNorm_zero`: Plancherel, `|f|_{\dot H^0} = ‖f‖_{L²}`.
* `MeasureTheory.Lp.eHomogeneousSobolevNorm_one_sq`: if the distributional derivatives
  `∂_{bᵢ} f` along an orthonormal basis `(bᵢ)` are the `L²` functions `dᵢ`, then
  `|f|²_{\dot H^1} = ∑ᵢ ‖dᵢ‖²_{L²}`, the squared `L²` norm of the gradient.
* `SchwartzMap.eNorm_sqrtNegLaplacianFourierToLp` identifies the extended norm of `D f̂` with the
  order-one homogeneous Sobolev seminorm; `SchwartzMap.norm_sqrtNegLaplacianFourierToLp_sq`
  identifies its squared norm with the gradient energy.
* `MeasureTheory.Lp.memLp_sqrtNegLaplacianSymbol_smul_fourier_iff`: `ξ ↦ 2π ‖ξ‖ 𝓕 f(ξ)` is
  square integrable exactly when `|f|_{\dot H^1}` is finite, and then an `L²` representative of it
  has norm `|f|_{\dot H^1}` (`MeasureTheory.Lp.eNorm_eq_eHomogeneousSobolevNorm_of_ae_eq`) and is
  the Fourier transform of an `L²` function
  (`MeasureTheory.Lp.exists_fourier_ae_eq_sqrtNegLaplacianSymbol_smul`).
* `MeasureTheory.Lp.enorm_translateLp_sub_le`: `‖f (· + h) - f‖_{L²} ≤ ‖h‖ |f|_{\dot H^1}`.
* `TauCeti.HasWeakFDerivOn.eHomogeneousSobolevNorm_one_eq_eLpNorm_hilbertSchmidtNorm`: for a
  function `f ∈ L²` with values in a real Hilbert space and a weak derivative `D ∈ L²`, the
  seminorm `|f|_{\dot H^1}` of its complexification is the `L²` norm of `x ↦ ‖D x‖_HS`.
* `MeasureTheory.Lp.eHomogeneousSobolevNorm_le_rpow_mul_rpow`: the interpolation inequality
  `|f|_{\dot H^{(1-θ)s₀ + θs₁}} ≤ |f|_{\dot H^{s₀}}^{1-θ} |f|_{\dot H^{s₁}}^θ` for `s₀, s₁ ≥ 0`
  and `θ ∈ [0, 1]`.
* `MeasureTheory.Lp.eHomogeneousSobolevNorm_half_sq_le`: its case
  `|f|²_{\dot H^{1/2}} ≤ ‖f‖_{L²} |f|_{\dot H^1}`.

## References

* T. Tao, *254A: Incompressible fluid equations*, lecture notes, 2018, Notes 1: the homogeneous
  Sobolev norms of the critical Navier–Stokes theory.
* H. Bahouri, J.-Y. Chemin, R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Springer, 2011, §1.3.1: homogeneous Sobolev spaces and their interpolation
  inequality.
-/

public section

noncomputable section

namespace MeasureTheory.Lp

open Real TemperedDistribution
open scoped ENNReal FourierTransform LineDeriv RealInnerProductSpace SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- The **homogeneous Sobolev seminorm** `|f|_{\dot H^s} = ‖ ‖2πξ‖ˢ 𝓕 f ‖_{L²}` of `f ∈ L²(E; F)`,
as an extended nonnegative real. It is infinite when `‖2πξ‖ˢ 𝓕 f` is not square integrable. With the
factor `2π`, `|f|_{\dot H^1}` is the `L²` norm of the gradient of `f`
(`MeasureTheory.Lp.eHomogeneousSobolevNorm_one_sq`). -/
def eHomogeneousSobolevNorm (f : Lp F 2 (volume : Measure E)) (s : ℝ) : ℝ≥0∞ :=
  eLpNorm (fun ξ ↦ (2 * π * ‖ξ‖) ^ s • (𝓕 f : Lp F 2 (volume : Measure E)) ξ) 2 volume

/-- The defining formula `|f|_{\dot H^s} = ‖ ‖2πξ‖ˢ 𝓕 f ‖_{L²}`. -/
theorem eHomogeneousSobolevNorm_def (f : Lp F 2 (volume : Measure E)) (s : ℝ) :
    eHomogeneousSobolevNorm f s =
      eLpNorm (fun ξ ↦ (2 * π * ‖ξ‖) ^ s • (𝓕 f : Lp F 2 (volume : Measure E)) ξ) 2 volume :=
  (rfl)

/-- The homogeneous seminorms of the zero function vanish: `|0|_{\dot H^s} = 0`. -/
@[simp]
theorem eHomogeneousSobolevNorm_zero_left (s : ℝ) :
    eHomogeneousSobolevNorm (0 : Lp F 2 (volume : Measure E)) s = 0 := by
  rw [eHomogeneousSobolevNorm_def, FourierTransform.fourier_zero]
  refine (eLpNorm_congr_ae ?_).trans eLpNorm_zero
  filter_upwards [Lp.coeFn_zero F 2 (volume : Measure E)] with ξ hξ
  rw [hξ, Pi.zero_apply, smul_zero]

/-- The homogeneous seminorms are absolutely homogeneous: `|c • f|_{\dot H^s} = ‖c‖ |f|_{\dot H^s}`
for `c : ℂ`. -/
@[simp]
theorem eHomogeneousSobolevNorm_smul (c : ℂ) (f : Lp F 2 (volume : Measure E)) (s : ℝ) :
    eHomogeneousSobolevNorm (c • f) s = ‖c‖ₑ * eHomogeneousSobolevNorm f s := by
  rw [eHomogeneousSobolevNorm_def, eHomogeneousSobolevNorm_def, FourierTransform.fourier_smul,
    ← eLpNorm_const_smul]
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c (𝓕 f : Lp F 2 (volume : Measure E))] with ξ hξ
  simp [hξ, smul_comm c]

/-- **The triangle inequality** for the homogeneous seminorms:
`|f + g|_{\dot H^s} ≤ |f|_{\dot H^s} + |g|_{\dot H^s}`. -/
theorem eHomogeneousSobolevNorm_add_le (f g : Lp F 2 (volume : Measure E)) (s : ℝ) :
    eHomogeneousSobolevNorm (f + g) s ≤
      eHomogeneousSobolevNorm f s + eHomogeneousSobolevNorm g s := by
  rw [eHomogeneousSobolevNorm_def, eHomogeneousSobolevNorm_def, eHomogeneousSobolevNorm_def,
    FourierTransform.fourier_add]
  refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_add_le one_le_two)
  filter_upwards [Lp.coeFn_add (𝓕 f : Lp F 2 (volume : Measure E)) (𝓕 g)] with ξ hξ
  simp only [hξ, Pi.add_apply, smul_add]

/-- **The Fourier integral of a homogeneous Sobolev seminorm.** For `s ≥ 0`,
`|f|²_{\dot H^s} = ∫ (2π‖ξ‖)^{2s} ‖𝓕 f(ξ)‖² dξ`. -/
theorem eHomogeneousSobolevNorm_sq {s : ℝ} (hs : 0 ≤ s) (f : Lp F 2 (volume : Measure E)) :
    eHomogeneousSobolevNorm f s ^ 2 = ∫⁻ ξ, ENNReal.ofReal (2 * π * ‖ξ‖) ^ (2 * s) *
      ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
  have hmeas : AEStronglyMeasurable
      (fun ξ : E ↦ (2 * π * ‖ξ‖) ^ s • (𝓕 f : Lp F 2 (volume : Measure E)) ξ) volume :=
    (by fun_prop : Measurable fun ξ : E ↦ (2 * π * ‖ξ‖) ^ s).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable _)
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hmeas
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] at h
  rw [eHomogeneousSobolevNorm_def, h]
  refine lintegral_congr fun ξ ↦ ?_
  rw [eNorm_smul, Real.eNorm_of_nonneg (by positivity), mul_pow,
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hs, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul, Nat.cast_ofNat, mul_comm s]

/-- **`Hˢ` and the homogeneous seminorm.** For `s ≥ 0`, a function `f ∈ L²` is in the
Bessel-potential space `Hˢ` if and only if `|f|_{\dot H^s}` is finite. -/
theorem eHomogeneousSobolevNorm_ne_top_iff_memSobolev {s : ℝ} (hs : 0 ≤ s)
    (f : Lp F 2 (volume : Measure E)) :
    eHomogeneousSobolevNorm f s ≠ ∞ ↔ MemSobolev s 2 (f : 𝓢'(E, F)) := by
  have hm : AEStronglyMeasurable
      (fun ξ : E ↦ (2 * π * ‖ξ‖) ^ s • (𝓕 f : Lp F 2 (volume : Measure E)) ξ) volume :=
    (by fun_prop : Measurable fun ξ : E ↦ (2 * π * ‖ξ‖) ^ s).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable _)
  have hg : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  rw [memSobolev_iff_exists_smulLeftCLM_fourier, eHomogeneousSobolevNorm_def,
    Lp.fourier_toTemperedDistribution_eq]
  constructor
  · intro h
    have hmem : MemLp (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) •
        (𝓕 f : Lp F 2 (volume : Measure E)) ξ) 2 volume := by
      refine (((Lp.memLp (𝓕 f)).norm.add (memLp_iff.2 h.lt_top).norm).const_mul
        (2 ^ (s / 2))).mono (hg.1.continuous.aestronglyMeasurable.smul
          (Lp.aestronglyMeasurable _)) (.of_forall fun ξ ↦ ?_)
      have hw := Real.one_add_sq_rpow_le_two_rpow_mul_one_add_mul_abs_rpow ‖ξ‖
        (by linarith [two_le_pi] : 1 ≤ 2 * π) hs
      rw [abs_norm] at hw
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Pi.add_apply,
        norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (s / 2)),
        Real.norm_of_nonneg (by positivity), norm_smul, Real.norm_of_nonneg (by positivity)]
      calc _ ≤ 2 ^ (s / 2) * (1 + (2 * π * ‖ξ‖) ^ s) *
            ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ := by gcongr
        _ = _ := by ring
    refine ⟨hmem.toLp _, ?_⟩
    exact ((toTemperedDistribution_eq_smulLeftCLM_iff hg _ _).2 hmem.coeFn_toLp).symm
  · rintro ⟨g, h⟩
    have hgf := (toTemperedDistribution_eq_smulLeftCLM_iff hg g (𝓕 f)).1 h.symm
    refine ((eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := (2 * π) ^ s) (g := g) hm ?_ 2).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top g))).ne
    filter_upwards [hgf] with ξ hξ
    rw [hξ, norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), mul_rpow (by positivity) (norm_nonneg ξ), ← mul_assoc]
    gcongr
    rw [← sq_rpow_div_two (norm_nonneg ξ)]
    exact rpow_le_rpow (by positivity) (by linarith) (by positivity)

/-- **Plancherel's identity** for the homogeneous seminorm of order zero:
`|f|_{\dot H^0} = ‖f‖_{L²}`. -/
@[simp]
theorem eHomogeneousSobolevNorm_zero (f : Lp F 2 (volume : Measure E)) :
    eHomogeneousSobolevNorm f 0 = ‖f‖ₑ := by
  simp only [eHomogeneousSobolevNorm_def, Real.rpow_zero, one_smul]
  rw [← Lp.eNorm_def, ← ofReal_norm, Lp.norm_fourier_eq, ofReal_norm]

/-- **The homogeneous seminorm of order one is the `L²` norm of the gradient.** If `(bᵢ)` is an
orthonormal basis of `E` and the distributional derivatives `∂_{bᵢ} f` of `f ∈ L²` are the `L²`
functions `dᵢ`, then `|f|²_{\dot H^1} = ∑ᵢ ‖dᵢ‖²_{L²}`. -/
theorem eHomogeneousSobolevNorm_one_sq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (f : Lp F 2 (volume : Measure E)) {d : ι → Lp F 2 (volume : Measure E)}
    (hd : ∀ i, ∂_{b i} (f : 𝓢'(E, F)) = d i) :
    eHomogeneousSobolevNorm f 1 ^ 2 = ∑ i, ‖d i‖ₑ ^ 2 := by
  -- On the Fourier side `‖𝓕 dᵢ(ξ)‖² = (2π)² ⟪ξ, bᵢ⟫² ‖𝓕 f(ξ)‖²`, and `∑ᵢ ⟪ξ, bᵢ⟫² = ‖ξ‖²`.
  have hfour (g : Lp F 2 (volume : Measure E)) :
      ‖g‖ₑ ^ 2 = ∫⁻ ξ, ‖(𝓕 g : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
    simpa using eHomogeneousSobolevNorm_sq le_rfl g
  have hv := Lp.fourier_toTemperedDistribution_eq f
  have hpt (i : ι) : (fun ξ ↦ ‖(𝓕 (d i) : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2) =ᵐ[volume]
      fun ξ ↦ ENNReal.ofReal ((2 * π) ^ 2 * ⟪ξ, b i⟫ ^ 2) *
        ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
    filter_upwards [Lp.fourier_ae_eq_of_lineDerivOp_eq hv (hd i)] with ξ hξ
    rw [hξ, eNorm_smul, mul_pow, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    congr 2
    simp [Complex.norm_real, mul_pow, abs_of_pos pi_pos]
  simp_rw [hfour, fun i ↦ lintegral_congr_ae (hpt i)]
  rw [← lintegral_finsetSum' _ fun i _ ↦ by fun_prop, eHomogeneousSobolevNorm_sq zero_le_one]
  refine lintegral_congr fun ξ ↦ ?_
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity, ← Finset.mul_sum,
    b.sum_sq_inner_left, mul_one, ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity), mul_pow]

/-- **Interpolation of homogeneous seminorms.** For `s₀, s₁ ≥ 0` and `θ ∈ [0, 1]`,
`|f|_{\dot H^{(1-θ)s₀ + θs₁}} ≤ |f|_{\dot H^{s₀}}^{1-θ} |f|_{\dot H^{s₁}}^θ`: the map
`s ↦ log |f|_{\dot H^s}` is convex on `[0, ∞)`. -/
theorem eHomogeneousSobolevNorm_le_rpow_mul_rpow {s₀ s₁ θ : ℝ} (hs₀ : 0 ≤ s₀) (hs₁ : 0 ≤ s₁)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (f : Lp F 2 (volume : Measure E)) :
    eHomogeneousSobolevNorm f ((1 - θ) * s₀ + θ * s₁) ≤
      eHomogeneousSobolevNorm f s₀ ^ (1 - θ) * eHomogeneousSobolevNorm f s₁ ^ θ := by
  have hθ' : 0 ≤ 1 - θ := sub_nonneg.2 hθ₁
  have hsq (x : ℝ≥0∞) (r : ℝ) : (x ^ r) ^ 2 = (x ^ 2) ^ r := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast x, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      mul_comm]
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow, hsq, hsq,
    eHomogeneousSobolevNorm_sq (by positivity), eHomogeneousSobolevNorm_sq hs₀,
    eHomogeneousSobolevNorm_sq hs₁]
  -- Hölder's inequality with exponents `1/(1-θ)` and `1/θ` for the measure `‖𝓕 f‖² dξ`.
  refine le_of_eq_of_le (lintegral_congr fun ξ ↦ ?_)
    (ENNReal.lintegral_mul_norm_pow_le (by fun_prop) (by fun_prop) hθ' hθ₀ (sub_add_cancel 1 θ))
  rw [ENNReal.mul_rpow_of_nonneg _ _ hθ', ENNReal.mul_rpow_of_nonneg _ _ hθ₀, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, mul_mul_mul_comm, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity)
    (by positivity), ← ENNReal.rpow_add_of_nonneg _ _ hθ' hθ₀, sub_add_cancel, ENNReal.rpow_one]
  ring_nf

/-- **The interpolation inequality at order one half**:
`|f|²_{\dot H^{1/2}} ≤ ‖f‖_{L²} |f|_{\dot H^1}`.
Together with `MeasureTheory.Lp.eHomogeneousSobolevNorm_one_sq` this is
`|f|²_{\dot H^{1/2}} ≤ ‖f‖_{L²} ‖∇f‖_{L²}`. -/
theorem eHomogeneousSobolevNorm_half_sq_le (f : Lp F 2 (volume : Measure E)) :
    eHomogeneousSobolevNorm f (1 / 2) ^ 2 ≤ ‖f‖ₑ * eHomogeneousSobolevNorm f 1 := by
  have h := eHomogeneousSobolevNorm_le_rpow_mul_rpow le_rfl zero_le_one (θ := 1 / 2)
    (by norm_num) (by norm_num) f
  have hs : (1 - 1 / 2 : ℝ) * 0 + 1 / 2 * 1 = 1 / 2 := by norm_num
  have hθ : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hs, hθ, eHomogeneousSobolevNorm_zero,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at h
  calc _ ≤ ((‖f‖ₑ * eHomogeneousSobolevNorm f 1) ^ (1 / 2 : ℝ)) ^ 2 := ENNReal.pow_le_pow_left h
    _ = _ := by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

/-- **Translation differences are controlled by the gradient.** For `f ∈ L²`,
`‖f (· + h) - f‖₂ ≤ ‖h‖ |f|_{\dot H^1}`. -/
theorem enorm_translateLp_sub_le (h : E) (f : Lp F 2 (volume : Measure E)) :
    ‖volume.translateLp 2 h f - f‖ₑ ≤ ‖h‖ₑ * eHomogeneousSobolevNorm f 1 := by
  rw [← ofReal_norm, ← Lp.norm_fourier_eq, ofReal_norm, Lp.eNorm_def,
    eHomogeneousSobolevNorm_def, ← eNorm_norm h, ← eLpNorm_const_smul,
    FourierTransform.fourier_sub]
  refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
  filter_upwards [Lp.coeFn_sub (𝓕 (volume.translateLp 2 h f) : Lp F 2 (volume : Measure E)) (𝓕 f),
    coeFn_fourier_translateLp h f] with ξ h₁ h₂
  have hchar := Real.norm_fourierChar_sub_fourierChar_le ⟪h, ξ⟫ 0
  rw [AddChar.map_zero_eq_one, Circle.coe_one, sub_zero] at hchar
  have hsub (c : ℂ) (v : F) : c • v - v = (c - 1) • v := by rw [sub_smul, one_smul]
  rw [h₁, Pi.sub_apply, h₂, Pi.smul_apply, Real.rpow_one, norm_smul, norm_smul, norm_norm,
    Real.norm_of_nonneg (by positivity), hsub, norm_smul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖(𝐞 ⟪h, ξ⟫ : ℂ) - 1‖ ≤ 2 * π * |⟪h, ξ⟫| := hchar
    _ ≤ 2 * π * (‖h‖ * ‖ξ‖) := by
      gcongr
      exact abs_real_inner_le_norm h ξ
    _ = ‖h‖ * (2 * π * ‖ξ‖) := by ring

section SqrtNegLaplacian

open TauCeti

/-- `‖2π ‖ξ‖ 𝓕 f‖_{L²} = |f|_{\dot H^1}`. -/
theorem eLpNorm_sqrtNegLaplacianSymbol_smul_fourier (f : Lp F 2 (volume : Measure E)) :
    eLpNorm (fun ξ ↦ sqrtNegLaplacianSymbol ξ • 𝓕 f ξ) 2 volume = eHomogeneousSobolevNorm f 1 := by
  simp [eHomogeneousSobolevNorm_def]

/-- The weighted Fourier transform `ξ ↦ 2π ‖ξ‖ 𝓕 f(ξ)` is square integrable exactly when
`|f|_{\dot H^1} = ‖∇f‖₂` is finite. -/
theorem memLp_sqrtNegLaplacianSymbol_smul_fourier_iff {f : Lp F 2 (volume : Measure E)} :
    MemLp (fun ξ ↦ sqrtNegLaplacianSymbol ξ • 𝓕 f ξ) 2 volume ↔
      eHomogeneousSobolevNorm f 1 ≠ ∞ := by
  rw [memLp_iff, eLpNorm_sqrtNegLaplacianSymbol_smul_fourier, lt_top_iff_ne_top]

/-- An `L²` representative `a` of the weighted Fourier transform `ξ ↦ 2π ‖ξ‖ 𝓕 f(ξ)` has norm
`|f|_{\dot H^1} = ‖∇f‖₂`. -/
theorem eNorm_eq_eHomogeneousSobolevNorm_of_ae_eq {f a : Lp F 2 (volume : Measure E)}
    (ha : a =ᵐ[volume] fun ξ ↦ sqrtNegLaplacianSymbol ξ • 𝓕 f ξ) :
    ‖a‖ₑ = eHomogeneousSobolevNorm f 1 := by
  rw [Lp.eNorm_def, eLpNorm_congr_ae ha, eLpNorm_sqrtNegLaplacianSymbol_smul_fourier]

/-- If the weighted Fourier transform `ξ ↦ 2π ‖ξ‖ 𝓕 f(ξ)` has an `L²` representative, then
`|f|_{\dot H^1}` is finite. -/
theorem eHomogeneousSobolevNorm_ne_top_of_ae_eq {f a : Lp F 2 (volume : Measure E)}
    (ha : a =ᵐ[volume] fun ξ ↦ sqrtNegLaplacianSymbol ξ • 𝓕 f ξ) :
    eHomogeneousSobolevNorm f 1 ≠ ∞ := by
  rw [← eNorm_eq_eHomogeneousSobolevNorm_of_ae_eq ha]
  exact eNorm_ne_top

/-- `D f` exists in `L²` when `|f|_{\dot H^1}` is finite: some `h ∈ L²` has
`𝓕 h = 2π ‖ξ‖ 𝓕 f`. -/
theorem exists_fourier_ae_eq_sqrtNegLaplacianSymbol_smul {f : Lp F 2 (volume : Measure E)}
    (hf : eHomogeneousSobolevNorm f 1 ≠ ∞) :
    ∃ h : Lp F 2 (volume : Measure E),
      𝓕 h =ᵐ[volume] fun ξ ↦ (sqrtNegLaplacianSymbol ξ : ℂ) • 𝓕 f ξ := by
  have hmem : MemLp (fun ξ ↦ (sqrtNegLaplacianSymbol ξ : ℂ) • 𝓕 f ξ) 2 volume := by
    simpa only [Complex.coe_smul] using memLp_sqrtNegLaplacianSymbol_smul_fourier_iff.2 hf
  exact ⟨𝓕⁻ (hmem.toLp _), by rw [FourierTransform.fourier_fourierInv_eq]; exact hmem.coeFn_toLp⟩

end SqrtNegLaplacian

end MeasureTheory.Lp

namespace SchwartzMap

open MeasureTheory TauCeti

open scoped ENNReal FourierTransform LineDeriv SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- The extended norm of `D f̂` equals the order-one homogeneous Sobolev seminorm of `f`. -/
theorem eNorm_sqrtNegLaplacianFourierToLp (f : 𝓢(E, F)) :
    ‖sqrtNegLaplacianFourierToLp f‖ₑ = Lp.eHomogeneousSobolevNorm (f.toLp 2) 1 := by
  rw [Lp.eNorm_def, Lp.eHomogeneousSobolevNorm_def, f.toLp_fourier_eq]
  refine eLpNorm_congr_ae ?_
  filter_upwards [f.coeFn_sqrtNegLaplacianFourierToLp, (𝓕 f).coeFn_toLp 2] with ξ hξ hF
  rw [hξ, hF, Real.rpow_one, sqrtNegLaplacianSymbol_apply]

/-- For a Schwartz map, the squared `L²` norm of `D f̂` is the sum of the squared `L²` norms of
the directional derivatives along a finite orthonormal basis. -/
theorem norm_sqrtNegLaplacianFourierToLp_sq {ι : Type*} [Fintype ι]
    (f : 𝓢(E, F)) (b : OrthonormalBasis ι ℝ E) :
    ‖sqrtNegLaplacianFourierToLp f‖ ^ 2 = ∑ i, ‖(∂_{b i} f).toLp 2‖ ^ 2 := by
  let d (i : ι) : Lp F 2 (volume : Measure E) := (∂_{b i} f).toLp 2
  have hd (i : ι) : ∂_{b i} ((f.toLp 2 : Lp F 2 (volume : Measure E)) :
      𝓢'(E, F)) = d i :=
    lineDerivOp_toTemperedDistribution_eq_of_contDiff (f.smooth 1)
      (f.coeFn_toLp 2) ((∂_{b i} f).coeFn_toLp 2)
  have hs : Lp.eHomogeneousSobolevNorm (f.toLp 2) 1 ^ 2 = ∑ i, ‖d i‖ₑ ^ 2 := by
    apply Lp.eHomogeneousSobolevNorm_one_sq b
    exact hd
  rw [← f.eNorm_sqrtNegLaplacianFourierToLp] at hs
  have hreal := congrArg ENNReal.toReal hs
  rw [ENNReal.toReal_pow, toReal_eNorm,
    ENNReal.toReal_sum (fun i _ ↦ ENNReal.pow_ne_top (eNorm_ne_top (x := d i)))] at hreal
  simpa only [ENNReal.toReal_pow, toReal_eNorm] using hreal

end SchwartzMap

namespace TauCeti

open MeasureTheory TopologicalSpace
open scoped ENNReal LineDeriv SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F]

/-- **The homogeneous seminorm of order one of a real function.** Let `f ∈ L²(E; F)`, with `F` a
real Hilbert space, have a weak derivative `D ∈ L²` on the whole space. Then the seminorm
`|f|_{\dot H^1}`, computed for the complexification of `f`, is the `L²` norm of the pointwise
Hilbert–Schmidt norm of `D`. -/
theorem HasWeakFDerivOn.eHomogeneousSobolevNorm_one_eq_eLpNorm_hilbertSchmidtNorm
    {f : Lp F 2 (volume : Measure E)} {D : E → E →L[ℝ] F}
    (hD : HasWeakFDerivOn volume ⊤ f D) (hD₂ : MemLp D 2 volume) :
    Lp.eHomogeneousSobolevNorm
        ((WithLp.complexificationOfRealₗᵢ F).compLpₗᵢ 2 volume f) 1 =
      eLpNorm (fun x ↦ (D x).hilbertSchmidtNorm) 2 volume := by
  let b := stdOrthonormalBasis ℝ E
  let J := WithLp.complexificationOfRealₗᵢ F
  -- The derivative of the complexification in the direction `bᵢ` is that of `f`.
  have hd₂ (i) : MemLp (fun x ↦ J (D x (b i))) 2 volume :=
    (J.toContinuousLinearMap ∘L ContinuousLinearMap.apply ℝ F (b i)).comp_memLp' hD₂
  have hd (i) : ∂_{b i} (J.compLpₗᵢ 2 volume f : 𝓢'(E, WithLp 2 (Complexification F))) =
      ((hd₂ i).toLp _ : Lp (WithLp 2 (Complexification F)) 2 (volume : Measure E)) :=
    (((hD.hasWeakLineDerivOn (b i)).clm_comp J.toContinuousLinearMap).congr_ae
      (by simpa using (J.coeFn_compLpₗᵢ f).symm)).congr_ae_deriv
      (by simpa using (hd₂ i).coeFn_toLp.symm) |>.lineDerivOp_toTemperedDistribution_eq
  refine ENNReal.rpow_left_injective (x := 2) two_ne_zero ?_
  simp only [ENNReal.rpow_two]
  rw [Lp.eHomogeneousSobolevNorm_one_sq b _ hd,
    eLpNorm_two_sq_eq_lintegral hD₂.hilbertSchmidtNorm.aestronglyMeasurable]
  have hsum (x : E) : ‖(D x).hilbertSchmidtNorm‖ₑ ^ 2 = ∑ i, ‖J (D x (b i))‖ₑ ^ 2 := by
    rw [Real.eNorm_of_nonneg (D x).hilbertSchmidtNorm_nonneg,
      ← ENNReal.ofReal_pow (D x).hilbertSchmidtNorm_nonneg, (D x).sq_hilbertSchmidtNorm_eq_sum b,
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity]
    simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, J.eNorm_map]
  simp_rw [hsum]
  rw [lintegral_finsetSum' _ fun i _ ↦ (hd₂ i).aestronglyMeasurable.eNorm.pow_const 2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Lp.eNorm_toLp, eLpNorm_two_sq_eq_lintegral (hd₂ i).aestronglyMeasurable]

end TauCeti
