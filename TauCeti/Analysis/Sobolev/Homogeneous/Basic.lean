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
import TauCeti.MeasureTheory.Function.Lp.Basic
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
* `MeasureTheory.Lp.eHomogeneousSobolevNorm_one`: `|f|_{\dot H^1} = ‖ 2π‖ξ‖ 𝓕 f ‖_{L²}`.
* `MeasureTheory.Lp.eHomogeneousSobolevNorm_zero_left`,
  `MeasureTheory.Lp.eHomogeneousSobolevNorm_smul`,
  `MeasureTheory.Lp.eHomogeneousSobolevNorm_add_le`:
  `f ↦ |f|_{\dot H^s}` vanishes at zero, is absolutely homogeneous and satisfies the triangle
  inequality.
* `MeasureTheory.Lp.eHomogeneousSobolevNorm_sq`: for `s ≥ 0`,
  `|f|²_{\dot H^s} = ∫ (2π‖ξ‖)^{2s} ‖𝓕 f(ξ)‖² dξ`, and
  `MeasureTheory.Lp.eHomogeneousSobolevNorm_sq_eq_lintegral`: for every real `s`,
  `|f|²_{\dot H^s} = ∫ ((2π‖ξ‖)^s)² ‖𝓕 f(ξ)‖² dξ`.
* `MeasureTheory.Lp.eHomogeneousSobolevNorm_ne_top_iff_memSobolev`: for `s ≥ 0`, `|f|_{\dot H^s}` is
  finite if and only if `f` is in the Bessel-potential space `Hˢ`; quantitatively
  (`MeasureTheory.Lp.eHomogeneousSobolevNorm_le_of_besselPotential_eq`),
  `|f|_{\dot H^s} ≤ (2π) ^ s ‖J^s f‖_{L²}`.
* `MeasureTheory.Lp.eHomogeneousSobolevNorm_zero`: Plancherel, `|f|_{\dot H^0} = ‖f‖_{L²}`; in
  squared form, `MeasureTheory.Lp.enorm_sq_eq_lintegral_fourier`.
* `MeasureTheory.Lp.sum_enorm_fourier_apply_sq_ae_eq` and
  `MeasureTheory.Lp.eHomogeneousSobolevNorm_one_sq`: if the distributional derivatives
  `∂_{bᵢ} f` along an orthonormal basis `(bᵢ)` are the `L²` functions `dᵢ`, then
  `∑ᵢ ‖𝓕 dᵢ(ξ)‖² = (2π‖ξ‖)² ‖𝓕 f(ξ)‖²` almost everywhere, and
  `|f|²_{\dot H^1} = ∑ᵢ ‖dᵢ‖²_{L²}`, the squared `L²` norm of the gradient.
* `SchwartzMap.eNorm_sqrtNegLaplacianFourierToLp` identifies the extended norm of `D f̂` with the
  order-one homogeneous Sobolev seminorm; `SchwartzMap.norm_sqrtNegLaplacianFourierToLp_sq`
  identifies its squared norm with the gradient energy.
* `MeasureTheory.Lp.eHomogeneousSobolevNorm_dilateLp`: the normalized dilation of `L²` by `r > 0`
  multiplies `|f|_{\dot H^s}` by `r ^ (-s)`, for every real `s`.
* `MeasureTheory.Lp.eHomogeneousSobolevNorm_ofReal_rpow_smul_dilateLp`: on a space of dimension
  `d`, `|λ ^ b f(λ ·)|_{\dot H^s} = λ ^ (s + b - d/2) |f|_{\dot H^s}` for every real amplitude `b`,
  where `λ ^ b f(λ ·)` is written as a multiple of a normalized dilation
  (`MeasureTheory.Measure.coeFn_rpow_smul_dilateLp_inv`).
* `TauCeti.eHomogeneousSobolevNorm_rpow_smul_dilateLp`: its case `b = 1` for a real field `u₀`,
  `|λ u₀(λ ·)|_{\dot H^s} = λ ^ (s + 1 - d/2) |u₀|_{\dot H^s}`, with the seminorms of the
  complexifications. This is the scaling of Navier–Stokes initial data.
* `MeasureTheory.Lp.enorm_translateLp_sub_le`: `‖f (· + h) - f‖_{L²} ≤ ‖h‖ |f|_{\dot H^1}`.
* `TauCeti.HasWeakFDerivOn.eHomogeneousSobolevNorm_one_eq_eLpNorm_hilbertSchmidtNorm`: for a
  function `f ∈ L²` with values in a real Hilbert space and a weak derivative `D ∈ L²`, the
  seminorm `|f|_{\dot H^1}` of its complexification is the `L²` norm of `x ↦ ‖D x‖_HS`.
* `TauCeti.ofReal_sum_norm_apply_sq`: for such `f` the squared `L²` norm of the gradient is
  `∫ (2π‖ξ‖)² ‖𝓕 (f + 0 i)(ξ)‖²`, where `TauCeti.complexificationOfRealLpₗᵢ` is the complexification
  `f ↦ f + 0 i`.
* `MeasureTheory.Lp.eHomogeneousSobolevNorm_le_rpow_mul_rpow`: the interpolation inequality
  `|f|_{\dot H^{(1-θ)s₀ + θs₁}} ≤ |f|_{\dot H^{s₀}}^{1-θ} |f|_{\dot H^{s₁}}^θ` for `s₀, s₁ ≥ 0`
  and `θ ∈ [0, 1]`.
* `MeasureTheory.Lp.eHomogeneousSobolevNorm_half_sq_le`: its case
  `|f|²_{\dot H^{1/2}} ≤ ‖f‖_{L²} |f|_{\dot H^1}`.
* `MeasureTheory.Lp.eHomogeneousSobolevNorm_le_enorm_add`: its consequence
  `|f|_{\dot H^s} ≤ ‖f‖_{L²} + |f|_{\dot H^t}` for `0 ≤ s ≤ t`.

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

/-- The order-one seminorm `|f|_{\dot H^1} = ‖ 2π‖ξ‖ 𝓕 f ‖_{L²}`, without the real power. -/
theorem eHomogeneousSobolevNorm_one (f : Lp F 2 (volume : Measure E)) :
    eHomogeneousSobolevNorm f 1 =
      eLpNorm (fun ξ ↦ (2 * π * ‖ξ‖) • (𝓕 f : Lp F 2 (volume : Measure E)) ξ) 2 volume := by
  simp only [eHomogeneousSobolevNorm_def, Real.rpow_one]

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

/-- **The Fourier integral of a homogeneous Sobolev seminorm, for every real order.**
`|f|²_{\dot H^s} = ∫ ((2π‖ξ‖)^s)² ‖𝓕 f(ξ)‖² dξ` for every real `s`. Unlike
`MeasureTheory.Lp.eHomogeneousSobolevNorm_sq`, the power is taken in `ℝ`, where `0^s` is finite, so
negative `s` is allowed. -/
theorem eHomogeneousSobolevNorm_sq_eq_lintegral (s : ℝ) (f : Lp F 2 (volume : Measure E)) :
    eHomogeneousSobolevNorm f s ^ 2 =
      ∫⁻ ξ, ENNReal.ofReal (((2 * π * ‖ξ‖) ^ s) ^ 2) *
        ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
  have hmeas : AEStronglyMeasurable
      (fun ξ : E ↦ (2 * π * ‖ξ‖) ^ s • (𝓕 f : Lp F 2 (volume : Measure E)) ξ) volume :=
    (by fun_prop : Measurable fun ξ : E ↦ (2 * π * ‖ξ‖) ^ s).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable _)
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hmeas
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] at h
  rw [eHomogeneousSobolevNorm_def, h]
  refine lintegral_congr fun ξ ↦ ?_
  rw [eNorm_smul, Real.eNorm_of_nonneg (by positivity), mul_pow, ENNReal.ofReal_pow (by positivity)]

/-- **The Fourier integral of a homogeneous Sobolev seminorm.** For `s ≥ 0`,
`|f|²_{\dot H^s} = ∫ (2π‖ξ‖)^{2s} ‖𝓕 f(ξ)‖² dξ`. -/
theorem eHomogeneousSobolevNorm_sq {s : ℝ} (hs : 0 ≤ s) (f : Lp F 2 (volume : Measure E)) :
    eHomogeneousSobolevNorm f s ^ 2 = ∫⁻ ξ, ENNReal.ofReal (2 * π * ‖ξ‖) ^ (2 * s) *
      ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
  rw [eHomogeneousSobolevNorm_sq_eq_lintegral]
  refine lintegral_congr fun ξ ↦ ?_
  rw [ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hs,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat, mul_comm s]

/-- **The homogeneous seminorm is bounded by the Bessel-potential norm.** For `s ≥ 0`, if the
Bessel potential `J^s f` of `f ∈ L²` is the `L²` function `g`, then
`|f|_{\dot H^s} ≤ (2π) ^ s ‖g‖_{L²}`, since `(2π‖ξ‖) ^ s ≤ (2π) ^ s (1 + ‖ξ‖ ^ 2) ^ (s / 2)`. -/
theorem eHomogeneousSobolevNorm_le_of_besselPotential_eq {s : ℝ} (hs : 0 ≤ s)
    {f g : Lp F 2 (volume : Measure E)}
    (h : besselPotential E F s (f : 𝓢'(E, F)) = (g : 𝓢'(E, F))) :
    eHomogeneousSobolevNorm f s ≤ ENNReal.ofReal ((2 * π) ^ s) * ‖g‖ₑ := by
  have hm : AEStronglyMeasurable
      (fun ξ : E ↦ (2 * π * ‖ξ‖) ^ s • (𝓕 f : Lp F 2 (volume : Measure E)) ξ) volume :=
    (by fun_prop : Measurable fun ξ : E ↦ (2 * π * ‖ξ‖) ^ s).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable _)
  have hg : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  -- On the Fourier side, `𝓕 g = (1 + ‖ξ‖ ^ 2) ^ (s / 2) • 𝓕 f` almost everywhere.
  have hgf : (𝓕 g : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • (𝓕 f : Lp F 2 (volume : Measure E)) ξ := by
    refine (toTemperedDistribution_eq_smulLeftCLM_iff hg _ _).1 ?_
    rw [← Lp.fourier_toTemperedDistribution_eq, ← Lp.fourier_toTemperedDistribution_eq, ← h,
      fourier_besselPotential_eq_smulLeftCLM_fourier_apply]
  rw [← ofReal_norm, ← norm_fourier_eq g, ofReal_norm, Lp.eNorm_def, eHomogeneousSobolevNorm_def]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := (2 * π) ^ s) hm ?_ 2
  filter_upwards [hgf] with ξ hξ
  rw [hξ, norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), mul_rpow (by positivity) (norm_nonneg ξ), ← mul_assoc]
  gcongr
  rw [← sq_rpow_div_two (norm_nonneg ξ)]
  exact rpow_le_rpow (by positivity) (by linarith) (by positivity)

/-- **`Hˢ` and the homogeneous seminorm.** For `s ≥ 0`, a function `f ∈ L²` is in the
Bessel-potential space `Hˢ` if and only if `|f|_{\dot H^s}` is finite. -/
theorem eHomogeneousSobolevNorm_ne_top_iff_memSobolev {s : ℝ} (hs : 0 ≤ s)
    (f : Lp F 2 (volume : Measure E)) :
    eHomogeneousSobolevNorm f s ≠ ∞ ↔ MemSobolev s 2 (f : 𝓢'(E, F)) := by
  refine ⟨fun h ↦ ?_, fun ⟨g, hg⟩ ↦
    ((eHomogeneousSobolevNorm_le_of_besselPotential_eq hs hg).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top)).ne⟩
  have hg : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  rw [eHomogeneousSobolevNorm_def] at h
  rw [memSobolev_iff_exists_smulLeftCLM_fourier, Lp.fourier_toTemperedDistribution_eq]
  have hmem : MemLp (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) •
      (𝓕 f : Lp F 2 (volume : Measure E)) ξ) 2 volume := by
    refine (((Lp.memLp (𝓕 f)).norm.add
      ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 h.lt_top).norm).const_mul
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

/-- **Plancherel's identity** for the homogeneous seminorm of order zero:
`|f|_{\dot H^0} = ‖f‖_{L²}`. -/
@[simp]
theorem eHomogeneousSobolevNorm_zero (f : Lp F 2 (volume : Measure E)) :
    eHomogeneousSobolevNorm f 0 = ‖f‖ₑ := by
  simpa only [eHomogeneousSobolevNorm_def, Real.rpow_zero, one_smul] using eLpNorm_fourier_eq f

/-- **Plancherel** in the form `‖f‖² = ∫ ‖𝓕 f‖²`, as extended reals. -/
theorem enorm_sq_eq_lintegral_fourier (f : Lp F 2 (volume : Measure E)) :
    ‖f‖ₑ ^ 2 = ∫⁻ ξ, ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
  simpa using eHomogeneousSobolevNorm_sq le_rfl f

/-- **The partial derivatives on the Fourier side.** If `(bᵢ)` is an orthonormal basis of `E` and
the distributional derivatives `∂_{bᵢ} f` of `f ∈ L²` are the `L²` functions `dᵢ`, then
`∑ᵢ ‖𝓕 dᵢ(ξ)‖² = (2π‖ξ‖)² ‖𝓕 f(ξ)‖²` for almost every `ξ`. -/
theorem sum_enorm_fourier_apply_sq_ae_eq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (f : Lp F 2 (volume : Measure E)) {d : ι → Lp F 2 (volume : Measure E)}
    (hd : ∀ i, ∂_{b i} (f : 𝓢'(E, F)) = d i) :
    (fun ξ ↦ ∑ i, ‖(𝓕 (d i) : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2) =ᵐ[volume]
      fun ξ ↦ ENNReal.ofReal ((2 * π * ‖ξ‖) ^ 2) *
        ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
  -- Each term is `‖𝓕 dᵢ(ξ)‖² = (2π)² ⟪ξ, bᵢ⟫² ‖𝓕 f(ξ)‖²`, and `∑ᵢ ⟪ξ, bᵢ⟫² = ‖ξ‖²`.
  have hv := Lp.fourier_toTemperedDistribution_eq f
  have hpt (i : ι) : (fun ξ ↦ ‖(𝓕 (d i) : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2) =ᵐ[volume]
      fun ξ ↦ ENNReal.ofReal ((2 * π) ^ 2 * ⟪ξ, b i⟫ ^ 2) *
        ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
    filter_upwards [Lp.fourier_ae_eq_of_lineDerivOp_eq hv (hd i)] with ξ hξ
    rw [hξ, eNorm_smul, mul_pow, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    congr 2
    simp [Complex.norm_real, mul_pow, abs_of_pos pi_pos]
  filter_upwards [ae_all_iff.2 hpt] with ξ hξ
  simp_rw [hξ]
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity, ← Finset.mul_sum,
    b.sum_sq_inner_left]
  congr 2
  ring

/-- **The homogeneous seminorm of order one is the `L²` norm of the gradient.** If `(bᵢ)` is an
orthonormal basis of `E` and the distributional derivatives `∂_{bᵢ} f` of `f ∈ L²` are the `L²`
functions `dᵢ`, then `|f|²_{\dot H^1} = ∑ᵢ ‖dᵢ‖²_{L²}`. -/
theorem eHomogeneousSobolevNorm_one_sq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (f : Lp F 2 (volume : Measure E)) {d : ι → Lp F 2 (volume : Measure E)}
    (hd : ∀ i, ∂_{b i} (f : 𝓢'(E, F)) = d i) :
    eHomogeneousSobolevNorm f 1 ^ 2 = ∑ i, ‖d i‖ₑ ^ 2 := by
  simp_rw [enorm_sq_eq_lintegral_fourier]
  rw [← lintegral_finsetSum' _ fun i _ ↦ by fun_prop,
    lintegral_congr_ae (sum_enorm_fourier_apply_sq_ae_eq b f hd),
    eHomogeneousSobolevNorm_sq_eq_lintegral]
  simp_rw [Real.rpow_one]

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
  calc _ ≤ ((‖f‖ₑ * eHomogeneousSobolevNorm f 1) ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left h _
    _ = _ := by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

/-- **Lower homogeneous seminorms by the `L²` norm and a higher one.** For `0 ≤ s ≤ t` and
`f ∈ L²(E, F)`, `|f|_{\dot H^s} ≤ ‖f‖₂ + |f|_{\dot H^t}`. -/
theorem eHomogeneousSobolevNorm_le_enorm_add {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (f : Lp F 2 (volume : Measure E)) :
    eHomogeneousSobolevNorm f s ≤ ‖f‖ₑ + eHomogeneousSobolevNorm f t := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [eHomogeneousSobolevNorm_zero]
    exact le_self_add
  have ht : 0 < t := hs.trans_le hst
  set θ := s / t
  have hθ₀ : 0 ≤ θ := by positivity
  have hθ₁ : θ ≤ 1 := (div_le_one ht).2 hst
  -- Interpolate between `0` and `t`, then bound the geometric mean by the arithmetic mean.
  have h := eHomogeneousSobolevNorm_le_rpow_mul_rpow le_rfl ht.le hθ₀ hθ₁ f
  rw [mul_zero, zero_add, div_mul_cancel₀ s ht.ne', eHomogeneousSobolevNorm_zero] at h
  have h1 := ENNReal.geom_mean_le_arith_mean2_weighted (1 - θ).toNNReal θ.toNNReal ‖f‖ₑ
    (eHomogeneousSobolevNorm f t) (by rw [← Real.toNNReal_add (by linarith) hθ₀]; simp)
  rw [Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ hθ₀] at h1
  refine h.trans (h1.trans (add_le_add ?_ ?_)) <;>
  · exact mul_le_of_le_one_left' (ENNReal.coe_le_one_iff.2 (Real.toNNReal_le_one.2 (by linarith)))

/-- **Dilations scale the homogeneous seminorms.** The normalized dilation
`f ↦ r ^ (-n / 2) • f (r⁻¹ • ·)` of `L²` by `r > 0`, where `n` is the dimension of `E`, multiplies
`|f|_{\dot H^s}` by `r ^ (-s)`, for every real `s`. Equivalently,
`|f (λ ·)|_{\dot H^s} = λ ^ (s - n / 2) |f|_{\dot H^s}` for `λ > 0`. -/
theorem eHomogeneousSobolevNorm_dilateLp {r : ℝ} (hr : 0 < r) (f : Lp F 2 (volume : Measure E))
    (s : ℝ) :
    eHomogeneousSobolevNorm (Measure.dilateLp volume ℝ 2 r hr f) s =
      ENNReal.ofReal (r ^ (-s)) * eHomogeneousSobolevNorm f s := by
  set g : E → F := fun ξ ↦ (2 * π * ‖ξ‖) ^ s • (𝓕 f : Lp F 2 (volume : Measure E)) ξ
  -- The transform of the dilate is the dilate by `r⁻¹` of `𝓕 f`, and the weight `‖2πξ‖ˢ` moves
  -- the normalization from `r ^ (n / 2)` to `r ^ (n / 2 - s)`.
  have hfun : (fun ξ : E ↦ (2 * π * ‖ξ‖) ^ s •
      (𝓕 (Measure.dilateLp volume ℝ 2 r hr f) : Lp F 2 (volume : Measure E)) ξ) =ᵐ[volume]
      fun ξ ↦ r⁻¹ ^ (-((Module.finrank ℝ E : ℝ) / 2 - s)) • g (r⁻¹⁻¹ • ξ) := by
    rw [fourier_dilateLp]
    filter_upwards [Measure.coeFn_dilateLp (𝕜 := ℝ) (inv_pos.2 hr)
      (𝓕 f : Lp F 2 (volume : Measure E))] with ξ hξ
    rw [hξ, ENNReal.toReal_ofNat, inv_inv]
    simp only [g, smul_smul, norm_smul, Real.norm_of_nonneg hr.le]
    congr 1
    have hrs : (2 * π * (r * ‖ξ‖)) ^ s = r ^ s * (2 * π * ‖ξ‖) ^ s := by
      rw [← Real.mul_rpow hr.le (by positivity)]
      ring_nf
    have hr' : r⁻¹ ^ (-((Module.finrank ℝ E : ℝ) / 2 - s)) * r ^ s =
        r⁻¹ ^ (-((Module.finrank ℝ E : ℝ) / 2)) := by
      rw [Real.inv_rpow hr.le, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, ← Real.rpow_neg hr.le,
        ← Real.rpow_add hr]
      ring_nf
    rw [hrs, ← hr']
    ring
  rw [eHomogeneousSobolevNorm_def, eLpNorm_congr_ae hfun,
    Measure.eLpNorm_rpow_neg_smul_comp_inv_smul volume g (inv_pos.2 hr),
    eHomogeneousSobolevNorm_def]
  simp [g, Real.inv_rpow hr.le, Real.rpow_neg hr.le]

/-- **Scaling of the homogeneous seminorms.** For `λ > 0` and every real amplitude `b`, write the
rescaled function `λ ^ b f (λ ·)` as `λ ^ (b - n / 2)` times the normalized dilation of
`f ∈ L²` by `λ⁻¹` (`MeasureTheory.Measure.coeFn_rpow_smul_dilateLp_inv`), where `n` is the
dimension of `E`. Then `|λ ^ b f (λ ·)|_{\dot H^s} = λ ^ (s + b - n / 2) |f|_{\dot H^s}` for every
real `s`. -/
theorem eHomogeneousSobolevNorm_ofReal_rpow_smul_dilateLp (b : ℝ) {l : ℝ} (hl : 0 < l)
    (f : Lp F 2 (volume : Measure E)) (s : ℝ) :
    eHomogeneousSobolevNorm (((l ^ (b - (Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) •
        Measure.dilateLp volume ℝ 2 l⁻¹ (inv_pos.2 hl) f) s =
      ENNReal.ofReal (l ^ (s + b - (Module.finrank ℝ E : ℝ) / 2)) *
        eHomogeneousSobolevNorm f s := by
  rw [eHomogeneousSobolevNorm_smul, eHomogeneousSobolevNorm_dilateLp, ← mul_assoc, ← ofReal_norm,
    ← ENNReal.ofReal_mul (norm_nonneg _), Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.inv_rpow hl.le, Real.rpow_neg hl.le, inv_inv, ← Real.rpow_add hl]
  ring_nf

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

end MeasureTheory.Lp

namespace SchwartzMap

open MeasureTheory TauCeti

open scoped ENNReal FourierTransform LineDeriv Real SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- The extended norm of `D f̂` equals the order-one homogeneous Sobolev seminorm of `f`. -/
theorem eNorm_sqrtNegLaplacianFourierToLp (f : 𝓢(E, F)) :
    ‖sqrtNegLaplacianFourierToLp f‖ₑ = Lp.eHomogeneousSobolevNorm (f.toLp 2) 1 := by
  rw [Lp.eNorm_def, Lp.eHomogeneousSobolevNorm_def, f.toLp_fourier_eq]
  refine eLpNorm_congr_ae ?_
  filter_upwards [f.coeFn_sqrtNegLaplacianFourierToLp, (𝓕 f).coeFn_toLp two_ne_zero] with ξ hξ hF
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
      (f.coeFn_toLp two_ne_zero volume) ((∂_{b i} f).coeFn_toLp two_ne_zero volume)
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
open scoped ENNReal FourierTransform LineDeriv Real SchwartzMap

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

variable (E F) in
/-- The complexification `f ↦ f + 0 i` of real `L²` fields. The homogeneous seminorms of a real
field are those of its complexification. -/
abbrev complexificationOfRealLpₗᵢ : Lp F 2 (volume : Measure E) →ₗᵢ[ℝ]
    Lp (WithLp 2 (Complexification F)) 2 (volume : Measure E) :=
  (WithLp.complexificationOfRealₗᵢ F).compLpₗᵢ 2 volume

/-- The distributional derivatives of the complexification of a real field `f ∈ L²` with weak
derivative `D ∈ L²` are the complexified partial derivatives: `∂ₘ (f + 0 i) = D m + 0 i`. -/
theorem HasWeakFDerivOn.lineDerivOp_toTemperedDistribution_complexificationOfRealLpₗᵢ
    {f : Lp F 2 (volume : Measure E)} {D : Lp (E →L[ℝ] F) 2 (volume : Measure E)}
    (hD : HasWeakFDerivOn volume ⊤ f D) (m : E) :
    ∂_{m} (Lp.toTemperedDistribution (complexificationOfRealLpₗᵢ E F f)) =
      Lp.toTemperedDistribution
        (complexificationOfRealLpₗᵢ E F ((ContinuousLinearMap.apply ℝ F m).compLp D)) := by
  set L := (WithLp.complexificationOfRealₗᵢ F).toContinuousLinearMap
  have hc (g : Lp F 2 (volume : Measure E)) : complexificationOfRealLpₗᵢ E F g = L.compLp g :=
    congr($(LinearIsometry.toContinuousLinearMap_compLpₗᵢ 2 volume
      (WithLp.complexificationOfRealₗᵢ F)) g)
  rw [hc, hc, hD.lineDerivOp_toTemperedDistribution_compLp_eq (Lp.memLp D) L m, Lp.toLp_coeFn,
    ContinuousLinearMap.compLp_compLp]

/-- **The `L²` norm of the gradient on the Fourier side.** For a real field `f ∈ L²` with weak
derivative `D ∈ L²` and an orthonormal basis `(bᵢ)` of `E`,
`∑ᵢ ‖D bᵢ‖² = ∫ (2π‖ξ‖)² ‖𝓕 (f + 0 i)(ξ)‖²`. -/
theorem ofReal_sum_norm_apply_sq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {f : Lp F 2 (volume : Measure E)} {D : Lp (E →L[ℝ] F) 2 (volume : Measure E)}
    (hD : HasWeakFDerivOn volume ⊤ f D) :
    ENNReal.ofReal (∑ i, ‖(ContinuousLinearMap.apply ℝ F (b i)).compLp D‖ ^ 2) =
      ∫⁻ ξ, ENNReal.ofReal ((2 * π * ‖ξ‖) ^ 2) *
        ‖(𝓕 (complexificationOfRealLpₗᵢ E F f) : Lp (WithLp 2 (Complexification F)) 2
          (volume : Measure E)) ξ‖ₑ ^ 2 := by
  have h := Lp.eHomogeneousSobolevNorm_sq_eq_lintegral 1 (complexificationOfRealLpₗᵢ E F f)
  simp only [Real.rpow_one] at h
  rw [← h, Lp.eHomogeneousSobolevNorm_one_sq b _ fun i ↦
      hD.lineDerivOp_toTemperedDistribution_complexificationOfRealLpₗᵢ (b i),
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, LinearIsometry.eNorm_map]

/-! ### The Navier–Stokes scaling of data -/

variable {l : ℝ}

/-- **Scaling of the homogeneous seminorms of a datum.** For a real field `u₀ ∈ L²` on a space `E`
of dimension `d`, `|λ u₀(λ ·)|_{\dot H^s} = λ ^ (s + 1 - d/2) |u₀|_{\dot H^s}` for every real `s`.
Here `λ u₀(λ ·)` is `λ ^ (1 - d/2)` times the normalized dilation of `u₀` by `λ⁻¹`
(`MeasureTheory.Measure.coeFn_rpow_smul_dilateLp_inv`), and the seminorms are those of the
complexifications. -/
theorem eHomogeneousSobolevNorm_rpow_smul_dilateLp (hl : 0 < l) (u₀ : Lp F 2 (volume : Measure E))
    (s : ℝ) :
    Lp.eHomogeneousSobolevNorm ((WithLp.complexificationOfRealₗᵢ F).compLpₗᵢ 2 volume
        (l ^ (1 - (Module.finrank ℝ E : ℝ) / 2) •
          Measure.dilateLp volume ℝ 2 l⁻¹ (inv_pos.2 hl) u₀)) s =
      ENNReal.ofReal (l ^ (s + 1 - (Module.finrank ℝ E : ℝ) / 2)) * Lp.eHomogeneousSobolevNorm
        ((WithLp.complexificationOfRealₗᵢ F).compLpₗᵢ 2 volume u₀) s := by
  -- The real multiple `c • D` of a dilation `D` complexifies to the complex multiple `(c : ℂ) • D`.
  have h : (WithLp.complexificationOfRealₗᵢ F).compLpₗᵢ 2 volume
      (l ^ (1 - (Module.finrank ℝ E : ℝ) / 2) •
        Measure.dilateLp volume ℝ 2 l⁻¹ (inv_pos.2 hl) u₀) =
        ((l ^ (1 - (Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) • Measure.dilateLp volume ℝ 2 l⁻¹
          (inv_pos.2 hl) ((WithLp.complexificationOfRealₗᵢ F).compLpₗᵢ 2 volume u₀) := by
    rw [map_smul, LinearIsometry.compLpₗᵢ_dilateLp, Complex.coe_smul]
    -- The two sides differ only in the instance path of the real scalar action on `L²` of the
    -- complexified fields: `map_smul` produces the real structure and `Complex.coe_smul` the
    -- restriction of the complex one. They agree by definition.
    rfl
  rw [h, Lp.eHomogeneousSobolevNorm_ofReal_rpow_smul_dilateLp 1 hl]

end TauCeti
