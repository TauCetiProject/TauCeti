/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Distribution.Support
public import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.Analysis.Convolution.Commutator
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Fourier multipliers with integrable kernels on `Lᵖ` functions

Let `σ` be a Schwartz function on a finite-dimensional real inner product space `E`. The Fourier
multiplier `T_σ u = 𝓕⁻ (σ • 𝓕 u)` on tempered distributions
(`TemperedDistribution.fourierMultiplierCLM`) acts on the tempered distribution of an `Lᵖ`
function `f`, for any `1 ≤ p ≤ ∞`, as convolution with the Schwartz kernel `𝓕⁻ σ`:

`T_σ f = 𝓕⁻ σ ⋆ f`, where `(𝓕⁻ σ ⋆ f) x = ∫ y, 𝓕⁻ σ (x - y) • f y`.

Together with Young's convolution inequality this shows that `T_σ` maps `Lᵖ` to `Lᵠ` for every
`q ≥ p`, with `‖T_σ f‖_q ≤ ‖𝓕⁻ σ‖_r ‖f‖_p` whenever `1/p + 1/r = 1 + 1/q`.

More generally, the convolution identity `T_g f = K ⋆ f` (though not the `Lᵖ → Lᵠ` bound
above, which uses `K ∈ Lʳ`) holds for a symbol `g` of temperate growth which is the Fourier
transform `𝓕 K` of an integrable kernel `K`, not necessarily smooth or rapidly decreasing. Any
finite `Lᵠ` bound on `K ⋆ f` then makes `T_g f` an `Lᵠ` function. The Bessel potentials `J^{-δ}`,
whose kernels are singular at the origin, are of this kind.

The identity is proved by pairing with a test function `φ`: by definition
`T_g f (φ) = ∫ 𝓕 (g • 𝓕⁻ φ) • f`, the convolution theorem writes
`𝓕 (g • 𝓕⁻ φ) y = ∫ x, K (x - y) * φ x`, and Fubini's theorem exchanges the two integrals. The
double integral converges absolutely by Hölder's inequality in `y` and Young's inequality for the
inner integral, so no restriction on `p` is needed. This covers `p = ∞`, where the Schwartz
functions are not dense and the multiplier cannot be obtained by extension from them. For
`p = 2` the same kernel represents the `L²` multiplier `MeasureTheory.Lp.fourierMultiplierCLM`
(`SchwartzMap.coeFn_fourierMultiplierCLM_toLp`).

This is the form in which frequency-localized functions are handled: a function whose Fourier
transform is supported in a ball is reproduced by a multiplier whose symbol is a bump function
equal to one on that ball, so that it is a convolution with a fixed Schwartz kernel
(`TemperedDistribution.ae_eq_fourierInv_convolution_of_isVanishingOn`). Bernstein's inequalities
are derived this way.

## Main declarations

* `TemperedDistribution.fourierMultiplierCLM_toTemperedDistribution_apply_of_fourier_eq`: for an
  integrable kernel `K` with `𝓕 K = g`, the pairing of `T_g f` with a test function is the pairing
  of the convolution `K ⋆ f`.
* `TemperedDistribution.exists_fourierMultiplierCLM_toTemperedDistribution_eq_of_eLpNorm_le`:
  for such a kernel, a finite `Lᵠ` bound on `K ⋆ f` makes `T_g f` the `Lᵠ` function `K ⋆ f`.
* `TemperedDistribution.fourierMultiplierCLM_toTemperedDistribution_apply`: the pairing of `T_σ f`
  with a test function is the pairing of the convolution `𝓕⁻ σ ⋆ f`.
* `TemperedDistribution.exists_fourierMultiplierCLM_toTemperedDistribution_eq`: `T_σ f` is the
  `Lᵠ` function `𝓕⁻ σ ⋆ f`, with `‖T_σ f‖_q ≤ ‖𝓕⁻ σ‖_r ‖f‖_p`.
* `TemperedDistribution.exists_fourierMultiplierCLM_eq_and_norm_le`: the case `q = p`, `r = 1`,
  `‖T_σ f‖_p ≤ ‖𝓕⁻ σ‖₁ ‖f‖_p`.
* `TemperedDistribution.exists_fourierMultiplierCLM_comp_smul_eq_and_norm_le`: the same bound for
  every dilate of the symbol.
* `TemperedDistribution.ae_eq_fourierInv_convolution_of_fourierMultiplierCLM_eq`: an `Lᵠ`
  function representing `T_σ f` is almost everywhere the convolution `𝓕⁻ σ ⋆ f`.
* `TemperedDistribution.ae_eq_fourierInv_convolution_of_isVanishingOn`: the reproducing formula
  `f = 𝓕⁻ σ ⋆ f` when `σ` equals one near the spectrum of `f`.
* `TemperedDistribution.eLpNorm_sub_smul_le_of_fourierMultiplierCLM_eq`: the commutator of `T_σ`
  with a `K`-Lipschitz function is bounded on `Lᵖ` by `K ∫ ‖x‖ ‖𝓕⁻ σ x‖ dx`.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Sections 2.3 and 2.5.
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Section 2.1.
-/

public section

noncomputable section

namespace TemperedDistribution

open MeasureTheory SchwartzMap ContinuousLinearMap
open scoped ENNReal NNReal FourierTransform SchwartzMap Convolution RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]

omit [CompleteSpace F] in
/-- For an integrable kernel `K`, a test function `φ` and `f ∈ Lᵖ`, `1 ≤ p ≤ ∞`, the function
`(y, x) ↦ (K (x - y) * φ x) • f y` is integrable on `E × E`: its integral in `x` is `‖f y‖` times
the convolution of `‖φ‖` with the reflection `z ↦ ‖K (-z)‖`, which lies in the conjugate space of
`Lᵖ` by Young's inequality. -/
private theorem integrable_uncurry_sub_mul_smul {K : E → ℂ} (hK : Integrable K) (φ : 𝓢(E, ℂ))
    (f : Lp F p (volume : Measure E)) :
    Integrable (Function.uncurry fun y x ↦ (K (x - y) * φ x) • f y)
      ((volume : Measure E).prod volume) := by
  have hmeas : AEStronglyMeasurable (Function.uncurry fun y x ↦ (K (x - y) * φ x) • f y)
      ((volume : Measure E).prod volume) :=
    ((hK.aestronglyMeasurable.comp_quasiMeasurePreserving
      ((quasiMeasurePreserving_sub_of_right_invariant volume volume).comp
        Measure.measurePreserving_swap.quasiMeasurePreserving)).mul
      (φ.continuous.comp continuous_snd).aestronglyMeasurable).smul
      (Lp.aestronglyMeasurable f).comp_fst
  refine ⟨hmeas, ?_⟩
  have hK' : Integrable (fun z ↦ K (-z)) := hK.comp_neg
  set H : E → ℝ≥0∞ := (fun x ↦ ‖φ x‖ₑ) ⋆ₗ[volume] fun z ↦ ‖K (-z)‖ₑ
  have hinner : ∀ y, ∫⁻ x, ‖(K (x - y) * φ x) • f y‖ₑ = ‖f y‖ₑ * H y := fun y ↦ by
    simp only [H, lconvolution_def]
    rw [← lintegral_const_mul' _ _ eNorm_ne_top]
    refine lintegral_congr fun x ↦ ?_
    rw [eNorm_smul, eNorm_mul, neg_add_eq_sub, neg_sub]
    ring
  rw [HasFiniteIntegral, lintegral_prod _ hmeas.eNorm]
  simp only [Function.uncurry_apply_pair, hinner]
  -- Hölder's inequality with the conjugate exponent `p'` of `p`, then Young's inequality
  -- `‖H‖_{p'} ≤ ‖φ‖_{p'} ‖K‖_1`.
  set p' : ℝ≥0∞ := (1 - p⁻¹)⁻¹
  have hpp' : p.HolderConjugate p' := ENNReal.HolderConjugate.inv_one_sub_inv' hp.out
  have hp' : 1 ≤ p' := ENNReal.one_le_inv.2 tsub_le_self
  have hHm : AEMeasurable H volume :=
    aemeasurable_lconvolution φ.continuous.eNorm.aemeasurable
      hK'.aestronglyMeasurable.eNorm
  have hfH : AEStronglyMeasurable (fun y ↦ ‖f y‖ₑ * H y) volume :=
    ((Lp.aestronglyMeasurable f).eNorm.mul hHm).aestronglyMeasurable
  calc ∫⁻ y, ‖f y‖ₑ * H y
      = eLpNorm (fun y ↦ ‖f y‖ₑ * H y) 1 volume := by
        rw [eLpNorm_one_eq_lintegral_eNorm hfH]
        simp
    _ ≤ 1 * eLpNorm f p volume * eLpNorm H p' volume :=
        eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm (fun v h ↦ ‖v‖ₑ * h) 1
          (fun hf hH ↦ (hf.eNorm.mul hH.aemeasurable).aestronglyMeasurable)
          (Lp.aestronglyMeasurable f) hHm.aestronglyMeasurable
          (Filter.Eventually.of_forall fun _ ↦ by simp)
    _ ≤ 1 * eLpNorm f p volume *
          (eLpNorm (fun x ↦ ‖φ x‖ₑ) p' volume * eLpNorm (fun z ↦ ‖K (-z)‖ₑ) 1 volume) := by
        gcongr
        exact eLpNorm_lconvolution_le hp' le_rfl (by rw [inv_one, add_comm])
          φ.continuous.eNorm.aemeasurable hK'.aestronglyMeasurable.eNorm
    _ < ∞ := by
        rw [eLpNorm_eNorm _ φ.continuous.aestronglyMeasurable,
          eLpNorm_eNorm _ hK'.aestronglyMeasurable, one_mul]
        exact ENNReal.mul_lt_top (Lp.eLpNorm_lt_top f)
          (ENNReal.mul_lt_top (φ.eLpNorm_lt_top p' volume)
            (memLp_one_iff_integrable.2 hK').eLpNorm_lt_top)

/-- **A Fourier multiplier whose symbol is the Fourier transform of an integrable kernel acts on
`Lᵖ` by convolution.** If the symbol `g` of temperate growth is `𝓕 K` for an integrable kernel
`K`, then for `f ∈ Lᵖ`, `1 ≤ p ≤ ∞`, the tempered distribution `T_g f = 𝓕⁻ (g • 𝓕 f)` pairs with
every test function `φ` as the convolution `K ⋆ f` does. -/
theorem fourierMultiplierCLM_toTemperedDistribution_apply_of_fourier_eq {K : E → ℂ}
    (hK : Integrable K) {g : E → ℂ} (hg : g.HasTemperateGrowth) (hgK : 𝓕 K = g)
    (f : Lp F p (volume : Measure E)) (φ : 𝓢(E, ℂ)) :
    fourierMultiplierCLM F g (f : 𝓢'(E, F)) φ =
      ∫ x, φ x • (K ⋆[lsmul ℂ ℂ] (f : E → F)) x := by
  rw [fourierMultiplierCLM_apply_apply, Lp.toTemperedDistribution_apply]
  have hconv : ∀ x, (K ⋆[lsmul ℂ ℂ] (f : E → F)) x = ∫ y, K (x - y) • f y := fun x ↦ by
    rw [convolution_eq_swap]
    simp only [lsmul_apply]
  simp_rw [fourier_smulLeftCLM_fourierInv_apply hK hg hgK, hconv]
  calc ∫ y, (∫ x, K (x - y) * φ x) • f y
      = ∫ y, ∫ x, (K (x - y) * φ x) • f y := by
        simp_rw [integral_smul_const]
    _ = ∫ x, ∫ y, (K (x - y) * φ x) • f y :=
        integral_integral_swap (integrable_uncurry_sub_mul_smul hK φ f)
    _ = ∫ x, φ x • ∫ y, K (x - y) • f y := by
        simp_rw [← integral_smul, mul_comm (K _), mul_smul]

/-- **A Fourier multiplier with a Schwartz symbol acts on `Lᵖ` by convolution.** For a Schwartz
symbol `σ` and `f ∈ Lᵖ`, `1 ≤ p ≤ ∞`, the tempered distribution `T_σ f = 𝓕⁻ (σ • 𝓕 f)` pairs with
every test function `φ` as the convolution `𝓕⁻ σ ⋆ f` does. -/
theorem fourierMultiplierCLM_toTemperedDistribution_apply (σ : 𝓢(E, ℂ))
    (f : Lp F p (volume : Measure E)) (φ : 𝓢(E, ℂ)) :
    fourierMultiplierCLM F σ (f : 𝓢'(E, F)) φ =
      ∫ x, φ x • (𝓕⁻ (σ : E → ℂ) ⋆[lsmul ℂ ℂ] (f : E → F)) x := by
  rw [← SchwartzMap.fourierInv_coe]
  refine fourierMultiplierCLM_toTemperedDistribution_apply_of_fourier_eq (𝓕⁻ σ).integrable
    σ.hasTemperateGrowth ?_ f φ
  rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]

/-- **A finite `Lᵠ` bound on the convolution makes the multiplier an `Lᵠ` function.** If the
symbol `g` of temperate growth is `𝓕 K` for an integrable kernel `K`, `f ∈ Lᵖ`, `1 ≤ p ≤ ∞`, and
`‖K ⋆ f‖_q ≤ B < ∞`, then the tempered distribution `T_g f` is the `Lᵠ` function `K ⋆ f`, of norm
at most `B`. -/
theorem exists_fourierMultiplierCLM_toTemperedDistribution_eq_of_eLpNorm_le {K : E → ℂ}
    (hK : Integrable K) {g : E → ℂ} (hg : g.HasTemperateGrowth) (hgK : 𝓕 K = g)
    (f : Lp F p (volume : Measure E)) {q : ℝ≥0∞} [Fact (1 ≤ q)] {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hbound : eLpNorm (K ⋆[lsmul ℂ ℂ] (f : E → F)) q volume ≤ B) :
    ∃ u : Lp F q (volume : Measure E),
      fourierMultiplierCLM F g (f : 𝓢'(E, F)) = u ∧
      u =ᵐ[volume] K ⋆[lsmul ℂ ℂ] (f : E → F) ∧ ‖u‖ ≤ B.toReal := by
  set h := K ⋆[lsmul ℂ ℂ] (f : E → F)
  have hmem : MemLp h q volume :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne').2
      (hbound.trans_lt hB.lt_top)
  refine ⟨hmem.toLp h, ?_, hmem.coeFn_toLp, ?_⟩
  · ext φ
    rw [fourierMultiplierCLM_toTemperedDistribution_apply_of_fourier_eq hK hg hgK,
      Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with x hx
    rw [hx]
  · rw [Lp.norm_toLp]
    exact ENNReal.toReal_mono hB hbound

/-- **A Fourier multiplier with a Schwartz symbol maps `Lᵖ` to `Lᵠ`.** For a Schwartz symbol `σ`,
`f ∈ Lᵖ` and exponents with `1 ≤ r` and `1/p + 1/r = 1 + 1/q`, the tempered distribution
`T_σ f = 𝓕⁻ (σ • 𝓕 f)` is the `Lᵠ` function `𝓕⁻ σ ⋆ f`, and
`‖T_σ f‖_q ≤ ‖𝓕⁻ σ‖_r ‖f‖_p`. -/
theorem exists_fourierMultiplierCLM_toTemperedDistribution_eq (σ : 𝓢(E, ℂ))
    (f : Lp F p (volume : Measure E)) {q r : ℝ≥0∞} [Fact (1 ≤ q)] (hr : 1 ≤ r)
    (hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹) :
    ∃ g : Lp F q (volume : Measure E),
      fourierMultiplierCLM F σ (f : 𝓢'(E, F)) = g ∧
      g =ᵐ[volume] 𝓕⁻ (σ : E → ℂ) ⋆[lsmul ℂ ℂ] (f : E → F) ∧
      ‖g‖ ≤ (eLpNorm (𝓕⁻ (σ : E → ℂ)) r volume).toReal * ‖f‖ := by
  -- Work with the Schwartz kernel `𝓕⁻ σ`, which is continuous and lies in every `Lʳ`.
  rw [← SchwartzMap.fourierInv_coe]
  set K : 𝓢(E, ℂ) := 𝓕⁻ σ
  set h := (K : E → ℂ) ⋆[lsmul ℂ ℂ] (f : E → F)
  have hL : ‖lsmul ℂ ℂ (E := F)‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 opNorm_lsmul_le
  have hbound : eLpNorm h q volume ≤ eLpNorm K r volume * eLpNorm f p volume :=
    calc eLpNorm h q volume
        ≤ ‖lsmul ℂ ℂ (E := F)‖ₑ * eLpNorm K r volume * eLpNorm f p volume :=
          eLpNorm_convolution_le_of_inv_add_inv_eq _ hr hp.out (by rw [add_comm, hpqr])
            K.continuous.aestronglyMeasurable (Lp.aestronglyMeasurable f)
      _ ≤ eLpNorm K r volume * eLpNorm f p volume := by
          rw [mul_assoc]
          exact mul_le_of_le_one_left (zero_le) hL
  have hfin : eLpNorm K r volume * eLpNorm f p volume ≠ ∞ :=
    ENNReal.mul_ne_top (K.eLpNorm_lt_top r volume).ne (Lp.eLpNorm_lt_top f).ne
  obtain ⟨u, hu, huK, hun⟩ := exists_fourierMultiplierCLM_toTemperedDistribution_eq_of_eLpNorm_le
    K.integrable σ.hasTemperateGrowth
      (by rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]) f hfin hbound
  refine ⟨u, hu, huK, ?_⟩
  rw [ENNReal.toReal_mul, ← Lp.norm_def] at hun
  exact hun

/-- **`Lᵖ` bound for a multiplier with Schwartz symbol.** For `1 ≤ p ≤ ∞`, the Fourier multiplier
with a Schwartz symbol `σ` maps every `f ∈ Lᵖ` to a function `g ∈ Lᵖ` with
`‖g‖_p ≤ ‖𝓕⁻ σ‖₁ ‖f‖_p`. This is the case `q = p`, `r = 1` of
`TemperedDistribution.exists_fourierMultiplierCLM_toTemperedDistribution_eq`. -/
theorem exists_fourierMultiplierCLM_eq_and_norm_le (σ : 𝓢(E, ℂ))
    (f : Lp F p (volume : Measure E)) :
    ∃ g : Lp F p (volume : Measure E), fourierMultiplierCLM F σ (f : 𝓢'(E, F)) = g ∧
      ‖g‖ ≤ (∫ x, ‖𝓕⁻ (σ : E → ℂ) x‖) * ‖f‖ := by
  obtain ⟨g, hg, -, hgf⟩ :=
    exists_fourierMultiplierCLM_toTemperedDistribution_eq σ f (q := p) (r := 1) le_rfl
      (by rw [inv_one, add_comm])
  have hK : AEStronglyMeasurable (𝓕⁻ (σ : E → ℂ)) volume := by
    rw [← SchwartzMap.fourierInv_coe]
    exact (𝓕⁻ σ).continuous.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hK, ← integral_norm_eq_lintegral_eNorm hK] at hgf
  exact ⟨g, hg, hgf⟩

/-- **Dilating a Schwartz symbol does not change the `Lᵖ` bound of its multiplier.** For
`1 ≤ p ≤ ∞` and `c ≠ 0`, the Fourier multiplier with symbol `σ (c ·)` maps every `f ∈ Lᵖ` to a
function `g ∈ Lᵖ` with `‖g‖_p ≤ ‖𝓕⁻ σ‖₁ ‖f‖_p`: its kernel is an `L¹`-normalised dilate of
`𝓕⁻ σ`. -/
theorem exists_fourierMultiplierCLM_comp_smul_eq_and_norm_le (σ : 𝓢(E, ℂ)) {c : ℝ} (hc : c ≠ 0)
    (f : Lp F p (volume : Measure E)) :
    ∃ g : Lp F p (volume : Measure E),
      fourierMultiplierCLM F (fun ξ ↦ σ (c • ξ)) (f : 𝓢'(E, F)) = g ∧
        ‖g‖ ≤ (∫ x, ‖𝓕⁻ (σ : E → ℂ) x‖) * ‖f‖ := by
  obtain ⟨g, hg, hgf⟩ := exists_fourierMultiplierCLM_eq_and_norm_le (σ.dilate hc) f
  rw [SchwartzMap.coe_dilate] at hg
  rw [SchwartzMap.coe_dilate, TauCeti.integral_norm_fourierInv_comp_smul _ hc] at hgf
  exact ⟨g, hg, hgf⟩

/-- **A Fourier multiplier of an `Lᵖ` function that is an `Lᵠ` function is a convolution.** For a
Schwartz symbol `σ` and `f ∈ Lᵖ`, `1 ≤ p ≤ ∞`, if the tempered distribution `T_σ f` is the
`Lᵠ` function `g`, `1 ≤ q ≤ ∞`, then `g` agrees almost everywhere with the convolution
`𝓕⁻ σ ⋆ f`. -/
theorem ae_eq_fourierInv_convolution_of_fourierMultiplierCLM_eq {σ : 𝓢(E, ℂ)}
    {f : Lp F p (volume : Measure E)} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {g : Lp F q (volume : Measure E)} (h : fourierMultiplierCLM F σ (f : 𝓢'(E, F)) = g) :
    g =ᵐ[volume] 𝓕⁻ (σ : E → ℂ) ⋆[lsmul ℂ ℂ] (f : E → F) := by
  obtain ⟨g', hg', hg'c, -⟩ :=
    exists_fourierMultiplierCLM_toTemperedDistribution_eq σ f (q := p) le_rfl
      (by rw [inv_one, add_comm])
  refine (Lp.ae_eq_of_toTemperedDistribution_apply_eq g
    ((Lp.memLp g').locallyIntegrable hp.out) fun φ ↦ ?_).trans hg'c
  rw [← h, hg', Lp.toTemperedDistribution_apply]

/-- **The reproducing formula for frequency-localized functions.** If the Fourier transform of
`f ∈ Lᵖ`, `1 ≤ p ≤ ∞`, vanishes on `s`, and the Schwartz symbol `σ` equals one outside a closed
subset of `s` (that is, `tsupport (σ - 1) ⊆ s`), then `f` agrees almost everywhere with its
convolution with the kernel `𝓕⁻ σ`. -/
theorem ae_eq_fourierInv_convolution_of_isVanishingOn {f : Lp F p (volume : Measure E)}
    {s : Set E} (hf : Distribution.IsVanishingOn (𝓕 (f : 𝓢'(E, F)) : 𝓢'(E, F)) s)
    {σ : 𝓢(E, ℂ)} (hσ : tsupport (⇑σ - 1) ⊆ s) :
    f =ᵐ[volume] 𝓕⁻ (σ : E → ℂ) ⋆[lsmul ℂ ℂ] (f : E → F) :=
  ae_eq_fourierInv_convolution_of_fourierMultiplierCLM_eq
    (fourierMultiplierCLM_eq_self_of_isVanishingOn hf σ.hasTemperateGrowth hσ)

/-- **The commutator of a Fourier multiplier with a Lipschitz function.** Let `σ` be a Schwartz
symbol, let `a : E → ℂ` be `K`-Lipschitz, and let `g ∈ Lᵖ` be such that `a • g` is in `Lᵠ`,
represented by `ag`. If the `Lʳ` and `Lˢ` functions `u` and `w` represent `T_σ g` and
`T_σ (a • g)`, with all exponents in `[1, ∞]`, then
`‖T_σ (a • g) - a • T_σ g‖_p ≤ K (∫ ‖x‖ ‖𝓕⁻ σ x‖ dx) ‖g‖_p`. -/
theorem eLpNorm_sub_smul_le_of_fourierMultiplierCLM_eq {q r s : ℝ≥0∞} [hq : Fact (1 ≤ q)]
    [Fact (1 ≤ r)] [Fact (1 ≤ s)] {σ : 𝓢(E, ℂ)} {a : E → ℂ} {K : ℝ≥0} (ha : LipschitzWith K a)
    {g : Lp F p (volume : Measure E)} {ag : Lp F q (volume : Measure E)}
    {u : Lp F r (volume : Measure E)} {w : Lp F s (volume : Measure E)}
    (hag : ag =ᵐ[volume] fun x ↦ a x • g x) (hu : fourierMultiplierCLM F σ (g : 𝓢'(E, F)) = u)
    (hw : fourierMultiplierCLM F σ (ag : 𝓢'(E, F)) = w) :
    eLpNorm (fun x ↦ w x - a x • u x) p volume ≤
      K * ENNReal.ofReal (∫ x, ‖x‖ * ‖𝓕⁻ (σ : E → ℂ) x‖) * eLpNorm g p volume := by
  set κ : 𝓢(E, ℂ) := 𝓕⁻ σ
  have hκ : (κ : E → ℂ) = 𝓕⁻ (σ : E → ℂ) := SchwartzMap.fourierInv_coe σ
  -- Both convolutions with `κ` exist everywhere, by Hölder's inequality, so the commutator is
  -- the integral of `MeasureTheory.eLpNorm_integral_sub_smul_smul_le`.
  have hex {e : ℝ≥0∞} (he : 1 ≤ e) {h : E → F} (hh : MemLp h e volume) (x : E) :
      ConvolutionExistsAt (κ : E → ℂ) h x (lsmul ℂ ℂ) volume :=
    have : ((1 - e⁻¹)⁻¹).HolderConjugate e := (ENNReal.HolderConjugate.inv_one_sub_inv' he).symm
    ConvolutionExists.of_memLp_memLp _
      (κ.memLp (1 - e⁻¹)⁻¹ (ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top))) hh x
  have hae : (fun x ↦ w x - a x • u x) =ᵐ[volume]
      fun x ↦ ∫ t, (a (x - t) - a x) • κ t • g (x - t) := by
    filter_upwards [ae_eq_fourierInv_convolution_of_fourierMultiplierCLM_eq hu,
      ae_eq_fourierInv_convolution_of_fourierMultiplierCLM_eq hw] with x hux hwx
    rw [hux, hwx, ← hκ, convolution_congr (lsmul ℂ ℂ) (Filter.EventuallyEq.refl _ _) hag,
      convolution_smul_sub_smul_convolution (hex hq.out ((Lp.memLp ag).ae_eq hag) x)
        (hex hp.out (Lp.memLp g) x)]
  rw [eLpNorm_congr_ae hae]
  refine (eLpNorm_integral_sub_smul_smul_le ha κ.continuous.aestronglyMeasurable
    (Lp.aestronglyMeasurable g) hp.out).trans_eq ?_
  rw [← hκ, κ.ofReal_integral_norm_mul_norm_eq_lintegral_eNorm_mul_eNorm]

end TemperedDistribution
