/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.Holder
public import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley
import TauCeti.Analysis.Convolution.PointwiseWeight
import TauCeti.Analysis.Distribution.SchwartzSpace.KernelMoment
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.DyadicSymbol
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.PDE.HeatKernel.CarlesonEstimate
import TauCeti.Analysis.PDE.HeatKernel.Dyadic.Times
import TauCeti.Analysis.PDE.HeatKernel.TemperedDistribution
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# The endpoint estimate for resonant products with a bounded factor

Let `Δₖ` be the Littlewood–Paley blocks, let `g` be a bounded function with values in a complex
Hilbert space, and let `a k ∈ L²` be scalar functions such that the products `a k · Δₖ J^t g` have
frequencies at most `2^k R`. This file proves

`‖∑ₖ a k · Δₖ J^t g‖₂ ≤ C ‖g‖_∞ (∑ₖ (2^{kt} ‖a k‖₂)²)^{1/2}`

(`TemperedDistribution.exists_norm_sum_smul_littlewoodPaleyBlock_le`). In the resonant part of a
product `f · J^t g`, the functions `a k` are sums of blocks of `f ∈ H^t` with indices near `k`, so
this is the case of total regularity zero. The `L²` norms of the terms are then only
square-summable. Since the terms have frequencies in balls and not in annuli, they are not almost
orthogonal either, and the estimate fails if `Δₖ J^t g` is replaced by arbitrary functions of size
`2^{kt}` and frequency about `2^k`.

## The proof

The sum is paired with `f ∈ L²`. The `k`-th term has frequencies at most `2^k R`, so `f` can be
replaced by its heat average `e^{4^{-k} Δ} f`, with errors that are square-summable in `k`
(`TauCeti.sum_norm_fourierMultiplierCLM_sub_heatSemigroup_sq_le`). By the Cauchy–Schwarz inequality
it remains to bound `∑ₖ 4^{-kt} ‖Δₖ J^t g · e^{4^{-k} Δ} f‖₂²` by `C ‖g‖_∞² ‖f‖₂²`. For `k ≥ 1` the
block `Δₖ J^t g` is the convolution of `e^{(3/4) 4^{-k} Δ} g - e^{4^{-k} Δ} g` with a kernel at the
scale `2^{-k}`. The weight `e^{4^{-k} Δ} f` can be moved inside this convolution
(`MeasureTheory.eLpNorm_norm_mul_norm_convolution_le`), at the cost of its gradient. The gradients
are square-summable by `TauCeti.sum_mul_eHomogeneousSobolevNorm_heatSemigroup_sq_le`, and the main
term is bounded by the Carleson estimate for the heat flow,
`TauCeti.sum_integral_norm_heatKernel_convolution_sq_mul_norm_sub_sq_le`.

## References

* R. R. Coifman and Y. Meyer, *Au delà des opérateurs pseudo-différentiels*, Astérisque **57**
  (1978).
* T. Kato and G. Ponce, *Commutator estimates and the Euler and Navier–Stokes equations*, Comm.
  Pure Appl. Math. **41** (1988), 891–907.
-/

public section

open MeasureTheory Filter Set Metric Module
open scoped ENNReal NNReal FourierTransform SchwartzMap ContDiff Convolution InnerProductSpace Real

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

namespace TemperedDistribution

variable (φ : ContDiffBump (0 : E))

/-- The symbol of the difference `e^{(3/4)Δ} - e^Δ` of two heat operators. It does not vanish away
from the origin. -/
private noncomputable def heatDiffSymbol (ξ : E) : ℝ :=
  Real.exp (-(4 * π ^ 2 * (3 / 4) * ‖ξ‖ ^ 2)) - Real.exp (-(4 * π ^ 2 * ‖ξ‖ ^ 2))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem heatDiffSymbol_pos {ξ : E} (hξ : ξ ≠ 0) : 0 < heatDiffSymbol ξ := by
  have : 0 < 4 * π ^ 2 * ‖ξ‖ ^ 2 := by positivity
  exact sub_pos.2 (Real.exp_lt_exp.2 (by linarith))

omit [MeasurableSpace E] [BorelSpace E] in
/-- The symbol `ψ₀` of a Littlewood–Paley piece is supported away from the origin, so its quotient
by the symbol of `e^{(3/4)Δ} - e^Δ` is smooth. -/
private theorem contDiff_littlewoodPaley_div_heatDiffSymbol :
    ContDiff ℝ ∞ fun ξ ↦ φ.littlewoodPaley 0 ξ / heatDiffSymbol ξ := by
  have hD : ContDiff ℝ ∞ (heatDiffSymbol : E → ℝ) := by
    have h : ContDiff ℝ ∞ fun ξ : E ↦ ‖ξ‖ ^ 2 := contDiff_norm_sq ℝ
    exact ((contDiff_const.mul h).neg.exp).sub ((contDiff_const.mul h).neg.exp)
  refine contDiff_iff_contDiffAt.2 fun ξ ↦ ?_
  by_cases hξ : ξ ∈ tsupport (φ.littlewoodPaley 0)
  · have hξ0 : ξ ≠ 0 := fun h ↦ φ.zero_notMem_tsupport_littlewoodPaley 0 (h ▸ hξ)
    exact (φ.contDiff_littlewoodPaley 0).contDiffAt.div hD.contDiffAt (heatDiffSymbol_pos hξ0).ne'
  · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hξ] with ζ hζ
    rw [image_eq_zero_of_notMem_tsupport hζ, zero_div]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The piece `ψₖ`, `k ≥ 1`, as a multiple of the symbol of
`e^{(3/4) 4^{-k} Δ} - e^{4^{-k} Δ}`. -/
private theorem inhomogeneousLittlewoodPaley_eq_mul_heatDiffSymbol {k : ℕ} (hk : k ≠ 0) (ξ : E) :
    φ.inhomogeneousLittlewoodPaley k ξ =
      φ.littlewoodPaley 0 ((2 ^ k : ℝ)⁻¹ • ξ) / heatDiffSymbol ((2 ^ k : ℝ)⁻¹ • ξ) *
        (Real.exp (-(4 * π ^ 2 * ((3 / 4 * (1 / 4) ^ k : ℝ≥0) : ℝ) * ‖ξ‖ ^ 2)) -
          Real.exp (-(4 * π ^ 2 * (((1 / 4) ^ k : ℝ≥0) : ℝ) * ‖ξ‖ ^ 2))) := by
  have hnorm : ‖(2 ^ k : ℝ)⁻¹ • ξ‖ ^ 2 = (1 / 4) ^ k * ‖ξ‖ ^ 2 := by
    rw [norm_smul, mul_pow, norm_inv, norm_pow, Real.norm_two, inv_pow, ← pow_mul, mul_comm k,
      pow_mul, one_div, inv_pow]
    norm_num
  have hD : Real.exp (-(4 * π ^ 2 * ((3 / 4 * (1 / 4) ^ k : ℝ≥0) : ℝ) * ‖ξ‖ ^ 2)) -
      Real.exp (-(4 * π ^ 2 * (((1 / 4) ^ k : ℝ≥0) : ℝ) * ‖ξ‖ ^ 2)) =
        heatDiffSymbol ((2 ^ k : ℝ)⁻¹ • ξ) := by
    rw [heatDiffSymbol, hnorm]
    push_cast
    ring_nf
  have hψ : φ.inhomogeneousLittlewoodPaley k ξ = φ.littlewoodPaley 0 ((2 ^ k : ℝ)⁻¹ • ξ) := by
    rw [φ.inhomogeneousLittlewoodPaley_of_ne_zero hk,
      φ.littlewoodPaley_apply_eq_littlewoodPaley_zero_apply, zpow_natCast]
  rw [hD, hψ]
  rcases eq_or_ne ((2 ^ k : ℝ)⁻¹ • ξ) 0 with h0 | h0
  · rw [h0, φ.littlewoodPaley_apply_zero, zero_div, zero_mul]
  · rw [div_mul_cancel₀ _ (heatDiffSymbol_pos h0).ne']

omit [CompleteSpace H] in
/-- **The blocks as multipliers of differences of heat averages.** For `k ≥ 1` the frequencies of
`Δₖ` have size about `2^k`, where the symbol of `e^{(3/4) 4^{-k} Δ} - e^{4^{-k} Δ}` is bounded
below. So `J^t Δₖ` factors through this difference, with a kernel of `L¹` norm `O(2^{kt})` and
first moment `O(2^{k(t-1)})`. -/
private theorem exists_besselPotential_littlewoodPaleyBlock_eq_fourierMultiplierCLM_heat (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, k ≠ 0 → ∃ σ : 𝓢(E, ℂ),
      (∀ u : 𝓢'(E, H), besselPotential E H t (littlewoodPaleyBlock H φ k u) =
        fourierMultiplierCLM H σ
          (heatSemigroup E H (3 / 4 * (1 / 4) ^ k) u - heatSemigroup E H ((1 / 4) ^ k) u)) ∧
      ∫ x, ‖𝓕⁻ (σ : E → ℂ) x‖ ≤ C * 2 ^ (t * k) ∧
      ∫ x, ‖x‖ * ‖𝓕⁻ (σ : E → ℂ) x‖ ≤ C * 2 ^ ((t - 1) * k) := by
  set θ : E → ℝ := fun ξ ↦ φ.littlewoodPaley 0 ξ / heatDiffSymbol ξ
  have hθ : ContDiff ℝ ∞ θ := contDiff_littlewoodPaley_div_heatDiffSymbol φ
  have hθs : tsupport θ ⊆ tsupport (φ.littlewoodPaley 0) := by
    have hθψ : θ = φ.littlewoodPaley 0 * heatDiffSymbol⁻¹ := funext fun ξ ↦ div_eq_mul_inv _ _
    rw [hθψ]
    exact tsupport_mul_subset_left
  obtain ⟨C, hC, hCσ⟩ :=
    TauCeti.exists_schwartzMap_eq_comp_inv_smul_mul_one_add_norm_sq_rpow_and_integral_le t hθ
      (mul_pos (zpow_pos two_pos (0 - 1)) φ.rIn_pos)
      fun ξ hξ ↦ φ.tsupport_littlewoodPaley_subset 0 (hθs hξ)
  refine ⟨C, hC, fun k hk ↦ ?_⟩
  obtain ⟨σ, hσ, hσ₀, hσ₁⟩ := hCσ (2 ^ k) (one_le_pow₀ one_le_two)
  rw [← Real.rpow_natCast_mul zero_le_two, mul_comm (k : ℝ)] at hσ₀ hσ₁
  refine ⟨σ, fun u ↦ ?_, hσ₀, hσ₁⟩
  have hh := hasTemperateGrowth_heatSymbol (E := E)
  have hψ := φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley k
  rw [map_sub, eq_sub_iff_add_eq, besselPotential, littlewoodPaleyBlock_apply,
    heatSemigroup_eq_fourierMultiplierCLM, heatSemigroup_eq_fourierMultiplierCLM,
    fourierMultiplierCLM_fourierMultiplierCLM_apply hψ (by fun_prop),
    fourierMultiplierCLM_fourierMultiplierCLM_apply (hh _) σ.hasTemperateGrowth,
    fourierMultiplierCLM_fourierMultiplierCLM_apply (hh _) σ.hasTemperateGrowth,
    ← add_apply, ← fourierMultiplierCLM_add (hψ.mul (by fun_prop))
      ((hh _).mul σ.hasTemperateGrowth)]
  congr 2
  funext ξ
  simp only [Pi.add_apply, Pi.mul_apply, hσ]
  rw [inhomogeneousLittlewoodPaley_eq_mul_heatDiffSymbol φ hk ξ]
  simp only [θ, Complex.ofReal_mul, Complex.ofReal_sub]
  ring

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- The product of the norms of an `L²` function and an `L^∞` function is in `L²`. -/
private theorem memLp_norm_mul_norm (v : Lp H 2 (volume : Measure E))
    (h : Lp H ⊤ (volume : Measure E)) : MemLp (fun x ↦ ‖v x‖ * ‖h x‖) 2 volume :=
  (Lp.memLp v).norm.mul (Lp.memLp h).norm

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- The product of the norms of an `L²` function and an `L^∞` function has `L²` norm at most the
product of their norms. -/
private theorem toReal_eLpNorm_norm_mul_norm_le (v : Lp H 2 (volume : Measure E))
    (h : Lp H ⊤ (volume : Measure E)) :
    (eLpNorm (fun x ↦ ‖v x‖ * ‖h x‖) 2 volume).toReal ≤ ‖v‖ * ‖h‖ := by
  have hle : eLpNorm (fun x ↦ ‖v x‖ * ‖h x‖) 2 volume ≤
      ENNReal.ofReal ‖h‖ * eLpNorm v 2 volume := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (memLp_norm_mul_norm v h).aestronglyMeasurable ?_ 2
    filter_upwards [Lp.ae_norm_le_norm_top h] with x hx
    rw [Real.norm_of_nonneg (by positivity), mul_comm]
    gcongr
  refine (ENNReal.toReal_mono (by finiteness) hle).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _), ← Lp.norm_def, mul_comm]

/-- The translation differences of `v`, averaged against a kernel, cost the gradient of `v` times
the first moment of the kernel. -/
private theorem lintegral_enorm_mul_eLpNorm_sub_le {κ : E → ℂ} {B : ℝ}
    (hκ₁ : Integrable fun z ↦ ‖z‖ * ‖κ z‖)
    (hB : ∫ z, ‖z‖ * ‖κ z‖ ≤ B) (v : Lp H 2 (volume : Measure E)) :
    ∫⁻ z, ‖κ z‖ₑ * eLpNorm (fun x ↦ v (x - z) - v x) 2 volume ≤
      ENNReal.ofReal B * Lp.eHomogeneousSobolevNorm v 1 := by
  calc ∫⁻ z, ‖κ z‖ₑ * eLpNorm (fun x ↦ v (x - z) - v x) 2 volume
      ≤ ∫⁻ z, ENNReal.ofReal (‖z‖ * ‖κ z‖) * Lp.eHomogeneousSobolevNorm v 1 := by
        refine lintegral_mono fun z ↦ ?_
        have h := Lp.enorm_translateLp_sub_le (-z) v
        rw [Measure.enorm_translateLp_sub, eNorm_neg] at h
        simp only [← sub_eq_add_neg] at h
        rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm, mul_comm ‖z‖ₑ, mul_assoc]
        gcongr
    _ = (∫⁻ z, ENNReal.ofReal (‖z‖ * ‖κ z‖)) * Lp.eHomogeneousSobolevNorm v 1 :=
        lintegral_mul_const'' _ hκ₁.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    _ ≤ ENNReal.ofReal B * Lp.eHomogeneousSobolevNorm v 1 := by
        rw [← ofReal_integral_eq_lintegral_ofReal hκ₁ (.of_forall fun z ↦ by positivity)]
        gcongr

/-- **A block against a slowly varying weight.** Let `k ≥ 1`, `g ∈ L^∞`, and let `J^t Δₖ g` be the
function `b`. For a weight `v ∈ L²` with gradient in `L²`, the product `v b` is controlled by the
product of `v` with the difference of heat averages of `g` at the scale `2^{-k}`, and by the
gradient of `v`. -/
private theorem exists_toReal_eLpNorm_norm_mul_norm_le (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, k ≠ 0 → ∀ g b : Lp H ∞ (volume : Measure E),
      besselPotential E H t (littlewoodPaleyBlock H φ k (g : 𝓢'(E, H))) = b →
      ∀ v : Lp H 2 (volume : Measure E), Lp.eHomogeneousSobolevNorm v 1 ≠ ⊤ →
      (eLpNorm (fun x ↦ ‖v x‖ * ‖b x‖) 2 volume).toReal ≤ C * 2 ^ (t * k) *
        ((eLpNorm (fun x ↦ ‖v x‖ * ‖(TauCeti.heatKernel (3 / 4 * (1 / 4) ^ k) ⋆ (g : E → H)) x -
          (TauCeti.heatKernel ((1 / 4) ^ k) ⋆ (g : E → H)) x‖) 2 volume).toReal +
          2 * ‖g‖ * (1 / 2) ^ k * (Lp.eHomogeneousSobolevNorm v 1).toReal) := by
  obtain ⟨C, hC, hCσ⟩ :=
    exists_besselPotential_littlewoodPaleyBlock_eq_fourierMultiplierCLM_heat (H := H) φ t
  refine ⟨C, hC, fun k hk g b hb v hv ↦ ?_⟩
  obtain ⟨σ, hσ, hσ₀, hσ₁⟩ := hCσ k hk
  obtain ⟨g₁, hg₁, hg₁K, hg₁n⟩ := exists_heatSemigroup_eq_and_ae_eq_convolution
    (by positivity : (3 / 4 * (1 / 4) ^ k : ℝ≥0) ≠ 0) g
  obtain ⟨g₂, hg₂, hg₂K, hg₂n⟩ := exists_heatSemigroup_eq_and_ae_eq_convolution
    (by positivity : ((1 / 4) ^ k : ℝ≥0) ≠ 0) g
  -- `b` is the convolution of `g₁ - g₂` with the kernel of `σ`.
  have hbσ : b =ᵐ[volume] 𝓕⁻ (σ : E → ℂ) ⋆[.lsmul ℂ ℂ] ((g₁ - g₂ : Lp H ∞ volume) : E → H) := by
    refine ae_eq_fourierInv_convolution_of_fourierMultiplierCLM_eq ?_
    rw [← hb, hσ, hg₁, hg₂, Lp.toTemperedDistribution_sub]
  have hdiff : ((g₁ - g₂ : Lp H ∞ volume) : E → H) =ᵐ[volume] fun x ↦
      (TauCeti.heatKernel (3 / 4 * (1 / 4) ^ k) ⋆ (g : E → H)) x -
        (TauCeti.heatKernel ((1 / 4) ^ k) ⋆ (g : E → H)) x := by
    filter_upwards [Lp.coeFn_sub g₁ g₂, hg₁K, hg₂K] with x h₁ h₂ h₃
    rw [h₁, Pi.sub_apply, h₂, h₃]
    norm_num
  have hbound : ∀ᵐ x, ‖(g₁ - g₂ : Lp H ∞ volume) x‖ ≤ 2 * ‖g‖ :=
    (Lp.ae_norm_le_norm_top _).mono fun x hx ↦ hx.trans ((norm_sub_le _ _).trans (by linarith))
  have hκ : Integrable (𝓕⁻ (σ : E → ℂ)) := by
    rw [← SchwartzMap.fourierInv_coe]
    exact (𝓕⁻ σ).integrable
  have key := eLpNorm_norm_mul_norm_convolution_le hκ.aestronglyMeasurable
    (Lp.aestronglyMeasurable (g₁ - g₂)) hbound (Lp.aestronglyMeasurable v) one_le_two
    ENNReal.ofNat_ne_top
  rw [eLpNorm_congr_ae (hbσ.mono fun x hx ↦ by rw [hx])]
  set D := eLpNorm (fun x ↦ ‖v x‖ * ‖(TauCeti.heatKernel (3 / 4 * (1 / 4) ^ k) ⋆ (g : E → H)) x -
    (TauCeti.heatKernel ((1 / 4) ^ k) ⋆ (g : E → H)) x‖) 2 volume
  have hD : eLpNorm (fun x ↦ ‖v x‖ * ‖(g₁ - g₂ : Lp H ⊤ volume) x‖) 2 volume = D :=
    eLpNorm_congr_ae (hdiff.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
  have hκ₁ : Integrable fun z ↦ ‖z‖ * ‖𝓕⁻ (σ : E → ℂ) z‖ := by
    have h := (𝓕⁻ σ).integrable_pow_mul volume 1
    simpa only [← SchwartzMap.fourierInv_coe, pow_one] using h
  have hDtop : D ≠ ⊤ := by
    rw [← hD]
    exact (memLp_norm_mul_norm v _).eLpNorm_ne_top
  have hA : ∫⁻ z, ‖𝓕⁻ (σ : E → ℂ) z‖ₑ ≤ ENNReal.ofReal (C * 2 ^ (t * k)) := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hκ]
    exact ENNReal.ofReal_le_ofReal hσ₀
  have hle := key.trans (add_le_add (mul_le_mul' hA hD.le) (mul_le_mul_right
    (lintegral_enorm_mul_eLpNorm_sub_le hκ₁ hσ₁ v) _))
  refine (ENNReal.toReal_mono (by finiteness) hle).trans_eq ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    sub_one_mul, Real.rpow_sub two_pos, Real.rpow_natCast, one_div_pow]
  ring

/-- The gradients of the heat averages of `f` at the dyadic times are finite, with square sum at
most `‖f‖²`. -/
private theorem eHomogeneousSobolevNorm_heatSemigroup_ne_top_and_sum_le
    (f : Lp H 2 (volume : Measure E)) :
    (∀ k : ℕ, Lp.eHomogeneousSobolevNorm
      (TauCeti.heatSemigroup (p := 2) ENNReal.ofNat_ne_top ((1 / 4) ^ k) f) 1 ≠ ⊤) ∧
    ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / 4) ^ k * (Lp.eHomogeneousSobolevNorm
      (TauCeti.heatSemigroup (p := 2) ENNReal.ofNat_ne_top ((1 / 4) ^ k) f) 1).toReal ^ 2 ≤
        ‖f‖ ^ 2 := by
  have hsum := TauCeti.sum_mul_eHomogeneousSobolevNorm_heatSemigroup_sq_le f
  have hfin (k : ℕ) : ENNReal.ofReal ((1 / 4) ^ k) * Lp.eHomogeneousSobolevNorm
      (TauCeti.heatSemigroup (p := 2) ENNReal.ofNat_ne_top ((1 / 4) ^ k) f) 1 ^ 2 ≠ ⊤ :=
    ne_top_of_le_ne_top (by finiteness)
      ((Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.self_mem_range_succ k)).trans
        (hsum (k + 1)))
  refine ⟨fun k h ↦ hfin k ?_, fun n ↦ ?_⟩
  · rw [h, ENNReal.top_pow two_ne_zero, ENNReal.mul_top]
    simp
  · have h := ENNReal.toReal_mono (by finiteness) (hsum n)
    rw [ENNReal.toReal_sum fun k _ ↦ hfin k] at h
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_eNorm,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (1 / 4) ^ _)] using h

/-- `TauCeti.sum_integral_norm_heatKernel_convolution_sq_mul_norm_sub_sq_le` in terms of `L²`
norms. -/
private theorem sum_toReal_eLpNorm_heatKernel_sub_sq_le (g : Lp H ∞ (volume : Measure E))
    (f : Lp H 2 (volume : Measure E)) (n : ℕ) :
    ∑ k ∈ Finset.range n, (eLpNorm (fun x ↦
      ‖TauCeti.heatSemigroup (p := 2) ENNReal.ofNat_ne_top ((1 / 4) ^ k) f x‖ *
        ‖(TauCeti.heatKernel (3 / 4 * (1 / 4) ^ k) ⋆ (g : E → H)) x -
          (TauCeti.heatKernel ((1 / 4) ^ k) ⋆ (g : E → H)) x‖) 2 volume).toReal ^ 2 ≤
      18 * (3 / 2) ^ ((finrank ℝ E : ℝ) / 2) * (‖g‖ * ‖f‖) ^ 2 := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  have h := TauCeti.sum_integral_norm_heatKernel_convolution_sq_mul_norm_sub_sq_le (Lp.memLp f)
    (Lp.aestronglyMeasurable g) (Lp.ae_norm_le_norm_top g) n
  rw [Lp.integral_norm_sq_eq_norm_sq] at h
  refine (Finset.sum_le_sum fun k _ ↦ le_of_eq ?_).trans (h.trans_eq (by ring))
  have hm {s : ℝ} (hs : 0 < s) : AEStronglyMeasurable
      (TauCeti.heatKernel s ⋆ (g : E → H)) volume :=
    (TauCeti.integrable_heatKernel hs).aestronglyMeasurable.convolution _
      (Lp.aestronglyMeasurable g)
  have hk : (0 : ℝ) < (1 / 4) ^ k := by positivity
  refine (integral_norm_sq_eq_toReal_eLpNorm_sq ((Lp.aestronglyMeasurable _).norm.mul
    ((hm (by positivity : 0 < 3 / 4 * (1 / 4 : ℝ) ^ k)).sub (hm hk)).norm)).symm.trans ?_
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.heatSemigroup_ae_eq_convolution_coeFn (p := 2) ENNReal.ofNat_ne_top
    (by positivity : ((1 / 4) ^ k : ℝ≥0) ≠ 0) f] with x hx
  simp only [Pi.mul_apply, Pi.sub_apply, hx, norm_mul, norm_norm, mul_pow]
  norm_num

/-- The uniform bound `‖J^t Δₖ g‖_∞ ≤ C 2^{kt} ‖g‖_∞`. -/
private theorem exists_norm_le_of_besselPotential_littlewoodPaleyBlock_eq (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (g b : Lp H ∞ (volume : Measure E)),
      besselPotential E H t (littlewoodPaleyBlock H φ k (g : 𝓢'(E, H))) = b →
        ‖b‖ ≤ C * 2 ^ (t * k) * ‖g‖ := by
  obtain ⟨C₀, hC₀⟩ := exists_littlewoodPaleyBlock_eq_and_norm_le (F := H) φ
  obtain ⟨C₁, hC₁, h₁⟩ := exists_besselPotential_littlewoodPaleyBlock_eq_and_norm_le (F := H) φ t
  refine ⟨C₁ * max C₀ 0, by positivity, fun k g b hb ↦ ?_⟩
  obtain ⟨u, hu, hun⟩ := hC₀ k g
  obtain ⟨b', hb', hbn⟩ := h₁ k _ u hu
  rw [Lp.toTemperedDistribution_injective (hb.symm.trans hb')]
  calc ‖b'‖ ≤ C₁ * 2 ^ (t * k) * ‖u‖ := hbn
    _ ≤ C₁ * 2 ^ (t * k) * (max C₀ 0 * ‖g‖) := by
        gcongr
        exact hun.trans (by gcongr; exact le_max_left _ _)
    _ = C₁ * max C₀ 0 * 2 ^ (t * k) * ‖g‖ := by ring

/-- If `X k ≤ C (D k + 2 m 2^{-k} G k)` for `k ≥ 1`, then the square sum of `X` is controlled by
`X 0`, by that of `D`, and by that of `2^{-k} G k`. -/
private theorem sum_sq_le_of_le {X D G : ℕ → ℝ} {C m B P Q : ℝ} {n : ℕ} (hX0 : ∀ k, 0 ≤ X k)
    (hX : ∀ k, k ≠ 0 → X k ≤ C * (D k + 2 * m * (1 / 2) ^ k * G k)) (hB : X 0 ^ 2 ≤ B)
    (hD : ∑ k ∈ Finset.range n, D k ^ 2 ≤ P)
    (hG : ∑ k ∈ Finset.range n, (1 / 4) ^ k * G k ^ 2 ≤ Q) :
    ∑ k ∈ Finset.range n, X k ^ 2 ≤ 2 * C ^ 2 * (P + 4 * m ^ 2 * Q) + B := by
  have hterm (k : ℕ) (hk : k ≠ 0) :
      X k ^ 2 ≤ 2 * C ^ 2 * (D k ^ 2 + 4 * m ^ 2 * ((1 / 4) ^ k * G k ^ 2)) := by
    have h4 : ((1 / 2 : ℝ) ^ k) ^ 2 = (1 / 4) ^ k := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    calc X k ^ 2 ≤ (C * (D k + 2 * m * (1 / 2) ^ k * G k)) ^ 2 :=
          pow_le_pow_left₀ (hX0 k) (hX k hk) 2
      _ ≤ C ^ 2 * (2 * (D k ^ 2 + (2 * m * (1 / 2) ^ k * G k) ^ 2)) := by
          rw [mul_pow]
          gcongr
          exact add_sq_le
      _ = _ := by
          rw [← h4]
          ring
  have hB0 : 0 ≤ B := (sq_nonneg _).trans hB
  calc ∑ k ∈ Finset.range n, X k ^ 2
      ≤ ∑ k ∈ Finset.range n, (2 * C ^ 2 * (D k ^ 2 + 4 * m ^ 2 * ((1 / 4) ^ k * G k ^ 2)) +
          if k = 0 then B else 0) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rcases eq_or_ne k 0 with rfl | hk
        · rw [ite_eq_left rfl]
          exact hB.trans (le_add_of_nonneg_left (by positivity))
        · rw [ite_eq_right hk, add_zero]
          exact hterm k hk
    _ ≤ 2 * C ^ 2 * (P + 4 * m ^ 2 * Q) + B := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        gcongr
        rw [Finset.sum_ite_eq']
        split_ifs
        · exact le_rfl
        · exact hB0

/-- **The blocks of a bounded function against heat averages.** Let `g ∈ L^∞`, and let `J^t Δₖ g` be
the functions `b k`. For `f ∈ L²` the products `2^{-kt} b k · e^{4^{-k} Δ} f` are square-summable in
`L²`, with square sum at most a multiple of `‖g‖² ‖f‖²`. -/
private theorem exists_sum_eLpNorm_heatSemigroup_mul_sq_le (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : Lp H ∞ (volume : Measure E)) (b : ℕ → Lp H ∞ (volume : Measure E)),
      (∀ k, besselPotential E H t (littlewoodPaleyBlock H φ k (g : 𝓢'(E, H))) = b k) →
      ∀ (f : Lp H 2 (volume : Measure E)) (n : ℕ), ∑ k ∈ Finset.range n, ((2 ^ (t * k))⁻¹ *
        (eLpNorm (fun x ↦ ‖TauCeti.heatSemigroup (p := 2) ENNReal.ofNat_ne_top ((1 / 4) ^ k) f x‖ *
          ‖b k x‖) 2 volume).toReal) ^ 2 ≤ C * (‖g‖ * ‖f‖) ^ 2 := by
  obtain ⟨C, -, hCb⟩ := exists_toReal_eLpNorm_norm_mul_norm_le (H := H) φ t
  obtain ⟨C₀, -, hC₀b⟩ :=
    exists_norm_le_of_besselPotential_littlewoodPaleyBlock_eq (H := H) φ t
  set Cd : ℝ := 18 * (3 / 2) ^ ((finrank ℝ E : ℝ) / 2)
  refine ⟨2 * C ^ 2 * (Cd + 4) + C₀ ^ 2, by positivity, fun g b hb f n ↦ ?_⟩
  set v : ℕ → Lp H 2 (volume : Measure E) := fun k ↦
    TauCeti.heatSemigroup (p := 2) ENNReal.ofNat_ne_top ((1 / 4) ^ k) f
  obtain ⟨hGtop, hG⟩ := eHomogeneousSobolevNorm_heatSemigroup_ne_top_and_sum_le f
  set G : ℕ → ℝ := fun k ↦ (Lp.eHomogeneousSobolevNorm (v k) 1).toReal
  set D : ℕ → ℝ := fun k ↦ (eLpNorm (fun x ↦ ‖v k x‖ *
    ‖(TauCeti.heatKernel (3 / 4 * (1 / 4) ^ k) ⋆ (g : E → H)) x -
      (TauCeti.heatKernel ((1 / 4) ^ k) ⋆ (g : E → H)) x‖) 2 volume).toReal
  set X : ℕ → ℝ := fun k ↦ (2 ^ (t * k))⁻¹ *
    (eLpNorm (fun x ↦ ‖v k x‖ * ‖b k x‖) 2 volume).toReal
  have hD : ∑ k ∈ Finset.range n, D k ^ 2 ≤ Cd * (‖g‖ * ‖f‖) ^ 2 :=
    sum_toReal_eLpNorm_heatKernel_sub_sq_le g f n
  have hX0 : X 0 ^ 2 ≤ C₀ ^ 2 * (‖g‖ * ‖f‖) ^ 2 := by
    have h₁ : ‖v 0‖ ≤ ‖f‖ := ((TauCeti.heatSemigroup (p := 2) ENNReal.ofNat_ne_top).toFun
      ((1 / 4) ^ 0)).le_of_opNorm_le ((TauCeti.heatSemigroup (p := 2)
        ENNReal.ofNat_ne_top).contracting _) f |>.trans_eq (one_mul _)
    have h₂ : ‖b 0‖ ≤ C₀ * ‖g‖ := by simpa using hC₀b 0 g (b 0) (hb 0)
    have h₃ : X 0 ≤ ‖f‖ * (C₀ * ‖g‖) := by
      simp only [X, Nat.cast_zero, mul_zero, Real.rpow_zero, inv_one, one_mul]
      exact (toReal_eLpNorm_norm_mul_norm_le _ _).trans (by gcongr)
    calc X 0 ^ 2 ≤ (‖f‖ * (C₀ * ‖g‖)) ^ 2 := by gcongr
      _ = C₀ ^ 2 * (‖g‖ * ‖f‖) ^ 2 := by ring
  have hX (k : ℕ) (hk : k ≠ 0) : X k ≤ C * (D k + 2 * ‖g‖ * (1 / 2) ^ k * G k) := by
    simp only [X]
    rw [inv_mul_le_iff₀ (by positivity)]
    exact (hCb k hk g (b k) (hb k) (v k) (hGtop k)).trans_eq (by ring)
  refine (sum_sq_le_of_le (fun k ↦ by positivity) hX hX0 hD (hG n)).trans_eq ?_
  ring

omit [CompleteSpace H] in
/-- Hölder's inequality for the pairing of `a • b` with `v`, with the `L^∞` factor `b` kept together
with `v`. -/
private theorem norm_inner_smul_le (a : Lp ℂ 2 (volume : Measure E))
    (b : Lp H ∞ (volume : Measure E)) (v : Lp H 2 (volume : Measure E)) :
    ‖⟪(a • b : Lp H 2 (volume : Measure E)), v⟫_ℂ‖ ≤
      ‖a‖ * (eLpNorm (fun x ↦ ‖v x‖ * ‖b x‖) 2 volume).toReal := by
  have hvb := memLp_norm_mul_norm v b
  have ha : MemLp (fun x ↦ ‖a x‖) 2 volume := (Lp.memLp a).norm
  have h := real_inner_le_norm (ha.toLp _) (hvb.toLp _)
  rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable a), ← Lp.norm_def] at h
  refine le_trans ?_ h
  rw [L2.inner_def, L2.inner_def]
  refine norm_integral_le_of_norm_le (L2.integrable_inner _ _) ?_
  filter_upwards [Lp.coeFn_lpSMul (r := 2) a b, ha.coeFn_toLp, hvb.coeFn_toLp] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, Pi.smul_apply']
  refine (norm_inner_le_norm _ _).trans_eq ?_
  simp [norm_smul]
  ring

/-- A sequence of functions with frequencies at most `2^k R` pairs with `f ∈ L²` almost as with its
heat averages: the errors are square-summable. -/
private theorem exists_norm_inner_sub_heatSemigroup_le (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Lp H 2 (volume : Measure E), ∃ Y : ℕ → ℝ,
      (∀ k, 0 ≤ Y k) ∧ (∀ k, ∀ w : Lp H 2 (volume : Measure E),
        Distribution.IsVanishingOn (𝓕 (w : 𝓢'(E, H)) : 𝓢'(E, H)) (closedBall 0 (2 ^ k * R))ᶜ →
        ‖⟪w, f - TauCeti.heatSemigroup (p := 2) ENNReal.ofNat_ne_top ((1 / 4) ^ k) f⟫_ℂ‖ ≤
          ‖w‖ * Y k) ∧
      ∀ n, ∑ k ∈ Finset.range n, Y k ^ 2 ≤ C * ‖f‖ ^ 2 := by
  let ψ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  set r : ℕ → ℝ := fun k ↦ 2 ^ k * (|R| + 1)
  have hr (k : ℕ) : 0 < r k := by positivity
  -- The cutoffs `m k = ψ ((r k)⁻¹ ·)` are `1` near the ball of radius `2^k R`.
  have hmc (k : ℕ) : HasCompactSupport fun ξ ↦ ψ ((r k)⁻¹ • ξ) :=
    ψ.hasCompactSupport.comp_smul (inv_ne_zero (hr k).ne')
  have hms (k : ℕ) : ContDiff ℝ ∞ fun ξ ↦ ψ ((r k)⁻¹ • ξ) :=
    ψ.contDiff.comp (contDiff_const_smul _)
  have hm (k : ℕ) : MemLp (fun ξ ↦ (ψ ((r k)⁻¹ • ξ) : ℂ)) ∞ (volume : Measure E) :=
    ((hms k).continuous.memLp_top_of_hasCompactSupport (hmc k) volume).ofReal
  have hmg (k : ℕ) : (fun ξ ↦ (ψ ((r k)⁻¹ • ξ) : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp ((hmc k).hasTemperateGrowth (hms k))
  refine ⟨4 / 3 * Real.exp (4 * π ^ 2 * (2 * (|R| + 1)) ^ 2), by positivity, fun f ↦
    ⟨fun k ↦ ‖Lp.fourierMultiplierCLM H ((hm k).toLp _)
      (f - TauCeti.heatSemigroup (p := 2) ENNReal.ofNat_ne_top ((1 / 4) ^ k) f)‖,
      fun k ↦ norm_nonneg _, fun k w hw ↦ ?_, fun n ↦ ?_⟩⟩
  · have hself : Lp.fourierMultiplierCLM H ((hm k).toLp _) w = w := by
      refine Lp.toTemperedDistribution_injective
        ((Lp.fourierMultiplierCLM_toTemperedDistribution_eq w (hmg k) (hm k)).symm.trans
          (fourierMultiplierCLM_eq_self_of_isVanishingOn hw (hmg k) ?_))
      have hsub : tsupport ((fun ξ ↦ (ψ ((r k)⁻¹ • ξ) : ℂ)) - 1) ⊆ (ball 0 (r k))ᶜ := by
        refine closure_minimal (fun ξ hξ hξr ↦ hξ ?_) isOpen_ball.isClosed_compl
        have h1 : (r k)⁻¹ • ξ ∈ closedBall (0 : E) ψ.rIn := by
          rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (hr k).le,
            inv_mul_le_iff₀ (hr k), mul_one]
          exact (mem_ball_zero_iff.1 hξr).le
        simp [ψ.one_of_mem_closedBall h1]
      refine hsub.trans (compl_subset_compl.2 (closedBall_subset_ball ?_))
      exact mul_lt_mul_of_pos_left (by linarith [le_abs_self R]) (by positivity)
    have hsymm := (Lp.isSelfAdjoint_fourierMultiplierCLM (F := H)
      (Lp.star_eq_self_of_ae_eq_ofReal (hm k).coeFn_toLp)).isSymmetric
    calc _ = ‖⟪Lp.fourierMultiplierCLM H ((hm k).toLp _) w,
          f - TauCeti.heatSemigroup (p := 2) ENNReal.ofNat_ne_top ((1 / 4) ^ k) f⟫_ℂ‖ := by
          rw [hself]
      _ = ‖⟪w, Lp.fourierMultiplierCLM H ((hm k).toLp _)
          (f - TauCeti.heatSemigroup (p := 2) ENNReal.ofNat_ne_top ((1 / 4) ^ k) f)⟫_ℂ‖ :=
          congrArg _ (hsymm _ _)
      _ ≤ _ := norm_inner_le_norm _ _
  · refine TauCeti.sum_norm_fourierMultiplierCLM_sub_heatSemigroup_sq_le (fun k ↦ ?_) (fun k ↦ ?_)
      f n
    · filter_upwards [(hm k).coeFn_toLp] with ξ hξ
      rw [hξ, Complex.norm_real, Real.norm_of_nonneg ψ.nonneg]
      exact ψ.le_one
    · filter_upwards [(hm k).coeFn_toLp] with ξ hξ hlt
      rw [hξ, ψ.zero_of_le_dist, Complex.ofReal_zero]
      rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg (hr k).le,
        le_inv_mul_iff₀ (hr k)]
      exact (hlt.trans_eq' (by simp only [r, ψ]; ring)).le

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E] [CompleteSpace H] in
/-- The norm of a sum `W` of vectors `w k` is bounded by testing each of them against `W`. -/
private theorem norm_sum_le_of_norm_inner_le {w : ℕ → H} {A Z : ℕ → ℝ} {B : ℝ} {n : ℕ}
    (hB : 0 ≤ B) (hw : ∀ k < n, ‖⟪w k, ∑ i ∈ Finset.range n, w i⟫_ℂ‖ ≤ A k * Z k)
    (hZ : ∑ k ∈ Finset.range n, Z k ^ 2 ≤ (B * ‖∑ i ∈ Finset.range n, w i‖) ^ 2) :
    ‖∑ k ∈ Finset.range n, w k‖ ≤ B * √(∑ k ∈ Finset.range n, A k ^ 2) := by
  set W := ∑ i ∈ Finset.range n, w i
  have hWW : ‖W‖ * ‖W‖ ≤ B * √(∑ k ∈ Finset.range n, A k ^ 2) * ‖W‖ := by
    calc ‖W‖ * ‖W‖ = ‖⟪W, W⟫_ℂ‖ := by simp [inner_self_eq_norm_sq_to_K, sq]
      _ = ‖∑ k ∈ Finset.range n, ⟪w k, W⟫_ℂ‖ := by rw [← sum_inner]
      _ ≤ ∑ k ∈ Finset.range n, A k * Z k :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ hw k (Finset.mem_range.1 hk))
      _ ≤ √(∑ k ∈ Finset.range n, A k ^ 2) * √(∑ k ∈ Finset.range n, Z k ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ √(∑ k ∈ Finset.range n, A k ^ 2) * (B * ‖W‖) := by
          gcongr
          exact Real.sqrt_le_iff.2 ⟨by positivity, hZ⟩
      _ = _ := by ring
  rcases (norm_nonneg W).eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  · exact le_of_mul_le_mul_right hWW hpos

/-- **The endpoint estimate for resonant products.** Let `φ` be a bump function, `t` and `R` real.
There is `C ≥ 0` with the following property. Let `g ∈ L^∞`, with values in a complex Hilbert
space, and let the functions `b k ∈ L^∞` be the blocks `Δₖ J^t g`. Let `a k ∈ L²` be scalar
functions such that the product `a k • b k` has frequencies at most `2^k R` for each `k < n`. Then

`‖∑_{k < n} a k • b k‖₂ ≤ C ‖g‖_∞ (∑_{k < n} (2^{kt} ‖a k‖₂)²)^{1/2}`.

The terms of the sum have `L²` norm `O(2^{kt} ‖a k‖₂)`, a sequence that is only square-summable, and
their spectra are not separated. So the estimate uses the cancellation in the blocks of `g`. -/
theorem exists_norm_sum_smul_littlewoodPaleyBlock_le (t R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : Lp H ∞ (volume : Measure E)) (b : ℕ → Lp H ∞ (volume : Measure E)),
      (∀ k, littlewoodPaleyBlock H φ k (besselPotential E H t (g : 𝓢'(E, H))) = b k) →
      ∀ (a : ℕ → Lp ℂ 2 (volume : Measure E)) (n : ℕ),
      (∀ k < n, Distribution.IsVanishingOn
        (𝓕 ((a k • b k : Lp H 2 (volume : Measure E)) : 𝓢'(E, H)) : 𝓢'(E, H))
          (closedBall 0 (2 ^ k * R))ᶜ) →
      ‖∑ k ∈ Finset.range n, (a k • b k : Lp H 2 (volume : Measure E))‖ ≤
        C * ‖g‖ * √(∑ k ∈ Finset.range n, (2 ^ (t * k) * ‖a k‖) ^ 2) := by
  obtain ⟨C₀, -, hb₀⟩ :=
    exists_norm_le_of_besselPotential_littlewoodPaleyBlock_eq (H := H) φ t
  obtain ⟨C₁, hC₁, hX⟩ := exists_sum_eLpNorm_heatSemigroup_mul_sq_le (H := H) φ t
  obtain ⟨C₂, hC₂, hY⟩ := exists_norm_inner_sub_heatSemigroup_le (E := E) (H := H) R
  refine ⟨√(2 * C₁ + 2 * C₀ ^ 2 * C₂), by positivity, fun g b hb a n hspec ↦ ?_⟩
  simp only [littlewoodPaleyBlock_besselPotential_comm] at hb
  set w : ℕ → Lp H 2 (volume : Measure E) := fun k ↦ a k • b k
  set W := ∑ k ∈ Finset.range n, w k
  obtain ⟨Y, hY0, hYw, hYn⟩ := hY W
  set v : ℕ → Lp H 2 (volume : Measure E) := fun k ↦
    TauCeti.heatSemigroup (p := 2) ENNReal.ofNat_ne_top ((1 / 4) ^ k) W
  set A : ℕ → ℝ := fun k ↦ 2 ^ (t * k) * ‖a k‖
  set X : ℕ → ℝ := fun k ↦ (2 ^ (t * k))⁻¹ *
    (eLpNorm (fun x ↦ ‖v k x‖ * ‖b k x‖) 2 volume).toReal
  -- Pair each term with `W`, after replacing `W` by its heat average at the scale of the term.
  have hpair (k : ℕ) (hk : k < n) : ‖⟪w k, W⟫_ℂ‖ ≤ A k * (X k + C₀ * ‖g‖ * Y k) := by
    have hYk : ‖w k‖ * Y k ≤ A k * (C₀ * ‖g‖ * Y k) := by
      calc ‖w k‖ * Y k ≤ ‖a k‖ * (C₀ * 2 ^ (t * k) * ‖g‖) * Y k := by
            have := hY0 k
            gcongr
            exact (Lp.norm_smul_le _ _).trans (by gcongr; exact hb₀ k g (b k) (hb k))
        _ = A k * (C₀ * ‖g‖ * Y k) := by ring
    have hXk : ‖a k‖ * (eLpNorm (fun x ↦ ‖v k x‖ * ‖b k x‖) 2 volume).toReal = A k * X k := by
      simp only [A, X]
      field_simp
    calc ‖⟪w k, W⟫_ℂ‖ = ‖⟪w k, v k⟫_ℂ + ⟪w k, W - v k⟫_ℂ‖ := by
          rw [← inner_add_right, add_sub_cancel]
      _ ≤ ‖⟪w k, v k⟫_ℂ‖ + ‖⟪w k, W - v k⟫_ℂ‖ := norm_add_le _ _
      _ ≤ A k * X k + A k * (C₀ * ‖g‖ * Y k) :=
          add_le_add ((norm_inner_smul_le _ _ _).trans_eq hXk)
            ((hYw k _ (hspec k hk)).trans hYk)
      _ = _ := by ring
  have hZ : ∑ k ∈ Finset.range n, (X k + C₀ * ‖g‖ * Y k) ^ 2 ≤
      (2 * C₁ + 2 * C₀ ^ 2 * C₂) * (‖g‖ * ‖W‖) ^ 2 := by
    calc ∑ k ∈ Finset.range n, (X k + C₀ * ‖g‖ * Y k) ^ 2
        ≤ ∑ k ∈ Finset.range n, (2 * X k ^ 2 + 2 * C₀ ^ 2 * ‖g‖ ^ 2 * Y k ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ add_sq_le.trans_eq (by ring)
      _ = 2 * ∑ k ∈ Finset.range n, X k ^ 2 +
            2 * C₀ ^ 2 * ‖g‖ ^ 2 * ∑ k ∈ Finset.range n, Y k ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ 2 * (C₁ * (‖g‖ * ‖W‖) ^ 2) + 2 * C₀ ^ 2 * ‖g‖ ^ 2 * (C₂ * ‖W‖ ^ 2) := by
          gcongr
          exacts [hX g b hb W n, hYn n]
      _ = _ := by ring
  exact norm_sum_le_of_norm_inner_le (by positivity) hpair
    (hZ.trans_eq (by rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring))

end TemperedDistribution
