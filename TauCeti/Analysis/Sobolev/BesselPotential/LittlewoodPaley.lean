/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.Support
public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.DyadicSymbol
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.LittlewoodPaley.Synthesis
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Sobolev.BesselPotential.Besov
import TauCeti.Analysis.Sobolev.BesselPotential.Distribution
import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import TauCeti.MeasureTheory.Function.Lp.SequenceValued
import TauCeti.MeasureTheory.Function.Lp.SquareFunction

/-!
# The Littlewood–Paley characterization of `H^{s,p}`

Let `φ` be a smooth bump function on a finite-dimensional real inner product space `E`, let `Δⱼ`,
`j ≥ 0`, be the Littlewood–Paley blocks built from it, acting on tempered distributions with values
in a complex Hilbert space `H`, and let `1 < p < ∞`. This file characterizes Mathlib's
Bessel-potential space `H^{s,p}(E, H)`, for every real `s`, among all tempered distributions: `u`
lies in `H^{s,p}` exactly when its blocks `Δⱼ u` are `Lᵖ` functions with

`‖(∑ⱼ 2^{2js} ‖Δⱼ u‖²)^{1/2}‖_p < ∞`,

and this quantity is equivalent to the norm `‖J^s u‖_p`, where `J^s` is the Bessel potential. At
`s = 0` a tempered distribution is an `Lᵖ` function exactly when its square function is in `Lᵖ`. So
`H^{s,p}` is the Triebel–Lizorkin space `F^s_{p,2}`.

The two-sided estimate of `‖J^s f‖_p` for Schwartz functions `f` is in
`TauCeti.Analysis.Fourier.LittlewoodPaley.BesselPotential`, and the case `s = 0` for `f ∈ Lᵖ` is in
`TauCeti.Analysis.Fourier.LittlewoodPaley.LpSquareFunction`. Here nothing is assumed about `u`
beyond its blocks.

## The argument

* **From `H^{s,p}` to the square function.** The blocks are continuous from `H^{s,p}` to `Lᵖ`, so
  the bound for finitely many blocks passes from the Schwartz functions, which are dense in
  `H^{s,p}`, to all of `H^{s,p}`; the full square function is the increasing limit of the truncated
  ones.
* **From the square function to `H^{s,p}`.** This holds more generally for series `∑ⱼ hⱼ` of `Lᵖ`
  functions with spectra in dyadic annuli. For finitely many `L²` pieces the bound
  `‖J^s ∑_{j ∈ t} hⱼ‖_p ≤ C ‖(∑_{j ∈ t} 2^{2js} ‖hⱼ‖²)^{1/2}‖_p` is
  `TauCeti.exists_besselPotential_sum_eq_and_eLpNorm_le_of_annulus`. It extends to `Lᵖ` pieces by
  approximating each `hⱼ` in `Lᵖ` by Schwartz functions localized to a slightly larger annulus.
  If the full square function is in `Lᵖ`, its tails tend to zero in `Lᵖ` by dominated convergence,
  so `∑ⱼ J^s hⱼ` converges in `Lᵖ`. The blocks of `u` are such pieces, with sum `u`.

## Main results

* `BesselPotentialSpace.exists_hasSum_toDistr_and_eNorm_le_of_annulus`: a series of `Lᵖ` functions
  with spectra in dyadic annuli and weighted square function in `Lᵖ` converges to an element of
  `H^{s,p}`, with a bound on its norm.
* `BesselPotentialSpace.exists_littlewoodPaleyBlock_eq_and_eLpNorm_le` and
  `BesselPotentialSpace.exists_toDistr_eq_and_eNorm_le_of_littlewoodPaleyBlock_eq`: the two
  estimates between the `H^{s,p}` norm and the norm of the square function.
* `TemperedDistribution.memSobolev_iff_exists_littlewoodPaleyBlock_eq`: the characterization of
  `H^{s,p}`, and `TemperedDistribution.memSobolev_iff_eLpNorm_tsum_lt_top`, the same for blocks
  already known to be `Lᵖ` functions.
* `TemperedDistribution.exists_eq_and_eNorm_le_of_littlewoodPaleyBlock_eq`: a tempered distribution
  with square function in `Lᵖ` is an `Lᵖ` function.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics 249,
  Springer, 2014, Theorem 6.1.2.
* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics 250,
  Springer, 2014, Theorem 1.3.6.
* H. Triebel, *Theory of Function Spaces*, Birkhäuser, 1983, Chapter 2 (the spaces `F^s_{p,q}`).
-/

public section

open MeasureTheory Filter Topology Metric Distribution TemperedDistribution
open scoped ENNReal NNReal SchwartzMap FourierTransform BesselPotentialSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace TauCeti

/-! ### Square functions of sequences in `Lᵖ` -/

omit [CompleteSpace H] in
/-- The `Lᵖ` norm of a weighted square function of finitely many terms is the norm of the
`ℓ²`-valued function with these terms as coordinates. -/
private theorem eLpNorm_sum_sq_eq_eNorm_lpPi {G : Type*} [TopologicalSpace G] [AddCommMonoid G]
    [Module ℂ G] (T : ℕ → G →L[ℂ] Lp H p (volume : Measure E)) (s : ℝ) (t : Finset ℕ) (u : G) :
    eLpNorm (fun x ↦ (∑ j ∈ t, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) * ‖T j u x‖ₑ) ^ 2) ^
      (2⁻¹ : ℝ)) p volume =
      ‖Lp.lpPi 2 t (fun j ↦ ((((2 : ℝ) ^ j) ^ s : ℝ) : ℂ) • T j) u‖ₑ := by
  set T' : ℕ → G →L[ℂ] Lp H p (volume : Measure E) :=
    fun j ↦ ((((2 : ℝ) ^ j) ^ s : ℝ) : ℂ) • T j
  rw [Lp.eNorm_def, ← eLpNorm_eNorm _ (Lp.aestronglyMeasurable _)]
  refine eLpNorm_congr_ae ?_
  have hT' (j : ℕ) : ∀ᵐ x ∂(volume : Measure E),
      ‖T' j u x‖ₑ = ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) * ‖T j u x‖ₑ := by
    filter_upwards [Lp.coeFn_smul ((((2 : ℝ) ^ j) ^ s : ℝ) : ℂ) (T j u)] with x hx
    rw [smul_apply, hx, Pi.smul_apply, eNorm_smul, Complex.eNorm_of_nonneg (by positivity)]
  filter_upwards [Lp.coeFn_lpPi 2 t T' u, ae_all_iff.2 hT'] with x hx hx'
  simp only [hx, lp.enorm_sum_single, hx']

omit [CompleteSpace H] in
/-- The `Lᵖ` norm of a weighted square function of finitely many terms depends continuously on the
terms. -/
private theorem continuous_eLpNorm_sum_sq (s : ℝ) (t : Finset ℕ) :
    Continuous fun h : ℕ → Lp H p (volume : Measure E) ↦ eLpNorm (fun x ↦
      (∑ j ∈ t, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) * ‖h j x‖ₑ) ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
  refine (continuous_eNorm.comp (ContinuousLinearMap.continuous _)).congr fun h ↦
    (eLpNorm_sum_sq_eq_eNorm_lpPi
      (fun j ↦ ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ℕ ↦ Lp H p (volume : Measure E)) j)
      s t h).symm

omit [InnerProductSpace ℂ H] [CompleteSpace H] [Fact (1 ≤ p)] in
/-- A truncated weighted square function has at most the `Lᵖ` norm of the full one. -/
private theorem eLpNorm_sum_sq_le_eLpNorm_tsum_sq (s : ℝ) (t : Finset ℕ)
    (h : ℕ → Lp H p (volume : Measure E)) :
    eLpNorm (fun x ↦ (∑ j ∈ t, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) * ‖h j x‖ₑ) ^ 2) ^
      (2⁻¹ : ℝ)) p volume ≤
      eLpNorm (fun x ↦ (∑' j, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) * ‖h j x‖ₑ) ^ 2) ^
        (2⁻¹ : ℝ)) p volume := by
  refine eLpNorm_mono_eNorm ((Finset.aemeasurable_fun_sum t fun j _ ↦
    ((Lp.aestronglyMeasurable _).eNorm.const_mul _).pow_const 2).pow_const _).aestronglyMeasurable
      fun x ↦ ?_
  simp only [eNorm_eq_self]
  exact ENNReal.rpow_le_rpow (sum_le_tsum _) (by norm_num)

/-- **The tails of a square function in `Lᵖ` tend to zero in `Lᵖ`**, `p < ∞`, by dominated
convergence. -/
private theorem tendsto_eLpNorm_tsum_nat_add {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq_top : q ≠ ∞) {a : ℕ → α → ℝ≥0∞} (ha : ∀ j, AEMeasurable (a j) μ)
    (hfin : eLpNorm (fun x ↦ (∑' j, a j x) ^ (2⁻¹ : ℝ)) q μ < ∞) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦ (∑' j, a (j + n) x) ^ (2⁻¹ : ℝ)) q μ) atTop (𝓝 0) := by
  have hq : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hmeas (n : ℕ) : AEMeasurable (fun x ↦ (∑' j, a (j + n) x) ^ (2⁻¹ : ℝ)) μ :=
    (AEMeasurable.tsum fun j ↦ ha (j + n)).pow_const _
  have hm0 : AEMeasurable (fun x ↦ (∑' j, a j x) ^ (2⁻¹ : ℝ)) μ := hmeas 0
  simp_rw [fun n ↦ eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top (hmeas n).aestronglyMeasurable,
    eNorm_eq_self]
  have hint : ∫⁻ x, ((∑' j, a j x) ^ (2⁻¹ : ℝ)) ^ q.toReal ∂μ ≠ ∞ := by
    have h := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq0 hq_top
      hm0.aestronglyMeasurable).1 hfin
    simpa only [eNorm_eq_self] using h.ne
  have hlim : Tendsto (fun n ↦ ∫⁻ x, ((∑' j, a (j + n) x) ^ (2⁻¹ : ℝ)) ^ q.toReal ∂μ) atTop
      (𝓝 (∫⁻ _, 0 ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence' _ (fun n ↦ (hmeas n).pow_const _)
      (fun n ↦ .of_forall fun x ↦ ?_) hint ?_
    · refine ENNReal.rpow_le_rpow (ENNReal.rpow_le_rpow ?_ (by norm_num)) hq.le
      exact tsum_comp_le_tsum_of_injective (add_left_injective n) fun j ↦ a j x
    · filter_upwards [ae_lt_top' (hm0.pow_const _) hint] with x hx
      have hx' : ∑' j, a j x ≠ ∞ := fun h ↦ by
        simp [h, ENNReal.top_rpow_of_pos, hq] at hx
      have h := ((ENNReal.continuous_rpow_const (y := (2⁻¹ : ℝ))).tendsto 0).comp
        (ENNReal.tendsto_sum_nat_add (fun j ↦ a j x) hx')
      have h' := ((ENNReal.continuous_rpow_const (y := q.toReal)).tendsto _).comp h
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos, hq] using h'
  rw [lintegral_zero] at hlim
  have h := ((ENNReal.continuous_rpow_const (y := 1 / q.toReal)).tendsto 0).comp hlim
  simpa [Function.comp_def, ENNReal.zero_rpow_of_pos, hq] using h

/-! ### Approximation of spectrally localized functions -/

omit [CompleteSpace H] in
/-- The low-pass truncation at the scale `R (|b| + 1)` of the bump function with radii `1` and `2`
fixes the tempered distributions with Fourier transform vanishing outside the ball of radius
`R b`. -/
private theorem fourierMultiplierCLM_lowPassSchwartz_eq_self {φ : ContDiffBump (0 : E)}
    (hφ : φ.rIn = 1) {R b : ℝ} (hR : 0 < R) (hR' : 0 < R * (|b| + 1)) {u : 𝓢'(E, H)}
    (hu : IsVanishingOn (𝓕 u : 𝓢'(E, H)) (closedBall 0 (R * b))ᶜ) :
    fourierMultiplierCLM H (φ.lowPassSchwartz hR'.ne') u = u := by
  refine fourierMultiplierCLM_eq_self_of_isVanishingOn hu (SchwartzMap.hasTemperateGrowth _)
    ((φ.tsupport_lowPassSchwartz_sub_one_subset_compl_ball hR').trans
      (Set.compl_subset_compl.2 (closedBall_subset_ball ?_)))
  rw [hφ, mul_one]
  gcongr
  linarith [le_abs_self b]

omit [CompleteSpace H] in
/-- **A Schwartz cutoff to a dyadic annulus.** For `0 < a` and `b` real there is a Schwartz symbol
`σ` which vanishes outside the ball of radius `2^j (2 (|b| + 1))` and, for `j ≥ 1`, on the ball of
radius `2^j a / 4`, whose multiplier fixes the tempered distributions with Fourier transform
vanishing outside the ball of radius `2^j b` and, for `j ≥ 1`, on the ball of radius `2^j a`. -/
private theorem exists_schwartz_fourierMultiplierCLM_eq_self {a : ℝ} (ha : 0 < a) (b : ℝ) (j : ℕ) :
    ∃ σ : 𝓢(E, ℂ), (∀ ξ ∈ (closedBall (0 : E) (2 ^ j * (2 * (|b| + 1))))ᶜ, σ ξ = 0) ∧
      (0 < j → ∀ ξ ∈ ball (0 : E) (2 ^ j * (a / 4)), σ ξ = 0) ∧
      ∀ u : 𝓢'(E, H), IsVanishingOn (𝓕 u : 𝓢'(E, H)) (closedBall 0 (2 ^ j * b))ᶜ →
        (0 < j → IsVanishingOn (𝓕 u : 𝓢'(E, H)) (ball 0 (2 ^ j * a))) →
          fourierMultiplierCLM H σ u = u := by
  let φ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have hR₁ : (0 : ℝ) < 2 ^ j * (|b| + 1) := by positivity
  have hR₂ : (0 : ℝ) < 2 ^ j * (a / 4) := by positivity
  set σ₁ := φ.lowPassSchwartz hR₁.ne'
  set σ₂ := φ.lowPassSchwartz hR₂.ne'
  have hσ₁ (ξ : E) (hξ : ξ ∈ (closedBall (0 : E) (2 ^ j * (2 * (|b| + 1))))ᶜ) : σ₁ ξ = 0 := by
    by_contra h
    refine hξ (closedBall_subset_closedBall (le_of_eq ?_)
      (φ.support_lowPassSchwartz_subset hR₁.ne' h))
    rw [abs_of_pos hR₁]
    ring
  rcases Nat.eq_zero_or_pos j with hj | hj
  · exact ⟨σ₁, hσ₁, fun h ↦ absurd hj h.ne', fun u hu _ ↦
      fourierMultiplierCLM_lowPassSchwartz_eq_self rfl h2 hR₁ hu⟩
  have hg : (fun ξ ↦ 1 - σ₂ ξ).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const 1).sub σ₂.hasTemperateGrowth
  refine ⟨SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ 1 - σ₂ ξ) σ₁, fun ξ hξ ↦ ?_, fun _ ξ hξ ↦ ?_,
    fun u hu hu' ↦ ?_⟩
  · rw [SchwartzMap.smulLeftCLM_apply_apply hg, hσ₁ ξ hξ, smul_zero]
  · have h1 : σ₂ ξ = 1 := by
      rw [φ.lowPassSchwartz_apply, φ.one_of_mem_closedBall, Complex.ofReal_one]
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR₂.le,
        inv_mul_le_iff₀ hR₂]
      exact (mem_ball_zero_iff.1 hξ).le.trans_eq (mul_one _).symm
    rw [SchwartzMap.smulLeftCLM_apply_apply hg, h1, sub_self, zero_smul]
  · have hmul : ⇑(SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ 1 - σ₂ ξ) σ₁) =
        (σ₁ : E → ℂ) * fun ξ ↦ 1 - σ₂ ξ := by
      ext ξ
      rw [SchwartzMap.smulLeftCLM_apply_apply hg, Pi.mul_apply, smul_eq_mul, mul_comm]
    rw [hmul, ← fourierMultiplierCLM_fourierMultiplierCLM_apply σ₁.hasTemperateGrowth hg,
      fourierMultiplierCLM_lowPassSchwartz_eq_self rfl h2 hR₁ hu]
    refine fourierMultiplierCLM_eq_self_of_isVanishingOn (hu' hj) hg ?_
    have hsub : (fun ξ ↦ 1 - σ₂ ξ) - 1 = -⇑σ₂ := by
      ext ξ
      simp
    rw [hsub, tsupport, Function.support_neg]
    refine (closure_minimal (φ.support_lowPassSchwartz_subset hR₂.ne') isClosed_closedBall).trans
      (closedBall_subset_ball ?_)
    change |2 ^ j * (a / 4)| * 2 < 2 ^ j * a
    rw [abs_of_pos hR₂]
    nlinarith [mul_pos h2 ha]

/-- **Spectrally localized Schwartz functions are dense among spectrally localized functions.** A
function in `Lᵖ`, `p < ∞`, whose Fourier transform is carried by a dyadic annulus is a limit in `Lᵖ`
of Schwartz functions with Fourier transforms carried by a slightly larger annulus. -/
private theorem exists_seq_schwartz_tendsto_of_isVanishingOn (hp_top : p ≠ ∞) {a : ℝ} (ha : 0 < a)
    (b : ℝ) (j : ℕ) {h : Lp H p (volume : Measure E)}
    (hb : IsVanishingOn (𝓕 (h : 𝓢'(E, H)) : 𝓢'(E, H)) (closedBall 0 (2 ^ j * b))ᶜ)
    (ha' : 0 < j → IsVanishingOn (𝓕 (h : 𝓢'(E, H)) : 𝓢'(E, H)) (ball 0 (2 ^ j * a))) :
    ∃ k : ℕ → 𝓢(E, H),
      (∀ n, IsVanishingOn (𝓕 (k n : 𝓢'(E, H)) : 𝓢'(E, H))
        (closedBall 0 (2 ^ j * (2 * (|b| + 1))))ᶜ) ∧
      (∀ n, 0 < j → IsVanishingOn (𝓕 (k n : 𝓢'(E, H)) : 𝓢'(E, H)) (ball 0 (2 ^ j * (a / 4)))) ∧
      Tendsto (fun n ↦ (k n).toLp p (volume : Measure E)) atTop (𝓝 h) := by
  obtain ⟨σ, hσb, hσa, hσ⟩ :=
    exists_schwartz_fourierMultiplierCLM_eq_self (E := E) (H := H) ha b j
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.1
    ((SchwartzMap.denseRange_toLpCLM (F := H) (μ := (volume : Measure E)) hp_top).closure_range ▸
      Set.mem_univ h)
  choose η hη using hv
  have hcoe (n : ℕ) : ((SchwartzMap.fourierMultiplierCLM H σ (η n) : 𝓢(E, H)) : 𝓢'(E, H)) =
      fourierMultiplierCLM H σ (η n : 𝓢'(E, H)) :=
    (fourierMultiplierCLM_toTemperedDistributionCLM_eq σ.hasTemperateGrowth (η n)).symm
  refine ⟨fun n ↦ SchwartzMap.fourierMultiplierCLM H σ (η n), fun n ↦ ?_, fun n hj ↦ ?_, ?_⟩
  · rw [hcoe]
    exact isVanishingOn_fourier_fourierMultiplierCLM hσb _
  · rw [hcoe]
    exact isVanishingOn_fourier_fourierMultiplierCLM (hσa hj) _
  -- `σ(D) ηₙ - h = σ(D) (ηₙ - h)`, and `σ(D)` is bounded on `Lᵖ`.
  rw [tendsto_iff_norm_sub_tendsto_zero] at hlim ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa using hlim.const_mul (∫ x, ‖𝓕⁻ (σ : E → ℂ) x‖))
  obtain ⟨g, hg, hgn⟩ := exists_fourierMultiplierCLM_eq_and_norm_le σ (v n - h)
  refine (congrArg norm (Lp.toTemperedDistribution_injective ?_)).trans_le hgn
  dsimp only
  rw [← hg, Lp.toTemperedDistribution_sub, Lp.toTemperedDistribution_sub, map_sub, hσ _ hb ha',
    Lp.toTemperedDistribution_toLp_eq, hcoe, ← hη n, SchwartzMap.toLpCLM_apply,
    Lp.toTemperedDistribution_toLp_eq]

/-! ### Series of spectrally localized functions -/

/-- **Bessel potentials are continuous on spectrally localized functions.** If Schwartz functions
`kₙ` tend to `h` in `Lᵖ`, and all have Fourier transform carried by the same dyadic annulus, then
`J^s kₙ` tends to `J^s h` in `Lᵖ`. -/
private theorem tendsto_toLp_fourierMultiplierCLM_of_isVanishingOn (s : ℝ) {a : ℝ} (ha : 0 < a)
    (b : ℝ) (j : ℕ) {h w : Lp H p (volume : Measure E)} {k : ℕ → 𝓢(E, H)}
    (hb : IsVanishingOn (𝓕 (h : 𝓢'(E, H)) : 𝓢'(E, H)) (closedBall 0 (2 ^ j * b))ᶜ)
    (ha' : 0 < j → IsVanishingOn (𝓕 (h : 𝓢'(E, H)) : 𝓢'(E, H)) (ball 0 (2 ^ j * a)))
    (hkb : ∀ n, IsVanishingOn (𝓕 (k n : 𝓢'(E, H)) : 𝓢'(E, H)) (closedBall 0 (2 ^ j * b))ᶜ)
    (hka : ∀ n, 0 < j → IsVanishingOn (𝓕 (k n : 𝓢'(E, H)) : 𝓢'(E, H)) (ball 0 (2 ^ j * a)))
    (hw : besselPotential E H s (h : 𝓢'(E, H)) = w)
    (hk : Tendsto (fun n ↦ (k n).toLp p (volume : Measure E)) atTop (𝓝 h)) :
    Tendsto (fun n ↦ (SchwartzMap.fourierMultiplierCLM H
      (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (k n)).toLp p (volume : Measure E))
      atTop (𝓝 w) := by
  obtain ⟨K, -, hK⟩ := exists_besselPotential_eq_and_norm_le_of_isVanishingOn (E := E) (F := H) s
    ha b
  rw [tendsto_iff_norm_sub_tendsto_zero] at hk ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa using hk.const_mul (K * 2 ^ (s * j)))
  have hsub : 𝓕 (((k n).toLp p (volume : Measure E) - h : Lp H p volume) : 𝓢'(E, H)) =
      𝓕 (k n : 𝓢'(E, H)) - 𝓕 (h : 𝓢'(E, H)) := by
    rw [Lp.toTemperedDistribution_sub, Lp.toTemperedDistribution_toLp_eq,
      FourierTransform.fourier_sub]
  obtain ⟨g, hg, hgn⟩ := hK j ((k n).toLp p (volume : Measure E) - h)
    (hsub ▸ (hkb n).sub hb) fun hj ↦ hsub ▸ (hka n hj).sub (ha' hj)
  refine (congrArg norm (Lp.toTemperedDistribution_injective ?_)).trans_le hgn
  simp only [← hg, Lp.toTemperedDistribution_sub, map_sub, hw, Lp.toTemperedDistribution_toLp_eq,
    besselPotential_toTemperedDistributionCLM_eq]

/-- **The synthesis bound for finitely many `Lᵖ` pieces.** The bound of
`TauCeti.exists_besselPotential_sum_eq_and_eLpNorm_le_of_annulus` for `L²` pieces passes to pieces
in `Lᵖ` by approximation with Schwartz functions. -/
private theorem exists_eNorm_sum_le_of_annulus (s : ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) (hp : 1 < p)
    (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ h w : ℕ → Lp H p (volume : Measure E),
      (∀ j, IsVanishingOn (𝓕 (h j : 𝓢'(E, H)) : 𝓢'(E, H)) (closedBall 0 (2 ^ j * b))ᶜ) →
      (∀ j, 0 < j → IsVanishingOn (𝓕 (h j : 𝓢'(E, H)) : 𝓢'(E, H)) (ball 0 (2 ^ j * a))) →
      (∀ j, besselPotential E H s (h j : 𝓢'(E, H)) = w j) → ∀ t : Finset ℕ,
        ‖∑ j ∈ t, w j‖ₑ ≤ C * eLpNorm (fun x ↦
          (∑ j ∈ t, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) * ‖h j x‖ₑ) ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have ha4 : 0 < a / 4 := by positivity
  obtain ⟨C, hC⟩ := exists_besselPotential_sum_eq_and_eLpNorm_le_of_annulus (V := E) (F := H) s ha4
    (2 * (|b| + 1)) hp hp_top
  refine ⟨C, fun h w hb ha' hw t ↦ ?_⟩
  choose k hkb hka hk using fun j ↦
    exists_seq_schwartz_tendsto_of_isVanishingOn hp_top ha b j (hb j) (ha' j)
  -- The Schwartz functions `J^s kⱼₙ`.
  set W : ℕ → ℕ → 𝓢(E, H) := fun j n ↦ SchwartzMap.fourierMultiplierCLM H
    (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (k j n)
  have hW (j n : ℕ) : (W j n : 𝓢'(E, H)) = besselPotential E H s (k j n : 𝓢'(E, H)) :=
    (besselPotential_toTemperedDistributionCLM_eq _ _).symm
  -- The bound for the Schwartz approximations.
  have hbound (n : ℕ) : ‖∑ j ∈ t, (W j n).toLp p (volume : Measure E)‖ₑ ≤ C * eLpNorm (fun x ↦
      (∑ j ∈ t, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) *
        ‖(k j n).toLp p (volume : Measure E) x‖ₑ) ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
    obtain ⟨g, hg, hgn⟩ := hC (fun j ↦ (k j n).toLp 2) t
      (fun j _ ↦ by simpa only [Lp.toTemperedDistribution_toLp_eq] using hkb j n)
      (fun j _ hj ↦ by simpa only [Lp.toTemperedDistribution_toLp_eq] using hka j n hj)
    have hgW : g =ᵐ[volume] ⇑(∑ j ∈ t, (W j n).toLp p (volume : Measure E)) := by
      refine Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.1 ?_
      simp only [← hg, map_sum, Lp.toTemperedDistribution_sum, Lp.toTemperedDistribution_toLp_eq,
        hW]
    rw [Lp.eNorm_def, ← eLpNorm_congr_ae hgW]
    refine hgn.trans_eq (congrArg _ (eLpNorm_congr_ae ?_))
    filter_upwards [ae_all_iff.2 fun j ↦ ((k j n).coeFn_toLp two_ne_zero volume).trans
      ((k j n).coeFn_toLp hp0 volume).symm] with x hx
    simp only [hx]
  -- `J^s kⱼₙ → wⱼ` in `Lᵖ`, as `hⱼ` and `kⱼₙ` are localized to the same, larger annulus.
  have hWlim (j : ℕ) : Tendsto (fun n ↦ (W j n).toLp p (volume : Measure E)) atTop (𝓝 (w j)) := by
    refine tendsto_toLp_fourierMultiplierCLM_of_isVanishingOn s ha4 (2 * (|b| + 1)) j
      ((hb j).mono (Set.compl_subset_compl.2 (closedBall_subset_closedBall ?_)))
      (fun hj ↦ (ha' j hj).mono (ball_subset_ball ?_)) (hkb j) (hka j) (hw j) (hk j)
    · gcongr
      linarith [le_abs_self b, abs_nonneg b]
    · gcongr
      linarith
  refine le_of_tendsto_of_tendsto' ((continuous_eNorm.tendsto _).comp
    (tendsto_finsetSum t fun j _ ↦ hWlim j)) ?_ hbound
  exact ENNReal.Tendsto.const_mul
    (((continuous_eLpNorm_sum_sq s t).tendsto h).comp (tendsto_pi_nhds.2 hk))
    (Or.inr ENNReal.coe_ne_top)

end TauCeti

namespace BesselPotentialSpace

open TauCeti

/-- **Reconstruction in `H^{s,p}` from pieces with spectra in dyadic annuli.** Let `s` be real,
`a > 0`, `b` real and `1 < p < ∞`. There is a constant `C` with the following property. Let
`hⱼ ∈ Lᵖ` have Fourier transform vanishing outside the closed ball of radius `2^j b` and, for
`j ≥ 1`, on the open ball of radius `2^j a`. If the square function
`(∑ⱼ 2^{2js} ‖hⱼ‖²)^{1/2}` is in `Lᵖ`, then `∑ⱼ hⱼ` converges in the tempered distributions to an
element `v` of `H^{s,p}` with

`‖v‖ ≤ C ‖(∑ⱼ 2^{2js} ‖hⱼ‖²)^{1/2}‖_p`. -/
theorem exists_hasSum_toDistr_and_eNorm_le_of_annulus (s : ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ)
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ h : ℕ → Lp H p (volume : Measure E),
      (∀ j, IsVanishingOn (𝓕 (h j : 𝓢'(E, H)) : 𝓢'(E, H)) (closedBall 0 (2 ^ j * b))ᶜ) →
      (∀ j, 0 < j → IsVanishingOn (𝓕 (h j : 𝓢'(E, H)) : 𝓢'(E, H)) (ball 0 (2 ^ j * a))) →
      eLpNorm (fun x ↦ (∑' j, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) * ‖h j x‖ₑ) ^ 2) ^ (2⁻¹ : ℝ)) p
        volume < ∞ →
      ∃ v : H^{s, p}(E, H), HasSum (fun j ↦ (h j : 𝓢'(E, H))) v.toDistr ∧
        ‖v‖ₑ ≤ C * eLpNorm (fun x ↦
          (∑' j, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) * ‖h j x‖ₑ) ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  obtain ⟨C, hC⟩ := exists_eNorm_sum_le_of_annulus (E := E) (H := H) s ha b hp hp_top
  obtain ⟨K, -, hK⟩ := exists_besselPotential_eq_and_norm_le_of_isVanishingOn (E := E) (F := H) s
    ha b
  refine ⟨C, fun h hb ha' hfin ↦ ?_⟩
  choose w hw _ using fun j ↦ hK j (h j) (hb j) (ha' j)
  set A : ℕ → E → ℝ≥0∞ := fun j x ↦ (ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) * ‖h j x‖ₑ) ^ 2
  have hA (j : ℕ) : AEMeasurable (A j) volume :=
    ((Lp.aestronglyMeasurable _).eNorm.const_mul _).pow_const 2
  -- The sums over finite sets far out are bounded by the tails of the square function.
  have hsum : Summable w := by
    refine summable_iff_vanishing_norm.2 fun ε hε ↦ ?_
    have hT := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞))
      (tendsto_eLpNorm_tsum_nat_add hp0 hp_top hA hfin) (Or.inr ENNReal.coe_ne_top)
    rw [mul_zero] at hT
    obtain ⟨n, hn⟩ := (hT.eventually_lt_const (ENNReal.ofReal_pos.2 hε)).exists
    refine ⟨Finset.range n, fun t ht ↦ ?_⟩
    rw [← ENNReal.ofReal_lt_ofReal_iff hε, ofReal_norm]
    refine (hC h w hb ha' hw t).trans_lt (lt_of_le_of_lt ?_ hn)
    gcongr
    refine eLpNorm_mono_eNorm
      ((Finset.aemeasurable_fun_sum t fun j _ ↦ hA j).pow_const _).aestronglyMeasurable fun x ↦ ?_
    simp only [eNorm_eq_self]
    gcongr
    calc ∑ j ∈ t, A j x = ∑ j ∈ t.image (· - n), A (j + n) x := by
          have hge (j : ℕ) (hj : j ∈ t) : n ≤ j :=
            not_lt.1 fun h ↦ Finset.disjoint_left.1 ht hj (Finset.mem_range.2 h)
          rw [Finset.sum_image fun i hi j hj hij ↦ by
            have := hge i hi; have := hge j hj; grind]
          exact Finset.sum_congr rfl fun j hj ↦ by rw [Nat.sub_add_cancel (hge j hj)]
      _ ≤ ∑' j, A (j + n) x := _root_.sum_le_tsum _
  refine ⟨ofLp s (∑' j, w j), ?_, ?_⟩
  · have hmap := hsum.hasSum.mapL
      (besselPotential E H (-s) ∘L Lp.toTemperedDistributionCLM H (volume : Measure E) p)
    simpa [← hw] using hmap
  · rw [← enorm_toLp_eq, toLp_ofLp]
    refine le_of_tendsto ((continuous_eNorm.tendsto _).comp hsum.hasSum) (.of_forall fun t ↦ ?_)
    exact (hC h w hb ha' hw t).trans (by gcongr; exact eLpNorm_sum_sq_le_eLpNorm_tsum_sq s t h)

/-! ### The Littlewood–Paley blocks -/

variable (φ : ContDiffBump (0 : E))

/-- The block `Δⱼ : H^{s,p} → Lᵖ` as a continuous linear map. -/
private theorem exists_clm_littlewoodPaleyBlock (s : ℝ) (j : ℕ) :
    ∃ B : H^{s, p}(E, H) →L[ℂ] Lp H p (volume : Measure E),
      ∀ u, littlewoodPaleyBlock H φ j u.toDistr = B u :=
  ⟨{ toLinearMap := BesovSpace.blockₗ H φ s p ∞ j ∘ₗ (toBesovSpace φ).toLinearMap
     cont := ((BesovSpace.continuous_block j).comp (toBesovSpace φ).continuous).congr
      fun u ↦ (BesovSpace.blockₗ_apply _ j).symm }, fun u ↦ by
    rw [← toDistr_toBesovSpace (φ := φ) u, ← BesovSpace.coe_block, ← BesovSpace.blockₗ_apply]
    rfl⟩

/-- For a Schwartz function `f` whose block `Δⱼ f` is represented by `g ∈ Lᵖ`, the multiplier with
symbol `2^{js} ψⱼ` applied to `f` has norm `2^{js} ‖g‖` almost everywhere. -/
private theorem ae_eNorm_fourierMultiplierCLM_eq (s : ℝ) (j : ℕ) (f : 𝓢(E, H))
    {g : Lp H p (volume : Measure E)}
    (hg : (g : 𝓢'(E, H)) =
      littlewoodPaleyBlock H φ j (SchwartzMap.toBesselPotentialSpaceCLM s p f).toDistr) :
    ∀ᵐ x ∂(volume : Measure E), ‖SchwartzMap.fourierMultiplierCLM H
      (fun ξ ↦ ((((2 : ℝ) ^ j) ^ s * φ.inhomogeneousLittlewoodPaley j ξ : ℝ) : ℂ)) f x‖ₑ =
        ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) * ‖g x‖ₑ := by
  have hψ := φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j
  have hsym : (fun ξ ↦ ((((2 : ℝ) ^ j) ^ s * φ.inhomogeneousLittlewoodPaley j ξ : ℝ) : ℂ)) =
      ((((2 : ℝ) ^ j) ^ s : ℝ) : ℂ) • fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ) := by
    ext ξ
    simp
  have hg' : g = (SchwartzMap.fourierMultiplierCLM H
      (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) f).toLp p volume := by
    refine Lp.toTemperedDistribution_injective ?_
    dsimp only
    rw [hg, SchwartzMap.toDistr_toBesselPotentialSpaceCLM, littlewoodPaleyBlock_apply,
      fourierMultiplierCLM_toTemperedDistributionCLM_eq hψ, Lp.toTemperedDistribution_toLp_eq]
  rw [hsym, SchwartzMap.fourierMultiplierCLM_smul hψ, hg']
  filter_upwards [SchwartzMap.coeFn_toLp (SchwartzMap.fourierMultiplierCLM H
    (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) f)
      (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' volume] with x hx
  rw [hx, smul_apply, smul_apply, eNorm_smul, Complex.eNorm_of_nonneg (by positivity)]

/-- **The weighted square function of an element of `H^{s,p}`.** Let `φ` be a smooth bump function
on `E` with Littlewood–Paley blocks `Δⱼ`, let `s` be real and `1 < p < ∞`. There is a constant `C`
such that the blocks of every `u ∈ H^{s,p}(E, H)` are functions `gⱼ ∈ Lᵖ` with

`‖(∑ⱼ 2^{2js} ‖gⱼ‖²)^{1/2}‖_p ≤ C ‖u‖`. -/
theorem exists_littlewoodPaleyBlock_eq_and_eLpNorm_le (s : ℝ) (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ u : H^{s, p}(E, H), ∃ g : ℕ → Lp H p (volume : Measure E),
      (∀ j, littlewoodPaleyBlock H φ j u.toDistr = g j) ∧
      eLpNorm (fun x ↦ (∑' j, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) * ‖g j x‖ₑ) ^ 2) ^ (2⁻¹ : ℝ)) p
        volume ≤ C * ‖u‖ₑ := by
  obtain ⟨C, hC⟩ :=
    φ.exists_eLpNorm_tsum_inhomogeneousLittlewoodPaley_le_mul_eLpNorm_fourierMultiplierCLM (F := H)
      s hp hp_top
  choose B hB using exists_clm_littlewoodPaleyBlock (H := H) (p := p) φ s
  refine ⟨C, fun u ↦ ⟨fun j ↦ B j u, fun j ↦ hB j u, ?_⟩⟩
  set A : ℕ → H^{s, p}(E, H) → E → ℝ≥0∞ :=
    fun j u x ↦ (ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) * ‖B j u x‖ₑ) ^ 2
  have hA (j : ℕ) (u : H^{s, p}(E, H)) : AEMeasurable (A j u) volume :=
    ((Lp.aestronglyMeasurable _).eNorm.const_mul _).pow_const 2
  -- The bound for the truncated square functions extends from the Schwartz functions by continuity.
  have hfin (n : ℕ) : eLpNorm (fun x ↦ (∑ j ∈ Finset.range n, A j u x) ^ (2⁻¹ : ℝ)) p volume ≤
      C * ‖u‖ₑ := by
    refine DenseRange.induction_on (SchwartzMap.denseRange_toBesselPotentialSpaceCLM s hp_top) u
      (isClosed_le ?_ ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp continuous_eNorm))
      fun f ↦ ?_
    · simp only [A, eLpNorm_sum_sq_eq_eNorm_lpPi B]
      exact continuous_eNorm.comp (ContinuousLinearMap.continuous _)
    set u := SchwartzMap.toBesselPotentialSpaceCLM s p f
    have hu : ‖u‖ₑ = eLpNorm (SchwartzMap.fourierMultiplierCLM H
        (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) f) p volume := by
      rw [← enorm_toLp_eq, Lp.eNorm_def]
      exact eLpNorm_congr_ae (SchwartzMap.coeFn_toLp_toBesselPotentialSpaceCLM f)
    rw [hu]
    refine le_trans (eLpNorm_mono_eNorm_ae ((Finset.aemeasurable_fun_sum _ fun j _ ↦
      hA j u).pow_const _).aestronglyMeasurable ?_) (hC f)
    filter_upwards [ae_all_iff.2 fun j ↦
      ae_eNorm_fourierMultiplierCLM_eq φ s j f (hB j _).symm] with x hx
    simp only [eNorm_eq_self, hx]
    exact ENNReal.rpow_le_rpow (_root_.sum_le_tsum _) (by norm_num)
  -- The full square function is the increasing limit of the truncated ones.
  have hsup := eLpNorm_tsum_enorm_sq_rpow_eq_iSup (μ := (volume : Measure E)) (p := p)
    (g := fun j x ↦ ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) * ‖B j u x‖ₑ)
    fun j ↦ ((Lp.aestronglyMeasurable _).eNorm.const_mul _).aestronglyMeasurable
  simp only [eNorm_eq_self] at hsup
  exact hsup.trans_le (iSup_le hfin)

/-- **Membership in `H^{s,p}` from the square function.** Let `φ` be a smooth bump function on `E`
with Littlewood–Paley blocks `Δⱼ`, let `s` be real and `1 < p < ∞`. There is a constant `C` such
that every tempered distribution `u` whose blocks are functions `gⱼ ∈ Lᵖ` with
`(∑ⱼ 2^{2js} ‖gⱼ‖²)^{1/2}` in `Lᵖ` lies in `H^{s,p}(E, H)`, with

`‖u‖ ≤ C ‖(∑ⱼ 2^{2js} ‖gⱼ‖²)^{1/2}‖_p`. -/
theorem exists_toDistr_eq_and_eNorm_le_of_littlewoodPaleyBlock_eq (s : ℝ) (hp : 1 < p)
    (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (u : 𝓢'(E, H)) (g : ℕ → Lp H p (volume : Measure E)),
      (∀ j, littlewoodPaleyBlock H φ j u = g j) →
      eLpNorm (fun x ↦ (∑' j, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) * ‖g j x‖ₑ) ^ 2) ^ (2⁻¹ : ℝ)) p
        volume < ∞ →
      ∃ v : H^{s, p}(E, H), v.toDistr = u ∧ ‖v‖ₑ ≤ C * eLpNorm (fun x ↦
        (∑' j, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) * ‖g j x‖ₑ) ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
  obtain ⟨C, hC⟩ := exists_hasSum_toDistr_and_eNorm_le_of_annulus (E := E) (H := H) s
    (half_pos φ.rIn_pos) φ.rOut hp hp_top
  refine ⟨C, fun u g hg hfin ↦ ?_⟩
  -- For `j ≥ 1` the spectrum of `Δⱼ u` avoids the ball of radius `2^(j - 1) φ.rIn`.
  have hball (j : ℕ) (hj : 0 < j) :
      IsVanishingOn (𝓕 (g j : 𝓢'(E, H)) : 𝓢'(E, H)) (ball 0 (2 ^ j * (φ.rIn / 2))) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 hj
    have hr : (2 : ℝ) ^ (n + 1) * (φ.rIn / 2) = 2 ^ n * φ.rIn := by ring
    have hsub : ball (0 : E) (2 ^ (n + 1) * (φ.rIn / 2)) ⊆
        (closedBall 0 (2 ^ (n + 1) * φ.rOut) \ ball 0 (2 ^ n * φ.rIn))ᶜ :=
      fun ξ hξ h ↦ h.2 (hr ▸ hξ)
    exact hg (n + 1) ▸ (isVanishingOn_fourier_littlewoodPaleyBlock_succ φ n u).mono hsub
  obtain ⟨v, hv, hvn⟩ := hC g (fun j ↦ hg j ▸ isVanishingOn_fourier_littlewoodPaleyBlock φ j u)
    hball hfin
  refine ⟨v, hv.unique ?_, hvn⟩
  simpa only [hg] using hasSum_littlewoodPaleyBlock φ u

end BesselPotentialSpace

namespace TemperedDistribution

variable {φ : ContDiffBump (0 : E)} {s : ℝ}

/-- If the Littlewood–Paley blocks `Δⱼ u` of a tempered distribution are the `Lᵖ` functions `gⱼ`,
`1 < p < ∞`, then `u ∈ H^{s,p}` exactly when the square function `(∑ⱼ 2^{2js} ‖gⱼ‖²)^{1/2}` is in
`Lᵖ`. -/
theorem memSobolev_iff_eLpNorm_tsum_lt_top (hp : 1 < p) (hp_top : p ≠ ∞) {u : 𝓢'(E, H)}
    {g : ℕ → Lp H p (volume : Measure E)} (hg : ∀ j, littlewoodPaleyBlock H φ j u = g j) :
    u.MemSobolev s p ↔ eLpNorm (fun x ↦
      (∑' j, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) * ‖g j x‖ₑ) ^ 2) ^ (2⁻¹ : ℝ)) p volume < ∞ := by
  refine ⟨fun hu ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨C, hC⟩ :=
      BesselPotentialSpace.exists_littlewoodPaleyBlock_eq_and_eLpNorm_le (H := H) φ s hp hp_top
    obtain ⟨g', hg', hle⟩ := hC hu.toBesselPotentialSpace
    have hgg' : g' = g := funext fun j ↦ Lp.toTemperedDistribution_injective <|
      (hg' j).symm.trans (by rw [hu.toBesselPotentialSpace_toDistr, hg])
    rw [← hgg']
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top)
  · obtain ⟨C, hC⟩ :=
      BesselPotentialSpace.exists_toDistr_eq_and_eNorm_le_of_littlewoodPaleyBlock_eq (H := H) φ s
        hp hp_top
    obtain ⟨v, rfl, -⟩ := hC u g hg h
    exact v.memSobolev_toDistr

/-- **The Littlewood–Paley characterization of `H^{s,p}`**, `1 < p < ∞`. A tempered distribution `u`
lies in `H^{s,p}` exactly when its Littlewood–Paley blocks `Δⱼ u` are functions `gⱼ ∈ Lᵖ` with
square function `(∑ⱼ 2^{2js} ‖gⱼ‖²)^{1/2}` in `Lᵖ`. -/
theorem memSobolev_iff_exists_littlewoodPaleyBlock_eq (φ : ContDiffBump (0 : E)) (hp : 1 < p)
    (hp_top : p ≠ ∞) {u : 𝓢'(E, H)} :
    u.MemSobolev s p ↔ ∃ g : ℕ → Lp H p (volume : Measure E),
      (∀ j, littlewoodPaleyBlock H φ j u = g j) ∧ eLpNorm (fun x ↦
        (∑' j, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) * ‖g j x‖ₑ) ^ 2) ^ (2⁻¹ : ℝ)) p volume < ∞ := by
  refine ⟨fun hu ↦ ?_, fun ⟨g, hg, h⟩ ↦ (memSobolev_iff_eLpNorm_tsum_lt_top hp hp_top hg).2 h⟩
  have hg := (TauCeti.BesovSpace.coe_block (hu.memBesov φ).toBesovSpace · |>.symm)
  rw [MemBesov.toDistr_toBesovSpace] at hg
  exact ⟨_, hg, (memSobolev_iff_eLpNorm_tsum_lt_top hp hp_top hg).1 hu⟩

/-- **A tempered distribution with square function in `Lᵖ` is an `Lᵖ` function.** Let `1 < p < ∞`.
There is a constant `C` such that if the blocks `Δⱼ u` of a tempered distribution `u` are functions
`gⱼ ∈ Lᵖ` with `(∑ⱼ ‖gⱼ‖²)^{1/2}` in `Lᵖ`, then `u` is a function `f ∈ Lᵖ` with

`‖f‖_p ≤ C ‖(∑ⱼ ‖gⱼ‖²)^{1/2}‖_p`.

For `u` already known to be in `Lᵖ` this is the reverse square function inequality of
`TauCeti.Analysis.Fourier.LittlewoodPaley.LpSquareFunction`. -/
theorem exists_eq_and_eNorm_le_of_littlewoodPaleyBlock_eq (φ : ContDiffBump (0 : E)) (hp : 1 < p)
    (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (u : 𝓢'(E, H)) (g : ℕ → Lp H p (volume : Measure E)),
      (∀ j, littlewoodPaleyBlock H φ j u = g j) →
      eLpNorm (fun x ↦ (∑' j, ‖g j x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume < ∞ →
      ∃ f : Lp H p (volume : Measure E), u = f ∧
        ‖f‖ₑ ≤ C * eLpNorm (fun x ↦ (∑' j, ‖g j x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
  obtain ⟨C, hC⟩ :=
    BesselPotentialSpace.exists_toDistr_eq_and_eNorm_le_of_littlewoodPaleyBlock_eq (H := H) φ 0
      hp hp_top
  refine ⟨C, fun u g hg hfin ↦ ?_⟩
  simp only [Real.rpow_zero, ENNReal.ofReal_one, one_mul] at hC
  obtain ⟨v, rfl, hv⟩ := hC u g hg hfin
  exact ⟨v.toLp, by simp [← v.bessel_toDistr_eq_toLp],
    (BesselPotentialSpace.enorm_toLp_eq v).trans_le hv⟩

end TemperedDistribution
