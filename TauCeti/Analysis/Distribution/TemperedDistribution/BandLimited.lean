/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.Regularization
public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.TemperedDistribution.Bernstein
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.Support
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Band-limited `Lᵖ` functions are smooth

Let `f ∈ Lᵖ(E, F)`, `1 ≤ p ≤ ∞`, on a finite-dimensional real inner product space `E`, and suppose
that the Fourier transform of `f`, as a tempered distribution, is supported in a compact set `K`.
Then `f` agrees almost everywhere with a smooth function of temperate growth.

The representative is explicit. Let `χ` be a Schwartz function equal to one near `K`. The Fourier
multiplier with symbol `χ` fixes `f`, so `f` is almost everywhere the convolution
`TemperedDistribution.schwartzConvolution f (𝓕⁻ χ)` of `f` with the Schwartz function `𝓕⁻ χ`, and
such a convolution is smooth at every point. No regularity or decay of `f` is used, so the theorem
covers bounded functions, such as `x ↦ sin (2πRx)`, whose Fourier transform is not a function.

Bernstein's inequalities, in `TauCeti.Analysis.Distribution.TemperedDistribution.Bernstein`, bound
the distributional derivatives of `f` in `L^∞`. When `K` is the closed ball of radius `R`, they
therefore bound the classical derivatives of the smooth representative `G` at every point:
`‖D^m G‖ ≤ C ^ (m + 1) R ^ (m + n / p) ‖f‖_p`, where `n` is the dimension of `E`.

For `p < ∞`, an `Lᵖ` function whose Fourier transform is carried by the annulus `r ≤ ‖ξ‖ ≤ R` is
an `Lᵖ` limit of Schwartz functions whose Fourier transforms are carried by any strictly larger
annulus `r' ≤ ‖ξ‖ ≤ R'`. Such functions are approximated by applying to Schwartz approximants the
Fourier multiplier with a Schwartz symbol that vanishes off the larger annulus and fixes
everything carried by the smaller one.

## Main results

* `MeasureTheory.MemLp.exists_hasTemperateGrowth_ae_eq_of_dsupport_fourier_subset`,
  `MeasureTheory.MemLp.exists_contDiff_ae_eq_of_dsupport_fourier_subset`: an `Lᵖ` function whose
  Fourier transform has compact support agrees almost everywhere with a smooth function, which
  can be taken of temperate growth.
* `TauCeti.exists_contDiff_ae_eq_and_norm_iteratedFDeriv_le_of_isVanishingOn_fourier`: if the
  Fourier transform vanishes outside the closed ball of radius `R`, the smooth representative
  satisfies Bernstein's inequalities at every point.
* `TauCeti.exists_schwartz_fourierMultiplierCLM_eq_self`: a Schwartz symbol vanishing off an
  annulus whose multiplier fixes the tempered distributions with spectrum in a smaller annulus.
* `TauCeti.exists_seq_schwartz_tendsto_of_isVanishingOn`: Schwartz functions with spectrum in an
  annulus are dense in `Lᵖ`, `p < ∞`, among the functions with spectrum in a smaller annulus.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics 249, Springer,
  2014, Exercise 2.3.11, p. 133.
* B. Braams, `lean-SFIT`, `SFIT/Fourier/Distribution.lean`, uses the same convolution argument
  for bounded complex-valued functions whose Fourier transform is supported in a closed ball.
-/

public section

open Distribution Filter MeasureTheory TemperedDistribution
open scoped ContDiff ENNReal FourierTransform LineDeriv SchwartzMap Topology

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace MeasureTheory.MemLp

variable {f : E → F} {K : Set E}

/-- **Band-limited `Lᵖ` functions are smooth of temperate growth.** If `f ∈ Lᵖ` and its Fourier
transform, as a tempered distribution, is supported in a compact set, then `f` agrees almost
everywhere with a smooth function whose derivatives all grow at most polynomially. -/
theorem exists_hasTemperateGrowth_ae_eq_of_dsupport_fourier_subset (hf : MemLp f p)
    (hK : IsCompact K) (hs : dsupport (𝓕 (hf.toLp f : 𝓢'(E, F)) : 𝓢'(E, F)) ⊆ K) :
    ∃ g : E → F, g.HasTemperateGrowth ∧ f =ᵐ[volume] g := by
  obtain ⟨χ, -, -, hχ⟩ := hK.exists_schwartzMap_cutoff isOpen_univ (Set.subset_univ K)
  have hχK : tsupport (⇑χ - 1) ⊆ Kᶜ :=
    Disjoint.subset_compl_left
      (TauCeti.disjoint_tsupport_iff_eventuallyEq.2 (hχ.mono fun η hη ↦ by simp [hη]))
  have hv := isVanishingOn_compl_dsupport (𝓕 (hf.toLp f : 𝓢'(E, F)) : 𝓢'(E, F))
  refine ⟨_, hasTemperateGrowth_schwartzConvolution (hf.toLp f : 𝓢'(E, F)) (𝓕⁻ χ),
    hf.coeFn_toLp.symm.trans ?_⟩
  rw [Lp.schwartzConvolution_toTemperedDistribution_eq_convolution, SchwartzMap.fourierInv_coe]
  exact ae_eq_fourierInv_convolution_of_isVanishingOn hv (hχK.trans (Set.compl_subset_compl.2 hs))

/-- **Band-limited `Lᵖ` functions are smooth.** If `f ∈ Lᵖ` and its Fourier transform, as a tempered
distribution, is supported in a compact set, then `f` agrees almost everywhere with a smooth
function. -/
theorem exists_contDiff_ae_eq_of_dsupport_fourier_subset (hf : MemLp f p) (hK : IsCompact K)
    (hs : dsupport (𝓕 (hf.toLp f : 𝓢'(E, F)) : 𝓢'(E, F)) ⊆ K) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ f =ᵐ[volume] g :=
  (hf.exists_hasTemperateGrowth_ae_eq_of_dsupport_fourier_subset hK hs).imp fun _ hg ↦
    ⟨hg.1.1, hg.2⟩

end MeasureTheory.MemLp

namespace TauCeti

/-- **Bernstein's inequalities at every point.** For `1 ≤ p ≤ ∞` there is a constant `C`, depending
only on `E` and `p`, with the following property. Let `f ∈ Lᵖ`, with values in any complex Banach
space `F`, have Fourier transform vanishing outside the closed ball of radius `R > 0`. Then `f`
agrees almost everywhere with a smooth function `G` such that for every order `m`

`‖D^m G‖_∞ ≤ C ^ (m + 1) R ^ (m + n / p) ‖f‖_p`,

where `n` is the dimension of `E` and `n / ∞ = 0`. -/
theorem exists_contDiff_ae_eq_and_norm_iteratedFDeriv_le_of_isVanishingOn_fourier
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
      {R : ℝ}, 0 < R → ∀ f : Lp F p (volume : Measure E),
      IsVanishingOn (𝓕 (f : 𝓢'(E, F)) : 𝓢'(E, F)) (Metric.closedBall 0 R)ᶜ →
      ∃ G : E → F, f =ᵐ[volume] G ∧ ContDiff ℝ ∞ G ∧ ∀ (m : ℕ) (x : E),
        ‖iteratedFDeriv ℝ m G x‖ ≤
          C ^ (m + 1) * R ^ ((m : ℝ) + Module.finrank ℝ E / p.toReal) * ‖f‖ := by
  obtain ⟨C, hC, hB⟩ :=
    exists_iteratedLineDerivOp_eq_and_norm_le_of_isVanishingOn_fourier (E := E) (le_top (a := p))
  refine ⟨C, hC, fun {F} _ _ _ {R} hR f hf ↦ ?_⟩
  obtain ⟨G, hG, hfG⟩ := (Lp.memLp f).exists_contDiff_ae_eq_of_dsupport_fourier_subset
    (isCompact_closedBall (0 : E) R) (by
      rw [Lp.toLp_coeFn]
      exact hf.dsupport_subset Metric.isClosed_closedBall)
  refine ⟨G, hfG, hG, fun m x ↦ ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_⟩
  -- The distributional derivative of `f` along `v` is the `L^∞` function `g`, and it is also the
  -- classical derivative of `G`, which is continuous.
  obtain ⟨g, hg, hgn⟩ := hB m v hR f hf
  have hGm : ContDiff ℝ m G := hG.of_le (by exact_mod_cast le_top)
  have hgG : g =ᵐ[volume] fun y ↦ iteratedFDeriv ℝ m G y v := by
    have h₁ := hasWeakIteratedLineDerivOn_of_iteratedLineDerivOp_toTemperedDistribution_eq hg
    have h₂ := hGm.contDiffOn.hasWeakIteratedLineDerivOn_iteratedFDeriv (Ω := ⊤)
      (μ := (volume : Measure E)) v
    simpa using h₁.ae_eq (h₂.congr_ae (ae_restrict_of_ae hfG.symm))
  have hcont : Continuous fun y ↦ iteratedFDeriv ℝ m G y v :=
    (hGm.continuous_iteratedFDeriv le_rfl).eval_const v
  refine (Lp.norm_le_norm_top_of_ae_eq_of_continuousAt hgG hcont.continuousAt).trans
    (hgn.trans_eq ?_)
  rw [ENNReal.toReal_top, inv_zero, sub_zero, ← div_eq_mul_inv]
  ring

/-! ### Approximation by spectrally localized Schwartz functions -/

open Metric in
omit [CompleteSpace F] in
/-- **A Schwartz cutoff to an annulus.** For `r' < r` and `R < R'` there is a Schwartz symbol `σ`
vanishing outside the ball of radius `R'` and on the ball of radius `r'`, whose Fourier multiplier
fixes every tempered distribution with Fourier transform vanishing outside the ball of radius `R`
and on the ball of radius `r`. For `r ≤ 0` the conditions on the inner balls are empty. -/
theorem exists_schwartz_fourierMultiplierCLM_eq_self {r r' R R' : ℝ} (hr : r' < r) (hR : R < R') :
    ∃ σ : 𝓢(E, ℂ), (∀ ξ ∈ (closedBall (0 : E) R')ᶜ, σ ξ = 0) ∧ (∀ ξ ∈ ball (0 : E) r', σ ξ = 0) ∧
      ∀ u : 𝓢'(E, F), IsVanishingOn (𝓕 u : 𝓢'(E, F)) (closedBall 0 R)ᶜ →
        IsVanishingOn (𝓕 u : 𝓢'(E, F)) (ball 0 r) → fourierMultiplierCLM F σ u = u := by
  -- `σ = χ₁ (1 - χ₂)`, with `χ₁ = 1` near the ball of radius `R` and supported in that of radius
  -- `R'`, and `χ₂ = 1` near the ball of radius `r'` and supported in that of radius `r`.
  obtain ⟨χ₁, -, hχ₁U, hχ₁⟩ := (isCompact_closedBall (0 : E) R).exists_schwartzMap_cutoff
    isOpen_ball (closedBall_subset_ball hR)
  obtain ⟨χ₂, -, hχ₂U, hχ₂⟩ := (isCompact_closedBall (0 : E) r').exists_schwartzMap_cutoff
    isOpen_ball (closedBall_subset_ball hr)
  have hg : (fun ξ ↦ 1 - χ₂ ξ).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const 1).sub χ₂.hasTemperateGrowth
  have hσ (ξ : E) : SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ 1 - χ₂ ξ) χ₁ ξ = χ₁ ξ * (1 - χ₂ ξ) := by
    rw [SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul, mul_comm]
  refine ⟨SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ 1 - χ₂ ξ) χ₁, fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_,
    fun u hu hu' ↦ ?_⟩
  · rw [hσ, image_eq_zero_of_notMem_tsupport fun h ↦ hξ (ball_subset_closedBall (hχ₁U h)),
      zero_mul]
  · rw [hσ, hχ₂.self_of_nhdsSet ξ (ball_subset_closedBall hξ), sub_self, mul_zero]
  · have hmul : ⇑(SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ 1 - χ₂ ξ) χ₁) =
        (χ₁ : E → ℂ) * fun ξ ↦ 1 - χ₂ ξ := funext hσ
    have h₁ : tsupport (⇑χ₁ - 1) ⊆ (closedBall 0 R)ᶜ := fun ξ hξ hξR ↦
      notMem_tsupport_iff_eventuallyEq.2
        ((eventually_nhdsSet_iff_forall.1 hχ₁ ξ hξR).mono fun η hη ↦ by simp [hη]) hξ
    have h₂ : (fun ξ ↦ 1 - χ₂ ξ) - 1 = -⇑χ₂ := by
      ext ξ
      simp
    rw [hmul, ← fourierMultiplierCLM_fourierMultiplierCLM_apply χ₁.hasTemperateGrowth hg,
      fourierMultiplierCLM_eq_self_of_isVanishingOn hu χ₁.hasTemperateGrowth h₁]
    exact fourierMultiplierCLM_eq_self_of_isVanishingOn hu' hg (by rwa [h₂, tsupport_neg])

open Metric in
/-- **Spectrally localized Schwartz functions are dense among spectrally localized functions.** For
`p < ∞`, `r' < r` and `R < R'`, a function in `Lᵖ` whose Fourier transform vanishes outside the ball
of radius `R` and on the ball of radius `r` is a limit in `Lᵖ` of Schwartz functions whose Fourier
transforms vanish outside the ball of radius `R'` and on the ball of radius `r'`. -/
theorem exists_seq_schwartz_tendsto_of_isVanishingOn (hp_top : p ≠ ⊤) {r r' R R' : ℝ}
    (hr : r' < r) (hR : R < R') {h : Lp F p (volume : Measure E)}
    (hhR : IsVanishingOn (𝓕 (h : 𝓢'(E, F)) : 𝓢'(E, F)) (closedBall 0 R)ᶜ)
    (hhr : IsVanishingOn (𝓕 (h : 𝓢'(E, F)) : 𝓢'(E, F)) (ball 0 r)) :
    ∃ k : ℕ → 𝓢(E, F),
      (∀ n, IsVanishingOn (𝓕 (k n : 𝓢'(E, F)) : 𝓢'(E, F)) (closedBall 0 R')ᶜ) ∧
      (∀ n, IsVanishingOn (𝓕 (k n : 𝓢'(E, F)) : 𝓢'(E, F)) (ball 0 r')) ∧
      Tendsto (fun n ↦ (k n).toLp p (volume : Measure E)) atTop (𝓝 h) := by
  obtain ⟨σ, hσR, hσr, hσ⟩ := exists_schwartz_fourierMultiplierCLM_eq_self (E := E) (F := F) hr hR
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.1
    ((SchwartzMap.denseRange_toLpCLM (F := F) (μ := (volume : Measure E)) hp_top).closure_range ▸
      Set.mem_univ h)
  choose η hη using hv
  have hcoe (n : ℕ) : ((SchwartzMap.fourierMultiplierCLM F σ (η n) : 𝓢(E, F)) : 𝓢'(E, F)) =
      fourierMultiplierCLM F σ (η n : 𝓢'(E, F)) :=
    (fourierMultiplierCLM_toTemperedDistributionCLM_eq σ.hasTemperateGrowth (η n)).symm
  refine ⟨fun n ↦ SchwartzMap.fourierMultiplierCLM F σ (η n), fun n ↦ ?_, fun n ↦ ?_, ?_⟩
  · rw [hcoe]
    exact isVanishingOn_fourier_fourierMultiplierCLM hσR _
  · rw [hcoe]
    exact isVanishingOn_fourier_fourierMultiplierCLM hσr _
  -- `σ(D) ηₙ - h = σ(D) (ηₙ - h)`, and `σ(D)` is bounded on `Lᵖ`.
  rw [tendsto_iff_norm_sub_tendsto_zero] at hlim ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa using hlim.const_mul (∫ x, ‖𝓕⁻ (σ : E → ℂ) x‖))
  obtain ⟨g, hg, hgn⟩ := exists_fourierMultiplierCLM_eq_and_norm_le σ (v n - h)
  refine (congrArg norm (Lp.toTemperedDistribution_injective ?_)).trans_le hgn
  dsimp only
  rw [← hg, Lp.toTemperedDistribution_sub, Lp.toTemperedDistribution_sub, map_sub, hσ _ hhR hhr,
    Lp.toTemperedDistribution_toLp_eq, hcoe, ← hη n, SchwartzMap.toLpCLM_apply,
    Lp.toTemperedDistribution_toLp_eq]

end TauCeti
