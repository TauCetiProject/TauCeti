/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Paraproduct.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Conjugation
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.LowPass
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Paraproduct.Estimate
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.PowerSingularity

/-!
# Divergence of the resonant series of a function with non-integrable square

Bony's decomposition (`TauCeti.BesovSpace.lowPass_smul_lowPass`) writes the product
`S_M u · S_M v` of the low-frequency cut-offs `S_M = ∑_{k < M} Δₖ` as the truncations of the two
paraproducts `T_u v`, `T_v u` and of the resonant part

`R(u, v) = ∑_{|j - k| ≤ N} Δⱼ u · Δₖ v`.

For `u ∈ 𝒞^α` and `v ∈ 𝒞^β` the resonant part converges when `α + β > 0`
(`TauCeti.BesovSpace.tendsto_sum_block_smul_sum_resonantCLM`), and the product `u v` is then
defined (`TauCeti.BesovSpace.smulL`). This file shows that the condition `α + β > 0` cannot simply
be dropped: the resonant series can diverge, and the products of the cut-offs with it.

Let `u` be an element of a Besov space `B^s_{∞,q}` whose tempered distribution is a real `Lᵖ`
function `f` with `f²` not locally integrable. Then the products `S_M u · S_M u` do not converge in
the tempered distributions (`TauCeti.BesovSpace.not_tendsto_lowPass_smul_lowPass`): a nonnegative
bump `ψ` with `∫ ψ f² = ∞` has pairings `∫ ψ (S_M u)²` that are unbounded, by Fatou's lemma,
since `S_M u → f` in `Lᵖ` (`TauCeti.BesovSpace.tendsto_lowPass_of_toDistr_eq`) and the cut-offs
of a real function are real. Both paraproducts converge whatever the regularity, since `u` lies in
`𝒞^{s'}` for some `s' < 0`, where the paraproduct estimates hold for every second factor
(`TauCeti.BesovSpace.paraproductNegCLM`, `TauCeti.BesovSpace.paraproductRightNegCLM`). So the
truncated resonant sums `∑_{j < M} Δⱼ u · ∑_{k < M, |k - j| ≤ N} Δₖ u` of Bony's decomposition
diverge as well (`TauCeti.BesovSpace.not_tendsto_sum_block_smul_sum_block`).

The model case is `u = ‖x‖ ^ (-n/2)` cut off outside the unit ball, in dimension `n ≥ 1`. It lies in
`𝒞^{-n/2}` and its square `‖x‖ ^ (-n)` is not locally integrable
(`TauCeti.BesovSpace.exists_memBesov_and_not_locallyIntegrable_mul_self`), so its resonant series
diverges (`TauCeti.BesovSpace.exists_not_tendsto_sum_block_smul_sum_block`). Here the total
regularity is `α + β = -n`. On the line this is `|x| ^ (-1/2) ∈ 𝒞^{-1/2}`, whose square is `|x|⁻¹`.

## Main declarations

* `TauCeti.BesovSpace.not_tendsto_lowPass_smul_lowPass`: the products `S_M u · S_M u` diverge.
* `TauCeti.BesovSpace.not_tendsto_sum_block_smul_sum_block`: the truncated resonant sums diverge.
* `TauCeti.BesovSpace.exists_not_tendsto_sum_block_smul_sum_block`: the resonant series of
  `‖x‖ ^ (-n/2)` cut off outside the unit ball diverges.

## References

* J.-M. Bony, *Calcul symbolique et propagation des singularités pour les équations aux dérivées
  partielles non linéaires*, Ann. Sci. École Norm. Sup. (4) 14 (1981), 209–246.
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.8.
-/

public section

noncomputable section

open MeasureTheory Filter TemperedDistribution
open scoped ENNReal SchwartzMap ComplexConjugate Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace TauCeti.BesovSpace

/-- A function whose square is not locally integrable has an infinite weighted square integral
against some nonnegative smooth compactly supported weight. -/
private theorem exists_lintegral_ofReal_mul_enorm_sq_eq_top {f : E → ℂ}
    (hf : AEStronglyMeasurable f volume) (hsq : ¬LocallyIntegrable (fun x ↦ f x * f x) volume) :
    ∃ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ (∀ x, 0 ≤ ψ x) ∧
      ∫⁻ x, ENNReal.ofReal (ψ x) * ‖f x‖ₑ ^ 2 = ⊤ := by
  obtain ⟨K, hK, hKi⟩ : ∃ K, IsCompact K ∧ ¬IntegrableOn (fun x ↦ f x * f x) K volume := by
    by_contra! h
    exact hsq (locallyIntegrable_iff.2 h)
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_closedBall_lt 0 0
  let b : ContDiffBump (0 : E) := ⟨R, R + 1, hR, by linarith⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, fun x ↦ b.nonneg, eq_top_iff.2 ?_⟩
  have hinf : ∫⁻ x in K, ‖f x * f x‖ₑ = ⊤ := by
    by_contra h
    exact hKi ⟨(hf.mul hf).restrict, lt_top_iff_ne_top.2 h⟩
  calc ⊤ = ∫⁻ x in K, ‖f x * f x‖ₑ := hinf.symm
    _ = ∫⁻ x in K, ENNReal.ofReal (b x) * ‖f x‖ₑ ^ 2 := by
      refine setLIntegral_congr_fun hK.measurableSet fun x hx ↦ ?_
      rw [b.one_of_mem_closedBall (hKR hx), ENNReal.ofReal_one, one_mul, eNorm_mul, sq]
    _ ≤ ∫⁻ x, ENNReal.ofReal (b x) * ‖f x‖ₑ ^ 2 := setLIntegral_le_lintegral _ _

/-- The pairing of the square of an almost everywhere real bounded function `g` with a nonnegative
smooth compactly supported weight `ψ` is the weighted square integral `∫ ψ |g|²`. -/
private theorem enorm_toTemperedDistribution_smul_apply {ψ : E → ℝ}
    (hψd : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) (hψ0 : ∀ x, 0 ≤ ψ x)
    (g : Lp ℂ ∞ (volume : Measure E)) (hg : ∀ᵐ x, conj (g x) = g x) :
    ‖((g • g : Lp ℂ ∞ (volume : Measure E)) : 𝓢'(E, ℂ))
        ((hψc.comp_left Complex.ofReal_zero).toSchwartzMap
          (Complex.ofRealCLM.contDiff.comp hψd))‖ₑ =
      ∫⁻ x, ENNReal.ofReal (ψ x) * ‖g x‖ₑ ^ 2 := by
  set Ψ : 𝓢(E, ℂ) := (hψc.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hψd)
  have hΨ (x : E) : Ψ x = (ψ x : ℂ) := rfl
  have hpt : ∀ᵐ x, Ψ x • (g • g : Lp ℂ ∞ (volume : Measure E)) x =
      ((ψ x * ‖g x‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [hg, Lp.coeFn_lpSMul (r := ∞) g g] with x hx hxs
    rw [hxs, Pi.smul_apply', smul_eq_mul, hΨ, smul_eq_mul, Complex.ofReal_mul]
    congr 1
    rw [← Complex.conj_eq_iff_re.1 hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    push_cast
    ring
  have hint : Integrable (fun x ↦ ψ x * ‖g x‖ ^ 2) volume := by
    refine (Lp.integrable_schwartzMap_smul Ψ (g • g : Lp ℂ ∞ (volume : Measure E))).norm.congr ?_
    filter_upwards [hpt] with x hx
    rw [hx, Complex.norm_real, Real.norm_of_nonneg (by have := hψ0 x; positivity)]
  rw [Lp.toTemperedDistribution_apply, integral_congr_ae hpt, integral_complex_ofReal,
    ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun x ↦ by
      have := hψ0 x; positivity),
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun x ↦ by have := hψ0 x; positivity)]
  refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.ofReal_mul (hψ0 x), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The products of the cut-offs of a function with non-integrable square diverge.** Let
`u ∈ B^s_{∞,q}` have as tempered distribution a real `Lᵖ` function `f` whose square is not locally
integrable. Then the products `S_M u · S_M u` of the low-frequency cut-offs of `u` do not converge
in `𝓢'(E, ℂ)`. -/
theorem not_tendsto_lowPass_smul_lowPass (u : BesovSpace ℂ φ s ∞ q)
    {f : Lp ℂ p (volume : Measure E)} (hf : u.toDistr = f) (hreal : ∀ᵐ x, conj (f x) = f x)
    (hsq : ¬LocallyIntegrable (fun x ↦ f x * f x) volume) (T : 𝓢'(E, ℂ)) :
    ¬Tendsto (fun M ↦ ((u.lowPass M • u.lowPass M : Lp ℂ ∞ (volume : Measure E)) : 𝓢'(E, ℂ)))
      atTop (𝓝 T) := by
  intro hT
  -- A bounded function has a locally integrable square, so `p` is finite.
  have hp : p ≠ ∞ := by
    rintro rfl
    exact hsq (((Lp.memLp f).mul (r := ∞) (Lp.memLp f)).locallyIntegrable le_top)
  obtain ⟨ψ, hψd, hψc, hψ0, hψinf⟩ :=
    exists_lintegral_ofReal_mul_enorm_sq_eq_top (Lp.aestronglyMeasurable f) hsq
  set Ψ : 𝓢(E, ℂ) := (hψc.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hψd)
  -- The pairings with `Ψ` converge, so they are bounded.
  have hev := ((PointwiseConvergenceCLM.evalCLM (.id ℂ) ℂ Ψ).continuous.tendsto T).comp hT
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ hev)
  -- The cut-offs `S_M u` are real, since `u` is.
  set L : ℂ →L⋆[ℂ] ℂ := (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap
  have hL : conjPostcompCLM L u.toDistr = u.toDistr := by
    rw [hf]
    exact (conjPostcompCLM_toTemperedDistribution_eq_self_iff L f).2 hreal
  -- The cut-offs converge to `f` in `Lᵖ`, hence almost everywhere along a subsequence.
  have hae (M : ℕ) : u.lowPass M =ᵐ[volume] (ofLpCLM ℂ φ p f).lowPass M :=
    Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.1 (by
      rw [coe_lowPass, coe_lowPass, hf, toDistr_ofLpCLM])
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp
    (tendsto_lowPass_of_toDistr_eq hp (toDistr_ofLpCLM (φ := φ) f))).exists_seq_tendsto_ae
  -- Fatou's lemma bounds the weighted square integral of `f`, which is infinite.
  have hfatou : ∫⁻ x, ENNReal.ofReal (ψ x) * ‖f x‖ₑ ^ 2 ≤ ENNReal.ofReal C := by
    calc ∫⁻ x, ENNReal.ofReal (ψ x) * ‖f x‖ₑ ^ 2
        = ∫⁻ x, liminf (fun i ↦ ENNReal.ofReal (ψ x) * ‖u.lowPass (ns i) x‖ₑ ^ 2) atTop := by
          refine lintegral_congr_ae ?_
          filter_upwards [hns, ae_all_iff.2 fun i ↦ hae (ns i)] with x hx hx'
          refine (Tendsto.liminf_eq ?_).symm
          simp only [hx']
          exact ENNReal.Tendsto.const_mul
            (((ENNReal.continuous_pow 2).tendsto _).comp ((continuous_eNorm.tendsto _).comp hx))
            (Or.inr ENNReal.ofReal_ne_top)
      _ ≤ liminf (fun i ↦ ∫⁻ x, ENNReal.ofReal (ψ x) * ‖u.lowPass (ns i) x‖ₑ ^ 2) atTop :=
          lintegral_liminf_le' fun i ↦
            (ENNReal.continuous_ofReal.comp hψd.continuous).measurable.aemeasurable.mul
              ((Lp.aestronglyMeasurable _).eNorm.pow_const 2)
      _ ≤ ENNReal.ofReal C := by
          refine liminf_le_of_frequently_le' (.of_forall fun i ↦ ?_)
          rw [← enorm_toTemperedDistribution_smul_apply hψd hψc hψ0 _
            (ae_apply_lowPass_eq hL (ns i)), ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hC _ ⟨ns i, rfl⟩)
  rw [hψinf] at hfatou
  exact ENNReal.ofReal_ne_top (top_le_iff.1 hfatou)

/-- **The resonant series of a function with non-integrable square diverges.** Let
`u ∈ B^s_{∞,q}` have as tempered distribution a real `Lᵖ` function `f` whose square is not locally
integrable, and let the gap `N` satisfy `φ.rOut < 2 ^ N * φ.rIn`. Then the truncated resonant sums
`∑_{j < M} Δⱼ u · ∑_{k < M, |k - j| ≤ N} Δₖ u` of Bony's decomposition of `S_M u · S_M u` do not
converge in `𝓢'(E, ℂ)`. -/
theorem not_tendsto_sum_block_smul_sum_block {N : ℕ}
    (hN : φ.rOut < 2 ^ N * φ.rIn) (u : BesovSpace ℂ φ s ∞ q)
    {f : Lp ℂ p (volume : Measure E)} (hf : u.toDistr = f) (hreal : ∀ᵐ x, conj (f x) = f x)
    (hsq : ¬LocallyIntegrable (fun x ↦ f x * f x) volume) (T : 𝓢'(E, ℂ)) :
    ¬Tendsto (fun M ↦ ((∑ j ∈ Finset.range M, (u.block j •
        ∑ k ∈ (Finset.range M).filter (fun k ↦ k ≤ j + N ∧ j ≤ k + N), u.block k :
          Lp ℂ ∞ (volume : Measure E)) : Lp ℂ ∞ (volume : Measure E)) : 𝓢'(E, ℂ)))
      atTop (𝓝 T) := by
  intro hT
  -- Read `u` in `𝒞^{s'}`, `s' = min s (-1) < 0`, where both paraproducts converge.
  have hs : min s (-1) < 0 := (min_le_right _ _).trans_lt (by norm_num)
  set v := (u.memBesov_toDistr.mono (min_le_left s (-1)) le_top).toBesovSpace
  have h₁ := (hasSum_paraproductNegCLM (r := ∞) (q := ∞) hN hs v v).tendsto_sum_nat
  have h₂ := (hasSum_paraproductRightNegCLM (r := ∞) (q := ∞) hN hs v v).tendsto_sum_nat
  refine not_tendsto_lowPass_smul_lowPass u hf hreal hsq _ ((h₁.add h₂).add hT |>.congr
    fun M ↦ ?_)
  rw [lowPass_smul_lowPass N M u u]
  simp only [v, lowPass_eq_sum, block_eq_of_toDistr_eq (MemBesov.toDistr_toBesovSpace _),
    ← Lp.toTemperedDistributionCLM_apply, map_add, map_sum]

/-- **The resonant series of `‖x‖ ^ (-n/2)` diverges.** In dimension `n ≥ 1`, the function
`‖x‖ ^ (-n/2)` cut off outside the unit ball defines an element `u` of `𝒞^{-n/2}` whose truncated
resonant sums `∑_{j < M} Δⱼ u · ∑_{k < M, |k - j| ≤ N} Δₖ u` do not converge in `𝓢'(E, ℂ)`, for
every gap `N` with `φ.rOut < 2 ^ N * φ.rIn`. The total regularity of the pair `(u, u)` is `-n`. -/
theorem exists_not_tendsto_sum_block_smul_sum_block [Nontrivial E] (φ : ContDiffBump (0 : E)) :
    ∃ u : BesovSpace ℂ φ (-(Module.finrank ℝ E / 2 : ℝ)) ∞ ∞,
      (∃ g : Lp ℂ 1 (volume : Measure E), g =ᵐ[volume]
          (Metric.ball (0 : E) 1).indicator
            (fun x ↦ ((‖x‖ ^ (-(Module.finrank ℝ E / 2 : ℝ)) : ℝ) : ℂ)) ∧ u.toDistr = g) ∧
      ∀ N : ℕ, φ.rOut < 2 ^ N * φ.rIn → ∀ T : 𝓢'(E, ℂ),
        ¬Tendsto (fun M ↦ ((∑ j ∈ Finset.range M, (u.block j •
          ∑ k ∈ (Finset.range M).filter (fun k ↦ k ≤ j + N ∧ j ≤ k + N), u.block k :
            Lp ℂ ∞ (volume : Measure E)) : Lp ℂ ∞ (volume : Measure E)) : 𝓢'(E, ℂ)))
          atTop (𝓝 T) := by
  obtain ⟨g, hg, hmem, hsq⟩ := exists_memBesov_and_not_locallyIntegrable_mul_self φ
  have hreal : ∀ᵐ x, conj (g x) = g x := by
    filter_upwards [hg] with x hx
    rw [hx]
    by_cases h : x ∈ Metric.ball (0 : E) 1
    · simp only [Set.indicator_of_mem h, Complex.conj_ofReal]
    · simp only [Set.indicator_of_notMem h, map_zero]
  have hu := hmem.toDistr_toBesovSpace
  exact ⟨hmem.toBesovSpace, ⟨g, hg, hu⟩,
    fun N hN T ↦ not_tendsto_sum_block_smul_sum_block hN _ hu hreal hsq T⟩

end TauCeti.BesovSpace
