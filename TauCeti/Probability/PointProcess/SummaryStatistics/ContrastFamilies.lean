/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.SummaryStatistics.MinimumContrast
public import TauCeti.Probability.PointProcess.SummaryStatistics.ThomasK
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Minimum contrast estimation for Thomas and log-Gaussian Cox processes

Minimum contrast estimation fits a parametric family of summary functions to an estimate by
minimising the contrast `∫_{t₀}^{t₁} (Shat(r)^c - S(r; θ)^c)² dr` over a set `T` of parameters. This
file treats two families in common use.

* The planar Thomas process, with parameters `κ, σ > 0`, fitted by its K-function
  `π r² + (1 - exp(-r²/(4σ²)))/κ`.
* The log-Gaussian Cox process whose Gaussian field has the power exponential covariance
  `C(r) = v exp(-(r/β)^δ)` at distance `r`, with a fixed exponent `δ ∈ (0, 2]` and parameters
  `v ≥ 0` and `β > 0`. Its pair correlation function is `g = exp ∘ C`, and it is fitted by
  `log g = C`. The value `v = 0` is the Poisson process, for which `β` is not identified.

Suppose the true parameter belongs to `T` and both its components are nonzero. In each family,
values at two suitable distances determine this parameter, and convergence of these values implies
convergence of the parameters. For `0 < c`, if almost everywhere strongly measurable estimates
converge uniformly to the true summary function on `[t₀, t₁]` with `t₀ < t₁` (and `0 ≤ t₀` for the
second family), then any family of eventual minimisers converges to the true parameter.
The set `T` need not be compact. It may be the whole parameter space,
although a minimiser need not exist then. The statements are deterministic
and concern the functions above; their connection with point processes, and the uniform convergence
of particular estimates, are not treated here.

## Main statements

* `TauCeti.Probability.SummaryStatistics.tendsto_minimumContrast_thomasK`: consistency for the
  K-function of the Thomas process.
* `TauCeti.Probability.SummaryStatistics.tendsto_and_tendsto_of_tendsto_mul_exp_neg_div_rpow`: for
  `δ, v₀ ≠ 0`, `β₀ > 0` and scales `β ≥ 0`, convergence of the values of `v exp(-(r/β)^δ)` at two
  distinct distances to those for `(v₀, β₀)` implies convergence of `v` to `v₀` and of `β` to `β₀`.
* `TauCeti.Probability.SummaryStatistics.eq_and_eq_of_mul_exp_neg_div_rpow_eq`: for
  `δ, v ≠ 0` and `β ≥ 0` the values at two distinct distances determine `v` and `β`.
* `TauCeti.Probability.SummaryStatistics.tendsto_minimumContrast_mul_exp_neg_div_rpow`: consistency
  for the family `v exp(-(r/β)^δ)` when `δ, v₀, β₀ ≠ 0`.
* `TauCeti.Probability.SummaryStatistics.tendsto_minimumContrast_log_of_tendstoUniformlyOn_exp`:
  consistency for the fit of `v exp(-(r/β)^δ)` to the logarithm of estimates of the pair
  correlation function when `δ, v₀, β₀ ≠ 0`.

## References

* J. Møller and R. P. Waagepetersen, *Statistical Inference and Simulation for Spatial Point
  Processes*, Chapman & Hall/CRC, 2004, §10.1.
* M. N. M. van Lieshout, *Theory of Spatial Statistics*, CRC Press, 2019, Example 4.17, p. 122.
-/

public section

open MeasureTheory Filter Set Topology

namespace TauCeti

namespace Probability.SummaryStatistics

variable {ι : Type*} {l : Filter ι} {T : Set (ℝ × ℝ)} {θ₀ : ℝ × ℝ} {θhat : ι → ℝ × ℝ}
  {c t₀ t₁ : ℝ}

/-- **Consistency of minimum contrast estimation for the Thomas process**: let `T` be a set of
parameters `(κ, σ)` with `κ, σ ≥ 0`, let `t₀ < t₁` and `0 < c`, and let `(κ₀, σ₀) ∈ T` with
`κ₀, σ₀ ≠ 0`. If almost everywhere strongly measurable estimates converge uniformly on `[t₀, t₁]` to
the K-function `thomasK κ₀ σ₀`, then the minimisers over `T` of their contrasts converge to
`(κ₀, σ₀)`. -/
theorem tendsto_minimumContrast_thomasK (hT : T ⊆ Ici 0 ×ˢ Ici 0) (ht : t₀ < t₁) (hc : 0 < c)
    (hθ₀ : θ₀ ∈ T) (hκ₀ : θ₀.1 ≠ 0) (hσ₀ : θ₀.2 ≠ 0) {Khat : ι → ℝ → ℝ}
    (hKhat : ∀ᶠ n in l, AEStronglyMeasurable (Khat n) (volume.restrict (Icc t₀ t₁)))
    (hunif : TendstoUniformlyOn Khat (thomasK θ₀.1 θ₀.2) l (Icc t₀ t₁))
    (hθhat : ∀ᶠ n in l, θhat n ∈ T)
    (hmin : ∀ᶠ n in l, IsMinOn (contrast (Khat n) (fun θ ↦ thomasK θ.1 θ.2) c t₀ t₁) T (θhat n)) :
    Tendsto θhat l (𝓝 θ₀) := by
  have hcont : ∀ θ : ℝ × ℝ, Continuous (thomasK θ.1 θ.2) := fun θ ↦
    continuous_iff_continuousAt.2 fun r ↦ (hasDerivAt_thomasK _ _ r).continuousAt
  refine tendsto_minimumContrast_of_tendstoUniformlyOn (S := fun θ ↦ thomasK θ.1 θ.2) hc
    (fun θ _ ↦ ((hcont θ).rpow_const fun _ ↦ .inr hc.le).continuousOn.memLp_restrict_Icc 2)
    (fun θ hθ r _ ↦ thomasK_nonneg (hT hθ).1 _ _) hθ₀
    (fun u hu hlim ↦ ?_) hKhat hunif hθhat hmin
  -- two distances in `[t₀, t₁]`, different from `0` and with distinct squares
  have : NeZero (volume.restrict (Icc t₀ t₁)) := ⟨by simpa [Measure.restrict_eq_zero] using ht⟩
  obtain ⟨r₁, hr₁, h₁⟩ := (((countable_singleton 0).ae_notMem _).and hlim).exists
  obtain ⟨r₂, hr₂, h₂⟩ := (((toFinite {0, r₁, -r₁}).countable.ae_notMem _).and hlim).exists
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hr₁ hr₂
  obtain ⟨hκ, hσ⟩ := tendsto_and_tendsto_sq_of_tendsto_thomasK hκ₀ hσ₀ hr₁ hr₂.1
    (fun h ↦ (sq_eq_sq_iff_eq_or_eq_neg.1 h.symm).elim hr₂.2.1 hr₂.2.2) h₁ h₂
  refine hκ.prodMk_nhds ?_
  simpa only [Real.sqrt_sq (hT hθ₀).2, Real.sqrt_sq (hT (hu _)).2] using hσ.sqrt

/-- For `δ ≠ 0`, `v₀ ≠ 0` and scales `β₀ > 0` and eventually `β i ≥ 0`, if at two distinct distances
`r₁, r₂ ≥ 0` the values of `v exp(-(r/β)^δ)` at the parameters `(v i, β i)` tend to those at
`(v₀, β₀)`, then `v i` tends to `v₀` and `β i` tends to `β₀`. For `β = 0` the function is the
constant `v`, by the conventions `x / 0 = 0` and `0 ^ δ = 0`. -/
theorem tendsto_and_tendsto_of_tendsto_mul_exp_neg_div_rpow {δ v₀ β₀ r₁ r₂ : ℝ} {v β : ι → ℝ}
    (hδ : δ ≠ 0) (hv₀ : v₀ ≠ 0) (hβ₀ : 0 < β₀) (hβ : ∀ᶠ i in l, 0 ≤ β i) (hr₁ : 0 ≤ r₁)
    (hr₂ : 0 ≤ r₂) (hr : r₁ ≠ r₂)
    (h₁ : Tendsto (fun i ↦ v i * Real.exp (-(r₁ / β i) ^ δ)) l
      (𝓝 (v₀ * Real.exp (-(r₁ / β₀) ^ δ))))
    (h₂ : Tendsto (fun i ↦ v i * Real.exp (-(r₂ / β i) ^ δ)) l
      (𝓝 (v₀ * Real.exp (-(r₂ / β₀) ^ δ)))) :
    Tendsto v l (𝓝 v₀) ∧ Tendsto β l (𝓝 β₀) := by
  have hne : ∀ r, v₀ * Real.exp (-(r / β₀) ^ δ) ≠ 0 := fun r ↦
    mul_ne_zero hv₀ (Real.exp_ne_zero _)
  -- the difference of the logarithms of the two values is a multiple of `(β ^ δ)⁻¹`
  have hd : r₂ ^ δ - r₁ ^ δ ≠ 0 := sub_ne_zero.2 ((Real.rpow_left_injOn hδ).ne hr₂ hr₁ hr.symm)
  have hlog : ∀ {w b : ℝ}, w ≠ 0 → 0 ≤ b →
      (Real.log (w * Real.exp (-(r₁ / b) ^ δ)) - Real.log (w * Real.exp (-(r₂ / b) ^ δ))) /
        (r₂ ^ δ - r₁ ^ δ) = (b ^ δ)⁻¹ := fun {w b} hw hb ↦ by
    rw [Real.log_mul hw (Real.exp_ne_zero _), Real.log_mul hw (Real.exp_ne_zero _), Real.log_exp,
      Real.log_exp, Real.div_rpow hr₁ hb, Real.div_rpow hr₂ hb, div_eq_iff hd]
    ring
  have hinv : Tendsto (fun i ↦ (β i ^ δ)⁻¹) l (𝓝 (β₀ ^ δ)⁻¹) := by
    rw [← hlog hv₀ hβ₀.le]
    refine (((h₁.log (hne r₁)).sub (h₂.log (hne r₂))).div_const _).congr' ?_
    filter_upwards [h₁.eventually_ne (hne r₁), hβ] with i hi hb
    exact hlog (left_ne_zero_of_mul hi) hb
  have hβlim : Tendsto β l (𝓝 β₀) := by
    have h := (hinv.inv₀ (inv_ne_zero (Real.rpow_pos_of_pos hβ₀ δ).ne')).rpow_const
      (p := δ⁻¹) (.inl (inv_ne_zero (inv_ne_zero (Real.rpow_pos_of_pos hβ₀ δ).ne')))
    simp only [inv_inv, Real.rpow_rpow_inv hβ₀.le hδ] at h
    exact h.congr' (hβ.mono fun _ hb ↦ Real.rpow_rpow_inv hb hδ)
  refine ⟨?_, hβlim⟩
  have hexp : Tendsto (fun i ↦ Real.exp (-(r₁ / β i) ^ δ)) l
      (𝓝 (Real.exp (-(r₁ / β₀) ^ δ))) := by
    have hdiv : ∀ {b}, 0 ≤ b → (r₁ / b) ^ δ = r₁ ^ δ * (b ^ δ)⁻¹ := fun hb ↦ by
      rw [Real.div_rpow hr₁ hb, div_eq_mul_inv]
    rw [hdiv hβ₀.le]
    refine (hinv.const_mul _).neg.rexp.congr' ?_
    filter_upwards [hβ] with i hi
    rw [hdiv hi]
  have hquot := h₁.div hexp (Real.exp_ne_zero _)
  rw [mul_div_cancel_right₀ _ (Real.exp_ne_zero _)] at hquot
  exact hquot.congr fun i ↦ mul_div_cancel_right₀ _ (Real.exp_ne_zero _)

/-- **Identifiability of the power exponential covariance**: for `δ ≠ 0`, `v ≠ 0` and scales
`β, β' ≥ 0`, if `v exp(-(r/β)^δ)` and `v' exp(-(r/β')^δ)` agree at two distinct distances
`r₁, r₂ ≥ 0`, then `v = v'` and `β = β'`. -/
theorem eq_and_eq_of_mul_exp_neg_div_rpow_eq {δ v v' β β' r₁ r₂ : ℝ} (hδ : δ ≠ 0) (hv : v ≠ 0)
    (hβ : 0 ≤ β) (hβ' : 0 ≤ β') (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hr : r₁ ≠ r₂)
    (h₁ : v * Real.exp (-(r₁ / β) ^ δ) = v' * Real.exp (-(r₁ / β') ^ δ))
    (h₂ : v * Real.exp (-(r₂ / β) ^ δ) = v' * Real.exp (-(r₂ / β') ^ δ)) :
    v = v' ∧ β = β' := by
  wlog hβ₀ : 0 < β generalizing v v' β β'
  · obtain rfl : β = 0 := hβ.antisymm' (not_lt.1 hβ₀)
    rcases hβ'.eq_or_lt' with rfl | hβ₀'
    · exact ⟨mul_right_cancel₀ (Real.exp_ne_zero _) h₁, rfl⟩
    · have hv' : v' ≠ 0 := left_ne_zero_of_mul (h₁ ▸ mul_ne_zero hv (Real.exp_ne_zero _))
      exact (this hv' hβ' le_rfl h₁.symm h₂.symm hβ₀').imp Eq.symm Eq.symm
  obtain ⟨h, h'⟩ := tendsto_and_tendsto_of_tendsto_mul_exp_neg_div_rpow
    (l := (atTop : Filter ℕ)) (v := fun _ ↦ v') (β := fun _ ↦ β') hδ hv hβ₀ (.of_forall fun _ ↦ hβ')
    hr₁ hr₂ hr (h₁ ▸ tendsto_const_nhds) (h₂ ▸ tendsto_const_nhds)
  exact ⟨tendsto_nhds_unique h tendsto_const_nhds, tendsto_nhds_unique h' tendsto_const_nhds⟩

/-- For `v, β, r ≥ 0` the values of `v exp(-(r/β)^δ)` lie in `[0, v]`. -/
private theorem mul_exp_neg_div_rpow_mem_Icc {v β r : ℝ} (hv : 0 ≤ v) (hβ : 0 ≤ β) (hr : 0 ≤ r)
    (δ : ℝ) : v * Real.exp (-(r / β) ^ δ) ∈ Icc 0 v :=
  ⟨mul_nonneg hv (Real.exp_pos _).le, mul_le_of_le_one_right hv
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (Real.rpow_nonneg (div_nonneg hr hβ) δ)))⟩

/-- **Consistency of minimum contrast estimation for the power exponential covariance**: let `T` be
a set of parameters `(v, β)` with `v, β ≥ 0`, let `δ ≠ 0`, `0 ≤ t₀ < t₁` and `0 < c`, and let
`(v₀, β₀) ∈ T` with `v₀, β₀ ≠ 0`. If almost everywhere strongly measurable estimates converge
uniformly on `[t₀, t₁]` to `v₀ exp(-(r/β₀)^δ)`, then the minimisers over `T` of their contrasts
converge to `(v₀, β₀)`. -/
theorem tendsto_minimumContrast_mul_exp_neg_div_rpow (hT : T ⊆ Ici 0 ×ˢ Ici 0) {δ : ℝ}
    (hδ : δ ≠ 0) (ht₀ : 0 ≤ t₀) (ht : t₀ < t₁) (hc : 0 < c) (hθ₀ : θ₀ ∈ T) (hv₀ : θ₀.1 ≠ 0)
    (hβ₀ : θ₀.2 ≠ 0) {Chat : ι → ℝ → ℝ}
    (hChat : ∀ᶠ n in l, AEStronglyMeasurable (Chat n) (volume.restrict (Icc t₀ t₁)))
    (hunif : TendstoUniformlyOn Chat (fun r ↦ θ₀.1 * Real.exp (-(r / θ₀.2) ^ δ)) l (Icc t₀ t₁))
    (hθhat : ∀ᶠ n in l, θhat n ∈ T)
    (hmin : ∀ᶠ n in l, IsMinOn
      (contrast (Chat n) (fun θ r ↦ θ.1 * Real.exp (-(r / θ.2) ^ δ)) c t₀ t₁) T (θhat n)) :
    Tendsto θhat l (𝓝 θ₀) := by
  have hmem : ∀ θ ∈ T, ∀ r ∈ Icc t₀ t₁, θ.1 * Real.exp (-(r / θ.2) ^ δ) ∈ Icc 0 θ.1 :=
    fun θ hθ r hr ↦ mul_exp_neg_div_rpow_mem_Icc (hT hθ).1 (hT hθ).2 (ht₀.trans hr.1) δ
  have hmeas : ∀ θ : ℝ × ℝ, AEStronglyMeasurable
      (fun r ↦ (θ.1 * Real.exp (-(r / θ.2) ^ δ)) ^ c) (volume.restrict (Icc t₀ t₁)) := fun θ ↦
    (((((measurable_id.div_const θ.2).pow_const δ).neg.exp).const_mul θ.1).pow_const
      c).aestronglyMeasurable
  refine tendsto_minimumContrast_of_tendstoUniformlyOn
    (S := fun θ r ↦ θ.1 * Real.exp (-(r / θ.2) ^ δ))
    hc (fun θ hθ ↦ MemLp.of_bound (hmeas θ) (θ.1 ^ c)
      (ae_restrict_of_forall_mem measurableSet_Icc fun r hr ↦ ?_))
    (fun θ hθ r hr ↦ (hmem θ hθ r hr).1) hθ₀
    (fun u hu hlim ↦ ?_) hChat hunif hθhat hmin
  · obtain ⟨h0, h1⟩ := hmem θ hθ r hr
    rw [Real.norm_of_nonneg (Real.rpow_nonneg h0 c)]
    exact Real.rpow_le_rpow h0 h1 hc.le
  · -- two distinct distances in `[t₀, t₁]`
    have : NeZero (volume.restrict (Icc t₀ t₁)) := ⟨by simpa [Measure.restrict_eq_zero] using ht⟩
    have hlim' := (ae_restrict_mem measurableSet_Icc).and hlim
    obtain ⟨r₁, hr₁, h₁⟩ := hlim'.exists
    obtain ⟨r₂, hne, hr₂, h₂⟩ := (((countable_singleton r₁).ae_notMem _).and hlim').exists
    obtain ⟨hv, hβ⟩ := tendsto_and_tendsto_of_tendsto_mul_exp_neg_div_rpow hδ hv₀
      ((hT hθ₀).2.lt_of_ne' hβ₀)
      (.of_forall fun n ↦ (hT (hu n)).2) (ht₀.trans hr₁.1) (ht₀.trans hr₂.1)
      (Ne.symm hne) h₁ h₂
    exact hv.prodMk_nhds hβ

/-- **Consistency of minimum contrast estimation for the log-Gaussian Cox process with power
exponential covariance**: let `T` be a set of parameters `(v, β)` with `v, β ≥ 0`, let `δ ≠ 0`,
`0 ≤ t₀ < t₁` and `0 < c`, and let `(v₀, β₀) ∈ T` with `v₀, β₀ ≠ 0`. If almost everywhere strongly
measurable estimates `ghat n` converge uniformly on `[t₀, t₁]` to the pair correlation function
`exp(v₀ exp(-(r/β₀)^δ))`, then the minimisers over `T` of the contrasts between `log (ghat n)` and
`v exp(-(r/β)^δ)` converge to `(v₀, β₀)`. The function `v exp(-(r/β)^δ)` is a covariance only for
suitable `δ`, among them `0 < δ ≤ 2`; the statement does not need this. -/
theorem tendsto_minimumContrast_log_of_tendstoUniformlyOn_exp (hT : T ⊆ Ici 0 ×ˢ Ici 0) {δ : ℝ}
    (hδ : δ ≠ 0) (ht₀ : 0 ≤ t₀) (ht : t₀ < t₁) (hc : 0 < c) (hθ₀ : θ₀ ∈ T) (hv₀ : θ₀.1 ≠ 0)
    (hβ₀ : θ₀.2 ≠ 0) {ghat : ι → ℝ → ℝ}
    (hghat : ∀ᶠ n in l, AEStronglyMeasurable (ghat n) (volume.restrict (Icc t₀ t₁)))
    (hunif : TendstoUniformlyOn ghat
      (fun r ↦ Real.exp (θ₀.1 * Real.exp (-(r / θ₀.2) ^ δ))) l (Icc t₀ t₁))
    (hθhat : ∀ᶠ n in l, θhat n ∈ T)
    (hmin : ∀ᶠ n in l, IsMinOn (contrast (fun r ↦ Real.log (ghat n r))
      (fun θ r ↦ θ.1 * Real.exp (-(r / θ.2) ^ δ)) c t₀ t₁) T (θhat n)) :
    Tendsto θhat l (𝓝 θ₀) := by
  refine tendsto_minimumContrast_mul_exp_neg_div_rpow hT hδ ht₀ ht hc hθ₀ hv₀ hβ₀
    (hghat.mono fun _ hn ↦ hn.aemeasurable.log.aestronglyMeasurable) ?_ hθhat hmin
  -- the pair correlation function takes its values in `[1, exp v₀]`, where `log` is continuous
  simpa only [Real.log_exp] using
    (isCompact_Icc (a := 1) (b := Real.exp θ₀.1)).comp_tendstoUniformlyOn_of_mapsTo
      (fun y hy ↦ Real.continuousAt_log (one_pos.trans_le hy.1).ne') (fun r hr ↦ by
        obtain ⟨h0, h1⟩ := mul_exp_neg_div_rpow_mem_Icc (hT hθ₀).1 (hT hθ₀).2 (ht₀.trans hr.1) δ
        exact ⟨Real.one_le_exp h0, Real.exp_le_exp.2 h1⟩) hunif

end Probability.SummaryStatistics

end TauCeti
