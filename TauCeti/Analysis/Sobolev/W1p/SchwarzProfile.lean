/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Analysis.Sobolev.W1p.PolyaSzego
public import TauCeti.Analysis.Sobolev.WeakDeriv.Radial
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Integral.Average

/-!
# The radial profile of the Schwarz rearrangement of a `W^{1,1}` function

Let `E` be a nontrivial finite-dimensional real inner product space of dimension `n`, and let
`u : W1p volume ⊤ 1` be a `W^{1,1}` function on `E`. The Schwarz rearrangement of its positive part
is `u* x = v ‖x‖` for the radial profile `v = schwarzProfile volume (ENNReal.ofReal ∘ u)`, which is
nonincreasing and finite at every positive radius. Since `u*` lies in `W^{1,1}` with weak gradient
`G = W1p.gradient (W1p.schwarzRearrangement u)` (the `W^{1,1}` Pólya–Szegő theorem), the real
profile `V r = (v r).toReal` is weakly differentiable on `(0, ∞)`, with weak derivative the
spherical mean

`V' r = ⨍ y in sphere 0 r, ⟪G y, ‖y‖⁻¹ • y⟫ ∂Hⁿ⁻¹`

(`TauCeti.W1p.hasWeakLineDerivOn_Ioi_toReal_schwarzProfile`). Consequently `V` is absolutely
continuous on every compact subinterval of `(0, ∞)`
(`TauCeti.W1p.absolutelyContinuousOnInterval_toReal_schwarzProfile`) and its classical derivative
is this spherical mean at almost every positive radius
(`TauCeti.W1p.ae_hasDerivAt_toReal_schwarzProfile`). Polar integration then bounds the weighted
integral `n ω_n ∫₀^∞ |V' r| rⁿ⁻¹ dr` by `∫ ‖∇u‖`
(`TauCeti.W1p.lintegral_enorm_deriv_toReal_schwarzProfile_le`).

The weak gradient of the rearrangement is radial: `G x = V' ‖x‖ • ‖x‖⁻¹ • x` at almost every `x`,
with `V'` the classical derivative of the profile
(`TauCeti.W1p.ae_gradient_schwarzRearrangement_eq`), because a radial function with a weakly
differentiable profile has this weak gradient off the origin
(`TauCeti.HasWeakLineDerivOn.hasWeakFDerivOn_comp_norm`) and weak gradients are unique. In dimension
`n ≥ 2`, the weighted bound and the fundamental theorem of calculus on `[r, δ]` give
`rⁿ⁻¹ V r → 0` as `r → 0⁺` (`TauCeti.W1p.tendsto_pow_mul_toReal_schwarzProfile`), although `V`
may be unbounded near `0`: for `0 < α < n - 1`, the rearrangement of `(‖x‖^(-α) - 1)⁺` is itself,
with profile `r^(-α) - 1` on `(0, 1)`.

The weak derivative alone determines `V` only almost everywhere; it is monotonicity that makes the
absolutely continuous representative equal to `V` at every positive radius, since a monotone
function with a weak derivative on an open interval is continuous there
(`TauCeti.HasWeakLineDerivOn.continuousOn_of_antitoneOn`).

## References

* G. Bianchi, R. J. Gardner, P. Gronchi, M. Kiderlen, *The Pólya–Szegő inequality for smoothing
  rearrangements*, J. Funct. Anal. **287** (2024), Theorem 6.3.
* J. Brothers, W. P. Ziemer, *Minimal rearrangements of Sobolev functions*, J. Reine Angew. Math.
  **384** (1988), 153–179.
-/

public section

noncomputable section

open MeasureTheory Metric Module Set Filter TopologicalSpace
open scoped ENNReal RealInnerProductSpace Topology

namespace TauCeti.W1p

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **The weak derivative of the radial profile.** For `u ∈ W^{1,1}(E)`, the real radial profile
`r ↦ (schwarzProfile volume (ENNReal.ofReal ∘ u) r).toReal` of the Schwarz rearrangement of the
positive part of `u` has weak derivative on `(0, ∞)` the spherical mean over `sphere 0 r` of the
radial component `⟪G y, ‖y‖⁻¹ • y⟫` of the weak gradient `G` of the rearrangement. -/
theorem hasWeakLineDerivOn_Ioi_toReal_schwarzProfile (u : W1p (volume : Measure E) ⊤ 1) :
    HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩
      (fun r ↦ (schwarzProfile volume (fun y ↦ ENNReal.ofReal (W1p.value u y)) r).toReal)
      (fun r ↦ ⨍ y in sphere (0 : E) r,
        ⟪W1p.gradient (W1p.schwarzRearrangement u) y, ‖y‖⁻¹ • y⟫ ∂μHE[finrank ℝ E - 1]) 1 := by
  have h := hasWeakFDerivOn_toReal_schwarzRearrangement u
  simp_rw [schwarzRearrangement_eq_schwarzProfile] at h
  simpa only [innerSL_apply_apply] using HasWeakFDerivOn.hasWeakLineDerivOn_Ioi_of_comp_norm
    (V := fun r ↦ (schwarzProfile volume (fun y ↦ ENNReal.ofReal (W1p.value u y)) r).toReal) h

/-- The real radial profile of the Schwarz rearrangement of `u ∈ W^{1,1}(E)` is continuous on
`(0, ∞)`. -/
private theorem continuousOn_toReal_schwarzProfile (u : W1p (volume : Measure E) ⊤ 1) :
    ContinuousOn
      (fun r ↦ (schwarzProfile volume (fun y ↦ ENNReal.ofReal (W1p.value u y)) r).toReal)
      (Ioi 0) := by
  intro r hr
  -- The profile is nonincreasing and finite at positive radii, and weakly differentiable on
  -- `(0, r + 1)`.
  refine ((((hasWeakLineDerivOn_Ioi_toReal_schwarzProfile u).mono
    (Ω' := ⟨Ioo 0 (r + 1), isOpen_Ioo⟩) Ioo_subset_Ioi_self).continuousOn_of_antitoneOn
    fun s hs t _ hst ↦ ENNReal.toReal_mono
      ((W1p.integrable_value u).schwarzProfile_ofReal_ne_top hs.1)
      (antitone_schwarzProfile _ _ hst)).continuousAt
    (Ioo_mem_nhds hr (lt_add_one r))).continuousWithinAt

/-- **Absolute continuity of the radial profile.** For `u ∈ W^{1,1}(E)`, the real radial profile
`r ↦ (schwarzProfile volume (ENNReal.ofReal ∘ u) r).toReal` of the Schwarz rearrangement of the
positive part of `u` is absolutely continuous on every compact interval of positive radii. -/
theorem absolutelyContinuousOnInterval_toReal_schwarzProfile (u : W1p (volume : Measure E) ⊤ 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    AbsolutelyContinuousOnInterval
      (fun r ↦ (schwarzProfile volume (fun y ↦ ENNReal.ofReal (W1p.value u y)) r).toReal) a b := by
  -- Work on an open interval `(a', b')` of positive radii containing `[a, b]`, on whose closure
  -- the profile is continuous, so that it is its own continuous representative.
  set a' := min a b / 2
  set b' := max a b + 1
  have ha' : 0 < a' := half_pos (lt_min ha hb)
  have hsub : uIcc a b ⊆ Ioo a' b' := fun r hr ↦
    ⟨(half_lt_self (lt_min ha hb)).trans_le hr.1, hr.2.trans_lt (lt_add_one _)⟩
  have hab' : a' ≤ b' := ((hsub left_mem_uIcc).1.trans (hsub left_mem_uIcc).2).le
  have hIcc : Icc a' b' ⊆ Ioi 0 := fun r hr ↦ ha'.trans_le hr.1
  have h := hasWeakLineDerivOn_Ioi_toReal_schwarzProfile u
  refine ((h.mono (Ω' := ⟨Ioo a' b', isOpen_Ioo⟩)
    (Ioo_subset_Icc_self.trans hIcc)).absolutelyContinuousOnInterval
    ((h.locallyIntegrableOn_deriv.integrableOn_compact_subset hIcc isCompact_Icc).mono_set
      Ioo_subset_Icc_self) ((continuousOn_toReal_schwarzProfile u).mono hIcc)
    EventuallyEq.rfl hab').mono ?_
  rw [uIcc_of_le hab']
  exact hsub.trans Ioo_subset_Icc_self

/-- **The derivative of the radial profile.** For `u ∈ W^{1,1}(E)`, at almost every positive
radius `r` the real radial profile `r ↦ (schwarzProfile volume (ENNReal.ofReal ∘ u) r).toReal` of
the Schwarz rearrangement of the positive part of `u` is differentiable, with derivative the
spherical mean over `sphere 0 r` of the radial component `⟪G y, ‖y‖⁻¹ • y⟫` of the weak gradient
`G` of the rearrangement. -/
theorem ae_hasDerivAt_toReal_schwarzProfile (u : W1p (volume : Measure E) ⊤ 1) :
    ∀ᵐ r, 0 < r → HasDerivAt
      (fun r ↦ (schwarzProfile volume (fun y ↦ ENNReal.ofReal (W1p.value u y)) r).toReal)
      (⨍ y in sphere (0 : E) r,
        ⟪W1p.gradient (W1p.schwarzRearrangement u) y, ‖y‖⁻¹ • y⟫ ∂μHE[finrank ℝ E - 1]) r := by
  -- On each interval `(0, n)` the continuous profile is its own continuous representative.
  have hn (n : ℕ) := ((hasWeakLineDerivOn_Ioi_toReal_schwarzProfile u).mono
    (Ω' := ⟨Ioo 0 (n : ℝ), isOpen_Ioo⟩) Ioo_subset_Ioi_self).ae_hasDerivAt
    ((continuousOn_toReal_schwarzProfile u).mono Ioo_subset_Ioi_self) EventuallyEq.rfl
    n.cast_nonneg
  filter_upwards [ae_all_iff.2 hn] with r hr hr0
  obtain ⟨n, hn⟩ := exists_nat_ge r
  exact hr n (by rw [uIoc_of_le n.cast_nonneg]; exact ⟨hr0, hn⟩)

/-- The derivative of the radial profile at almost every radius `r > 0`, weighted by the area of
`sphere 0 r`, is controlled by the integral of the weak gradient of the rearrangement over that
sphere. -/
private theorem ae_enorm_deriv_toReal_schwarzProfile_mul_le (u : W1p (volume : Measure E) ⊤ 1) :
    ∀ᵐ r, r ∈ Ioi 0 →
      ‖deriv (fun r ↦ (schwarzProfile volume
          (fun y ↦ ENNReal.ofReal (W1p.value u y)) r).toReal) r‖ₑ *
        μHE[finrank ℝ E - 1] (sphere (0 : E) r) ≤
      ∫⁻ y in sphere (0 : E) r, ‖W1p.gradient (W1p.schwarzRearrangement u) y‖ₑ
        ∂μHE[finrank ℝ E - 1] := by
  filter_upwards [ae_hasDerivAt_toReal_schwarzProfile u] with r hr hr0
  -- The area times the norm of the mean is at most the integral of the norm.
  rw [(hr hr0).deriv, mul_comm]
  refine (measure_mul_enorm_setAverage_le _ _ _).trans (lintegral_mono fun y ↦ ?_)
  -- The radial component of the gradient is at most its norm.
  exact eNorm_le_iff_norm_le.2 ((abs_real_inner_le_norm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (norm_inv_norm_smul_le_one y)))

/-- **The weighted bound for the derivative of the radial profile.** For `u ∈ W^{1,1}(E)` with
`E` of dimension `n`, the derivative of the real radial profile `v` of the Schwarz rearrangement of
the positive part of `u` satisfies `n ω_n ∫₀^∞ |v' r| rⁿ⁻¹ dr ≤ ∫ ‖∇u‖`, where
`ω_n = volume (ball 0 1)`. -/
theorem lintegral_enorm_deriv_toReal_schwarzProfile_le (u : W1p (volume : Measure E) ⊤ 1) :
    finrank ℝ E * volume (ball (0 : E) 1) *
        ∫⁻ r in Ioi 0, ‖deriv (fun r ↦ (schwarzProfile volume
          (fun y ↦ ENNReal.ofReal (W1p.value u y)) r).toReal) r‖ₑ *
          ENNReal.ofReal r ^ (finrank ℝ E - 1) ≤
      ∫⁻ x, ‖W1p.gradient u x‖ₑ := by
  set G := W1p.gradient (W1p.schwarzRearrangement u)
  -- Absorb the constant into the area `n ω_n rⁿ⁻¹` of `sphere 0 r`.
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp) measure_ball_lt_top.ne)]
  calc _ = ∫⁻ r in Ioi 0, ‖deriv (fun r ↦ (schwarzProfile volume
          (fun y ↦ ENNReal.ofReal (W1p.value u y)) r).toReal) r‖ₑ *
            μHE[finrank ℝ E - 1] (sphere (0 : E) r) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
        rw [euclideanHausdorffMeasure_sphere 0 hr]
        ring
    _ ≤ ∫⁻ r in Ioi 0, ∫⁻ y in sphere (0 : E) r, ‖G y‖ₑ ∂μHE[finrank ℝ E - 1] :=
        setLIntegral_mono_ae' measurableSet_Ioi (ae_enorm_deriv_toReal_schwarzProfile_mul_le u)
    _ = ∫⁻ x, ‖G x‖ₑ :=
        (lintegral_eq_lintegral_Ioi_setLIntegral_sphere 0
          (Lp.stronglyMeasurable _).measurable.eNorm.aemeasurable).symm
    _ ≤ ∫⁻ x, ‖W1p.gradient u x‖ₑ := by
        rw [← ofReal_integral_norm_eq_lintegral_eNorm (W1p.integrable_gradient _),
          ← ofReal_integral_norm_eq_lintegral_eNorm (W1p.integrable_gradient _)]
        exact ENNReal.ofReal_le_ofReal (integral_norm_gradient_schwarzRearrangement_le u)

/-- **The weak gradient of the Schwarz rearrangement is radial.** For `u ∈ W^{1,1}(E)`, the weak
gradient `G` of the Schwarz rearrangement of the positive part of `u` is, at almost every point,
`G x = v' ‖x‖ • ‖x‖⁻¹ • x`, where `v'` is the derivative of the real radial profile
`v r = (schwarzProfile volume (ENNReal.ofReal ∘ u) r).toReal`: the gradient has no tangential
component, and its radial component is the derivative of the profile. -/
theorem ae_gradient_schwarzRearrangement_eq (u : W1p (volume : Measure E) ⊤ 1) :
    ∀ᵐ x, W1p.gradient (W1p.schwarzRearrangement u) x =
      deriv (fun r ↦ (schwarzProfile volume
        (fun y ↦ ENNReal.ofReal (W1p.value u y)) r).toReal) ‖x‖ • ‖x‖⁻¹ • x := by
  set G := W1p.gradient (W1p.schwarzRearrangement u)
  -- Off the origin, the rearrangement has weak gradient `G` and also the radial field built from
  -- the weak derivative of its profile; weak gradients are unique.
  have h1 := (hasWeakLineDerivOn_Ioi_toReal_schwarzProfile u).hasWeakFDerivOn_comp_norm (E := E)
  have h2 : HasWeakFDerivOn volume ⟨{0}ᶜ, isOpen_compl_singleton⟩
      (fun x ↦ (schwarzProfile volume (fun y ↦ ENNReal.ofReal (W1p.value u y)) ‖x‖).toReal)
      (fun x ↦ innerSL ℝ (G x)) := by
    have h := hasWeakFDerivOn_toReal_schwarzRearrangement u
    simp_rw [schwarzRearrangement_eq_schwarzProfile] at h
    exact h.mono le_top
  have h3 := (ae_restrict_iff' (measurableSet_singleton (0 : E)).compl).1 (h2.ae_eq h1)
  -- At almost every positive radius the classical derivative of the profile is that weak
  -- derivative, and this transfers to almost every point through the norm.
  have h4 := (quasiMeasurePreserving_norm (μ := (volume : Measure E))).ae
    (ae_hasDerivAt_toReal_schwarzProfile u)
  filter_upwards [h3, h4, measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : E))]
    with x hx3 hx4 hx0
  rw [(hx4 (norm_pos_iff.2 hx0)).deriv]
  exact ext_inner_right ℝ fun y ↦ by
    simpa only [innerSL_apply_apply] using congrArg (fun L : E →L[ℝ] ℝ ↦ L y) (hx3 hx0)

/-- For `0 < r ≤ δ`, the real radial profile `v` of the Schwarz rearrangement of the positive part
of `u ∈ W^{1,1}(E)` satisfies `rⁿ⁻¹ v r ≤ rⁿ⁻¹ v δ + ∫_(0, δ] |v'| sⁿ⁻¹`, by the fundamental
theorem of calculus on `[r, δ]` and `rⁿ⁻¹ ≤ sⁿ⁻¹` there. -/
private theorem ofReal_pow_mul_toReal_schwarzProfile_le (u : W1p (volume : Measure E) ⊤ 1)
    {r δ : ℝ} (hr : 0 < r) (hrδ : r ≤ δ) :
    ENNReal.ofReal (r ^ (finrank ℝ E - 1) *
        (schwarzProfile volume (fun y ↦ ENNReal.ofReal (W1p.value u y)) r).toReal) ≤
      ENNReal.ofReal (r ^ (finrank ℝ E - 1) *
          (schwarzProfile volume (fun y ↦ ENNReal.ofReal (W1p.value u y)) δ).toReal) +
        ∫⁻ s in Ioc 0 δ, ‖deriv (fun r ↦ (schwarzProfile volume
          (fun y ↦ ENNReal.ofReal (W1p.value u y)) r).toReal) s‖ₑ *
            ENNReal.ofReal s ^ (finrank ℝ E - 1) := by
  set V := fun r ↦ (schwarzProfile volume (fun y ↦ ENNReal.ofReal (W1p.value u y)) r).toReal
  set d := finrank ℝ E - 1
  have hftc := (absolutelyContinuousOnInterval_toReal_schwarzProfile u hr
    (hr.trans_le hrδ)).integral_deriv_eq_sub
  have hle : r ^ d * V r ≤ r ^ d * V δ + r ^ d * ‖∫ s in r..δ, deriv V s‖ := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr.le d)
    rw [Real.norm_eq_abs]
    linarith [neg_abs_le (∫ s in r..δ, deriv V s)]
  refine (ENNReal.ofReal_le_ofReal hle).trans (ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_))
  rw [ENNReal.ofReal_mul (pow_nonneg hr.le d), ofReal_norm, intervalIntegral.integral_of_le hrδ]
  calc ENNReal.ofReal (r ^ d) * ‖∫ s in Ioc r δ, deriv V s‖ₑ
      ≤ ENNReal.ofReal (r ^ d) * ∫⁻ s in Ioc r δ, ‖deriv V s‖ₑ := by
        gcongr
        exact eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ s in Ioc r δ, ENNReal.ofReal (r ^ d) * ‖deriv V s‖ₑ :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ s in Ioc r δ, ‖deriv V s‖ₑ * ENNReal.ofReal s ^ d := by
        refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_
        rw [ENNReal.ofReal_pow hr.le, mul_comm]
        gcongr
        exact hs.1.le
    _ ≤ ∫⁻ s in Ioc 0 δ, ‖deriv V s‖ₑ * ENNReal.ofReal s ^ d :=
        lintegral_mono_set (Ioc_subset_Ioc_left hr.le)

/-- **The radial profile at the origin.** If `E` has dimension `n ≥ 2` and `u ∈ W^{1,1}(E)`, the
real radial profile `v r = (schwarzProfile volume (ENNReal.ofReal ∘ u) r).toReal` of the Schwarz
rearrangement of the positive part of `u` satisfies `rⁿ⁻¹ v r → 0` as `r → 0⁺`, although `v` itself
may be unbounded near `0`. -/
theorem tendsto_pow_mul_toReal_schwarzProfile (hn : 2 ≤ finrank ℝ E)
    (u : W1p (volume : Measure E) ⊤ 1) :
    Tendsto (fun r ↦ r ^ (finrank ℝ E - 1) *
      (schwarzProfile volume (fun y ↦ ENNReal.ofReal (W1p.value u y)) r).toReal)
      (𝓝[>] 0) (𝓝 0) := by
  set V := fun r ↦ (schwarzProfile volume (fun y ↦ ENNReal.ofReal (W1p.value u y)) r).toReal
  set d := finrank ℝ E - 1
  have hd : d ≠ 0 := by omega
  set f : ℝ → ℝ≥0∞ := fun r ↦ ‖deriv V r‖ₑ * ENNReal.ofReal r ^ d
  -- The weighted integral `∫₀^∞ |v'| rⁿ⁻¹` is finite, by the weighted bound for `v'`.
  have hfin : ∫⁻ r in Ioi 0, f r ≠ ∞ := by
    have hC : (finrank ℝ E * volume (ball (0 : E) 1) : ℝ≥0∞) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.2 finrank_pos.ne') (measure_ball_pos volume 0 one_pos).ne'
    intro htop
    have h := lintegral_enorm_deriv_toReal_schwarzProfile_le u
    rw [htop, ENNReal.mul_top hC, top_le_iff] at h
    exact (W1p.integrable_gradient u).2.ne h
  -- Its tail `∫₀^δ |v'| rⁿ⁻¹` tends to `0` with `δ`.
  have hT : Tendsto (fun δ ↦ ∫⁻ r in Ioc 0 δ, f r) (𝓝[>] 0) (𝓝 0) := by
    have hvol (δ : ℝ) : volume.restrict (Ioi 0) (Ioc 0 δ) = ENNReal.ofReal δ := by
      rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self,
        Real.volume_Ioc, sub_zero]
    have h0 : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0) := by
      simpa using (ENNReal.tendsto_ofReal (tendsto_id (x := 𝓝 (0 : ℝ)))).mono_left
        nhdsWithin_le_nhds
    have := tendsto_setLIntegral_zero (μ := volume.restrict (Ioi 0)) hfin
      (l := 𝓝[>] (0 : ℝ)) (s := fun δ ↦ Ioc 0 δ) (by simpa [Function.comp_def, hvol] using h0)
    simpa [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self]
      using this
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun ε hε ↦ ?_⟩
  · exact eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦
      ha.trans_le (mul_nonneg (pow_nonneg hr.le _) ENNReal.toReal_nonneg)
  -- Choose `δ` with a tail below `ε / 2`, then `r` so small that `rⁿ⁻¹ v δ < ε / 2`.
  have hε2 : 0 < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.2 (half_pos hε)
  obtain ⟨δ, hδT, hδ0⟩ :=
    ((hT.eventually (gt_mem_nhds hε2)).and self_mem_nhdsWithin).exists
  have hcont : Tendsto (fun r ↦ r ^ d * V δ) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun r : ℝ ↦ r ^ d * V δ := by fun_prop
    simpa [zero_pow hd] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [hcont.eventually (gt_mem_nhds (half_pos hε)), Ioo_mem_nhdsGT hδ0]
    with r hr1 hr2
  -- Conclude with `rⁿ⁻¹ v r ≤ rⁿ⁻¹ v δ + ∫_(0, δ] |v'| sⁿ⁻¹`.
  refine (ENNReal.ofReal_lt_ofReal_iff hε).1
    ((ofReal_pow_mul_toReal_schwarzProfile_le u hr2.1 hr2.2.le).trans_lt ?_)
  calc ENNReal.ofReal (r ^ d * V δ) + ∫⁻ s in Ioc 0 δ, f s
      < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        ENNReal.add_lt_add ((ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).2 hr1) hδT
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

end TauCeti.W1p
