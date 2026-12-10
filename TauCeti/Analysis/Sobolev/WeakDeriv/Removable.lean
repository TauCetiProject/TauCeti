/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.FDeriv.Integral
import TauCeti.Analysis.Sobolev.WeakDeriv.IntegrationByParts
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.NormRpow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Removable sets for weak derivatives

A continuous map on an open subset of a finite-dimensional real space has its classical
derivative as a weak derivative if the classical derivative exists outside a countable set
and is locally integrable across that set. No differentiability at the exceptional points
is assumed. In particular, a continuous filling of a puncture does not acquire a point-mass
term in its distributional first derivative.

Integration by parts is obtained by applying
`TauCeti.integral_apply_eq_zero_of_hasFDerivAt_off_countable` to the product of the map with a
test function. This is the weak-derivative step in the removal of isolated singularities,
separate from both integrability estimates and subsequent elliptic regularity.

A single point `p` is also removable for functions that need not be continuous or bounded near
it, as long as they are small there in mean: if `u` has the weak derivative `U` off `p`, both are
locally integrable, and `r⁻¹ ∫_{B(p, r)} ‖u‖ → 0` as `r → 0⁺`, then `U` is the weak derivative of
`u` across `p` (`TauCeti.HasWeakLineDerivOn.of_diff_singleton`,
`TauCeti.HasWeakFDerivOn.of_diff_singleton`). The proof cuts the test function off near `p` by a
cutoff equal to `1` on `B(p, r)`, vanishing off `B(p, 2 r)`, with derivative of size `O(1 / r)`
(`TauCeti.exists_cutoff_fderiv_bound`); the error made by the cutoff is bounded by the mean, and
dominated convergence handles the other terms. The mean condition holds when
`‖u x‖ ≤ C ‖p - x‖ ^ s` near `p` with `s > 1 - d` in dimension `d`
(`TauCeti.tendsto_inv_mul_setIntegral_norm_ball_of_ae_norm_le_rpow`). In dimension `d ≥ 2` this
applies to unbounded functions such as `log log (4 / ‖x‖)`, the borderline example of the Sobolev
embedding (`TauCeti.hasWeakFDerivOn_logLogInterior`).
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-- A continuous map with a locally integrable classical derivative outside a countable
exceptional set has that derivative as a weak derivative on the whole open domain.
The derivative field is unconstrained at the exceptional points. -/
theorem hasWeakFDerivOn_of_hasFDerivAt_off_countable
    {u : E → F} {U : E → E →L[ℝ] F} {s : Set E} (hs : s.Countable)
    (hu : ContinuousOn u Ω) (hU : LocallyIntegrableOn U Ω μ)
    (hd : ∀ x ∈ (Ω : Set E) \ s, HasFDerivAt u (U x) x) :
    HasWeakFDerivOn μ Ω u U := by
  have hui : LocallyIntegrableOn u Ω μ := hu.locallyIntegrableOn Ω.isOpen.measurableSet
  refine hasWeakFDerivOn_iff.2 fun v ↦ hasWeakLineDerivOn_iff_testFunction.2
    ⟨inferInstance, hui, ?_, fun φ ↦ ?_⟩
  · simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
      (ContinuousLinearMap.apply ℝ F v).locallyIntegrableOn_comp hU
  let D : E → E →L[ℝ] F := fun x ↦
    (φ : E → ℝ) x • U x + (fderiv ℝ (φ : E → ℝ) x).smulRight (u x)
  have hc : Continuous (fun x ↦ (φ : E → ℝ) x • u x) :=
    (φ.contDiff.continuous.continuousOn.smul hu).continuous_of_tsupport_subset Ω.isOpen
      ((tsupport_smul_subset_left _ _).trans φ.tsupport_subset)
  have hdφ : ∀ x ∉ s, HasFDerivAt (fun x ↦ (φ : E → ℝ) x • u x) (D x) x := by
    intro x hx
    by_cases hxΩ : x ∈ (Ω : Set E)
    · exact (φ.contDiff.differentiable (by simp) x).hasFDerivAt.smul (hd x ⟨hxΩ, hx⟩)
    · have hxφ : x ∉ tsupport (φ : E → ℝ) := fun h ↦ hxΩ (φ.tsupport_subset h)
      have hzero : (fun x ↦ (φ : E → ℝ) x • u x) =ᶠ[nhds x] 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp hxφ).mono fun y hy ↦ by simp [hy]
      have hDx : D x = 0 := by
        simp [D, image_eq_zero_of_notMem_tsupport hxφ, fderiv_of_notMem_tsupport ℝ hxφ]
      rw [hDx]
      exact (hasFDerivAt_const (0 : F) x).congr_of_eventuallyEq hzero
  have hφd : ∀ x, fderiv ℝ (φ : E → ℝ) x v = lineDeriv ℝ (φ : E → ℝ) x v :=
    fun x ↦ ((φ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv.symm
  have hD : ∀ x, D x v = (φ : E → ℝ) x • U x v +
      lineDeriv ℝ (φ : E → ℝ) x v • u x := by
    intro x
    simp [D, hφd]
  have hi₁ : Integrable (fun x ↦ (φ : E → ℝ) x • U x v) μ :=
    φ.integrable_smul (by simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
        (ContinuousLinearMap.apply ℝ F v).locallyIntegrableOn_comp hU)
  have hi₂ := integrable_lineDeriv_smul_of_locallyIntegrableOn hui φ v
  have hzero := integral_apply_eq_zero_of_hasFDerivAt_off_countable (μ := μ) hs hc
    φ.hasCompactSupport.smul_right hdφ v
  rw [integral_congr_ae (Filter.Eventually.of_forall hD), integral_add hi₁ hi₂] at hzero
  exact eq_neg_of_add_eq_zero_right hzero

section RemovablePoint

omit [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
/-- The weak identity of `u` on `Ω'` tested against `(1 - ρ) φ`, for a test function `φ` on `Ω`
and a cutoff `ρ` equal to `1` near `p`, so that `(1 - ρ) φ` is supported in `Ω \ {p}`. -/
private theorem integral_one_sub_smul_sub_integral_eq {Ω' : Opens E} {p : E} {u u' : E → F}
    {v : E} (h : HasWeakLineDerivOn μ Ω' u u' v) (hΩ' : (Ω : Set E) \ {p} ⊆ Ω')
    (hu : LocallyIntegrableOn u Ω μ) {φ : E → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) {ρ : E → ℝ}
    {ρ' : E → E →L[ℝ] ℝ} {r : ℝ} (hr : 0 < r) (hρs : ContDiff ℝ 1 ρ)
    (hρ1 : ∀ x ∈ closedBall p r, ρ x = 1) (hρd : ∀ x, HasFDerivAt ρ (ρ' x) x)
    (hρc : Continuous ρ') :
    (∫ x, (1 - ρ x) • (fderiv ℝ φ x v • u x) ∂μ) - ∫ x, (ρ' x v * φ x) • u x ∂μ =
      -∫ x, (1 - ρ x) • (φ x • u' x) ∂μ := by
  set ψ : E → ℝ := fun x ↦ (1 - ρ x) * φ x
  have hψ : ContDiff ℝ 1 ψ := (contDiff_const.sub hρs).mul hφ
  -- `ψ` vanishes on `B(p, r)`, so its support avoids `p`.
  have hψs : tsupport ψ ⊆ Ω' := by
    intro x hx
    refine hΩ' ⟨hφs (tsupport_mul_subset_right hx), fun hxp ↦ ?_⟩
    subst hxp
    refine notMem_tsupport_iff_eventuallyEq.2 ?_ hx
    filter_upwards [ball_mem_nhds x hr] with y hy
    simp [ψ, hρ1 y (ball_subset_closedBall hy)]
  have hψd (x : E) : fderiv ℝ ψ x v = (1 - ρ x) * fderiv ℝ φ x v - ρ' x v * φ x := by
    have hd : HasFDerivAt ψ ((1 - ρ x) • fderiv ℝ φ x + φ x • (0 - ρ' x)) x :=
      ((hasFDerivAt_const (1 : ℝ) x).sub (hρd x)).mul
        ((hφ.differentiable one_ne_zero x).hasFDerivAt)
    rw [hd.fderiv]
    simp only [zero_sub, add_apply, smul_apply, neg_apply, smul_eq_mul]
    ring
  have hdφ : Continuous fun x ↦ fderiv ℝ φ x v :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hiA : Integrable (fun x ↦ ((1 - ρ x) * fderiv ℝ φ x v) • u x) μ :=
    hu.integrable_smul_left_of_hasCompactSupport
      (((continuous_const.sub hρs.continuous).mul hdφ).continuousOn)
      ((hφc.fderiv_apply ℝ v).mul_left)
      ((tsupport_mul_subset_right).trans ((tsupport_fderiv_apply_subset ℝ v).trans hφs))
  have hiB : Integrable (fun x ↦ (ρ' x v * φ x) • u x) μ :=
    hu.integrable_smul_left_of_hasCompactSupport
      ((hρc.clm_apply continuous_const).mul hφ.continuous).continuousOn hφc.mul_left
      (tsupport_mul_subset_right.trans hφs)
  simp_rw [← mul_smul]
  rw [← integral_sub hiA hiB, ← h.integral_fderiv_smul_eq_neg_integral_smul hψ hφc.mul_left hψs]
  exact integral_congr_ae (.of_forall fun x ↦ by simp only [hψd, sub_smul])

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
/-- The error made by the cutoff: if `‖ρ'‖ ≤ C / r`, `ρ'` vanishes off `B(p, 2 r)` and `|φ| ≤ B`,
then `‖∫ (ρ' v φ) • u‖ ≤ 3 C ‖v‖ B (3 r)⁻¹ ∫_{B(p, 3 r)} ‖u‖`. -/
private theorem norm_integral_smul_le_of_cutoff {p : E} {u : E → F} {v : E} {φ : E → ℝ}
    {ρ' : E → E →L[ℝ] ℝ} {r C B : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hu : IntegrableOn u (ball p (3 * r)) μ)
    (hρb : ∀ x, ‖ρ' x‖ ≤ C * r⁻¹) (hρ0 : ∀ x, 2 * r < dist x p → ρ' x = 0)
    (hB : ∀ x, ‖φ x‖ ≤ B) :
    ‖∫ x, (ρ' x v * φ x) • u x ∂μ‖ ≤
      3 * (C * ‖v‖ * B) * ((3 * r)⁻¹ * ∫ x in ball p (3 * r), ‖u x‖ ∂μ) := by
  calc ‖∫ x, (ρ' x v * φ x) • u x ∂μ‖
      ≤ ∫ x, (ball p (3 * r)).indicator (fun x ↦ C * r⁻¹ * ‖v‖ * B * ‖u x‖) x ∂μ := by
        refine norm_integral_le_of_norm_le (IntegrableOn.integrable_indicator
          (Integrable.const_mul hu.norm _) measurableSet_ball) (.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ ball p (3 * r)
        · rw [indicator_of_mem hx, norm_smul, norm_mul]
          gcongr
          · exact ((ρ' x).le_opNorm v).trans (by gcongr; exact hρb x)
          · exact hB x
        · have h2 : 2 * r < dist x p := by
            rw [mem_ball, not_lt] at hx
            linarith
          simp [indicator_of_notMem hx, hρ0 x h2]
    _ = 3 * (C * ‖v‖ * B) * ((3 * r)⁻¹ * ∫ x in ball p (3 * r), ‖u x‖ ∂μ) := by
        rw [integral_indicator measurableSet_ball, integral_const_mul]
        field_simp

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace F] in
/-- Cutoffs `ρ n` with values in `[0, 1]` that vanish off balls `B(p, 2 r n)` with `r n → 0` do
not change integrals in the limit: `∫ (1 - ρ n) • g → ∫ g` for every integrable `g`. -/
private theorem tendsto_integral_one_sub_smul [NullSingletonClass μ] {p : E} {r : ℕ → ℝ}
    (hr0 : Tendsto r atTop (𝓝 0)) {ρ : ℕ → E → ℝ} (hρm : ∀ n, Continuous (ρ n))
    (hρ01 : ∀ n x, 0 ≤ ρ n x ∧ ρ n x ≤ 1) (hρ0 : ∀ n x, 2 * r n < dist x p → ρ n x = 0)
    {g : E → F} (hg : Integrable g μ) :
    Tendsto (fun n ↦ ∫ x, (1 - ρ n x) • g x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
  -- Away from `p`, the cutoffs eventually vanish.
  have hρlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ ρ n x) atTop (𝓝 0) := by
    filter_upwards [μ.ae_ne p] with x hx
    have hev : ∀ᶠ n in atTop, 2 * r n < dist x p :=
      (hr0.const_mul 2).eventually (gt_mem_nhds (by simpa using dist_pos.2 hx))
    exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ (hρ0 n x hn).symm)
  -- Dominated convergence for the multipliers `1 - ρ n → 1`, bounded by `1`.
  have hcK (n : ℕ) : ∀ᵐ x ∂μ, ‖1 - ρ n x‖ ≤ 1 := .of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (by linarith [(hρ01 n x).2])]
    linarith [(hρ01 n x).1]
  have hclim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ 1 - ρ n x) atTop (𝓝 (1 : ℝ)) := by
    filter_upwards [hρlim] with x hx
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hx
  simpa only [one_smul] using tendsto_integral_smul_of_tendsto_ae (c := fun n x ↦ 1 - ρ n x) hg
    (.of_forall fun n ↦ (continuous_const.sub (hρm n)).aestronglyMeasurable) (.of_forall hcK)
    hclim

/-- **A point is removable for weak derivatives of functions that are small near it.** Let `u`
and `u'` be locally integrable on `Ω`, and let `u'` be the weak derivative of `u` in the direction
`v` on an open set containing `Ω \ {p}`. If the mean `r⁻¹ ∫_{B(p, r)} ‖u‖` tends to `0` as
`r → 0⁺`, then `u'` is the weak derivative of `u` in the direction `v` on all of `Ω`.

The condition holds for instance when `‖u x‖ ≤ C ‖x - p‖ ^ s` near `p` with `s > 1 - d` in
dimension `d`: then `∫_{B(p, r)} ‖u‖` is of order `r ^ (d + s)`. It is not a growth condition on
`u'`, which only has to be locally integrable. -/
theorem HasWeakLineDerivOn.of_diff_singleton [NullSingletonClass μ] {Ω' : Opens E} {p : E}
    {u u' : E → F} {v : E} (h : HasWeakLineDerivOn μ Ω' u u' v) (hΩ' : (Ω : Set E) \ {p} ⊆ Ω')
    (hu : LocallyIntegrableOn u Ω μ) (hu' : LocallyIntegrableOn u' Ω μ)
    (hp : Tendsto (fun r ↦ r⁻¹ * ∫ x in ball p r, ‖u x‖ ∂μ) (𝓝[>] 0) (𝓝 0)) :
    HasWeakLineDerivOn μ Ω u u' v := by
  rw [hasWeakLineDerivOn_iff_contDiff_one hu hu']
  intro φ hφ hφc hφs
  by_cases hpφ : p ∈ tsupport φ
  swap
  · exact h.integral_fderiv_smul_eq_neg_integral_smul hφ hφc fun x hx ↦
      hΩ' ⟨hφs hx, fun hxp ↦ hpφ (hxp ▸ hx)⟩
  -- Choose radii `r n → 0⁺` whose balls `B(p, 3 r n)` lie in a fixed compact subset of `Ω`.
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen p (hφs hpφ)
  have hKΩ : closedBall p (ε / 2) ⊆ Ω := (closedBall_subset_ball (by linarith)).trans hεΩ
  set r : ℕ → ℝ := fun n ↦ ε / 6 * (1 / ((n : ℝ) + 1))
  have hr (n : ℕ) : 0 < r n := by positivity
  have hr3 (n : ℕ) : ball p (3 * r n) ⊆ closedBall p (ε / 2) := by
    refine ball_subset_closedBall.trans (closedBall_subset_closedBall ?_)
    have : r n ≤ ε / 6 := mul_le_of_le_one_right (by positivity)
      ((div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)]))
    linarith
  have hr0 : Tendsto r atTop (𝓝 0) := by
    simpa [r] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (ε / 6)
  -- Cutoffs `ρ n`, equal to `1` on `B(p, r n)` and `0` off `B(p, 2 r n)`, with `‖ρ n'‖ ≤ C / r n`.
  obtain ⟨C, hC, hcut⟩ := exists_cutoff_fderiv_bound (E := E)
  choose ρ ρ' hρs hρ01 hρ1 hρ0 hρd hρb hρc hρ'0 using fun n ↦ hcut p (r n) (hr n)
  obtain ⟨B, hB⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hρm (n : ℕ) : Continuous (ρ n) := (hρs n 0).continuous
  have hA := tendsto_integral_one_sub_smul hr0 hρm hρ01 hρ0
    (hu.integrable_smul_left_of_hasCompactSupport
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
      (hφc.fderiv_apply ℝ v) ((tsupport_fderiv_apply_subset ℝ v).trans hφs))
  have hD := tendsto_integral_one_sub_smul hr0 hρm hρ01 hρ0
    (hu'.integrable_smul_left_of_hasCompactSupport hφ.continuous.continuousOn hφc hφs)
  -- The error term is at most `3 C ‖v‖ B` times the mean of `‖u‖` over `B(p, 3 r n)`.
  have hBn : Tendsto (fun n ↦ ∫ x, (ρ' n x v * φ x) • u x ∂μ) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n ↦ 3 * r n) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
      ⟨by simpa using hr0.const_mul 3, .of_forall fun n ↦ mul_pos three_pos (hr n)⟩
    refine squeeze_zero_norm (fun n ↦ norm_integral_smul_le_of_cutoff (hr n) hC
      (IntegrableOn.mono_set (hu.integrableOn_compact_subset hKΩ (isCompact_closedBall p _))
        (hr3 n)) (hρb n) (hρ'0 n) hB) ?_
    simpa using (hp.comp h3).const_mul (3 * (C * ‖v‖ * B))
  have := (hA.sub hBn).congr fun n ↦ integral_one_sub_smul_sub_integral_eq h hΩ' hu hφ hφc
    hφs (hr n) (hρs n 1) (hρ1 n) (hρd n) (hρc n)
  rw [sub_zero] at this
  exact tendsto_nhds_unique this hD.neg

/-- **A point is removable for weak derivatives of functions that are small near it**, the
Fréchet form of `TauCeti.HasWeakLineDerivOn.of_diff_singleton`: if `U` is the weak derivative of
`u` on an open set containing `Ω \ {p}`, both are locally integrable on `Ω`, and
`r⁻¹ ∫_{B(p, r)} ‖u‖ → 0` as `r → 0⁺`, then `U` is the weak derivative of `u` on `Ω`. -/
theorem HasWeakFDerivOn.of_diff_singleton [NullSingletonClass μ] {Ω' : Opens E} {p : E}
    {u : E → F} {U : E → E →L[ℝ] F} (h : HasWeakFDerivOn μ Ω' u U)
    (hΩ' : (Ω : Set E) \ {p} ⊆ Ω') (hu : LocallyIntegrableOn u Ω μ)
    (hU : LocallyIntegrableOn U Ω μ)
    (hp : Tendsto (fun r ↦ r⁻¹ * ∫ x in ball p r, ‖u x‖ ∂μ) (𝓝[>] 0) (𝓝 0)) :
    HasWeakFDerivOn μ Ω u U :=
  hasWeakFDerivOn_iff.2 fun v ↦ (h.hasWeakLineDerivOn v).of_diff_singleton hΩ' hu
    (by simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
      (ContinuousLinearMap.apply ℝ F v).locallyIntegrableOn_comp hU) hp

end RemovablePoint

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- **A power bound near a point gives the removability condition.** If
`‖u x‖ ≤ C ‖p - x‖ ^ s` for almost every `x` in a ball `B(p, ε)`, with `s > 1 - d` in dimension
`d`, then the mean `r⁻¹ ∫_{B(p, r)} ‖u‖` tends to `0` as `r → 0⁺`, as
`TauCeti.HasWeakFDerivOn.of_diff_singleton` requires: for `r ≤ ε` it is at most a constant times
`r ^ (d + s - 1)`. -/
theorem tendsto_inv_mul_setIntegral_norm_ball_of_ae_norm_le_rpow {u : E → F} {p : E}
    {s C ε : ℝ} (hs : 1 - (Module.finrank ℝ E : ℝ) < s) (hε : 0 < ε)
    (hle : ∀ᵐ x ∂μ, x ∈ ball p ε → ‖u x‖ ≤ C * ‖p - x‖ ^ s) :
    Tendsto (fun r ↦ r⁻¹ * ∫ x in ball p r, ‖u x‖ ∂μ) (𝓝[>] 0) (𝓝 0) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hs' : -d < s := by linarith
  have hds : 0 < d + s := by linarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg _]
  set K : ℝ := C * (d * μ.real (ball (0 : E) 1) / (d + s))
  -- Compare with `∫_{B(p, r)} C ‖p - x‖ ^ s = C d |B(0, 1)| r ^ (d + s) / (d + s)`.
  have hbound : ∀ r ∈ Ioc (0 : ℝ) ε,
      r⁻¹ * ∫ x in ball p r, ‖u x‖ ∂μ ≤ K * r ^ (d + s - 1) := by
    rintro r ⟨hr0, hrε⟩
    have hle' : ∫ x in ball p r, ‖u x‖ ∂μ ≤ ∫ x in ball p r, C * ‖p - x‖ ^ s ∂μ := by
      refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
        ((integrableOn_norm_sub_rpow_ball hs' p).const_mul C) ?_
      filter_upwards [ae_restrict_of_ae hle, ae_restrict_mem measurableSet_ball] with x hx hxb
      exact hx (ball_subset_ball hrε hxb)
    rw [integral_const_mul, integral_norm_sub_rpow_ball hs' hr0.le] at hle'
    calc r⁻¹ * ∫ x in ball p r, ‖u x‖ ∂μ
        ≤ r⁻¹ * (C * (d * μ.real (ball (0 : E) 1) * (r ^ (d + s) / (d + s)))) := by gcongr
      _ = K * r ^ (d + s - 1) := by
          rw [Real.rpow_sub_one hr0.ne']
          simp only [K]
          field_simp
  have hlim : Tendsto (fun r : ℝ ↦ K * r ^ (d + s - 1)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun r : ℝ ↦ K * r ^ (d + s - 1) :=
      continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))
    simpa [Real.zero_rpow (by linarith : d + s - 1 ≠ 0)] using
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_nonneg (inv_nonneg.2 (le_of_lt hr)) (integral_nonneg fun _ ↦ norm_nonneg _)
  · filter_upwards [Ioc_mem_nhdsGT hε] with r hr using hbound r hr

end TauCeti
