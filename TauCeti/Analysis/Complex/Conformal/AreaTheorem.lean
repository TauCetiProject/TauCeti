/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.AreaEnergy
public import TauCeti.Analysis.Complex.Laurent.Darboux
public import TauCeti.Analysis.Complex.Laurent.Expansion
public import TauCeti.Analysis.Green.Examples.CurveArea.Jordan
public import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.JordanCurve
public import TauCeti.MeasureTheory.Integral.DominatedConvergence
public import TauCeti.Analysis.Complex.PlaneSeparation.Area
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# The exterior area theorem

This file records the exterior area theorem for univalent holomorphic maps on the exterior of the
unit disc, in the form needed for Bieberbach's first coefficient theorem. The proof uses
`TauCeti.hasSum_mul_sq_fourierCoeffOn_signedArea` together with the relation between circle Fourier
coefficients and Laurent coefficients (`TauCeti.zpow_smul_circleLaurentCoeff_eq_fourierCoeffOn`).

The main analytic steps are:
* the Fourier coefficients of `θ ↦ g (r e^{iθ})` are `r ^ n` times the `n`-th circle Laurent
  coefficient of `g`;
* the signed area is `π * ∑ n * ‖a n‖² * r ^ (2n)`;
* the coefficients for negative degrees are the usual expansion coefficients at infinity, and
  those for positive degrees vanish except the linear term because `g z - z` is bounded at
  infinity;
* signed area is positive (it is the area enclosed by a Jordan curve) and continuous in `r`, hence
  positive for all `r > 1`, which yields the area inequality `∑ n ‖b n‖² / r ^ (2n) ≤ r ^ 2`.

## Main declarations

* `TauCeti.IsExteriorUnivalent.circleLaurentCoeff_eq`: circle Laurent coefficients are independent
  of the radius `r > 1`.
* `TauCeti.IsExteriorUnivalent.circleLaurentCoeff_one` and
  `TauCeti.IsExteriorUnivalent.circleLaurentCoeff_eq_zero_of_two_le`: the positive-degree
  coefficients at infinity are `1` in degree `1` and `0` in degrees at least `2`.
* `TauCeti.exteriorAreaTerm` and `TauCeti.exteriorAreaSeries`: the terms and the sum `N(r)` of the
  area series, indexed by the negative Laurent coefficients at infinity.
* `TauCeti.IsExteriorUnivalent.signedArea_hasSum_terms`: the Fourier series of the signed area.
* `TauCeti.IsExteriorUnivalent.hasSum_neg_exteriorAreaTerm` and
  `TauCeti.IsExteriorUnivalent.signedArea_eq_pi_mul_sq_sub_exteriorAreaSeries`: splitting the
  Fourier series at zero gives `signedArea = π * r ^ 2 - N(r)`.
* `TauCeti.IsExteriorUnivalent.continuousOn_exteriorAreaSeries` and
  `TauCeti.IsExteriorUnivalent.tendsto_exteriorAreaSeries_atTop`: `N` is continuous on `(1, ∞)`
  and tends to `0` at infinity.
* `TauCeti.IsExteriorUnivalent.signedArea_pos` and
  `TauCeti.IsExteriorUnivalent.exteriorAreaSeries_lt_pi_mul_sq`: the signed area is positive for
  every radius, so `N(r) < π * r ^ 2`.
* `TauCeti.IsExteriorUnivalent.norm_circleLaurentCoeff_neg_one_le`: the area theorem, bounding the
  coefficient of `ζ⁻¹` at infinity by `1`.
-/

public section

noncomputable section

open Complex Filter Function Metric Set Topology MeasureTheory
open scoped Real ENNReal Topology

namespace TauCeti

/-- A univalent holomorphic map on the exterior of the unit disc, normalized at infinity so that
`g z - z` has a finite limit. -/
structure IsExteriorUnivalent (g : ℂ → ℂ) (b₀ : ℂ) : Prop where
  /-- `g` is holomorphic outside the closed unit disc. -/
  differentiableOn : DifferentiableOn ℂ g {z : ℂ | 1 < ‖z‖}
  /-- `g` is injective outside the closed unit disc. -/
  injective : Set.InjOn g {z : ℂ | 1 < ‖z‖}
  /-- `g z - z` has limit `b₀` at infinity. -/
  tendsto_sub : Tendsto (fun z : ℂ => g z - z) (cocompact ℂ) (𝓝 b₀)

-- The exterior area series is indexed by `m : ℕ`, with the `m`-th term attached to the circle
-- Laurent coefficient of degree `-(m + 1)`, i.e. to the coefficient of `ζ ^ (-(m + 1))` in the
-- expansion at infinity.

/-- The `m`-th term of the exterior area series at radius `r`: if `b` is the coefficient of
`ζ ^ (-(m + 1))` at infinity, the term is `π (m + 1) ‖b‖² r ^ (-2 (m + 1))`. -/
def exteriorAreaTerm (g : ℂ → ℂ) (m : ℕ) (r : ℝ) : ℝ :=
  Real.pi * ((m : ℝ) + 1) * ‖circleLaurentCoeff g 0 2 (-((m : ℤ) + 1))‖ ^ 2 *
    (r : ℝ) ^ (-2 * ((m : ℤ) + 1))

/-- The exterior area series `N(r) = ∑' m, exteriorAreaTerm g m r`, so that `N(r)` is the total
area contribution of the negative Laurent coefficients of `g` on the circle of radius `r`. -/
def exteriorAreaSeries (g : ℂ → ℂ) (r : ℝ) : ℝ :=
  ∑' m : ℕ, exteriorAreaTerm g m r

/-- The terms of the exterior area series are nonnegative for positive radius. -/
theorem exteriorAreaTerm_nonneg (g : ℂ → ℂ) (m : ℕ) {r : ℝ} (hr : 0 < r) :
    0 ≤ exteriorAreaTerm g m r := by
  have hpow : 0 ≤ (r : ℝ) ^ (-2 * ((m : ℤ) + 1)) := zpow_nonneg hr.le _
  exact mul_nonneg (by positivity) hpow

/-- For positive radii, the terms of the exterior area series decrease as the radius increases. -/
theorem exteriorAreaTerm_mono (g : ℂ → ℂ) (m : ℕ) {R r : ℝ} (hR : 0 < R) (hRr : R ≤ r) :
    exteriorAreaTerm g m r ≤ exteriorAreaTerm g m R := by
  have hpow : (r : ℝ) ^ (-2 * ((m : ℤ) + 1)) ≤ (R : ℝ) ^ (-2 * ((m : ℤ) + 1)) := by
    have hr0 : (0 : ℝ) < r := lt_of_lt_of_le hR hRr
    have h1 : (r : ℝ) ^ (-2 * ((m : ℤ) + 1)) = (r⁻¹) ^ (2 * ((m : ℤ) + 1)) := by
      rw [inv_zpow, ← zpow_neg, neg_mul]
    have h2 : (R : ℝ) ^ (-2 * ((m : ℤ) + 1)) = (R⁻¹) ^ (2 * ((m : ℤ) + 1)) := by
      rw [inv_zpow, ← zpow_neg, neg_mul]
    rw [h1, h2]
    exact zpow_le_zpow_left₀ (by omega) (by positivity) ((inv_le_inv₀ hr0 hR).mpr hRr)
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Each term of the exterior area series is continuous in the radius on the positive half-line. -/
theorem continuousOn_exteriorAreaTerm (g : ℂ → ℂ) (m : ℕ) :
    ContinuousOn (fun r : ℝ => exteriorAreaTerm g m r) (Set.Ioi 0) := by
  have hpow : ContinuousOn (fun r : ℝ => (r : ℝ) ^ (-2 * ((m : ℤ) + 1))) (Set.Ioi 0) :=
    (continuousOn_zpow₀ (-2 * ((m : ℤ) + 1))).mono fun r hr => ne_of_gt hr
  exact continuousOn_const.mul hpow

namespace IsExteriorUnivalent

variable {g : ℂ → ℂ} {b₀ : ℂ}

theorem differentiableAt (h : IsExteriorUnivalent g b₀) {z : ℂ} (hz : 1 < ‖z‖) :
    DifferentiableAt ℂ g z :=
  h.differentiableOn.differentiableAt
    ((isOpen_lt continuous_const continuous_norm).mem_nhds hz)

/-- Circle Laurent coefficients of an exterior univalent map do not depend on the radius `> 1`. -/
theorem circleLaurentCoeff_eq (h : IsExteriorUnivalent g b₀) {r R : ℝ} (hr : 1 < r)
    (hR : 1 < R) (n : ℤ) :
    circleLaurentCoeff g 0 r n = circleLaurentCoeff g 0 R n := by
  rcases le_total r R with hrR | hRr
  · have hcont : ContinuousOn g (closedBall (0 : ℂ) R \ ball 0 r) :=
      h.differentiableOn.continuousOn.mono fun z hz => by
        have : r ≤ ‖z‖ := by
          exact le_of_not_gt fun hlt =>
            hz.2 (by simpa [mem_ball, dist_zero_right] using hlt)
        change 1 < ‖z‖
        linarith
    have hdiff : ∀ z ∈ (ball (0 : ℂ) R \ closedBall 0 r) \ (∅ : Set ℂ),
        DifferentiableAt ℂ g z := by
      intro z hz
      have hz1 : 1 < ‖z‖ := by
        have : r ≤ ‖z‖ := by
          exact le_of_not_gt fun hlt =>
            hz.1.2 (by simpa [mem_closedBall, dist_zero_right] using hlt.le)
        linarith
      exact h.differentiableAt hz1
    have h := circleLaurentCoeff_eq_of_differentiable_on_annulus_off_countable
      (c := 0) (f := g) (r := r) (R := R) (by linarith) hrR countable_empty
      hcont hdiff n
    exact h.symm
  · have hcont : ContinuousOn g (closedBall (0 : ℂ) r \ ball 0 R) :=
      h.differentiableOn.continuousOn.mono fun z hz => by
        have : R ≤ ‖z‖ := by
          exact le_of_not_gt fun hlt =>
            hz.2 (by simpa [mem_ball, dist_zero_right] using hlt)
        change 1 < ‖z‖
        linarith
    have hdiff : ∀ z ∈ (ball (0 : ℂ) r \ closedBall 0 R) \ (∅ : Set ℂ),
        DifferentiableAt ℂ g z := by
      intro z hz
      have hz1 : 1 < ‖z‖ := by
        have : R ≤ ‖z‖ := by
          exact le_of_not_gt fun hlt =>
            hz.1.2 (by simpa [mem_closedBall, dist_zero_right] using hlt.le)
        linarith
      exact h.differentiableAt hz1
    exact circleLaurentCoeff_eq_of_differentiable_on_annulus_off_countable
      (c := 0) (f := g) (r := R) (R := r) (by linarith) hRr countable_empty
      hcont hdiff n

theorem exists_bound (h : IsExteriorUnivalent g b₀) :
    ∃ R0 C : ℝ, 0 < R0 ∧ 0 ≤ C ∧ ∀ z : ℂ, R0 ≤ ‖z‖ → ‖g z - z‖ ≤ C := by
  have hev : ∀ᶠ z in cocompact ℂ, ‖g z - z - b₀‖ < 1 := by
    have hb := Metric.tendsto_nhds.mp h.tendsto_sub 1 zero_lt_one
    filter_upwards [hb] with z hz
    simpa [dist_eq_norm] using hz
  rw [← Metric.cobounded_eq_cocompact] at hev
  obtain ⟨R0, -, hR0⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp hev
  refine ⟨max R0 1, ‖b₀‖ + 1, by positivity, by positivity, fun z hz => ?_⟩
  have h1 : R0 ≤ ‖z‖ := (le_max_left _ _).trans hz
  have h2 : ‖(g z - z) - b₀‖ < 1 := by
    have := hR0 h1
    simpa [dist_eq_norm] using this
  have hsum : g z - z = b₀ + ((g z - z) - b₀) := by ring
  rw [hsum]
  calc
    ‖b₀ + ((g z - z) - b₀)‖ ≤ ‖b₀‖ + ‖(g z - z) - b₀‖ := norm_add_le _ _
    _ ≤ ‖b₀‖ + 1 := by linarith

private lemma zpow_neg_le_neg_two {R : ℝ} (hR : 1 ≤ R) {k : ℤ} (hk : 2 ≤ k) :
    R ^ (-k) ≤ R ^ (-2 : ℤ) := by
  rw [← Real.rpow_intCast R (-k), ← Real.rpow_intCast R (-2 : ℤ)]
  refine Real.rpow_le_rpow_of_exponent_le hR ?_
  push_cast
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith

private lemma circleLaurentCoeff_id_one {R : ℝ} (hR : 0 < R) :
    circleLaurentCoeff (fun z : ℂ => z) 0 R 1 = 1 := by
  have h := circleLaurentCoeff_sub_zpow_smul (1 : ℂ) (0 : ℂ) hR (1 : ℤ) (1 : ℤ)
  simpa using h

theorem circleLaurentCoeff_one (h : IsExteriorUnivalent g b₀) {r : ℝ} (hr : 1 < r) :
    circleLaurentCoeff g 0 r 1 = 1 := by
  rw [h.circleLaurentCoeff_eq hr (by norm_num : (1 : ℝ) < 2) 1]
  obtain ⟨R0, C, _, _, hbound⟩ := h.exists_bound
  suffices hzero : circleLaurentCoeff g 0 2 1 - 1 = 0 by
    exact sub_eq_zero.mp hzero
  -- It is enough to use circles of radius tending to infinity.
  have hev : ∀ᶠ R : ℝ in atTop,
      ‖circleLaurentCoeff g 0 2 1 - 1‖ ≤ C * R⁻¹ := by
    have hlarge : ∀ᶠ R : ℝ in atTop, max R0 1 < R :=
      Filter.eventually_gt_atTop (max R0 1)
    filter_upwards [hlarge] with R hR
    have hR1 : 1 < R := (le_max_right R0 1).trans_lt hR
    have hRpos : 0 < R := by linarith
    have hR0le : R0 ≤ R := le_trans (le_max_left R0 1) hR.le
    have hgcont : ContinuousOn g (sphere (0 : ℂ) R) :=
      h.differentiableOn.continuousOn.mono fun z hz => by
        have hzR : ‖z‖ = R := by simpa [mem_sphere, dist_zero_right] using hz
        have : 1 < ‖z‖ := by rw [hzR]; linarith
        exact this
    have hgint : CircleIntegrable g 0 R := hgcont.circleIntegrable hRpos.le
    have hidint : CircleIntegrable (fun z : ℂ => z) 0 R :=
      continuousOn_id.circleIntegrable hRpos.le
    have hsub : circleLaurentCoeff g 0 2 1 - 1 =
        circleLaurentCoeff (fun z : ℂ => g z - z) 0 R 1 := by
      rw [h.circleLaurentCoeff_eq (by norm_num : (1:ℝ) < 2) hR1 1,
        circleLaurentCoeff_sub hgint hidint 1, circleLaurentCoeff_id_one hRpos]
    rw [hsub]
    refine (norm_circleLaurentCoeff_le (M := C) hRpos.le ?_ 1).trans ?_
    · intro z hz
      have hzR : ‖z‖ = R := by simpa [mem_sphere, dist_zero_right] using hz
      have := hbound z (by rw [hzR]; exact hR0le)
      simpa [hzR] using this
    · have hpow : R ^ (-(1 : ℤ)) = R⁻¹ := by simp
      rw [hpow]
  have hlim : Tendsto (fun R : ℝ => C * R⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul C
  have hle0 : ‖circleLaurentCoeff g 0 2 1 - 1‖ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim hev
  exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))

theorem circleLaurentCoeff_eq_zero_of_two_le (h : IsExteriorUnivalent g b₀) {r : ℝ} (hr : 1 < r)
    {k : ℤ} (hk : 2 ≤ k) : circleLaurentCoeff g 0 r k = 0 := by
  rw [h.circleLaurentCoeff_eq hr (by norm_num : (1 : ℝ) < 2) k]
  obtain ⟨R0, C, _, hCpos, hbound⟩ := h.exists_bound
  apply norm_eq_zero.mp
  have hev : ∀ᶠ R : ℝ in atTop, ‖circleLaurentCoeff g 0 2 k‖ ≤ 2 * R⁻¹ := by
    have hlarge : ∀ᶠ R : ℝ in atTop, max (max R0 1) (C + 1) < R :=
      Filter.eventually_gt_atTop _
    filter_upwards [hlarge] with R hR
    have hR1 : 1 < R := by
      refine lt_of_le_of_lt ?_ hR
      exact le_trans (le_max_right R0 1) (le_max_left (max R0 1) (C + 1))
    have hRpos : 0 < R := by linarith
    have hR0le : R0 ≤ R := by
      refine le_trans ?_ hR.le
      exact le_trans (le_max_left R0 1) (le_max_left (max R0 1) (C + 1))
    have hCle : C ≤ R := by
      refine le_trans ?_ hR.le
      exact le_trans (by linarith : C ≤ C + 1) (le_max_right (max R0 1) (C + 1))
    have hboundR : ‖circleLaurentCoeff g 0 R k‖ ≤ (R + C) * R ^ (-k) := by
      refine norm_circleLaurentCoeff_le (c := (0 : ℂ)) (f := g) (R := R)
        (M := R + C) hRpos.le ?_ k
      intro z hz
      have hzR : ‖z‖ = R := by simpa [mem_sphere, dist_zero_right] using hz
      have := hbound z (by rw [hzR]; exact hR0le)
      have hgz : ‖g z‖ ≤ R + C := by
        calc ‖g z‖ = ‖z + (g z - z)‖ := by ring_nf
          _ ≤ ‖z‖ + ‖g z - z‖ := norm_add_le _ _
          _ ≤ R + C := by rw [hzR]; linarith
      exact hgz
    have hcoeff : ‖circleLaurentCoeff g 0 2 k‖ ≤ (R + C) * R ^ (-k) := by
      rw [h.circleLaurentCoeff_eq (by norm_num : (1:ℝ) < 2) hR1 k]
      exact hboundR
    refine hcoeff.trans ?_
    have h1 : R + C ≤ 2 * R := by linarith
    have h2 : 0 ≤ R + C := by linarith
    have hpow : R ^ (-k) ≤ R ^ (-2 : ℤ) := zpow_neg_le_neg_two hR1.le hk
    calc
      (R + C) * R ^ (-k) ≤ (R + C) * R ^ (-2 : ℤ) :=
        mul_le_mul_of_nonneg_left hpow h2
      _ ≤ (2 * R) * R ^ (-2 : ℤ) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 * R⁻¹ := by
        rw [zpow_neg]
        field_simp [hRpos.ne']
  have hlim : Tendsto (fun R : ℝ => 2 * R⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 2
  have hle0 : ‖circleLaurentCoeff g 0 2 k‖ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim hev
  exact le_antisymm hle0 (norm_nonneg _)

private lemma contDiff_circle_comp (h : IsExteriorUnivalent g b₀) {r : ℝ} (hr : 1 < r) :
    ContDiff ℝ 1 (fun t : ℝ => g (circleMap 0 r t)) := by
  have hgo : IsOpen {z : ℂ | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hgC : ContDiffOn ℂ 1 g {z : ℂ | 1 < ‖z‖} := h.differentiableOn.contDiffOn hgo
  have hgR : ContDiffOn ℝ 1 g {z : ℂ | 1 < ‖z‖} := hgC.restrict_scalars ℝ
  have hmaps : MapsTo (circleMap 0 r) univ {z : ℂ | 1 < ‖z‖} := by
    intro t _
    have hnorm : ‖circleMap 0 r t‖ = r := by
      rw [norm_circleMap_zero, abs_of_pos (by linarith)]
    change 1 < ‖circleMap 0 r t‖
    rw [hnorm]
    exact hr
  have hcomp : ContDiffOn ℝ 1 (fun t : ℝ => g (circleMap 0 r t)) univ :=
    hgR.comp (contDiff_circleMap 0 r).contDiffOn hmaps
  exact contDiffOn_univ.mp hcomp

/-- The Fourier series of the signed area of `g (r e^{iθ})`, written in terms of circle Laurent
coefficients. -/
theorem signedArea_hasSum_terms (h : IsExteriorUnivalent g b₀) {r : ℝ} (hr : 1 < r) :
    HasSum (fun n : ℤ => Real.pi * (n : ℝ) *
      ‖((r : ℂ) ^ n) • circleLaurentCoeff g 0 r n‖ ^ 2)
      (signedArea (fun t : ℝ => g (circleMap 0 r t)) 0 (2 * Real.pi)) := by
  let γ : ℝ → ℂ := fun t => g (circleMap 0 r t)
  have hγ_cont : ContDiff ℝ 1 γ := contDiff_circle_comp h hr
  have hγ_ac : AbsolutelyContinuousOnInterval γ 0 (2 * Real.pi) :=
    hγ_cont.contDiffOn.absolutelyContinuousOnInterval
  have hγ_deriv : ∀ᵐ t : ℝ, t ∈ uIoc 0 (2 * Real.pi) → HasDerivAt γ (deriv γ t) t := by
    filter_upwards with t _
    exact (hγ_cont.differentiable one_ne_zero t).hasDerivAt
  have hclosed : γ 0 = γ (2 * Real.pi) := by
    simp [γ, circleMap, Complex.exp_two_pi_mul_I]
  have hderiv_cont : Continuous (deriv γ) :=
    hγ_cont.continuous_deriv (le_refl (1 : WithTop ℕ∞))
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hderiv_cont.continuousOn
  have hL2 : MemLp (deriv γ) 2 (volume.restrict (Ioc 0 (2 * Real.pi))) := by
    refine MemLp.of_bound hderiv_cont.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' : t ∈ uIcc (0 : ℝ) (2 * Real.pi) := by
      rw [uIcc_of_le Real.two_pi_pos.le]
      exact ⟨ht.1.le, ht.2⟩
    exact hM t ht'
  have hsum := hasSum_mul_sq_fourierCoeffOn_signedArea (γ := γ) (γ' := deriv γ)
    Real.two_pi_pos hγ_ac hγ_deriv hclosed hL2
  refine hsum.congr_fun fun n => ?_
  have hfourier := zpow_smul_circleLaurentCoeff_eq_fourierCoeffOn g 0
    (by linarith : r ≠ 0) n
  have hf : AddCircle.fourierCoeffOn Real.two_pi_pos γ n =
      ((r : ℂ) ^ n) • circleLaurentCoeff g 0 r n := by
    simpa [γ] using hfourier.symm
  rw [hf]

private lemma norm_zpow_smul_circleLaurentCoeff_sq {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (n : ℤ) :
    ‖((r : ℂ) ^ n) • circleLaurentCoeff g 0 r n‖ ^ 2 =
      (r : ℝ) ^ (2 * n) * ‖circleLaurentCoeff g 0 r n‖ ^ 2 := by
  rw [norm_smul, Complex.norm_zpow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    mul_pow]
  congr 1
  rw [sq, ← zpow_add₀ hr.ne', show n + n = 2 * n by ring]

/-- **Splitting the signed-area Fourier series at zero.** For an exterior univalent map `g` and
`r > 1`, the negative Laurent coefficients form a summable series of nonnegative terms with sum
`π r² - signedArea (g ∘ circle_r)`. -/
theorem hasSum_neg_exteriorAreaTerm (h : IsExteriorUnivalent g b₀) {r : ℝ} (hr : 1 < r) :
    HasSum (fun m : ℕ => -exteriorAreaTerm g m r)
      (signedArea (fun t : ℝ => g (circleMap 0 r t)) 0 (2 * Real.pi) - Real.pi * r ^ 2) := by
  let F : ℤ → ℝ := fun n => Real.pi * (n : ℝ) *
    ‖((r : ℂ) ^ n) • circleLaurentCoeff g 0 r n‖ ^ 2
  have hF : HasSum F
      (signedArea (fun t : ℝ => g (circleMap 0 r t)) 0 (2 * Real.pi)) :=
    h.signedArea_hasSum_terms hr
  have hsplit : HasSum (fun m : ℕ => F (m : ℤ) + F (-((m : ℤ) + 1)))
      (signedArea (fun t : ℝ => g (circleMap 0 r t)) 0 (2 * Real.pi)) :=
    hF.nat_add_neg_add_one
  -- The nonnegative part of the series is the single term `π r²`.
  have hP : HasSum (fun m : ℕ => F (m : ℤ)) (Real.pi * r ^ 2) := by
    have hfun : (fun m : ℕ => F (m : ℤ)) =
        fun m : ℕ => if m = 1 then Real.pi * r ^ 2 else 0 := by
      funext m
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0
        simp [F]
      · by_cases hm : m = 1
        · subst hm
          have hcoeff : circleLaurentCoeff g 0 r (1 : ℤ) = 1 := by
            simpa using h.circleLaurentCoeff_one hr
          simp [F, hcoeff]
        · have hcoeff : circleLaurentCoeff g 0 r (m : ℤ) = 0 := by
            refine h.circleLaurentCoeff_eq_zero_of_two_le hr ?_
            omega
          simp [F, hcoeff, hm]
    rw [hfun]
    exact hasSum_ite_eq 1 (Real.pi * r ^ 2)
  have hQ : HasSum (fun m : ℕ => F (-((m : ℤ) + 1)))
      (signedArea (fun t : ℝ => g (circleMap 0 r t)) 0 (2 * Real.pi) - Real.pi * r ^ 2) := by
    have hsub := hsplit.sub hP
    have hfun : (fun m : ℕ => (F (m : ℤ) + F (-((m : ℤ) + 1))) - F (m : ℤ)) =
        fun m : ℕ => F (-((m : ℤ) + 1)) := by
      funext m
      ring
    rwa [hfun] at hsub
  refine hQ.congr_fun fun m => ?_
  have hcoeff : circleLaurentCoeff g 0 r (-((m : ℤ) + 1)) =
      circleLaurentCoeff g 0 2 (-((m : ℤ) + 1)) :=
    h.circleLaurentCoeff_eq hr (by norm_num) _
  have hnorm := norm_zpow_smul_circleLaurentCoeff_sq (g := g) (r := r)
    (by linarith : (0 : ℝ) < r) (-((m : ℤ) + 1))
  simp only [F, exteriorAreaTerm]
  rw [hnorm]
  simp only [hcoeff]
  have hcast : ((-((m : ℤ) + 1) : ℤ) : ℝ) = -((m : ℝ) + 1) := by
    push_cast
    ring
  have hexp : (2 : ℤ) * -((m : ℤ) + 1) = -2 * ((m : ℤ) + 1) := by ring
  rw [hcast, hexp]
  ring

/-- The terms of the exterior area series are summable for every radius `r > 1`. -/
theorem summable_exteriorAreaTerm (h : IsExteriorUnivalent g b₀) {r : ℝ} (hr : 1 < r) :
    Summable (fun m : ℕ => exteriorAreaTerm g m r) :=
  (h.hasSum_neg_exteriorAreaTerm hr).summable.neg.congr fun m => by simp

/-- **The exterior area theorem.** For an exterior univalent map `g` and `r > 1`, the signed area
of the circle of radius `r` equals `π r² - N(r)`, where `N(r)` is the exterior area series. -/
theorem signedArea_eq_pi_mul_sq_sub_exteriorAreaSeries (h : IsExteriorUnivalent g b₀) {r : ℝ}
    (hr : 1 < r) :
    signedArea (fun t : ℝ => g (circleMap 0 r t)) 0 (2 * Real.pi) =
      Real.pi * r ^ 2 - exteriorAreaSeries g r := by
  have hneg : HasSum (fun m : ℕ => -exteriorAreaTerm g m r)
      (signedArea (fun t : ℝ => g (circleMap 0 r t)) 0 (2 * Real.pi) - Real.pi * r ^ 2) :=
    h.hasSum_neg_exteriorAreaTerm hr
  have hpos : HasSum (fun m : ℕ => exteriorAreaTerm g m r)
      (Real.pi * r ^ 2 - signedArea (fun t : ℝ => g (circleMap 0 r t)) 0 (2 * Real.pi)) := by
    convert hneg.neg using 1
    · funext m
      ring
    · ring
  have hseries : exteriorAreaSeries g r =
      Real.pi * r ^ 2 - signedArea (fun t : ℝ => g (circleMap 0 r t)) 0 (2 * Real.pi) :=
    hpos.tsum_eq
  rw [hseries]
  ring

/-- The exterior area series is continuous on `(1, ∞)`. -/
theorem continuousOn_exteriorAreaSeries (h : IsExteriorUnivalent g b₀) :
    ContinuousOn (fun r : ℝ => exteriorAreaSeries g r) (Set.Ioi 1) := by
  intro r₀ hr₀
  have hr₀' : 1 < r₀ := hr₀
  obtain ⟨δ, hδpos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ 1 < r₀ - δ :=
    ⟨(r₀ - 1) / 2, by linarith, by linarith⟩
  have hcont : ContinuousOn (fun r : ℝ => exteriorAreaSeries g r)
      (Set.Icc (r₀ - δ) (r₀ + δ)) := by
    refine continuousOn_tsum (u := fun m => exteriorAreaTerm g m (r₀ - δ)) ?_ ?_ ?_
    · intro m
      exact (continuousOn_exteriorAreaTerm g m).mono fun r hr => by
        have h1 : r₀ - δ ≤ r := hr.1
        exact lt_of_lt_of_le (by linarith : (0 : ℝ) < r₀ - δ) h1
    · exact h.summable_exteriorAreaTerm hδ
    · intro m r hr
      have h1 : r₀ - δ ≤ r := hr.1
      rw [Real.norm_of_nonneg (exteriorAreaTerm_nonneg g m (by linarith : (0 : ℝ) < r))]
      exact exteriorAreaTerm_mono g m (by linarith) h1
  have hmemo : r₀ ∈ Set.Icc (r₀ - δ) (r₀ + δ) := ⟨by linarith, by linarith⟩
  have hmem : Set.Icc (r₀ - δ) (r₀ + δ) ∈ 𝓝[Set.Ioi 1] r₀ :=
    nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith))
  exact (hcont r₀ hmemo).mono_of_mem_nhdsWithin hmem

/-- The exterior area series tends to zero as the radius tends to infinity. -/
theorem tendsto_exteriorAreaSeries_atTop (h : IsExteriorUnivalent g b₀) :
    Tendsto (fun r : ℝ => exteriorAreaSeries g r) atTop (𝓝 0) := by
  have hsum2 : Summable (fun m : ℕ => exteriorAreaTerm g m 2) :=
    h.summable_exteriorAreaTerm (by norm_num)
  have hterm : ∀ m : ℕ, Tendsto (fun r : ℝ => exteriorAreaTerm g m r) atTop (𝓝 0) := by
    intro m
    have hpow : Tendsto (fun r : ℝ => (r : ℝ) ^ (-2 * ((m : ℤ) + 1))) atTop (𝓝 0) := by
      have h := tendsto_rpow_neg_atTop (y := 2 * ((m : ℝ) + 1)) (by positivity)
      refine h.congr' ?_
      filter_upwards with r
      rw [← Real.rpow_intCast]
      congr 1
      push_cast
      ring
    have hconst : Tendsto (fun _ : ℝ => Real.pi * ((m : ℝ) + 1) *
        ‖circleLaurentCoeff g 0 2 (-((m : ℤ) + 1))‖ ^ 2) atTop
        (𝓝 (Real.pi * ((m : ℝ) + 1) *
          ‖circleLaurentCoeff g 0 2 (-((m : ℤ) + 1))‖ ^ 2)) :=
      tendsto_const_nhds
    simpa [exteriorAreaTerm] using hconst.mul hpow
  have hbound : ∀ᶠ r in atTop, ∀ m : ℕ, ‖exteriorAreaTerm g m r‖ ≤ exteriorAreaTerm g m 2 := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with r hr m
    rw [Real.norm_of_nonneg (exteriorAreaTerm_nonneg g m (by linarith : (0 : ℝ) < r))]
    exact exteriorAreaTerm_mono g m (by norm_num) hr
  simpa [exteriorAreaSeries] using tendsto_tsum_of_dominated_convergence hsum2 hterm hbound

/-- For `r > 1`, the signed area of the image of the circle of radius `r` is the area of the
inside of a Jordan curve, hence nonzero. -/
theorem signedArea_ne_zero (h : IsExteriorUnivalent g b₀) {r : ℝ} (hr : 1 < r) :
    signedArea (fun t : ℝ => g (circleMap 0 r t)) 0 (2 * Real.pi) ≠ 0 := by
  let γ : ℝ → ℂ := fun t => g (circleMap 0 r t)
  have hγ_cont : ContDiff ℝ 1 γ := contDiff_circle_comp h hr
  have hγ_ac : AbsolutelyContinuousOnInterval γ 0 (2 * Real.pi) :=
    hγ_cont.contDiffOn.absolutelyContinuousOnInterval
  have hclosed : γ 0 = γ (2 * Real.pi) := by
    simp [γ, circleMap, Complex.exp_two_pi_mul_I]
  have hinj_circle : InjOn (circleMap (0 : ℂ) r) (Set.Ico 0 (2 * Real.pi)) :=
    injOn_circleMap_of_abs_sub_le' (by linarith : r ≠ 0) (by linarith [Real.two_pi_pos])
  have hmaps : MapsTo (circleMap (0 : ℂ) r) (Set.Ico 0 (2 * Real.pi)) {z : ℂ | 1 < ‖z‖} := by
    intro t _
    rw [Set.mem_ofPred_eq, norm_circleMap_zero, abs_of_pos (by linarith : (0 : ℝ) < r)]
    exact hr
  have hinj : InjOn γ (Set.Ico 0 (2 * Real.pi)) := h.injective.comp hinj_circle hmaps
  have hvol := hγ_ac.abs_signedArea_eq_volume_real Real.two_pi_pos hclosed hinj
  have hjordan : IsJordanCurve (γ '' uIcc 0 (2 * Real.pi)) :=
    hγ_ac.isJordanCurve_image_uIcc Real.two_pi_pos hclosed hinj
  have hpos : 0 < |signedArea γ 0 (2 * Real.pi)| := by
    rw [hvol]
    exact hjordan.measureReal_filledHull_sdiff_pos
  exact abs_pos.mp hpos

/-- For `r > 1`, the signed area of the image of the circle of radius `r` is positive. -/
theorem signedArea_pos (h : IsExteriorUnivalent g b₀) {r : ℝ} (hr : 1 < r) :
    0 < signedArea (fun t : ℝ => g (circleMap 0 r t)) 0 (2 * Real.pi) := by
  have hcont : ContinuousOn
      (fun r : ℝ => signedArea (fun t : ℝ => g (circleMap 0 r t)) 0 (2 * Real.pi))
      (Set.Ioi 1) := by
    have hpoly : ContinuousOn (fun r : ℝ => Real.pi * r ^ 2) (Set.Ioi 1) :=
      (continuous_const.mul (continuous_pow 2)).continuousOn
    refine (hpoly.sub h.continuousOn_exteriorAreaSeries).congr fun r hr => ?_
    rw [Pi.sub_apply]
    exact h.signedArea_eq_pi_mul_sq_sub_exteriorAreaSeries hr
  have hne : ∀ r ∈ Set.Ioi 1,
      signedArea (fun t : ℝ => g (circleMap 0 r t)) 0 (2 * Real.pi) ≠ 0 :=
    fun r hr => h.signedArea_ne_zero hr
  have hlarge : ∃ r ∈ Set.Ioi 1,
      0 < signedArea (fun t : ℝ => g (circleMap 0 r t)) 0 (2 * Real.pi) := by
    have hsmall : ∀ᶠ r : ℝ in atTop, exteriorAreaSeries g r < Real.pi :=
      h.tendsto_exteriorAreaSeries_atTop.eventually (gt_mem_nhds Real.pi_pos)
    obtain ⟨r, hrN, hr2⟩ := (hsmall.and (eventually_ge_atTop (2 : ℝ))).exists
    have hr1 : 1 < r := lt_of_lt_of_le (by norm_num) hr2
    refine ⟨r, hr1, ?_⟩
    rw [h.signedArea_eq_pi_mul_sq_sub_exteriorAreaSeries hr1]
    have hsq : (4 : ℝ) ≤ r ^ 2 := by nlinarith
    nlinarith [Real.pi_pos, hsq, hrN]
  exact isPreconnected_Ioi.lt_of_ne hcont hne hlarge hr

/-- The exterior area inequality: for `r > 1`, the area series is strictly smaller than `π r²`. -/
theorem exteriorAreaSeries_lt_pi_mul_sq (h : IsExteriorUnivalent g b₀) {r : ℝ} (hr : 1 < r) :
    exteriorAreaSeries g r < Real.pi * r ^ 2 := by
  have hpos := h.signedArea_pos hr
  rw [h.signedArea_eq_pi_mul_sq_sub_exteriorAreaSeries hr] at hpos
  linarith

/-- **The area theorem**: the coefficient of `ζ⁻¹` at infinity of an exterior univalent map has
modulus at most `1`. -/
theorem norm_circleLaurentCoeff_neg_one_le (h : IsExteriorUnivalent g b₀) :
    ‖circleLaurentCoeff g 0 2 (-1)‖ ≤ 1 := by
  have hterm_le : ∀ r : ℝ, 1 < r →
      Real.pi * (r : ℝ) ^ (-2 : ℤ) * ‖circleLaurentCoeff g 0 2 (-1)‖ ^ 2 ≤
        Real.pi * r ^ 2 := by
    intro r hr
    have hr0 : (0 : ℝ) < r := by linarith
    have hle : exteriorAreaTerm g 0 r ≤ Real.pi * r ^ 2 :=
      ((h.summable_exteriorAreaTerm hr).le_tsum 0
        fun j _ => exteriorAreaTerm_nonneg g j hr0).trans (h.exteriorAreaSeries_lt_pi_mul_sq hr).le
    have heq : exteriorAreaTerm g 0 r =
        Real.pi * (r : ℝ) ^ (-2 : ℤ) * ‖circleLaurentCoeff g 0 2 (-1)‖ ^ 2 := by
      simp only [exteriorAreaTerm, Nat.cast_zero, zero_add, mul_one]
      ring
    rwa [heq] at hle
  have hsq_le : ∀ r : ℝ, 1 < r → ‖circleLaurentCoeff g 0 2 (-1)‖ ^ 2 ≤ r ^ 4 := by
    intro r hr
    have hr0 : (0 : ℝ) < r := by linarith
    have hle := hterm_le r hr
    have h1 : (r : ℝ) ^ (-2 : ℤ) * ‖circleLaurentCoeff g 0 2 (-1)‖ ^ 2 ≤ r ^ 2 := by
      have h' : Real.pi * ((r : ℝ) ^ (-2 : ℤ) * ‖circleLaurentCoeff g 0 2 (-1)‖ ^ 2) ≤
          Real.pi * r ^ 2 := by
        simpa [mul_assoc] using hle
      exact le_of_mul_le_mul_left h' Real.pi_pos
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ r ^ 2)
    have hp : (r : ℝ) ^ 2 * (r : ℝ) ^ (-2 : ℤ) = 1 := by
      rw [← zpow_natCast r 2, ← zpow_add₀ hr0.ne']
      norm_num
    rw [← mul_assoc, hp, one_mul] at h2
    calc ‖circleLaurentCoeff g 0 2 (-1)‖ ^ 2 ≤ r ^ 2 * r ^ 2 := h2
      _ = r ^ 4 := by ring
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 1, ‖circleLaurentCoeff g 0 2 (-1)‖ ^ 2 ≤ r ^ 4 := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hsq_le r hr
  have hlim : Tendsto (fun r : ℝ => r ^ 4) (𝓝[>] 1) (𝓝 1) := by
    have hc : ContinuousAt (fun r : ℝ => r ^ 4) 1 := (continuous_pow 4).continuousAt
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hsq : ‖circleLaurentCoeff g 0 2 (-1)‖ ^ 2 ≤ 1 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim hev
  have hsq' : ‖circleLaurentCoeff g 0 2 (-1)‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by simpa using hsq
  exact le_of_sq_le_sq hsq' zero_le_one

end IsExteriorUnivalent

end TauCeti

end

end
