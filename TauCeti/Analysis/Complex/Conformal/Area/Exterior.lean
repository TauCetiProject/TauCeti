/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Laurent.Basic
public import TauCeti.Analysis.Green.Examples.CurveArea.SignedArea
import TauCeti.Analysis.Fourier.AreaEnergy
import TauCeti.Analysis.Complex.Laurent.Darboux
import TauCeti.Analysis.Green.Examples.CurveArea.Jordan
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.JordanCurve
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.Complex.PlaneSeparation.Area
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The exterior area theorem

This file records the exterior area theorem for univalent holomorphic maps on the exterior of the
unit disc, in the form needed for Bieberbach's second coefficient theorem. The proof uses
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

The analytic statements only use the weaker structure `TauCeti.IsExteriorHolomorphic`, which
records holomorphy and the normalization at infinity but not injectivity; injectivity is used only
to know that the signed area of the image circle does not vanish.

## Main declarations

* `TauCeti.circleLaurentCoeff_eq`: circle Laurent coefficients are independent of the radius
  `r > 1` for functions holomorphic outside the closed unit disc.
* `TauCeti.IsExteriorHolomorphic.circleLaurentCoeff_eq_id_of_pos`,
  `TauCeti.IsExteriorHolomorphic.circleLaurentCoeff_one` and
  `TauCeti.IsExteriorHolomorphic.circleLaurentCoeff_eq_zero_of_two_le`: the positive-degree
  coefficients at infinity are `1` in degree `1` and `0` in degrees at least `2`.
* `TauCeti.exteriorAreaTerm` and `TauCeti.exteriorAreaSeries`: the terms and the sum `N(r)` of the
  area series, indexed by the negative Laurent coefficients at radius `r`.
* `TauCeti.IsExteriorHolomorphic.hasSum_mul_sq_circleLaurentCoeff_signedArea`: the Fourier series
  of the signed area.
* `TauCeti.IsExteriorHolomorphic.hasSum_exteriorAreaTerm`,
  `TauCeti.IsExteriorHolomorphic.hasSum_neg_exteriorAreaTerm` and
  `TauCeti.IsExteriorHolomorphic.signedArea_eq_pi_mul_sq_sub_exteriorAreaSeries`: splitting the
  Fourier series at zero gives the **exterior area theorem** `signedArea = π * r ^ 2 - N(r)`.
* `TauCeti.IsExteriorHolomorphic.continuousOn_exteriorAreaSeries`,
  `TauCeti.IsExteriorHolomorphic.tendsto_exteriorAreaSeries_atTop` and
  `TauCeti.IsExteriorHolomorphic.antitoneOn_exteriorAreaSeries`: `N` is continuous and antitone on
  `(1, ∞)` and tends to `0` at infinity.
* `TauCeti.IsExteriorUnivalent.signedArea_pos` and
  `TauCeti.IsExteriorUnivalent.exteriorAreaSeries_lt_pi_mul_sq`: the signed area is positive for
  every radius, so `N(r) < π * r ^ 2`.
* `TauCeti.IsExteriorUnivalent.norm_circleLaurentCoeff_neg_one_le`: corollary of the area theorem
  bounding the coefficient of `ζ⁻¹` at infinity by `1`.

## References

* T. H. Gronwall, *Some remarks on conformal representation*, Annals of Mathematics 16 (1914),
  72–76.
* P. L. Duren, *Univalent Functions*, Grundlehren der mathematischen Wissenschaften 259, Springer,
  1983, §2.1 (Theorem 2.1).
* Ch. Pommerenke, *Univalent Functions*, Vandenhoeck & Ruprecht, 1975, Chapter 1.
-/

public section

noncomputable section

open Complex Filter Function Metric Set Topology MeasureTheory
open scoped Real ENNReal Topology

namespace TauCeti

/-- A holomorphic map on the exterior of the unit disc, normalized at infinity so that `g z - z`
has a finite limit. No injectivity is assumed. -/
structure IsExteriorHolomorphic (g : ℂ → ℂ) (b₀ : ℂ) : Prop where
  /-- `g` is holomorphic outside the closed unit disc. -/
  differentiableOn : DifferentiableOn ℂ g {z : ℂ | 1 < ‖z‖}
  /-- `g z - z` has limit `b₀` at infinity. -/
  tendsto_sub : Tendsto (fun z : ℂ => g z - z) (cocompact ℂ) (𝓝 b₀)

/-- A univalent holomorphic map on the exterior of the unit disc, normalized at infinity so that
`g z - z` has a finite limit. -/
structure IsExteriorUnivalent (g : ℂ → ℂ) (b₀ : ℂ) : Prop extends IsExteriorHolomorphic g b₀ where
  /-- `g` is injective outside the closed unit disc. -/
  injective : Set.InjOn g {z : ℂ | 1 < ‖z‖}

/-- The open exterior of the closed unit disc is the open annulus with inner radius `1` and outer
radius `∞`. -/
private lemma eball_top_sdiff_closedBall_one :
    Metric.eball (0 : ℂ) ⊤ \ Metric.closedBall 0 1 = {z : ℂ | 1 < ‖z‖} := by
  ext z
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Metric.mem_eball, Metric.mem_closedBall,
    dist_zero_right, edist_dist, ENNReal.ofReal_lt_top, true_and, not_le]

theorem IsExteriorHolomorphic.differentiableAt (h : IsExteriorHolomorphic g b₀) {z : ℂ}
    (hz : 1 < ‖z‖) : DifferentiableAt ℂ g z :=
  h.differentiableOn.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hz)

/-- Circle Laurent coefficients of a function holomorphic outside the closed unit disc do not
depend on the radius `> 1`. -/
theorem circleLaurentCoeff_eq {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g {z : ℂ | 1 < ‖z‖})
    {r R : ℝ} (hr : 1 < r) (hR : 1 < R) (n : ℤ) :
    circleLaurentCoeff g 0 r n = circleLaurentCoeff g 0 R n := by
  have hcont : ContinuousOn g (Metric.eball (0 : ℂ) ⊤ \ Metric.closedBall 0 1) := by
    rw [eball_top_sdiff_closedBall_one]
    exact hg.continuousOn
  have hdiff : ∀ z ∈ (Metric.eball (0 : ℂ) ⊤ \ Metric.closedBall 0 1) \ (∅ : Set ℂ),
      DifferentiableAt ℂ g z := by
    intro z hz
    rw [eball_top_sdiff_closedBall_one] at hz
    exact hg.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hz.1)
  exact circleLaurentCoeff_eq_of_differentiable_on_open_annulus_off_countable
    (c := 0) (f := g) (r := 1) (ρ₁ := r) (ρ₂ := R) (R := ⊤) zero_le_one hr hR
    ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top countable_empty hcont hdiff n

/-- The `m`-th term of the exterior area series at radius `r`, built from the circle Laurent
coefficient of degree `-(m + 1)` at the same radius `r`:
`π (m + 1) ‖circleLaurentCoeff g 0 r (-(m + 1))‖² r ^ (-2 (m + 1))`.
For exterior holomorphic `g` and `r > 1`, this coefficient is independent of `r` and equals the
coefficient of `ζ ^ (-(m + 1))` in the expansion at infinity (`TauCeti.circleLaurentCoeff_eq`). -/
def exteriorAreaTerm (g : ℂ → ℂ) (m : ℕ) (r : ℝ) : ℝ :=
  Real.pi * ((m : ℝ) + 1) *
    ‖circleLaurentCoeff g 0 r (-((m : ℤ) + 1))‖ ^ 2 * (r : ℝ) ^ (-2 * ((m : ℤ) + 1))

/-- The exterior area series `N(r) = ∑' m, exteriorAreaTerm g m r`. The radius `r` enters both
through the circle Laurent coefficients and through the weight `r ^ (-2 (m + 1))`; for exterior
holomorphic `g` with `r > 1`, those coefficients agree with the expansion coefficients at
infinity (`TauCeti.circleLaurentCoeff_eq`). -/
def exteriorAreaSeries (g : ℂ → ℂ) (r : ℝ) : ℝ :=
  ∑' m : ℕ, exteriorAreaTerm g m r

/-- Each term of the exterior area series is nonnegative for every real radius: the exponent
`-2 * (m + 1)` is even. -/
theorem exteriorAreaTerm_nonneg (g : ℂ → ℂ) (m : ℕ) (r : ℝ) :
    0 ≤ exteriorAreaTerm g m r := by
  have heven : Even (-2 * ((m : ℤ) + 1)) := ⟨-((m : ℤ) + 1), by ring⟩
  have hpow : 0 ≤ (r : ℝ) ^ (-2 * ((m : ℤ) + 1)) := heven.zpow_nonneg r
  exact mul_nonneg (by positivity) hpow

/-- The exterior area series is nonnegative for every radius: it is a sum of nonnegative
terms. -/
theorem exteriorAreaSeries_nonneg (g : ℂ → ℂ) (r : ℝ) : 0 ≤ exteriorAreaSeries g r :=
  tsum_nonneg fun m => exteriorAreaTerm_nonneg g m r

/-- For radii `1 < R ≤ r`, the terms of the exterior area series decrease as the radius
increases. -/
theorem exteriorAreaTerm_anti {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g {z : ℂ | 1 < ‖z‖})
    (m : ℕ) {R r : ℝ} (hR : 1 < R) (hRr : R ≤ r) :
    exteriorAreaTerm g m r ≤ exteriorAreaTerm g m R := by
  have hr : 1 < r := hR.trans_le hRr
  have hcoeff : circleLaurentCoeff g 0 r (-((m : ℤ) + 1)) =
      circleLaurentCoeff g 0 R (-((m : ℤ) + 1)) :=
    circleLaurentCoeff_eq hg hr hR _
  have hpow : (r : ℝ) ^ (-2 * ((m : ℤ) + 1)) ≤ (R : ℝ) ^ (-2 * ((m : ℤ) + 1)) := by
    have hr0 : (0 : ℝ) < r := by linarith
    have hR0 : (0 : ℝ) < R := by linarith
    have h1 : (r : ℝ) ^ (-2 * ((m : ℤ) + 1)) = (r⁻¹) ^ (2 * ((m : ℤ) + 1)) := by
      rw [inv_zpow, ← zpow_neg, neg_mul]
    have h2 : (R : ℝ) ^ (-2 * ((m : ℤ) + 1)) = (R⁻¹) ^ (2 * ((m : ℤ) + 1)) := by
      rw [inv_zpow, ← zpow_neg, neg_mul]
    rw [h1, h2]
    exact zpow_le_zpow_left₀ (by omega) (by positivity) ((inv_le_inv₀ hr0 hR0).mpr hRr)
  rw [exteriorAreaTerm, exteriorAreaTerm, hcoeff]
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Each term of the exterior area series is continuous in the radius on `(1, ∞)`. -/
theorem continuousOn_exteriorAreaTerm (h : IsExteriorHolomorphic g b₀) (m : ℕ) :
    ContinuousOn (fun r : ℝ => exteriorAreaTerm g m r) (Set.Ioi 1) := by
  have hpow : ContinuousOn (fun r : ℝ => (r : ℝ) ^ (-2 * ((m : ℤ) + 1))) (Set.Ioi 1) :=
    (continuousOn_zpow₀ (-2 * ((m : ℤ) + 1))).mono fun r hr => ne_of_gt (by
      linarith [Set.mem_Ioi.mp hr])
  have hfun : ∀ r ∈ Set.Ioi (1 : ℝ), exteriorAreaTerm g m r =
      (Real.pi * ((m : ℝ) + 1) *
          ‖circleLaurentCoeff g 0 2 (-((m : ℤ) + 1))‖ ^ 2) *
        (r : ℝ) ^ (-2 * ((m : ℤ) + 1)) := by
    intro r hr
    simp only [exteriorAreaTerm]
    rw [circleLaurentCoeff_eq h.differentiableOn hr (by norm_num : (1 : ℝ) < 2)]
  exact (continuousOn_const.mul hpow).congr hfun

namespace IsExteriorHolomorphic

variable {g : ℂ → ℂ} {b₀ : ℂ}

/-- If `g z - z` tends to `b₀` at infinity, then `g z - z` is bounded for large `z`: there are
`R0 > 0` and `C ≥ 0` with `‖g z - z‖ ≤ C` for every `‖z‖ ≥ R0`. -/
theorem exists_bound (h : IsExteriorHolomorphic g b₀) :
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

/-- For a holomorphic exterior map and `r > 1`, the circle Laurent coefficients of positive degree
are the coefficients of the identity function: `1` in degree `1` and `0` in every degree at least
`2`. -/
theorem circleLaurentCoeff_eq_id_of_pos (h : IsExteriorHolomorphic g b₀) {r : ℝ} (hr : 1 < r)
    {k : ℤ} (hk : 0 < k) :
    circleLaurentCoeff g 0 r k = if k = 1 then (1 : ℂ) else 0 := by
  obtain ⟨R0, C, -, _, hbound⟩ := h.exists_bound
  -- At a large radius `R`, split `g` into the identity and the bounded remainder `g - id`.
  have hev : ∀ᶠ R : ℝ in atTop,
      ‖circleLaurentCoeff g 0 r k - (if k = 1 then (1 : ℂ) else 0)‖ ≤ C * R ^ (-k) := by
    filter_upwards [Filter.eventually_gt_atTop (max R0 1)] with R hR
    have hR1 : 1 < R := (le_max_right R0 1).trans_lt hR
    have hRpos : 0 < R := by linarith
    have hR0le : R0 ≤ R := (le_max_left R0 1).trans hR.le
    rw [circleLaurentCoeff_eq h.differentiableOn hr hR1 k]
    have hgcont : ContinuousOn g (sphere (0 : ℂ) R) :=
      h.differentiableOn.continuousOn.mono fun z hz => by
        have hzR : ‖z‖ = R := by simpa [mem_sphere, dist_zero_right] using hz
        have : 1 < ‖z‖ := by rw [hzR]; linarith
        exact this
    have hgint : CircleIntegrable g 0 R := hgcont.circleIntegrable hRpos.le
    have hidint : CircleIntegrable (fun z : ℂ => z) 0 R :=
      continuousOn_id.circleIntegrable hRpos.le
    have hsub : circleLaurentCoeff g 0 R k - (if k = 1 then (1 : ℂ) else 0) =
        circleLaurentCoeff (fun z : ℂ => g z - z) 0 R k := by
      have hid : circleLaurentCoeff (fun z : ℂ => z) 0 R k =
          if k = 1 then (1 : ℂ) else 0 := circleLaurentCoeff_id hRpos k
      rw [← hid, ← circleLaurentCoeff_sub hgint hidint k]
    rw [hsub]
    refine norm_circleLaurentCoeff_le (M := C) hRpos.le ?_ k
    intro z hz
    have hzR : ‖z‖ = R := by simpa [mem_sphere, dist_zero_right] using hz
    have hbound' := hbound z (by rw [hzR]; exact hR0le)
    simpa [hzR] using hbound'
  have hle : ‖circleLaurentCoeff g 0 r k - (if k = 1 then (1 : ℂ) else 0)‖ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds
      (by
        have hz : Tendsto (fun R : ℝ => R ^ (-k)) atTop (𝓝 0) :=
          tendsto_zpow_atTop_zero (by omega)
        simpa [mul_comm] using hz.const_mul C)
      hev
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))

/-- For an exterior holomorphic map and `r > 1`, the degree-`1` circle Laurent coefficient is `1`
(equivalently, the coefficient of `ζ⁻¹` in the expansion at infinity is `1`). -/
theorem circleLaurentCoeff_one (h : IsExteriorHolomorphic g b₀) {r : ℝ} (hr : 1 < r) :
    circleLaurentCoeff g 0 r 1 = 1 := by
  simpa using h.circleLaurentCoeff_eq_id_of_pos hr (by norm_num : (0 : ℤ) < 1)

/-- For an exterior holomorphic map and `r > 1`, every circle Laurent coefficient of degree at
least `2` vanishes (equivalently, the coefficients of `ζ ^ (-k)` for `k ≥ 2` in the expansion at
infinity vanish). -/
theorem circleLaurentCoeff_eq_zero_of_two_le (h : IsExteriorHolomorphic g b₀) {r : ℝ}
    (hr : 1 < r) {k : ℤ} (hk : 2 ≤ k) : circleLaurentCoeff g 0 r k = 0 := by
  have hkpos : 0 < k := by omega
  have hk1 : k ≠ 1 := by omega
  simpa [hk1] using h.circleLaurentCoeff_eq_id_of_pos hr hkpos

/-- The signed-area integrand `t ↦ g (circleMap 0 r t)` is `C¹` for `r > 1`. -/
private lemma contDiff_circle_comp (h : IsExteriorHolomorphic g b₀) {r : ℝ} (hr : 1 < r) :
    ContDiff ℝ 1 (fun t : ℝ => g (circleMap 0 r t)) := by
  have hgo : IsOpen {z : ℂ | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hgC : ContDiffOn ℂ 1 g {z : ℂ | 1 < ‖z‖} := h.differentiableOn.contDiffOn hgo
  have hgR : ContDiffOn ℝ 1 g {z : ℂ | 1 < ‖z‖} := hgC.restrict_scalars ℝ
  have hmaps : MapsTo (circleMap 0 r) univ {z : ℂ | 1 < ‖z‖} := by
    intro t _
    have hnorm : ‖circleMap 0 r t‖ = r := by
      rw [norm_circleMap_zero, abs_of_pos (by linarith)]
    rw [Set.mem_ofPred_eq, hnorm]
    exact hr
  have hcomp : ContDiffOn ℝ 1 (fun t : ℝ => g (circleMap 0 r t)) univ :=
    hgR.comp (contDiff_circleMap 0 r).contDiffOn hmaps
  exact contDiffOn_univ.mp hcomp

/-- The Fourier series of the signed area of `g (r e^{iθ})`, written in terms of circle Laurent
coefficients: `π ∑ n ‖r ^ n • a n‖²` sums to the signed area. -/
theorem hasSum_mul_sq_circleLaurentCoeff_signedArea (h : IsExteriorHolomorphic g b₀) {r : ℝ}
    (hr : 1 < r) :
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
  have hL2 : MemLp (deriv γ) 2 (volume.restrict (Ioc 0 (2 * Real.pi))) :=
    hderiv_cont.memLp_restrict_Ioc 2
  have hsum := hasSum_mul_sq_fourierCoeffOn_signedArea (γ := γ) (γ' := deriv γ)
    Real.two_pi_pos hγ_ac hγ_deriv hclosed hL2
  refine hsum.congr_fun fun n => ?_
  have hfourier := zpow_smul_circleLaurentCoeff_eq_fourierCoeffOn g 0
    (by linarith : r ≠ 0) n
  have hf : AddCircle.fourierCoeffOn Real.two_pi_pos γ n =
      ((r : ℂ) ^ n) • circleLaurentCoeff g 0 r n := by
    simpa [γ] using hfourier.symm
  rw [hf]

/-- The squared norm of `r ^ n` times a circle Laurent coefficient, rewritten using the norm of
`r`. -/
private lemma norm_zpow_smul_circleLaurentCoeff_sq {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (n : ℤ) :
    ‖((r : ℂ) ^ n) • circleLaurentCoeff g 0 r n‖ ^ 2 =
      (r : ℝ) ^ (2 * n) * ‖circleLaurentCoeff g 0 r n‖ ^ 2 := by
  rw [norm_smul, Complex.norm_zpow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    mul_pow]
  congr 1
  rw [sq, ← zpow_add₀ hr.ne', show n + n = 2 * n by ring]

/-- **Splitting the signed-area Fourier series at zero.** For an exterior holomorphic map `g` and
`r > 1`, the negated area terms `-exteriorAreaTerm g m r` are summable and sum to
`signedArea (g ∘ circleMap 0 r) 0 (2π) - π r²`. The terms are nonpositive; the positive series and
its nonnegativity are recorded in `hasSum_exteriorAreaTerm` and `exteriorAreaTerm_nonneg`. -/
theorem hasSum_neg_exteriorAreaTerm (h : IsExteriorHolomorphic g b₀) {r : ℝ} (hr : 1 < r) :
    HasSum (fun m : ℕ => -exteriorAreaTerm g m r)
      (signedArea (fun t : ℝ => g (circleMap 0 r t)) 0 (2 * Real.pi) - Real.pi * r ^ 2) := by
  let F : ℤ → ℝ := fun n => Real.pi * (n : ℝ) *
    ‖((r : ℂ) ^ n) • circleLaurentCoeff g 0 r n‖ ^ 2
  have hF : HasSum F
      (signedArea (fun t : ℝ => g (circleMap 0 r t)) 0 (2 * Real.pi)) :=
    h.hasSum_mul_sq_circleLaurentCoeff_signedArea hr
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
  have hnorm := norm_zpow_smul_circleLaurentCoeff_sq (g := g) (r := r)
    (by linarith : (0 : ℝ) < r) (-((m : ℤ) + 1))
  simp only [F, exteriorAreaTerm]
  rw [hnorm]
  have hcast : ((-((m : ℤ) + 1) : ℤ) : ℝ) = -((m : ℝ) + 1) := by
    push_cast
    ring
  have hexp : (2 : ℤ) * -((m : ℤ) + 1) = -2 * ((m : ℤ) + 1) := by ring
  rw [hcast, hexp]
  ring

/-- The terms of the exterior area series are summable for every radius `r > 1`. -/
theorem summable_exteriorAreaTerm (h : IsExteriorHolomorphic g b₀) {r : ℝ} (hr : 1 < r) :
    Summable (fun m : ℕ => exteriorAreaTerm g m r) :=
  (h.hasSum_neg_exteriorAreaTerm hr).summable.neg.congr fun m => by simp

/-- The positive exterior area series converges to `exteriorAreaSeries g r` for `r > 1`. -/
theorem hasSum_exteriorAreaTerm (h : IsExteriorHolomorphic g b₀) {r : ℝ} (hr : 1 < r) :
    HasSum (fun m : ℕ => exteriorAreaTerm g m r) (exteriorAreaSeries g r) := by
  have hneg := h.hasSum_neg_exteriorAreaTerm hr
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
  exact hpos

/-- **The exterior area theorem.** For an exterior holomorphic map `g` and `r > 1`, the signed
area of the circle of radius `r` equals `π r² - N(r)`, where `N(r)` is the exterior area
series. -/
theorem signedArea_eq_pi_mul_sq_sub_exteriorAreaSeries (h : IsExteriorHolomorphic g b₀) {r : ℝ}
    (hr : 1 < r) :
    signedArea (fun t : ℝ => g (circleMap 0 r t)) 0 (2 * Real.pi) =
      Real.pi * r ^ 2 - exteriorAreaSeries g r := by
  have hneg := h.hasSum_neg_exteriorAreaTerm hr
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
theorem continuousOn_exteriorAreaSeries (h : IsExteriorHolomorphic g b₀) :
    ContinuousOn (fun r : ℝ => exteriorAreaSeries g r) (Set.Ioi 1) := by
  intro r₀ hr₀
  have hr₀' : 1 < r₀ := Set.mem_Ioi.mp hr₀
  obtain ⟨δ, hδpos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ 1 < r₀ - δ :=
    ⟨(r₀ - 1) / 2, by linarith, by linarith⟩
  have hcont : ContinuousOn (fun r : ℝ => exteriorAreaSeries g r)
      (Set.Icc (r₀ - δ) (r₀ + δ)) := by
    refine continuousOn_tsum (u := fun m => exteriorAreaTerm g m (r₀ - δ)) ?_ ?_ ?_
    · intro m
      exact (continuousOn_exteriorAreaTerm h m).mono fun r hr => by
        have h1 : r₀ - δ ≤ r := hr.1
        exact lt_of_lt_of_le hδ h1
    · exact h.summable_exteriorAreaTerm hδ
    · intro m r hr
      have h1 : r₀ - δ ≤ r := hr.1
      rw [Real.norm_of_nonneg (exteriorAreaTerm_nonneg g m r)]
      exact exteriorAreaTerm_anti h.differentiableOn m hδ h1
  have hmemo : r₀ ∈ Set.Icc (r₀ - δ) (r₀ + δ) := ⟨by linarith, by linarith⟩
  have hmem : Set.Icc (r₀ - δ) (r₀ + δ) ∈ 𝓝[Set.Ioi 1] r₀ :=
    nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith))
  exact (hcont r₀ hmemo).mono_of_mem_nhdsWithin hmem

/-- The exterior area series is antitone in the radius on `(1, ∞)`. -/
theorem antitoneOn_exteriorAreaSeries (h : IsExteriorHolomorphic g b₀) :
    AntitoneOn (fun r : ℝ => exteriorAreaSeries g r) (Set.Ioi 1) := by
  intro a ha b hb hab
  have hab' : a ≤ b := hab
  have hasum := h.summable_exteriorAreaTerm ha
  have hbsum := h.summable_exteriorAreaTerm hb
  exact hbsum.tsum_le_tsum
    (fun m => exteriorAreaTerm_anti h.differentiableOn m (Set.mem_Ioi.mp ha) hab') hasum

/-- The exterior area series tends to zero as the radius tends to infinity. -/
theorem tendsto_exteriorAreaSeries_atTop (h : IsExteriorHolomorphic g b₀) :
    Tendsto (fun r : ℝ => exteriorAreaSeries g r) atTop (𝓝 0) := by
  have hsum2 : Summable (fun m : ℕ => exteriorAreaTerm g m 2) :=
    h.summable_exteriorAreaTerm (by norm_num)
  have hterm : ∀ m : ℕ, Tendsto (fun r : ℝ => exteriorAreaTerm g m r) atTop (𝓝 0) := by
    intro m
    have hpow : Tendsto (fun r : ℝ => (r : ℝ) ^ (-2 * ((m : ℤ) + 1))) atTop (𝓝 0) := by
      have h := tendsto_zpow_atTop_zero (𝕜 := ℝ) (show -2 * ((m : ℤ) + 1) < 0 by omega)
      simpa using h
    have hconst : Tendsto (fun _ : ℝ => Real.pi * ((m : ℝ) + 1) *
        ‖circleLaurentCoeff g 0 2 (-((m : ℤ) + 1))‖ ^ 2) atTop
        (𝓝 (Real.pi * ((m : ℝ) + 1) *
          ‖circleLaurentCoeff g 0 2 (-((m : ℤ) + 1))‖ ^ 2)) :=
      tendsto_const_nhds
    have hlim : Tendsto (fun r : ℝ => (Real.pi * ((m : ℝ) + 1) *
        ‖circleLaurentCoeff g 0 2 (-((m : ℤ) + 1))‖ ^ 2) *
        (r : ℝ) ^ (-2 * ((m : ℤ) + 1))) atTop (𝓝 0) := by
      simpa using hconst.mul hpow
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with r hr
    simp only [exteriorAreaTerm]
    rw [circleLaurentCoeff_eq h.differentiableOn hr (by norm_num : (1 : ℝ) < 2)]
  have hbound : ∀ᶠ r in atTop, ∀ m : ℕ, ‖exteriorAreaTerm g m r‖ ≤ exteriorAreaTerm g m 2 := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with r hr m
    rw [Real.norm_of_nonneg (exteriorAreaTerm_nonneg g m r)]
    exact exteriorAreaTerm_anti h.differentiableOn m (by norm_num) hr
  simpa [exteriorAreaSeries] using tendsto_tsum_of_dominated_convergence hsum2 hterm hbound

end IsExteriorHolomorphic

namespace IsExteriorUnivalent

variable {g : ℂ → ℂ} {b₀ : ℂ}

/-- For `r > 1`, the signed area of the image of the circle of radius `r` is the area of the
inside of a Jordan curve, hence nonzero. -/
theorem signedArea_ne_zero (h : IsExteriorUnivalent g b₀) {r : ℝ} (hr : 1 < r) :
    signedArea (fun t : ℝ => g (circleMap 0 r t)) 0 (2 * Real.pi) ≠ 0 := by
  let γ : ℝ → ℂ := fun t => g (circleMap 0 r t)
  have hγ_cont : ContDiff ℝ 1 γ := h.toIsExteriorHolomorphic.contDiff_circle_comp hr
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
  have hh := h.toIsExteriorHolomorphic
  have hcont : ContinuousOn
      (fun r : ℝ => signedArea (fun t : ℝ => g (circleMap 0 r t)) 0 (2 * Real.pi))
      (Set.Ioi 1) := by
    have hpoly : ContinuousOn (fun r : ℝ => Real.pi * r ^ 2) (Set.Ioi 1) :=
      (continuous_const.mul (continuous_pow 2)).continuousOn
    refine (hpoly.sub hh.continuousOn_exteriorAreaSeries).congr fun r hr => ?_
    rw [Pi.sub_apply]
    exact hh.signedArea_eq_pi_mul_sq_sub_exteriorAreaSeries hr
  have hne : ∀ r ∈ Set.Ioi 1,
      signedArea (fun t : ℝ => g (circleMap 0 r t)) 0 (2 * Real.pi) ≠ 0 :=
    fun r hr => h.signedArea_ne_zero hr
  have hlarge : ∃ r ∈ Set.Ioi 1,
      0 < signedArea (fun t : ℝ => g (circleMap 0 r t)) 0 (2 * Real.pi) := by
    have hsmall : ∀ᶠ r : ℝ in atTop, exteriorAreaSeries g r < Real.pi :=
      hh.tendsto_exteriorAreaSeries_atTop.eventually (gt_mem_nhds Real.pi_pos)
    obtain ⟨r, hrN, hr2⟩ := (hsmall.and (eventually_ge_atTop (2 : ℝ))).exists
    have hr1 : 1 < r := lt_of_lt_of_le (by norm_num) hr2
    refine ⟨r, hr1, ?_⟩
    rw [hh.signedArea_eq_pi_mul_sq_sub_exteriorAreaSeries hr1]
    have hsq : (4 : ℝ) ≤ r ^ 2 := by nlinarith
    nlinarith [Real.pi_pos, hsq, hrN]
  exact isPreconnected_Ioi.lt_of_ne hcont hne hlarge hr

/-- The exterior area inequality: for `r > 1`, the area series is strictly smaller than `π r²`. -/
theorem exteriorAreaSeries_lt_pi_mul_sq (h : IsExteriorUnivalent g b₀) {r : ℝ} (hr : 1 < r) :
    exteriorAreaSeries g r < Real.pi * r ^ 2 := by
  have hpos := h.signedArea_pos hr
  rw [h.toIsExteriorHolomorphic.signedArea_eq_pi_mul_sq_sub_exteriorAreaSeries hr] at hpos
  linarith

/-- **Corollary of the exterior area theorem**: for `r > 1`, the coefficient of `ζ⁻¹` at radius
`r` (equivalently, the coefficient of `ζ⁻¹` in the expansion at infinity) has modulus at most
`1`. -/
theorem norm_circleLaurentCoeff_neg_one_le (h : IsExteriorUnivalent g b₀) {r : ℝ} (hr : 1 < r) :
    ‖circleLaurentCoeff g 0 r (-1)‖ ≤ 1 := by
  have hh := h.toIsExteriorHolomorphic
  have hterm_le : ∀ R : ℝ, 1 < R →
      Real.pi * (R : ℝ) ^ (-2 : ℤ) * ‖circleLaurentCoeff g 0 R (-1)‖ ^ 2 ≤
        Real.pi * R ^ 2 := by
    intro R hR
    have hle : exteriorAreaTerm g 0 R ≤ Real.pi * R ^ 2 :=
      ((hh.summable_exteriorAreaTerm hR).le_tsum 0
        fun j _ => exteriorAreaTerm_nonneg g j R).trans
        (h.exteriorAreaSeries_lt_pi_mul_sq hR).le
    have heq : exteriorAreaTerm g 0 R =
        Real.pi * (R : ℝ) ^ (-2 : ℤ) * ‖circleLaurentCoeff g 0 R (-1)‖ ^ 2 := by
      simp only [exteriorAreaTerm, Nat.cast_zero, zero_add, mul_one]
      ring
    rwa [heq] at hle
  have hsq_le : ∀ R : ℝ, 1 < R → ‖circleLaurentCoeff g 0 R (-1)‖ ^ 2 ≤ R ^ 4 := by
    intro R hR
    have hR0 : (0 : ℝ) < R := by linarith
    have hle := hterm_le R hR
    have h1 : (R : ℝ) ^ (-2 : ℤ) * ‖circleLaurentCoeff g 0 R (-1)‖ ^ 2 ≤ R ^ 2 := by
      have h' : Real.pi * ((R : ℝ) ^ (-2 : ℤ) * ‖circleLaurentCoeff g 0 R (-1)‖ ^ 2) ≤
          Real.pi * R ^ 2 := by
        simpa [mul_assoc] using hle
      exact le_of_mul_le_mul_left h' Real.pi_pos
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ R ^ 2)
    have hp : (R : ℝ) ^ 2 * (R : ℝ) ^ (-2 : ℤ) = 1 := by
      rw [← zpow_natCast R 2, ← zpow_add₀ hR0.ne']
      norm_num
    rw [← mul_assoc, hp, one_mul] at h2
    calc ‖circleLaurentCoeff g 0 R (-1)‖ ^ 2 ≤ R ^ 2 * R ^ 2 := h2
      _ = R ^ 4 := by ring
  -- The coefficient is independent of the radius, so let the radius tend down to `1`.
  have hev : ∀ᶠ R : ℝ in 𝓝[>] (1 : ℝ),
      ‖circleLaurentCoeff g 0 r (-1)‖ ^ 2 ≤ R ^ 4 := by
    filter_upwards [self_mem_nhdsWithin] with R hR
    have hcoeff : circleLaurentCoeff g 0 R (-1) = circleLaurentCoeff g 0 r (-1) :=
      circleLaurentCoeff_eq hh.differentiableOn hR hr (-1)
    rw [← hcoeff]
    exact hsq_le R hR
  have hlim : Tendsto (fun R : ℝ => R ^ 4) (𝓝[>] 1) (𝓝 1) := by
    have hc : ContinuousAt (fun R : ℝ => R ^ 4) 1 := (continuous_pow 4).continuousAt
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hsq : ‖circleLaurentCoeff g 0 r (-1)‖ ^ 2 ≤ 1 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim hev
  have hsq' : ‖circleLaurentCoeff g 0 r (-1)‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by simpa using hsq
  exact le_of_sq_le_sq hsq' zero_le_one

end IsExteriorUnivalent

end TauCeti

end

end
