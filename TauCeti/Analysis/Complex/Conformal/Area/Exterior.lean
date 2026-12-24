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
import TauCeti.Topology.MetricSpace.Pseudo.Defs
import TauCeti.Analysis.Complex.PlaneSeparation.Area
import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap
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
* the absolute value of the signed area is the area enclosed by the Jordan curve
  `θ ↦ g (r e^{iθ})`, so the signed area is nonzero; normalization at infinity gives positive
  signed area for large radii, and continuity in `r` then keeps the signed area positive for all
  `r > 1`, which yields the area inequality `∑ n ‖b n‖² / r ^ (2n) ≤ r ^ 2`.

The Fourier-series, termwise and series statements (`hasSum_mul_sq_circleLaurentCoeff_signedArea`,
`exteriorAreaTerm_nonneg`, `DifferentiableOn.exteriorAreaTerm_anti`,
`DifferentiableOn.continuousOn_exteriorAreaTerm`, `DifferentiableOn.summable_exteriorAreaTerm`,
`DifferentiableOn.hasSum_exteriorAreaTerm`, `DifferentiableOn.continuousOn_exteriorAreaSeries`,
`DifferentiableOn.antitoneOn_exteriorAreaSeries` and
`DifferentiableOn.tendsto_exteriorAreaSeries_atTop`) need only
`DifferentiableOn ℂ g {z | 1 < ‖z‖}` (and the Fourier series needs only analyticity near a single
circle). The coefficient identification and the area formula
`signedArea_eq_pi_mul_sq_sub_exteriorAreaSeries` need `IsExteriorHolomorphic`, that is,
holomorphy together with the normalization `g z - z → b₀` at infinity. Only nonvanishing and
positivity of the signed area and the coefficient bounds need injectivity, through
`IsExteriorUnivalent`.

## Main declarations

* `TauCeti.IsExteriorHolomorphic`, `TauCeti.IsExteriorUnivalent`: holomorphic and univalent maps on
  the exterior of the unit disc, normalized at infinity by `g z - z → b₀`.
* `TauCeti.circleLaurentCoeff_eq_of_differentiable_on_compl_closedBall` (in
  `TauCeti.Analysis.Complex.Laurent.Basic`): if `f` is holomorphic outside a closed disc, its
  circle Laurent coefficients agree at any two radii strictly greater than the disc's radius.
* `TauCeti.circleLaurentCoeff_eq_zero_of_tendsto_zero` (in
  `TauCeti.Analysis.Complex.Laurent.Basic`): if `f` is holomorphic outside a closed disc and tends
  to `0` at infinity, its nonnegative-degree circle Laurent coefficients vanish at every radius
  strictly greater than the disc's radius.
* `TauCeti.IsExteriorHolomorphic.circleLaurentCoeff_eq_ite_of_pos`,
  `TauCeti.IsExteriorHolomorphic.circleLaurentCoeff_one`,
  `TauCeti.IsExteriorHolomorphic.circleLaurentCoeff_eq_zero_of_two_le` and
  `TauCeti.IsExteriorHolomorphic.circleLaurentCoeff_zero_eq`: the Laurent coefficients of an
  exterior holomorphic map are `1` in degree `1`, `b₀` in degree `0`, and `0` in every degree at
  least `2`.
* `TauCeti.exteriorAreaTerm`, `TauCeti.exteriorAreaTerm_def`, `TauCeti.exteriorAreaSeries` and
  `TauCeti.exteriorAreaSeries_def`: the terms and the sum `N(r)` of the area series, indexed by the
  negative Laurent coefficients at radius `r`; `DifferentiableOn.exteriorAreaTerm_eq_of_one_lt`
  rewrites each term using the coefficients at any reference radius `R > 1`.
* `TauCeti.hasSum_mul_sq_circleLaurentCoeff_signedArea`: the Fourier series of the signed area.
* `DifferentiableOn.hasSum_exteriorAreaTerm`,
  `TauCeti.IsExteriorHolomorphic.hasSum_neg_exteriorAreaTerm` and
  `TauCeti.IsExteriorHolomorphic.signedArea_eq_pi_mul_sq_sub_exteriorAreaSeries`: splitting the
  Fourier series at zero gives the **exterior area theorem** `signedArea = π * r ^ 2 - N(r)`.
* `DifferentiableOn.continuousOn_exteriorAreaTerm`,
  `DifferentiableOn.continuousOn_exteriorAreaSeries`,
  `DifferentiableOn.tendsto_exteriorAreaSeries_atTop` and
  `DifferentiableOn.antitoneOn_exteriorAreaSeries`: `N` is continuous and antitone on
  `(1, ∞)` and tends to `0` at infinity.
* `AnalyticOnNhd.signedArea_ne_zero`: a map analytic on a circle and injective there has nonzero
  signed area.
* `TauCeti.IsExteriorUnivalent.signedArea_pos` and
  `TauCeti.IsExteriorUnivalent.exteriorAreaSeries_lt_pi_mul_sq`: for `r > 1` the signed area is
  positive, so `N(r) < π * r ^ 2`.
* `TauCeti.IsExteriorUnivalent.summable_mul_sq_circleLaurentCoeff_neg` and
  `TauCeti.IsExteriorUnivalent.tsum_mul_sq_circleLaurentCoeff_neg_le_one`: the general exterior
  area theorem `∑ m, (m + 1) ‖b_{-(m+1)}‖² ≤ 1`.
* `TauCeti.IsExteriorUnivalent.norm_circleLaurentCoeff_neg_one_le_one`: the `m = 0` term of the
  general area theorem, bounding the coefficient of `ζ⁻¹` at infinity by `1`.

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
  /-- `g` is injective on the exterior of the closed unit disc. -/
  injOn : Set.InjOn g {z : ℂ | 1 < ‖z‖}

/-- Exterior holomorphy is differentiability off the closed unit disc. -/
private lemma differentiableOn_compl_closedBall_one {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g {z : ℂ | 1 < ‖z‖}) :
    DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) 1)ᶜ := by
  have hset : (Metric.closedBall (0 : ℂ) 1)ᶜ = {z : ℂ | 1 < ‖z‖} := by
    rw [compl_closedBall]
    simp [dist_zero_right]
  rwa [hset]

/-- A map holomorphic outside the closed unit disc is analytic on every circle of radius `r > 1`
about `0`. -/
private lemma analyticOnNhd_sphere_of_one_lt {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g {z : ℂ | 1 < ‖z‖}) {r : ℝ} (hr : 1 < r) :
    AnalyticOnNhd ℂ g (sphere (0 : ℂ) |r|) := by
  have hgo : IsOpen {z : ℂ | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  refine (hg.analyticOnNhd hgo).mono fun z hz => ?_
  have hzr : ‖z‖ = r := by
    simpa [mem_sphere, dist_zero_right, abs_of_pos (by linarith : (0 : ℝ) < r)] using hz
  rw [Set.mem_ofPred_eq, hzr]
  exact hr

/-- An exterior holomorphic map is complex differentiable at every point `z` with `1 < ‖z‖`. -/
theorem IsExteriorHolomorphic.differentiableAt (h : IsExteriorHolomorphic g b₀) {z : ℂ}
    (hz : 1 < ‖z‖) : DifferentiableAt ℂ g z :=
  h.differentiableOn.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hz)

/-- The `m`-th term of the exterior area series at radius `r`, built from the circle Laurent
coefficient of degree `-(m + 1)` at the same radius `r`:
`π (m + 1) ‖circleLaurentCoeff g 0 r (-(m + 1))‖² r ^ (-2 (m + 1))`.
For exterior holomorphic `g` and `r > 1`, this coefficient is independent of `r` and equals the
coefficient of `ζ ^ (-(m + 1))` in the expansion at infinity
(`TauCeti.circleLaurentCoeff_eq_of_differentiable_on_compl_closedBall`). -/
def exteriorAreaTerm (g : ℂ → ℂ) (m : ℕ) (r : ℝ) : ℝ :=
  Real.pi * ((m : ℝ) + 1) *
    ‖circleLaurentCoeff g 0 r (-((m : ℤ) + 1))‖ ^ 2 * (r : ℝ) ^ (-2 * ((m : ℤ) + 1))

/-- The defining formula for each exterior area term. -/
theorem exteriorAreaTerm_def (g : ℂ → ℂ) (m : ℕ) (r : ℝ) :
    exteriorAreaTerm g m r =
      Real.pi * ((m : ℝ) + 1) *
        ‖circleLaurentCoeff g 0 r (-((m : ℤ) + 1))‖ ^ 2 *
          (r : ℝ) ^ (-2 * ((m : ℤ) + 1)) := (rfl)

/-- The exterior area series `N(r) = ∑' m, exteriorAreaTerm g m r`. The radius `r` enters both
through the circle Laurent coefficients and through the weight `r ^ (-2 (m + 1))`; for exterior
holomorphic `g` with `r > 1`, those coefficients agree with the expansion coefficients at
infinity (`TauCeti.circleLaurentCoeff_eq_of_differentiable_on_compl_closedBall`). -/
def exteriorAreaSeries (g : ℂ → ℂ) (r : ℝ) : ℝ :=
  ∑' m : ℕ, exteriorAreaTerm g m r

/-- The defining formula for the exterior area series. -/
theorem exteriorAreaSeries_def (g : ℂ → ℂ) (r : ℝ) :
    exteriorAreaSeries g r = ∑' m : ℕ, exteriorAreaTerm g m r := (rfl)

/-- Each term of the exterior area series is nonnegative for every real radius: the exponent
`-2 * (m + 1)` is even. -/
theorem exteriorAreaTerm_nonneg (g : ℂ → ℂ) (m : ℕ) (r : ℝ) :
    0 ≤ exteriorAreaTerm g m r := by
  rw [exteriorAreaTerm_def]
  have heven : Even (-2 * ((m : ℤ) + 1)) := ⟨-((m : ℤ) + 1), by ring⟩
  have hpow : 0 ≤ (r : ℝ) ^ (-2 * ((m : ℤ) + 1)) := heven.zpow_nonneg r
  exact mul_nonneg (by positivity) hpow

/-- The exterior area series is nonnegative for every radius: it is a sum of nonnegative
terms. -/
theorem exteriorAreaSeries_nonneg (g : ℂ → ℂ) (r : ℝ) : 0 ≤ exteriorAreaSeries g r :=
  tsum_nonneg fun m => exteriorAreaTerm_nonneg g m r

/-- For radii `1 < R ≤ r`, the terms of the exterior area series decrease as the radius
increases. -/
theorem _root_.DifferentiableOn.exteriorAreaTerm_anti {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g {z : ℂ | 1 < ‖z‖})
    (m : ℕ) {R r : ℝ} (hR : 1 < R) (hRr : R ≤ r) :
    exteriorAreaTerm g m r ≤ exteriorAreaTerm g m R := by
  have hr : 1 < r := hR.trans_le hRr
  have hcoeff : circleLaurentCoeff g 0 r (-((m : ℤ) + 1)) =
      circleLaurentCoeff g 0 R (-((m : ℤ) + 1)) :=
    circleLaurentCoeff_eq_of_differentiable_on_compl_closedBall (c := 0) (ρ := 1)
      zero_le_one hr hR (differentiableOn_compl_closedBall_one hg) _
  have hpow : (r : ℝ) ^ (-2 * ((m : ℤ) + 1)) ≤ (R : ℝ) ^ (-2 * ((m : ℤ) + 1)) := by
    have hr0 : (0 : ℝ) < r := by linarith
    have hR0 : (0 : ℝ) < R := by linarith
    have h1 : (r : ℝ) ^ (-2 * ((m : ℤ) + 1)) = (r⁻¹) ^ (2 * ((m : ℤ) + 1)) := by
      rw [inv_zpow, ← zpow_neg, neg_mul]
    have h2 : (R : ℝ) ^ (-2 * ((m : ℤ) + 1)) = (R⁻¹) ^ (2 * ((m : ℤ) + 1)) := by
      rw [inv_zpow, ← zpow_neg, neg_mul]
    rw [h1, h2]
    exact zpow_le_zpow_left₀ (by omega) (by positivity) ((inv_le_inv₀ hr0 hR0).mpr hRr)
  rw [exteriorAreaTerm_def, exteriorAreaTerm_def, hcoeff]
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

/-- For `r > 1` and any reference radius `R > 1`, each exterior area term is independent of the
radius up to the weight `r ^ (-2 (m + 1))`: it equals
`π (m + 1) ‖circleLaurentCoeff g 0 R (-(m + 1))‖ ^ 2 * r ^ (-2 (m + 1))`. -/
theorem _root_.DifferentiableOn.exteriorAreaTerm_eq_of_one_lt {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g {z : ℂ | 1 < ‖z‖}) (m : ℕ) {r R : ℝ} (hr : 1 < r) (hR : 1 < R) :
    exteriorAreaTerm g m r =
      (Real.pi * ((m : ℝ) + 1) *
          ‖circleLaurentCoeff g 0 R (-((m : ℤ) + 1))‖ ^ 2) *
        (r : ℝ) ^ (-2 * ((m : ℤ) + 1)) := by
  rw [exteriorAreaTerm_def,
    circleLaurentCoeff_eq_of_differentiable_on_compl_closedBall (c := 0) (ρ := 1)
      zero_le_one hr hR (differentiableOn_compl_closedBall_one hg) _]

/-- Each term of the exterior area series is continuous in the radius on `(1, ∞)`. -/
theorem _root_.DifferentiableOn.continuousOn_exteriorAreaTerm {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g {z : ℂ | 1 < ‖z‖}) (m : ℕ) :
    ContinuousOn (fun r : ℝ => exteriorAreaTerm g m r) (Set.Ioi 1) := by
  have hpow : ContinuousOn (fun r : ℝ => (r : ℝ) ^ (-2 * ((m : ℤ) + 1))) (Set.Ioi 1) :=
    (continuousOn_zpow₀ (-2 * ((m : ℤ) + 1))).mono fun r hr => ne_of_gt (by
      linarith [Set.mem_Ioi.mp hr])
  exact (continuousOn_const.mul hpow).congr fun r hr =>
    hg.exteriorAreaTerm_eq_of_one_lt m (R := 2) (Set.mem_Ioi.mp hr) (by norm_num)

/-- The signed-area integrand `t ↦ g (circleMap c R t)` is `C¹` when `g` is analytic on the circle
`|z - c| = |R|`. -/
private lemma contDiff_circle_comp {g : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hg : AnalyticOnNhd ℂ g (sphere c |R|)) :
    ContDiff ℝ 1 (fun t : ℝ => g (circleMap c R t)) := by
  simpa [Function.comp_def] using hg.contDiff_comp_circleMap (c := c) (R := R) (n := 1)

/-- The curve `t ↦ g (circleMap c R t)` is `C¹`, absolutely continuous on `[0, 2π]`, and closed,
when `g` is analytic on the circle `|z - c| = |R|`. -/
private lemma curve_facts {g : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hg : AnalyticOnNhd ℂ g (sphere c |R|)) :
    ContDiff ℝ 1 (fun t : ℝ => g (circleMap c R t)) ∧
      AbsolutelyContinuousOnInterval (fun t : ℝ => g (circleMap c R t)) 0 (2 * Real.pi) ∧
      (fun t : ℝ => g (circleMap c R t)) 0 =
        (fun t : ℝ => g (circleMap c R t)) (2 * Real.pi) := by
  have hcont : ContDiff ℝ 1 (fun t : ℝ => g (circleMap c R t)) := contDiff_circle_comp hg
  have hac : AbsolutelyContinuousOnInterval (fun t : ℝ => g (circleMap c R t)) 0 (2 * Real.pi) :=
    hcont.contDiffOn.absolutelyContinuousOnInterval
  have hclosed : (fun t : ℝ => g (circleMap c R t)) 0 =
      (fun t : ℝ => g (circleMap c R t)) (2 * Real.pi) := by
    simp [circleMap, Complex.exp_two_pi_mul_I]
  exact ⟨hcont, hac, hclosed⟩

/-- The Fourier series of the signed area of `g (c + R e^{iθ})`, written in terms of circle Laurent
coefficients: `π ∑ n ‖R ^ n • a n‖²` sums to the signed area, for `g` analytic on the circle of
radius `|R|` about `c` with `R ≠ 0`. -/
theorem hasSum_mul_sq_circleLaurentCoeff_signedArea {g : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : R ≠ 0)
    (hg : AnalyticOnNhd ℂ g (sphere c |R|)) :
    HasSum (fun n : ℤ => Real.pi * (n : ℝ) *
      ‖((R : ℂ) ^ n) • circleLaurentCoeff g c R n‖ ^ 2)
      (signedArea (fun t : ℝ => g (circleMap c R t)) 0 (2 * Real.pi)) := by
  let γ : ℝ → ℂ := fun t => g (circleMap c R t)
  obtain ⟨hγ_cont, hγ_ac, hclosed⟩ := curve_facts (c := c) (R := R) hg
  have hγ_deriv : ∀ᵐ t : ℝ, t ∈ uIoc 0 (2 * Real.pi) → HasDerivAt γ (deriv γ t) t := by
    filter_upwards with t _
    exact (hγ_cont.differentiable one_ne_zero t).hasDerivAt
  have hderiv_cont : Continuous (deriv γ) :=
    hγ_cont.continuous_deriv (le_refl (1 : WithTop ℕ∞))
  have hL2 : MemLp (deriv γ) 2 (volume.restrict (Ioc 0 (2 * Real.pi))) :=
    hderiv_cont.memLp_restrict_Ioc 2
  have hsum := hasSum_mul_sq_fourierCoeffOn_signedArea (γ := γ) (γ' := deriv γ)
    Real.two_pi_pos hγ_ac hγ_deriv hclosed hL2
  refine hsum.congr_fun fun n => ?_
  have hfourier := zpow_smul_circleLaurentCoeff_eq_fourierCoeffOn g c hR n
  have hf : AddCircle.fourierCoeffOn Real.two_pi_pos γ n =
      ((R : ℂ) ^ n) • circleLaurentCoeff g c R n := by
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

/-- The negative-degree terms of the signed-area Fourier series are the negatives of the exterior
area terms. -/
private lemma fourierTerm_neg_eq_neg_exteriorAreaTerm {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (m : ℕ) :
    Real.pi * ((-((m : ℤ) + 1) : ℤ) : ℝ) *
        ‖((r : ℂ) ^ (-((m : ℤ) + 1))) • circleLaurentCoeff g 0 r (-((m : ℤ) + 1))‖ ^ 2 =
      -exteriorAreaTerm g m r := by
  have hnorm := norm_zpow_smul_circleLaurentCoeff_sq (g := g) (r := r) hr (-((m : ℤ) + 1))
  rw [exteriorAreaTerm_def, hnorm]
  have hcast : ((-((m : ℤ) + 1) : ℤ) : ℝ) = -((m : ℝ) + 1) := by
    push_cast
    ring
  have hexp : (2 : ℤ) * -((m : ℤ) + 1) = -2 * ((m : ℤ) + 1) := by ring
  rw [hcast, hexp]
  ring

/-- The negative-index part of the signed-area Fourier series is summable when `g` is holomorphic
outside the closed unit disc. -/
private lemma summable_neg_exteriorAreaTerm_of_differentiableOn {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g {z : ℂ | 1 < ‖z‖}) {r : ℝ} (hr : 1 < r) :
    Summable (fun m : ℕ => -exteriorAreaTerm g m r) := by
  let F : ℤ → ℝ := fun n => Real.pi * (n : ℝ) *
    ‖((r : ℂ) ^ n) • circleLaurentCoeff g 0 r n‖ ^ 2
  have hF : Summable F :=
    (hasSum_mul_sq_circleLaurentCoeff_signedArea (c := 0) (R := r) (by linarith : r ≠ 0)
      (analyticOnNhd_sphere_of_one_lt hg hr)).summable
  have hinj : Function.Injective (fun m : ℕ => -((m : ℤ) + 1)) := by
    intro a b hab
    have h : (a : ℤ) + 1 = (b : ℤ) + 1 := by
      have := congrArg Neg.neg hab
      simpa using this
    have : (a : ℤ) = (b : ℤ) := by omega
    exact_mod_cast this
  have hcomp : Summable (fun m : ℕ => F (-((m : ℤ) + 1))) := hF.comp_injective hinj
  refine hcomp.congr fun m => ?_
  simpa [F] using fourierTerm_neg_eq_neg_exteriorAreaTerm (g := g) (r := r) (by linarith) m

/-- The terms of the exterior area series are summable for every radius `r > 1` when `g` is
holomorphic outside the closed unit disc. -/
theorem _root_.DifferentiableOn.summable_exteriorAreaTerm {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g {z : ℂ | 1 < ‖z‖}) {r : ℝ} (hr : 1 < r) :
    Summable (fun m : ℕ => exteriorAreaTerm g m r) :=
  (summable_neg_exteriorAreaTerm_of_differentiableOn hg hr).neg.congr fun m => by simp

/-- The nonnegative exterior area series converges to `exteriorAreaSeries g r` for `r > 1` when `g`
is holomorphic outside the closed unit disc. -/
theorem _root_.DifferentiableOn.hasSum_exteriorAreaTerm {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g {z : ℂ | 1 < ‖z‖}) {r : ℝ} (hr : 1 < r) :
    HasSum (fun m : ℕ => exteriorAreaTerm g m r) (exteriorAreaSeries g r) := by
  rw [exteriorAreaSeries_def]
  exact (hg.summable_exteriorAreaTerm hr).hasSum

/-- The exterior area series is continuous on `(1, ∞)` when `g` is holomorphic outside the closed
unit disc. -/
theorem _root_.DifferentiableOn.continuousOn_exteriorAreaSeries {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g {z : ℂ | 1 < ‖z‖}) :
    ContinuousOn (fun r : ℝ => exteriorAreaSeries g r) (Set.Ioi 1) := by
  intro r₀ hr₀
  have hr₀' : 1 < r₀ := Set.mem_Ioi.mp hr₀
  obtain ⟨δ, hδpos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ 1 < r₀ - δ :=
    ⟨(r₀ - 1) / 2, by linarith, by linarith⟩
  have hcont : ContinuousOn (fun r : ℝ => exteriorAreaSeries g r)
      (Set.Icc (r₀ - δ) (r₀ + δ)) := by
    refine continuousOn_tsum (u := fun m => exteriorAreaTerm g m (r₀ - δ)) ?_ ?_ ?_
    · intro m
      exact (hg.continuousOn_exteriorAreaTerm m).mono fun r hr => by
        have h1 : r₀ - δ ≤ r := hr.1
        exact lt_of_lt_of_le hδ h1
    · exact hg.summable_exteriorAreaTerm hδ
    · intro m r hr
      have h1 : r₀ - δ ≤ r := hr.1
      rw [Real.norm_of_nonneg (exteriorAreaTerm_nonneg g m r)]
      exact hg.exteriorAreaTerm_anti m hδ h1
  have hmemo : r₀ ∈ Set.Icc (r₀ - δ) (r₀ + δ) := ⟨by linarith, by linarith⟩
  have hmem : Set.Icc (r₀ - δ) (r₀ + δ) ∈ 𝓝[Set.Ioi 1] r₀ :=
    nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith))
  exact (hcont r₀ hmemo).mono_of_mem_nhdsWithin hmem

/-- The exterior area series is antitone in the radius on `(1, ∞)` when `g` is holomorphic outside
the closed unit disc. -/
theorem _root_.DifferentiableOn.antitoneOn_exteriorAreaSeries {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g {z : ℂ | 1 < ‖z‖}) :
    AntitoneOn (fun r : ℝ => exteriorAreaSeries g r) (Set.Ioi 1) := by
  intro a ha b hb hab
  have hab' : a ≤ b := hab
  have hasum := hg.summable_exteriorAreaTerm (Set.mem_Ioi.mp ha)
  have hbsum := hg.summable_exteriorAreaTerm (Set.mem_Ioi.mp hb)
  exact hbsum.tsum_le_tsum
    (fun m => hg.exteriorAreaTerm_anti m (Set.mem_Ioi.mp ha) hab') hasum

/-- The exterior area series tends to zero as the radius tends to infinity when `g` is holomorphic
outside the closed unit disc. -/
theorem _root_.DifferentiableOn.tendsto_exteriorAreaSeries_atTop {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g {z : ℂ | 1 < ‖z‖}) :
    Tendsto (fun r : ℝ => exteriorAreaSeries g r) atTop (𝓝 0) := by
  have hsum2 : Summable (fun m : ℕ => exteriorAreaTerm g m 2) :=
    hg.summable_exteriorAreaTerm (by norm_num)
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
    exact (hg.exteriorAreaTerm_eq_of_one_lt m (R := 2) hr (by norm_num)).symm
  have hbound : ∀ᶠ r in atTop, ∀ m : ℕ, ‖exteriorAreaTerm g m r‖ ≤ exteriorAreaTerm g m 2 := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with r hr m
    rw [Real.norm_of_nonneg (exteriorAreaTerm_nonneg g m r)]
    exact hg.exteriorAreaTerm_anti m (by norm_num) hr
  simpa [exteriorAreaSeries_def] using tendsto_tsum_of_dominated_convergence hsum2 hterm hbound

namespace IsExteriorHolomorphic

variable {g : ℂ → ℂ} {b₀ : ℂ}

/-- `g z - z - b₀` tends to `0` at infinity. -/
private lemma tendsto_sub_sub_const (h : IsExteriorHolomorphic g b₀) :
    Tendsto (fun z : ℂ => g z - z - b₀) (cocompact ℂ) (𝓝 0) := by
  have hsub := h.tendsto_sub.sub_const b₀
  simpa using hsub

/-- `g` is continuous on every circle of radius `r > 1`. -/
private lemma continuousOn_sphere (h : IsExteriorHolomorphic g b₀) {r : ℝ} (hr : 1 < r) :
    ContinuousOn g (sphere (0 : ℂ) r) :=
  h.differentiableOn.continuousOn.mono fun z hz => by
    have hzr : ‖z‖ = r := by simpa [mem_sphere, dist_zero_right] using hz
    rw [Set.mem_ofPred_eq, hzr]
    exact hr

/-- Splitting `g` into the linear term `z + b₀` and the remainder `g z - z - b₀`, which tends to
`0` at infinity. -/
private lemma circleLaurentCoeff_eq_id_add_const_add (h : IsExteriorHolomorphic g b₀) {r : ℝ}
    (hr : 1 < r) (k : ℤ) :
    circleLaurentCoeff g 0 r k =
      circleLaurentCoeff (fun z : ℂ => z + b₀) 0 r k +
        circleLaurentCoeff (fun z : ℂ => g z - z - b₀) 0 r k := by
  have hr0 : 0 < r := by linarith
  have hg_eq : g = fun z : ℂ => (z + b₀) + (g z - z - b₀) := by
    funext z
    ring
  have hlin : CircleIntegrable (fun z : ℂ => z + b₀) 0 r :=
    (continuousOn_id.add continuousOn_const).circleIntegrable hr0.le
  have hrem : CircleIntegrable (fun z : ℂ => g z - z - b₀) 0 r :=
    ((h.continuousOn_sphere hr).sub continuousOn_id).sub continuousOn_const
      |>.circleIntegrable hr0.le
  exact (congrArg (fun f : ℂ → ℂ => circleLaurentCoeff f 0 r k) hg_eq).trans
    (circleLaurentCoeff_add hlin hrem k)

/-- The remainder `g z - z - b₀` is holomorphic outside the closed unit disc. -/
private lemma differentiableOn_sub_sub_const (h : IsExteriorHolomorphic g b₀) :
    DifferentiableOn ℂ (fun z : ℂ => g z - z - b₀) {z : ℂ | 1 < ‖z‖} :=
  (h.differentiableOn.sub differentiableOn_id).sub (differentiableOn_const b₀)

/-- For an exterior holomorphic map and `r > 1`, every nonnegative-degree circle Laurent coefficient
is `1` in degree `1`, `b₀` in degree `0`, and `0` in every other nonnegative degree. -/
private lemma circleLaurentCoeff_eq_add_ite_of_nonneg (h : IsExteriorHolomorphic g b₀) {r : ℝ}
    (hr : 1 < r) {k : ℤ} (hk : 0 ≤ k) :
    circleLaurentCoeff g 0 r k =
      (if k = 1 then (1 : ℂ) else 0) + (if k = 0 then b₀ else 0) := by
  have hr0 : 0 < r := by linarith
  have hrem : circleLaurentCoeff (fun z : ℂ => g z - z - b₀) 0 r k = 0 :=
    circleLaurentCoeff_eq_zero_of_tendsto_zero (c := 0) (ρ := 1) zero_le_one hr
      (differentiableOn_compl_closedBall_one h.differentiableOn_sub_sub_const)
      h.tendsto_sub_sub_const hk
  rw [h.circleLaurentCoeff_eq_id_add_const_add hr k, circleLaurentCoeff_id_add_const b₀ 0 hr0 k,
    hrem, add_zero]
  simp

/-- For an exterior holomorphic map and `r > 1`, the positive-degree circle Laurent coefficients
are those of the identity: `1` in degree `1` and `0` in every degree at least `2`. -/
theorem circleLaurentCoeff_eq_ite_of_pos (h : IsExteriorHolomorphic g b₀) {r : ℝ} (hr : 1 < r)
    {k : ℤ} (hk : 0 < k) :
    circleLaurentCoeff g 0 r k = if k = 1 then (1 : ℂ) else 0 := by
  have hk0 : k ≠ 0 := by omega
  rw [h.circleLaurentCoeff_eq_add_ite_of_nonneg hr hk.le]
  simp [hk0]

/-- For an exterior holomorphic map and `r > 1`, the degree-`1` circle Laurent coefficient is `1`
(equivalently, the coefficient of `ζ` in the expansion at infinity is `1`). -/
theorem circleLaurentCoeff_one (h : IsExteriorHolomorphic g b₀) {r : ℝ} (hr : 1 < r) :
    circleLaurentCoeff g 0 r 1 = 1 := by
  simpa using h.circleLaurentCoeff_eq_ite_of_pos hr (by norm_num : (0 : ℤ) < 1)

/-- For an exterior holomorphic map and `r > 1`, every circle Laurent coefficient of degree at
least `2` vanishes (equivalently, the coefficients of `ζ ^ k` for `k ≥ 2` in the expansion at
infinity vanish). -/
theorem circleLaurentCoeff_eq_zero_of_two_le (h : IsExteriorHolomorphic g b₀) {r : ℝ}
    (hr : 1 < r) {k : ℤ} (hk : 2 ≤ k) : circleLaurentCoeff g 0 r k = 0 := by
  have hkpos : 0 < k := by omega
  have hk1 : k ≠ 1 := by omega
  simpa [hk1] using h.circleLaurentCoeff_eq_ite_of_pos hr hkpos

/-- For an exterior holomorphic map and `r > 1`, the degree-`0` circle Laurent coefficient is the
normalization constant `b₀`: `circleLaurentCoeff g 0 r 0 = b₀`. -/
theorem circleLaurentCoeff_zero_eq (h : IsExteriorHolomorphic g b₀) {r : ℝ} (hr : 1 < r) :
    circleLaurentCoeff g 0 r 0 = b₀ := by
  rw [h.circleLaurentCoeff_eq_add_ite_of_nonneg hr le_rfl]
  simp

/-- **Splitting the signed-area Fourier series at zero.** For an exterior holomorphic map `g` and
`r > 1`, the negated area terms `-exteriorAreaTerm g m r` are summable and sum to
`signedArea (g ∘ circleMap 0 r) 0 (2π) - π r²`. The terms are nonpositive; the nonnegative series
and its nonnegativity are recorded in `DifferentiableOn.hasSum_exteriorAreaTerm` and
`exteriorAreaTerm_nonneg`. -/
theorem hasSum_neg_exteriorAreaTerm (h : IsExteriorHolomorphic g b₀) {r : ℝ} (hr : 1 < r) :
    HasSum (fun m : ℕ => -exteriorAreaTerm g m r)
      (signedArea (fun t : ℝ => g (circleMap 0 r t)) 0 (2 * Real.pi) - Real.pi * r ^ 2) := by
  let F : ℤ → ℝ := fun n => Real.pi * (n : ℝ) *
    ‖((r : ℂ) ^ n) • circleLaurentCoeff g 0 r n‖ ^ 2
  have hF : HasSum F
      (signedArea (fun t : ℝ => g (circleMap 0 r t)) 0 (2 * Real.pi)) :=
    hasSum_mul_sq_circleLaurentCoeff_signedArea (by linarith : r ≠ 0)
      (analyticOnNhd_sphere_of_one_lt h.differentiableOn hr)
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
  simpa [F] using (fourierTerm_neg_eq_neg_exteriorAreaTerm (g := g) (r := r) (by linarith) m).symm

/-- **The exterior area theorem.** For an exterior holomorphic map `g` and `r > 1`, the signed
area of the image under `g` of the circle of radius `r` equals `π r² - N(r)`, where `N(r)` is the
exterior area series. -/
theorem signedArea_eq_pi_mul_sq_sub_exteriorAreaSeries (h : IsExteriorHolomorphic g b₀) {r : ℝ}
    (hr : 1 < r) :
    signedArea (fun t : ℝ => g (circleMap 0 r t)) 0 (2 * Real.pi) =
      Real.pi * r ^ 2 - exteriorAreaSeries g r := by
  have huniq := (h.hasSum_neg_exteriorAreaTerm hr).unique
    (h.differentiableOn.hasSum_exteriorAreaTerm hr).neg
  linarith

end IsExteriorHolomorphic

namespace IsExteriorUnivalent

variable {g : ℂ → ℂ} {b₀ : ℂ}

/-- For a map `g` analytic on the circle of radius `|r|` about `0` and injective there, with
`r ≠ 0`, the signed area of the image of the circle is nonzero: its absolute value is the area
enclosed by the Jordan curve the image traces. -/
theorem _root_.AnalyticOnNhd.signedArea_ne_zero {g : ℂ → ℂ} {r : ℝ}
    (hg : AnalyticOnNhd ℂ g (sphere (0 : ℂ) |r|)) (hr : r ≠ 0)
    (hinj : Set.InjOn g (sphere (0 : ℂ) |r|)) :
    signedArea (fun t : ℝ => g (circleMap 0 r t)) 0 (2 * Real.pi) ≠ 0 := by
  let γ : ℝ → ℂ := fun t => g (circleMap 0 r t)
  obtain ⟨_, hγ_ac, hclosed⟩ := curve_facts (c := 0) (R := r) hg
  have hinj_circle : InjOn (circleMap (0 : ℂ) r) (Set.Ico 0 (2 * Real.pi)) :=
    injOn_circleMap_of_abs_sub_le' hr (by linarith [Real.two_pi_pos])
  have hmaps : MapsTo (circleMap (0 : ℂ) r) (Set.Ico 0 (2 * Real.pi)) (sphere (0 : ℂ) |r|) := by
    intro t _
    rw [mem_sphere, dist_zero_right, norm_circleMap_zero]
  have hinjγ : InjOn γ (Set.Ico 0 (2 * Real.pi)) := hinj.comp hinj_circle hmaps
  have hvol := hγ_ac.abs_signedArea_eq_volume_real Real.two_pi_pos hclosed hinjγ
  have hjordan : IsJordanCurve (γ '' uIcc 0 (2 * Real.pi)) :=
    hγ_ac.isJordanCurve_image_uIcc Real.two_pi_pos hclosed hinjγ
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
    refine (hpoly.sub hh.differentiableOn.continuousOn_exteriorAreaSeries).congr fun r hr => ?_
    rw [Pi.sub_apply]
    exact hh.signedArea_eq_pi_mul_sq_sub_exteriorAreaSeries hr
  have hne : ∀ r ∈ Set.Ioi 1,
      signedArea (fun t : ℝ => g (circleMap 0 r t)) 0 (2 * Real.pi) ≠ 0 := by
    intro r hr
    have hr1 : 1 < r := Set.mem_Ioi.mp hr
    exact AnalyticOnNhd.signedArea_ne_zero
      (analyticOnNhd_sphere_of_one_lt hh.differentiableOn hr1) (by linarith : r ≠ 0)
      (h.injOn.mono fun z hz => by
        rw [mem_sphere, dist_zero_right, abs_of_pos (by linarith : (0 : ℝ) < r)] at hz
        rw [Set.mem_ofPred_eq, hz]
        exact hr1)
  have hlarge : ∃ r ∈ Set.Ioi 1,
      0 < signedArea (fun t : ℝ => g (circleMap 0 r t)) 0 (2 * Real.pi) := by
    have hsmall : ∀ᶠ r : ℝ in atTop, exteriorAreaSeries g r < Real.pi :=
      hh.differentiableOn.tendsto_exteriorAreaSeries_atTop.eventually (gt_mem_nhds Real.pi_pos)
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

/-- **The exterior area theorem, finite partial sums.** For an exterior univalent map `g` and
`r > 1`, every finite partial sum of `(m + 1) * ‖circleLaurentCoeff g 0 r (-(m + 1))‖ ^ 2` is at
most `1`. -/
private lemma sum_range_mul_sq_circleLaurentCoeff_neg_le_one (h : IsExteriorUnivalent g b₀)
    {r : ℝ} (hr : 1 < r) (N : ℕ) :
    ∑ m ∈ Finset.range N, ((m : ℝ) + 1) *
      ‖circleLaurentCoeff g 0 r (-((m : ℤ) + 1))‖ ^ 2 ≤ 1 := by
  have hh := h.toIsExteriorHolomorphic
  let S : ℕ → ℝ := fun m => ((m : ℝ) + 1) *
    ‖circleLaurentCoeff g 0 r (-((m : ℤ) + 1))‖ ^ 2
  have hbound : ∀ s : ℝ, 1 < s →
      ∑ m ∈ Finset.range N, S m * s ^ (-2 * ((m : ℤ) + 1)) < s ^ 2 := by
    intro s hs
    have hcoeff : ∀ m : ℕ,
        circleLaurentCoeff g 0 s (-((m : ℤ) + 1)) =
          circleLaurentCoeff g 0 r (-((m : ℤ) + 1)) :=
      fun m => circleLaurentCoeff_eq_of_differentiable_on_compl_closedBall (c := 0) (ρ := 1)
        zero_le_one hs hr (differentiableOn_compl_closedBall_one hh.differentiableOn) _
    have hpartial : ∑ m ∈ Finset.range N, exteriorAreaTerm g m s ≤ exteriorAreaSeries g s :=
      (hh.differentiableOn.summable_exteriorAreaTerm hs).sum_le_tsum (Finset.range N)
        fun m _ => exteriorAreaTerm_nonneg g m s
    have hlt := hpartial.trans_lt (h.exteriorAreaSeries_lt_pi_mul_sq hs)
    have hfact : ∑ m ∈ Finset.range N, exteriorAreaTerm g m s =
        Real.pi * ∑ m ∈ Finset.range N, S m * s ^ (-2 * ((m : ℤ) + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [exteriorAreaTerm_def]
      simp only [S]
      rw [hcoeff m]
      ring
    rw [hfact] at hlt
    exact lt_of_mul_lt_mul_left hlt Real.pi_pos.le
  have hlim : Tendsto (fun s : ℝ => ∑ m ∈ Finset.range N, S m * s ^ (-2 * ((m : ℤ) + 1)))
      (𝓝[>] (1 : ℝ)) (𝓝 (∑ m ∈ Finset.range N, S m)) := by
    refine tendsto_finsetSum (Finset.range N) fun a _ => ?_
    have hp : Tendsto (fun s : ℝ => s ^ (-2 * ((a : ℤ) + 1)))
        (𝓝[>] (1 : ℝ)) (𝓝 1) := by
      have hc : ContinuousAt (fun s : ℝ => s ^ (-2 * ((a : ℤ) + 1))) 1 :=
        continuousAt_zpow₀ 1 _ (Or.inl one_ne_zero)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa using hp.const_mul (S a)
  have hlim' : Tendsto (fun s : ℝ => s ^ 2) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
    have hc : ContinuousAt (fun s : ℝ => s ^ 2) 1 := (continuous_pow 2).continuousAt
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto hlim hlim' <| by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hbound s hs).le

/-- **The exterior area theorem, coefficient form.** For an exterior univalent map `g` and
`r > 1`, the series `∑ m, (m + 1) * ‖b_{-(m+1)}‖ ^ 2` of the exterior Laurent coefficients is
summable. -/
theorem summable_mul_sq_circleLaurentCoeff_neg (h : IsExteriorUnivalent g b₀) {r : ℝ}
    (hr : 1 < r) :
    Summable (fun m : ℕ => ((m : ℝ) + 1) *
      ‖circleLaurentCoeff g 0 r (-((m : ℤ) + 1))‖ ^ 2) :=
  summable_of_sum_range_le (fun m => by positivity)
    (h.sum_range_mul_sq_circleLaurentCoeff_neg_le_one hr)

/-- **The exterior area theorem, coefficient form.** For an exterior univalent map `g` and
`r > 1`, `∑ m, (m + 1) * ‖b_{-(m+1)}‖ ^ 2 ≤ 1`, where `b_{-(m+1)}` is the coefficient of
`ζ ^ (-(m + 1))` in the expansion at infinity. -/
theorem tsum_mul_sq_circleLaurentCoeff_neg_le_one (h : IsExteriorUnivalent g b₀) {r : ℝ}
    (hr : 1 < r) :
    (∑' m : ℕ, ((m : ℝ) + 1) *
      ‖circleLaurentCoeff g 0 r (-((m : ℤ) + 1))‖ ^ 2) ≤ 1 :=
  Real.tsum_le_of_sum_range_le (fun m => by positivity)
    (h.sum_range_mul_sq_circleLaurentCoeff_neg_le_one hr)

/-- **Corollary of the exterior area theorem**: for `r > 1`, the coefficient of `ζ⁻¹` at radius
`r` (equivalently, the coefficient of `ζ⁻¹` in the expansion at infinity) has modulus at most
`1`. -/
theorem norm_circleLaurentCoeff_neg_one_le_one (h : IsExteriorUnivalent g b₀) {r : ℝ}
    (hr : 1 < r) :
    ‖circleLaurentCoeff g 0 r (-1)‖ ≤ 1 := by
  have hsum := h.summable_mul_sq_circleLaurentCoeff_neg hr
  have hle := h.tsum_mul_sq_circleLaurentCoeff_neg_le_one hr
  have h0 : ‖circleLaurentCoeff g 0 r (-1)‖ ^ 2 ≤
      ∑' m : ℕ, ((m : ℝ) + 1) *
        ‖circleLaurentCoeff g 0 r (-((m : ℤ) + 1))‖ ^ 2 := by
    have hterm := hsum.le_tsum 0 (fun m _ => by positivity)
    simpa using hterm
  have hsq : ‖circleLaurentCoeff g 0 r (-1)‖ ^ 2 ≤ 1 := h0.trans hle
  have hsq' : ‖circleLaurentCoeff g 0 r (-1)‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by simpa using hsq
  exact le_of_sq_le_sq hsq' zero_le_one

end IsExteriorUnivalent

end TauCeti

end

end
