/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing
public import TauCeti.Analysis.Sobolev.Conformal.BandChart.MulLeft
public import TauCeti.Analysis.Sobolev.Conformal.BandChart.OfAeMem
public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Translate
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Transfer
import TauCeti.Analysis.Complex.RealChart.Mul
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Affine
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex.EquivRealProd

/-!
# Gluing a cylinder operator into an end of a sphere with moving input ends

A sphere with moving input ends is the plane minus the centers `c i` of its input ends, with
nonzero scales `a i`, and an output end at `∞`; the associativity family of the pair-of-pants
product lives on such spheres. Its ends are charted by `TauCeti.Floer.movingEndChart c a e`: the
input end `i` by `ψ_i = realChart (z ↦ c i + a i φ₀(z))`, the output end by the positive end chart
`φ'_∞` of the pair of pants. Gluing a Floer cylinder that breaks off an end `e` needs a right
inverse of the linearized operator along the pre-glued map, bounded independently of the neck
length. This file states that estimate for first-order operators on the sphere minus the centers,
realized on `W^{1,2}_0` of the cylindrical weight `ρ = TauCeti.Floer.movingEndsWeight c`, into
whose end `e` the operator of a cylinder is glued
(`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_movingEndGluing`), by supplying
the two inputs of the gluing estimate on a domain with a conformal band chart,
`TauCeti.ConformalBandChart.exists_forall_ge_exists_rightInverse_jetOperator_endGluing`.

* **The ends as band charts.** Each end chart is a conformal band chart of the sphere minus the
  centers (`TauCeti.Floer.movingEndBandChart`): the output end chart is the band chart `φ'_∞` of the
  pair of pants, and the input end chart `ψ_i` is the band chart `φ'_0` of the end `0` of the pair
  of pants moved by `w ↦ c i + a i w` (`TauCeti.ConformalBandChart.mulLeft`,
  `TauCeti.ConformalBandChart.translate`), each read on the sphere minus the centers, which has
  full measure (`TauCeti.ConformalBandChart.ofAeMem`). Its chart is the end chart
  (`TauCeti.Floer.movingEndBandChart_chart`), its first band coordinate is the longitudinal
  coordinate of the end (`TauCeti.Floer.fst_movingEndBandChart_bandCoord`), its center is the
  center of the end (`TauCeti.Floer.movingEndBandChart_center`) and its conformal scale is
  `2π |w - c_e|` at the point `w` it reaches (`TauCeti.Floer.movingEndBandChart_scale`). If the
  discs `|w - c i| < |a i| / 2` are disjoint and inside the disc `|w| ≤ 2 exp (2π)`, the weighted
  conformal scale `r √ρ` is bounded beyond the height `2` of every end
  (`TauCeti.Floer.exists_forall_movingEndBandChart_scale_mul_sqrt_le`). It is at least `1` beyond
  the height `0` of every end (`TauCeti.Floer.one_le_movingEndBandChart_scale_mul_sqrt`), and the
  chart of an end leaves every compact subset of the sphere minus the centers
  (`TauCeti.Floer.exists_forall_le_fst_movingEndBandChart_chart_notMem`): the further inputs of
  the index of glued operators, in
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Gluing.Index`. Far out on an input end
  whose center is distinct from the others, `r √ρ` tends to `2π`
  (`TauCeti.Floer.tendsto_movingEndBandChart_some_scale_mul_sqrt_movingEndsWeight`), the factor
  that relates the jet coefficients of the transfer on `W^{1,2}` and on `W^{1,p}` there.
* **The far-end transfer.** The cutoff of the end `e` at the height `3`
  (`TauCeti.Floer.movingEndFarCutoff`) is the end cutoff `TauCeti.Floer.endCutoff` of the pair of
  pants, read on an input end `i` through `w ↦ (w - c i) / a i`. It is radial about the center of
  the end, vanishes below the height `2` and is `1` beyond the height `4` of the end. Its
  derivative decays like the inverse distance to the center, and its support avoids the other
  centers. So the jet coefficient of the
  transfer along the end chart with this cutoff is bounded
  (`TauCeti.Floer.exists_forall_norm_transferCoeff_movingEndFarCutoff_le`), vanishes below the
  height `2` (`TauCeti.Floer.transferCoeff_movingEndFarCutoff_of_le_two`) and, beyond the height
  `4`, is that of the cutoff `1` (`TauCeti.Floer.transferCoeff_movingEndFarCutoff_of_four_le`),
  and the transfer is a bounded operator `TauCeti.Floer.movingEndFarTransfer` from
  `W^{1,2}(ℝ × S¹, V)` to `W^{1,2}_0` of the sphere minus the centers.

The hypotheses on the centers and scales are those of the Fredholm theory on spheres with moving
input ends, which the members of the associativity family satisfy
(`TauCeti.Floer.associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le`).

## Main definitions

* `TauCeti.Floer.movingEndBandChart`: the chart of an end of a sphere with moving input ends, as a
  conformal band chart of the sphere minus the centers.
* `TauCeti.Floer.movingEndFarCutoff`: the cutoff of an end at the height `3`.
* `TauCeti.Floer.movingEndFarTransfer`: the transfer along the end chart with that cutoff, from
  `W^{1,2}` of the cylinder to `W^{1,2}_0` of the sphere minus the centers.

## Main results

* `TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_movingEndGluing`: operators
  glued from an operator on the sphere minus the centers and a cylinder operator at an end have
  right inverses bounded independently of the neck length, when the pieces have bounded right
  inverses.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through spheres with moving
  input ends, and on gluing Floer cylinders to their ends.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on uniformly bounded right inverses of the linearized operators along pre-glued maps.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal Topology
open TauCeti.Complex (realChart realChart_apply equivRealProdCLM_symm_realChart
  realChart_equivRealProdCLM realChart_sub_div_realChart_add_mul)

namespace TauCeti.Floer

variable {ι : Type*} {c a : ι → ℂ}

/-! ### The ends as conformal band charts -/

section BandChart

variable [Finite ι]

/-- **The chart of an end of a sphere with moving input ends, as a conformal band chart** of the
sphere minus the centers `c i`. For the output end it is the positive end chart `φ'_∞`; for the
input end `i`, of nonzero scale, it is the positive end chart `φ'_0` of the end `0` of the pair of
pants moved by `w ↦ c i + a i w`. -/
def movingEndBandChart (c a : ι → ℂ) :
    (e : Option ι) → (∀ i, e = some i → a i ≠ 0) →
      ConformalBandChart {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
  | none, _ => (positiveEndBandChart inf).ofAeMem (Complex.ae_forall_equivRealProdCLM_symm_ne c)
  | some i, ha => (((positiveEndBandChart zero).mulLeft (ha i rfl)).translate
      (Complex.equivRealProdCLM (c i))).ofAeMem (Complex.ae_forall_equivRealProdCLM_symm_ne c)

/-- The transfer along the band chart of the output end has the jet coefficient of the transfer
along the positive end chart `φ'_∞` of the pair of pants. -/
@[simp]
theorem transferCoeff_movingEndBandChart_none {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (ha : ∀ i, (none : Option ι) = some i → a i ≠ 0) (ρ β : ℝ × ℝ → ℝ) :
    (movingEndBandChart c a none ha).transferCoeff (V := V) ρ β =
      (positiveEndBandChart inf).transferCoeff (V := V) ρ β :=
  ConformalBandChart.transferCoeff_ofAeMem _ _ _ _

/-- The chart of the band chart of an end is the chart of the end. -/
@[simp]
theorem movingEndBandChart_chart (e : Option ι) (ha : ∀ i, e = some i → a i ≠ 0) :
    (movingEndBandChart c a e ha).chart = movingEndChart c a e := by
  cases e with
  | none => simp [movingEndBandChart]
  | some i =>
    funext ζ
    rw [movingEndChart_some, ← realChart_add_mul_positiveEndChart_zero]
    simp [movingEndBandChart, realChart_apply, add_comm]

/-- The center of the band chart of an end is the center of the end. -/
@[simp]
theorem movingEndBandChart_center (e : Option ι) (ha : ∀ i, e = some i → a i ≠ 0) :
    (movingEndBandChart c a e ha).center = Complex.equivRealProdCLM (movingEndCenter c e) := by
  cases e with
  | none => simp [movingEndBandChart]
  | some i =>
    simp [movingEndBandChart, realChart_apply, -Complex.equivRealProdCLM_apply]

/-- A point of the plane is not the center of the band chart of an end exactly when, read in `ℂ`,
it is not the center of the end. -/
theorem ne_movingEndBandChart_center_iff {e : Option ι} {ha : ∀ i, e = some i → a i ≠ 0}
    {z : ℝ × ℝ} :
    z ≠ (movingEndBandChart c a e ha).center ↔
      Complex.equivRealProdCLM.symm z ≠ movingEndCenter c e := by
  rw [movingEndBandChart_center]
  exact Complex.equivRealProdCLM.symm_apply_eq.not.symm

/-- The first band coordinate of a point is its longitudinal coordinate on the end. -/
@[simp]
theorem fst_movingEndBandChart_bandCoord (e : Option ι) (ha : ∀ i, e = some i → a i ≠ 0)
    (z : ℝ × ℝ) : ((movingEndBandChart c a e ha).bandCoord z).1 = movingEndCoord c a e z := by
  cases e with
  | none => simp [movingEndBandChart, endBandCoord_apply]
  | some i =>
    rw [movingEndCoord_some_eq_fst_positiveEndCoord]
    simp [movingEndBandChart, endBandCoord_apply, realChart_apply,
      -Complex.equivRealProdCLM_apply]

/-- **The conformal scale of the band chart of an end** at `ζ` is `2π |w - c_e|`, for the point
`w` that the chart reaches and the center `c_e` of the end. -/
theorem movingEndBandChart_scale (e : Option ι) (ha : ∀ i, e = some i → a i ≠ 0) (ζ : ℝ × ℝ) :
    (movingEndBandChart c a e ha).scale ζ =
      2 * π * ‖Complex.equivRealProdCLM.symm (movingEndChart c a e ζ) - movingEndCenter c e‖ := by
  cases e with
  | none => simp [movingEndBandChart, positiveEndChartScale_apply]
  | some i =>
    rw [movingEndChart_some, ← realChart_add_mul_positiveEndChart_zero]
    simp [movingEndBandChart, positiveEndChartScale_apply, equivRealProdCLM_symm_realChart]
    ring

/-- **The band coordinates of an end read sections of the cylinder as smooth maps away from its
center.** A `Cⁿ` map of period one in the angular coordinate, read in the band coordinates of the
end `e`, is `Cⁿ` at every point other than the center of the end. -/
theorem contDiffAt_comp_movingEndBandChart_bandCoord {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : Option ι) (ha : ∀ i, e = some i → a i ≠ 0) {n : WithTop ℕ∞}
    {F : ℝ × ℝ → E} (hF : ContDiff ℝ n F) (hFp : ∀ s t, F (s, t + 1) = F (s, t)) {z : ℝ × ℝ}
    (hz : z ≠ (movingEndBandChart c a e ha).center) :
    ContDiffAt ℝ n (F ∘ (movingEndBandChart c a e ha).bandCoord) z := by
  rw [ne_movingEndBandChart_center_iff] at hz
  cases e with
  | none =>
    rw [movingEndBandChart, ConformalBandChart.ofAeMem_bandCoord, positiveEndBandChart_bandCoord]
    exact contDiffAt_comp_endBandCoord inf hF hFp (by simpa using hz)
  | some i =>
    rw [movingEndCenter_some] at hz
    -- The band coordinates are those of `φ'_0` read through `w ↦ (w - c i) / a i`.
    set A : ℝ × ℝ → ℝ × ℝ :=
      fun z ↦ realChart (fun w ↦ w / a i) (z - Complex.equivRealProdCLM (c i))
    have hA : ContDiff ℝ n A :=
      (TauCeti.Complex.contDiff_realChart (contDiff_id.div_const (a i))).comp
        (contDiff_id.sub contDiff_const)
    have hAz : Complex.equivRealProdCLM.symm (A z) ≠ zero.endCenter := by
      rw [endCenter_zero, equivRealProdCLM_symm_realChart, map_sub,
        ContinuousLinearEquiv.symm_apply_apply, div_ne_zero_iff, sub_ne_zero]
      exact ⟨hz, ha i rfl⟩
    have hb : (movingEndBandChart c a (some i) ha).bandCoord = endBandCoord zero ∘ A := by
      funext z
      rw [movingEndBandChart, ConformalBandChart.ofAeMem_bandCoord,
        ConformalBandChart.translate_bandCoord, ConformalBandChart.mulLeft_bandCoord,
        positiveEndBandChart_bandCoord, comp_apply]
    rw [hb, ← comp_assoc]
    exact (contDiffAt_comp_endBandCoord zero hF hFp hAz).comp z hA.contDiffAt

/-- **The chart of an end leaves every compact subset of the sphere minus the centers** far out
on the end: for such a compact set `K` there is an `N` such that the chart of the end misses `K`
wherever `s ≥ N`. -/
theorem exists_forall_le_fst_movingEndBandChart_chart_notMem (e : Option ι)
    (ha : ∀ i, e = some i → a i ≠ 0) {K : Set (ℝ × ℝ)}
    (hKU : K ⊆ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) (hK : IsCompact K) :
    ∃ N, ∀ ζ : ℝ × ℝ, N ≤ ζ.1 → (movingEndBandChart c a e ha).chart ζ ∉ K := by
  rw [movingEndBandChart_chart]
  cases e with
  | none => simpa using exists_forall_le_fst_positiveEndChart_inf_add_notMem 0 hK
  | some i =>
    -- The longitudinal coordinate of the end is continuous on `K`, which avoids `c i`.
    obtain ⟨N, hN⟩ := hK.exists_bound_of_continuousOn fun z hz ↦
      (contDiffAt_movingEndCoord (c := c) (a := a) (e := some i) (n := 0)
        (fun j _ _ ↦ hKU hz j) nofun).continuousAt.continuousWithinAt
    refine ⟨N + 1, fun ζ hζ hmem ↦ ?_⟩
    have h := hN _ hmem
    rw [movingEndCoord_movingEndChart ha, Real.norm_eq_abs] at h
    linarith [le_abs_self ζ.1]

variable [Fintype ι]

/-- **The weighted conformal scale is bounded far out on every end.** If the discs
`|w - c i| < |a i| / 2` of the input ends are pairwise disjoint and contained in the disc
`|w| ≤ 2 exp (2π)`, then beyond the height `2` of every end the conformal scale `r` of its band
chart and the cylindrical weight `ρ` of the sphere satisfy `r √ρ ≤ C`, for a constant `C`
depending on the end. -/
theorem exists_forall_movingEndBandChart_scale_mul_sqrt_le (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (e : Option ι) :
    ∃ C, ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      (movingEndBandChart c a e fun i _ ↦ ha i).scale ζ *
        √(movingEndsWeight c (movingEndChart c a e ζ)) ≤ C := by
  have hcoord (ζ : ℝ × ℝ) : movingEndCoord c a e (movingEndChart c a e ζ) = ζ.1 :=
    movingEndCoord_movingEndChart (fun i _ ↦ ha i) ζ
  -- From `|w - c_e|² ≤ K ρ⁻¹`, the area factor `ρ r² = ρ (2π |w - c_e|)²` is at most `(2π √K)²`.
  have key {K : ℝ} (hK : 0 ≤ K) (ζ : ℝ × ℝ)
      (h : ‖Complex.equivRealProdCLM.symm (movingEndChart c a e ζ) - movingEndCenter c e‖ ^ 2 ≤
        K * (movingEndsWeight c (movingEndChart c a e ζ))⁻¹) :
      (movingEndBandChart c a e fun i _ ↦ ha i).scale ζ *
        √(movingEndsWeight c (movingEndChart c a e ζ)) ≤ 2 * π * √K := by
    refine ConformalBandChart.scale_mul_sqrt_le_of_mul_sq_le _ (by positivity) ?_
    rw [le_mul_inv_iff₀ (movingEndsWeight_pos c _)] at h
    have hK' : (2 * π * √K) ^ 2 = (2 * π) ^ 2 * K := by rw [mul_pow, Real.sq_sqrt hK]
    rw [movingEndBandChart_scale, hK']
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (2 * π))]
  cases e with
  | none =>
    refine ⟨2 * π * √(4 * Fintype.card ι + 1), fun ζ hζ ↦ key (by positivity) ζ ?_⟩
    rw [movingEndCenter_none, sub_zero]
    exact norm_sq_le_mul_inv_movingEndsWeight_of_two_lt_movingEndCoord_none
      (fun i ↦ (le_add_of_nonneg_right (by positivity)).trans (hout i))
      (hζ.trans_eq (hcoord ζ).symm)
  | some i =>
    refine ⟨2 * π * √((∑ j, (‖a i‖ / ‖a j‖) ^ 2) + ‖a i‖ ^ 2 / 4), fun ζ hζ ↦
      key (by positivity) ζ ?_⟩
    rw [movingEndCenter_some]
    exact norm_sub_sq_le_mul_inv_movingEndsWeight_of_pos_movingEndCoord_some ha hsep
      ((zero_lt_two.trans hζ).trans_eq (hcoord ζ).symm)

/-- **The weighted conformal scale is at least `1` far out on every end.** Beyond the height `0` of
every end, the conformal scale `r` of its band chart and the cylindrical weight `ρ` of the sphere
satisfy `1 ≤ r √ρ`. -/
theorem one_le_movingEndBandChart_scale_mul_sqrt (e : Option ι)
    (ha : ∀ i, e = some i → a i ≠ 0) {ζ : ℝ × ℝ} (hζ : 0 < ζ.1) :
    1 ≤ (movingEndBandChart c a e ha).scale ζ *
      √(movingEndsWeight c (movingEndChart c a e ζ)) := by
  have hcoord := movingEndCoord_movingEndChart (c := c) ha ζ
  have hs := Real.sqrt_pos.2 (movingEndsWeight_pos c (movingEndChart c a e ζ))
  rw [movingEndBandChart_scale]
  cases e with
  | none =>
    -- On the output end `r = 2π |w|`, `ρ ≥ (1 + |w|²)⁻¹` and `|w| > 2`.
    rw [movingEndCenter_none, sub_zero]
    set d := ‖Complex.equivRealProdCLM.symm (movingEndChart c a none ζ)‖
    -- Beyond the height `0` of the output end, `|w| > 2`.
    have hd : 2 < d := by
      by_contra! h
      have := movingEndCoord_none_le (c := c) (a := a) le_rfl
        (z := movingEndChart c a none ζ) (by rwa [mul_zero, Real.exp_zero, mul_one])
      linarith
    have h1 : 1 ≤ (1 + d) * √(movingEndsWeight c (movingEndChart c a none ζ)) :=
      (inv_le_iff_one_le_mul₀ hs).1 (inv_sqrt_movingEndsWeight_le c (movingEndChart c a none ζ))
    have h2 : 1 + d ≤ 2 * π * d := by nlinarith [Real.two_le_pi]
    nlinarith [mul_le_mul_of_nonneg_right h2 hs.le]
  | some i =>
    -- On the input end `i`, `r = 2π |w - c i|` and `ρ ≥ |w - c i|⁻²`, so `r √ρ ≥ 2π`.
    rw [movingEndCenter_some]
    have hne : Complex.equivRealProdCLM.symm (movingEndChart c a (some i) ζ) ≠ c i := fun h ↦ by
      have := movingEndCoord_some_eq_zero (c := c) (a := a) (.inr h)
      linarith
    have h1 := (inv_le_iff_one_le_mul₀ hs).1 (inv_sqrt_movingEndsWeight_le_norm_sub i hne)
    nlinarith [Real.two_le_pi]

/-- **The conformal factor of a sphere with moving input ends at an input end.** If no other
center coincides with the center `c i`, then read along the chart of the input end `i`, of nonzero
scale, the conformal factor `r √ρ` of the cylindrical metric tends to `2π` as the height `s → ∞`:
with `d = |w - c i|` at the point `w` of the chart it is `2π √(d² ρ(w))`, and
`d² ρ(w) = 1 + ∑_{j ≠ i} d² / |w - c j|² + d² / (1 + |w|²)` tends to `1` as `w → c i`. -/
theorem tendsto_movingEndBandChart_some_scale_mul_sqrt_movingEndsWeight {i : ι}
    (ha : ∀ j, some i = some j → a j ≠ 0) (hc : ∀ j, j ≠ i → c j ≠ c i) :
    Tendsto (fun ζ ↦ (movingEndBandChart c a (some i) ha).scale ζ *
      √(movingEndsWeight c ((movingEndBandChart c a (some i) ha).chart ζ)))
        (comap Prod.fst atTop) (𝓝 (2 * π)) := by
  classical
  -- The distance `d = |a i| exp (-2π s) / 2` of the point of the chart to `c i` tends to `0`.
  have hd (ζ : ℝ × ℝ) : ‖Complex.equivRealProdCLM.symm (movingEndChart c a (some i) ζ) - c i‖ =
      ‖a i‖ * Real.exp (-(2 * π * ζ.1)) / 2 := by
    rw [movingEndChart_some]
    exact norm_equivRealProdCLM_symm_realChart_add_mul_cylindricalEndLift_sub _ _ _
  have hd0 (ζ : ℝ × ℝ) :
      ‖Complex.equivRealProdCLM.symm (movingEndChart c a (some i) ζ) - c i‖ ^ 2 ≠ 0 := by
    have := norm_pos_iff.2 (ha i rfl)
    rw [hd]
    positivity
  have hdt : Tendsto (fun ζ ↦ ‖Complex.equivRealProdCLM.symm (movingEndChart c a (some i) ζ) -
      c i‖) (comap Prod.fst atTop) (𝓝 0) := by
    have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_comap (f := Prod.fst (α := ℝ) (β := ℝ)) (x := atTop)).const_mul_atTop
        Real.two_pi_pos)
    simpa only [hd, Function.comp_def, mul_zero, zero_div] using (he.const_mul ‖a i‖).div_const 2
  have hw : Tendsto (fun ζ ↦ Complex.equivRealProdCLM.symm (movingEndChart c a (some i) ζ))
      (comap Prod.fst atTop) (𝓝 (c i)) :=
    tendsto_iff_norm_sub_tendsto_zero.2 hdt
  -- The term of `c i` in `d² ρ(w)` is `1`, the others tend to `0`.
  have hterm (j : ι) : Tendsto (fun ζ ↦
      ‖Complex.equivRealProdCLM.symm (movingEndChart c a (some i) ζ) - c i‖ ^ 2 *
        (‖Complex.equivRealProdCLM.symm (movingEndChart c a (some i) ζ) - c j‖ ^ 2)⁻¹)
      (comap Prod.fst atTop) (𝓝 (if j = i then 1 else 0)) := by
    split_ifs with hj
    · subst hj
      exact tendsto_const_nhds.congr fun ζ ↦ (mul_inv_cancel₀ (hd0 ζ)).symm
    · have hcj : ‖c i - c j‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 (hc j hj).symm))
      simpa using (hdt.pow 2).mul (((hw.sub_const (c j)).norm.pow 2).inv₀ hcj)
  have hsum := tendsto_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) ↦ hterm j
  have hlast : Tendsto (fun ζ ↦
      ‖Complex.equivRealProdCLM.symm (movingEndChart c a (some i) ζ) - c i‖ ^ 2 *
        (1 + ‖Complex.equivRealProdCLM.symm (movingEndChart c a (some i) ζ)‖ ^ 2)⁻¹)
      (comap Prod.fst atTop) (𝓝 0) := by
    simpa using (hdt.pow 2).mul ((tendsto_const_nhds.add (hw.norm.pow 2)).inv₀
      (by positivity : (1 : ℝ) + ‖c i‖ ^ 2 ≠ 0))
  have h := ((hsum.add hlast).sqrt.const_mul (2 * π))
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, add_zero, Real.sqrt_one, mul_one] at h
  refine h.congr fun ζ ↦ ?_
  rw [movingEndBandChart_scale, movingEndBandChart_chart, movingEndCenter_some,
    movingEndsWeight_apply, ← Finset.mul_sum, ← mul_add, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]
  ring

end BandChart

/-! ### The cutoffs of the ends -/

section Cutoff

/-- The cutoff of the end `e` of a sphere with moving input ends at the height `3`: the end cutoff
`TauCeti.Floer.endCutoff ∞ 3` of the pair of pants on the output end, and on the input end `i` the
end cutoff `TauCeti.Floer.endCutoff 0 3` of the end `0` read through `w ↦ (w - c i) / a i`, the
radial cutoff `ψ(2 - 4 exp (12π) |w - c i|² / |a i|²)` about its center for the smooth transition
function `ψ`. It vanishes below the height `2` of the end and is `1` beyond the height `4`. -/
def movingEndFarCutoff (c a : ι → ℂ) : Option ι → ℝ × ℝ → ℝ
  | none => endCutoff inf 3
  | some i => endCutoff zero 3 ∘ realChart fun w ↦ (w - c i) / a i

/-- On the output end, the cutoff is the end cutoff of `∞` at the height `3`. -/
@[simp]
theorem movingEndFarCutoff_none (c a : ι → ℂ) : movingEndFarCutoff c a none = endCutoff inf 3 :=
  (rfl)

/-- On the input end `i`, the cutoff is the end cutoff of `0` at the height `3` read through
`w ↦ (w - c i) / a i`. -/
theorem movingEndFarCutoff_some (c a : ι → ℂ) (i : ι) :
    movingEndFarCutoff c a (some i) = endCutoff zero 3 ∘ realChart fun w ↦ (w - c i) / a i :=
  (rfl)

/-- Read in the chart of the input end `i`, its cutoff is the end cutoff of `0` at the height `3`
read in the positive end chart `φ'_0`. -/
theorem movingEndFarCutoff_some_movingEndChart_some {i : ι} (hai : a i ≠ 0) (ζ : ℝ × ℝ) :
    movingEndFarCutoff c a (some i) (movingEndChart c a (some i) ζ) =
      endCutoff zero 3 (positiveEndChart zero ζ) := by
  rw [movingEndFarCutoff_some, comp_apply, movingEndChart_some,
    ← realChart_add_mul_positiveEndChart_zero, realChart_sub_div_realChart_add_mul hai]

/-- The cutoffs of the ends are smooth. -/
theorem contDiff_movingEndFarCutoff (c a : ι → ℂ) (e : Option ι) {n : ℕ∞} :
    ContDiff ℝ n (movingEndFarCutoff c a e) := by
  cases e with
  | none => exact contDiff_endCutoff inf 3
  | some i =>
    rw [movingEndFarCutoff_some]
    exact (contDiff_endCutoff zero 3).comp
      (TauCeti.Complex.contDiff_realChart ((contDiff_id.sub contDiff_const).div_const (a i)))

/-- The derivative of the cutoff of the input end `i` is that of the end cutoff of `0` after that
of `w ↦ (w - c i) / a i`. -/
theorem fderiv_movingEndFarCutoff_some (c a : ι → ℂ) (i : ι) (z : ℝ × ℝ) :
    fderiv ℝ (movingEndFarCutoff c a (some i)) z =
      (fderiv ℝ (endCutoff zero 3) (realChart (fun w ↦ (w - c i) / a i) z)).comp
        (fderiv ℝ (realChart fun w ↦ (w - c i) / a i) z) := by
  rw [movingEndFarCutoff_some]
  exact fderiv_comp z ((contDiff_endCutoff zero 3 (n := 1)).differentiable one_ne_zero _)
    ((TauCeti.Complex.contDiff_realChart (n := 1)
      ((contDiff_id.sub contDiff_const).div_const (a i))).differentiable one_ne_zero _)

/-- The cutoffs of the ends are bounded by `1` in absolute value. -/
theorem abs_movingEndFarCutoff_le_one (c a : ι → ℂ) (e : Option ι) (z : ℝ × ℝ) :
    |movingEndFarCutoff c a e z| ≤ 1 := by
  cases e with
  | none =>
    rw [movingEndFarCutoff_none, abs_of_nonneg (endCutoff_nonneg inf 3 z)]
    exact endCutoff_le_one inf 3 z
  | some i =>
    rw [movingEndFarCutoff_some, comp_apply, abs_of_nonneg (endCutoff_nonneg zero 3 _)]
    exact endCutoff_le_one zero 3 _

/-- The cutoff of an end vanishes below the height `2` of the end. -/
theorem movingEndFarCutoff_movingEndChart_eq_zero {e : Option ι}
    (ha : ∀ i, e = some i → a i ≠ 0) {ζ : ℝ × ℝ} (hζ : ζ.1 ≤ 2) :
    movingEndFarCutoff c a e (movingEndChart c a e ζ) = 0 := by
  cases e with
  | none =>
    rw [movingEndFarCutoff_none, movingEndChart_none]
    exact endCutoff_positiveEndChart_eq_zero inf (by linarith)
  | some i =>
    rw [movingEndFarCutoff_some_movingEndChart_some (ha i rfl)]
    exact endCutoff_positiveEndChart_eq_zero zero (by linarith)

/-- The cutoff of an end is `1` beyond the height `4` of the end. -/
theorem movingEndFarCutoff_movingEndChart_eq_one {e : Option ι}
    (ha : ∀ i, e = some i → a i ≠ 0) {ζ : ℝ × ℝ} (hζ : 4 ≤ ζ.1) :
    movingEndFarCutoff c a e (movingEndChart c a e ζ) = 1 := by
  cases e with
  | none =>
    rw [movingEndFarCutoff_none, movingEndChart_none]
    exact endCutoff_positiveEndChart_eq_one inf (by linarith)
  | some i =>
    rw [movingEndFarCutoff_some_movingEndChart_some (ha i rfl)]
    exact endCutoff_positiveEndChart_eq_one zero (by linarith)

/-- The derivative of the cutoff of an end vanishes below the height `2` and beyond the height `4`
of the end. -/
theorem fderiv_movingEndFarCutoff_movingEndChart_eq_zero {e : Option ι}
    (ha : ∀ i, e = some i → a i ≠ 0) {ζ : ℝ × ℝ} (hζ : ζ.1 ≤ 2 ∨ 4 ≤ ζ.1) :
    fderiv ℝ (movingEndFarCutoff c a e) (movingEndChart c a e ζ) = 0 := by
  have hζ' : ζ.1 ≤ 3 - 1 ∨ 3 + 1 ≤ ζ.1 := hζ.imp (fun h ↦ by linarith) fun h ↦ by linarith
  cases e with
  | none =>
    rw [movingEndFarCutoff_none, movingEndChart_none]
    exact fderiv_endCutoff_positiveEndChart_eq_zero inf hζ'
  | some i =>
    rw [fderiv_movingEndFarCutoff_some, movingEndChart_some,
      ← realChart_add_mul_positiveEndChart_zero, realChart_sub_div_realChart_add_mul (ha i rfl),
      fderiv_endCutoff_positiveEndChart_eq_zero zero (T := 3) (ζ := ζ) hζ',
      ContinuousLinearMap.zero_comp]

/-- **The derivative of the cutoff of an end decays like the inverse distance to its center**:
`|w - c_e| ‖dβ(w)‖` is bounded on the plane. -/
theorem exists_forall_norm_sub_mul_norm_fderiv_movingEndFarCutoff_le (c a : ι → ℂ)
    (e : Option ι) :
    ∃ B, ∀ z : ℝ × ℝ, ‖Complex.equivRealProdCLM.symm z - movingEndCenter c e‖ *
      ‖fderiv ℝ (movingEndFarCutoff c a e) z‖ ≤ B := by
  cases e with
  | none =>
    obtain ⟨B, hB0, hB⟩ := exists_endCutoff_bound inf
    refine ⟨B, fun z ↦ ?_⟩
    rw [movingEndCenter_none, ← endCenter_inf]
    by_cases hz : Complex.equivRealProdCLM.symm z = inf.endCenter
    · rw [hz, sub_self, norm_zero, zero_mul]
      exact hB0.le
    · exact (hB 3 (by norm_num) z hz).2.2
  | some i =>
    -- The bound of the end cutoff of `0`, carried by `A(w) = (w - c i) / a i`: the distance to the
    -- center is multiplied by `|a i|⁻¹` and the derivative by `A` has norm at most `|a i|⁻¹ K`.
    obtain ⟨B, hB0, hB⟩ := exists_endCutoff_bound zero
    refine ⟨B * (‖(Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)‖ *
      ‖(Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)‖), fun z ↦ ?_⟩
    rw [movingEndCenter_some, fderiv_movingEndFarCutoff_some]
    set A := realChart fun w ↦ (w - c i) / a i with hA
    have hdA : ‖fderiv ℝ A z‖ ≤ ‖a i‖⁻¹ * (‖(Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)‖ *
        ‖(Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)‖) :=
      TauCeti.Complex.norm_fderiv_realChart_sub_div_le (c i) (a i) z
    have hAz : ‖Complex.equivRealProdCLM.symm (A z)‖ =
        ‖Complex.equivRealProdCLM.symm z - c i‖ * ‖a i‖⁻¹ := by
      rw [hA, equivRealProdCLM_symm_realChart, norm_div, div_eq_mul_inv]
    have hBz : ‖Complex.equivRealProdCLM.symm (A z)‖ * ‖fderiv ℝ (endCutoff zero 3) (A z)‖ ≤ B := by
      by_cases h : Complex.equivRealProdCLM.symm (A z) = zero.endCenter
      · rw [h, endCenter_zero, norm_zero, zero_mul]
        exact hB0.le
      · simpa only [endCenter_zero, sub_zero] using (hB 3 (by norm_num) (A z) h).2.2
    calc _ ≤ ‖Complex.equivRealProdCLM.symm z - c i‖ * (‖fderiv ℝ (endCutoff zero 3) (A z)‖ *
          (‖a i‖⁻¹ * (‖(Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)‖ *
            ‖(Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)‖))) := by
          gcongr
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)
      _ = ‖Complex.equivRealProdCLM.symm (A z)‖ * ‖fderiv ℝ (endCutoff zero 3) (A z)‖ *
          (‖(Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)‖ *
            ‖(Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)‖) := by
          rw [hAz]
          ring
      _ ≤ _ := by gcongr

/-- **The support of the cutoff of an end avoids the other centers.** If the discs
`|w - c i| < |a i| / 2` are pairwise disjoint and contained in the disc `|w| ≤ 2 exp (2π)`, every
point of the support of the cutoff of an end other than the center of the end lies on the sphere
minus the centers. -/
theorem forall_ne_of_mem_tsupport_movingEndFarCutoff (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {e : Option ι} {z : ℝ × ℝ}
    (hz : z ∈ tsupport (movingEndFarCutoff c a e))
    (hzc : Complex.equivRealProdCLM.symm z ≠ movingEndCenter c e) :
    ∀ j, Complex.equivRealProdCLM.symm z ≠ c j := by
  cases e with
  | none =>
    -- The support lies beyond the height `2`, where `|z| > 2 exp (4π) > 2 exp (2π) ≥ |c j|`.
    have hz0 : Complex.equivRealProdCLM.symm z ≠ 0 := by simpa using hzc
    have hs := sub_one_lt_fst_positiveEndCoord_of_mem_tsupport inf hz (by simpa using hzc)
    have hnorm := (lt_fst_positiveEndCoord_inf_iff (r := 2) hz0).1 (by linarith)
    have hexp : Real.exp (2 * π) ≤ Real.exp (2 * π * 2) := Real.exp_le_exp.2 (by nlinarith [pi_pos])
    intro j hj
    have hj' := (le_add_of_nonneg_right (by positivity)).trans (hout j)
    rw [← hj] at hj'
    linarith
  | some i =>
    -- The support lies beyond the height `2` of the end, inside the disc `|z - c i| < |a i| / 2`.
    rw [movingEndCenter_some] at hzc
    rw [movingEndFarCutoff_some] at hz
    have hz' : realChart (fun w ↦ (w - c i) / a i) z ∈ tsupport (endCutoff zero 3) :=
      tsupport_comp_subset_preimage _ (TauCeti.Complex.contDiff_realChart (n := 0)
        ((contDiff_id.sub contDiff_const).div_const (a i))).continuous hz
    have hc : Complex.equivRealProdCLM.symm (realChart (fun w ↦ (w - c i) / a i) z) ≠
        zero.endCenter := by
      rw [endCenter_zero, equivRealProdCLM_symm_realChart, div_ne_zero_iff, sub_ne_zero]
      exact ⟨hzc, ha i⟩
    have hs := sub_one_lt_fst_positiveEndCoord_of_mem_tsupport zero hz' hc
    rw [← movingEndCoord_some_eq_fst_positiveEndCoord] at hs
    have hexp : Real.exp (-(2 * π * 2)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [pi_pos])
    have hlt := not_le.1 ((movingEndCoord_some_le_iff (ha i) hzc (r := 2)).not.1 (by linarith))
    intro j hj
    rcases eq_or_ne j i with rfl | hji
    · exact hzc hj
    · have h : ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖ := hsep hji.symm
      have := norm_pos_iff.2 (ha j)
      rw [← hj, norm_sub_rev] at h
      linarith [mul_le_mul_of_nonneg_left hexp (norm_nonneg (a i))]

end Cutoff

/-! ### The far-end transfer and gluing at an end -/

section Transfer

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

section Finite

variable [Finite ι]

/-- Beyond the height `4` of an end, where its cutoff is `1` to first order, the transfer with the
cutoff has the jet coefficient of the transfer with the cutoff `1`, for every weight `ρ`. -/
theorem transferCoeff_movingEndFarCutoff_of_four_le {e : Option ι}
    (ha : ∀ i, e = some i → a i ≠ 0) (ρ : ℝ × ℝ → ℝ) {ζ : ℝ × ℝ} (hζ : 4 ≤ ζ.1) :
    (movingEndBandChart c a e ha).transferCoeff (V := V) ρ (movingEndFarCutoff c a e) ζ =
      (movingEndBandChart c a e ha).transferCoeff ρ (fun _ ↦ 1) ζ := by
  refine (movingEndBandChart c a e ha).transferCoeff_eq_of_eq_one ?_ ?_
  · rw [movingEndBandChart_chart]
    exact movingEndFarCutoff_movingEndChart_eq_one ha hζ
  · rw [movingEndBandChart_chart]
    exact fderiv_movingEndFarCutoff_movingEndChart_eq_zero ha (.inr hζ)

/-- Below the height `2` of an end, where its cutoff vanishes to first order, the transfer with the
cutoff has zero jet coefficient, for every weight `ρ`. -/
theorem transferCoeff_movingEndFarCutoff_of_le_two {e : Option ι}
    (ha : ∀ i, e = some i → a i ≠ 0) (ρ : ℝ × ℝ → ℝ) {ζ : ℝ × ℝ} (hζ : ζ.1 ≤ 2) :
    (movingEndBandChart c a e ha).transferCoeff (V := V) ρ (movingEndFarCutoff c a e) ζ = 0 := by
  refine (movingEndBandChart c a e ha).transferCoeff_eq_zero_of_eq_zero ?_ ?_
  · rw [movingEndBandChart_chart]
    exact movingEndFarCutoff_movingEndChart_eq_zero ha hζ
  · rw [movingEndBandChart_chart]
    exact fderiv_movingEndFarCutoff_movingEndChart_eq_zero ha (.inl hζ)

/-- If the discs `|w - c i| < |a i| / 2` are pairwise disjoint and contained in the disc
`|w| ≤ 2 exp (2π)`, the cutoff of an end is supported on the sphere minus the centers away from
the center of the end. -/
theorem mem_of_mem_tsupport_movingEndFarCutoff (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (e : Option ι) :
    ∀ z ∈ tsupport (movingEndFarCutoff c a e),
      z ≠ (movingEndBandChart c a e fun i _ ↦ ha i).center →
        z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} := fun _ hz hzc ↦
  forall_ne_of_mem_tsupport_movingEndFarCutoff ha hsep hout hz
    (ne_movingEndBandChart_center_iff.1 hzc)

end Finite

variable [Fintype ι]

/-- **The transfer along an end chart with the cutoff of the end is bounded.** If the discs
`|w - c i| < |a i| / 2` are pairwise disjoint and contained in the disc `|w| ≤ 2 exp (2π)`, the jet
coefficient of the transfer along the band chart of an end, for the cylindrical weight of the
sphere and the cutoff of the end at the height `3`, is bounded. -/
theorem exists_forall_norm_transferCoeff_movingEndFarCutoff_le (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (e : Option ι) :
    ∃ τ, ∀ ζ, ‖(movingEndBandChart c a e fun i _ ↦ ha i).transferCoeff (V := V)
      (movingEndsWeight c) (movingEndFarCutoff c a e) ζ‖ ≤ τ := by
  obtain ⟨C, hC⟩ := exists_forall_movingEndBandChart_scale_mul_sqrt_le ha hsep hout e
  obtain ⟨B, hB⟩ := exists_forall_norm_sub_mul_norm_fderiv_movingEndFarCutoff_le c a e
  refine ⟨max C 0 + 2 * π * B + 2, fun ζ ↦ ?_⟩
  refine ((movingEndBandChart c a e fun i _ ↦ ha i).norm_transferCoeff_le _ _ ζ).trans ?_
  rw [movingEndBandChart_chart]
  have hβ := abs_movingEndFarCutoff_le_one c a e (movingEndChart c a e ζ)
  -- The value term: the cutoff vanishes below the height `2`, and beyond it `r √ρ ≤ C`.
  have hval : (movingEndBandChart c a e fun i _ ↦ ha i).scale ζ *
      (√(movingEndsWeight c (movingEndChart c a e ζ)) *
        |movingEndFarCutoff c a e (movingEndChart c a e ζ)|) ≤ max C 0 := by
    rcases le_or_gt ζ.1 2 with h | h
    · rw [movingEndFarCutoff_movingEndChart_eq_zero (fun i _ ↦ ha i) h, abs_zero, mul_zero,
        mul_zero]
      exact le_max_right _ _
    · rw [← mul_assoc]
      calc _ ≤ max C 0 * 1 := mul_le_mul ((hC ζ h).trans (le_max_left _ _)) hβ (abs_nonneg _)
            (le_max_right _ _)
        _ = max C 0 := mul_one _
  -- The derivative term: `r = 2π |w - c_e|` and `|w - c_e| ‖dβ‖ ≤ B`.
  have hder : (movingEndBandChart c a e fun i _ ↦ ha i).scale ζ *
      ‖fderiv ℝ (movingEndFarCutoff c a e) (movingEndChart c a e ζ)‖ ≤ 2 * π * B := by
    rw [movingEndBandChart_scale, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hB _) (by positivity)
  linarith

/-- Under the hypotheses of `exists_forall_norm_transferCoeff_movingEndFarCutoff_le`, the jet
coefficient of the transfer along the band chart of an end with its cutoff is essentially
bounded. -/
theorem memLp_transferCoeff_movingEndFarCutoff (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (e : Option ι) :
    MemLp ((movingEndBandChart c a e fun i _ ↦ ha i).transferCoeff (V := V)
      (movingEndsWeight c) (movingEndFarCutoff c a e)) ∞ StripSobolev.stripMeasure := by
  obtain ⟨τ, hτ⟩ := exists_forall_norm_transferCoeff_movingEndFarCutoff_le (V := V) ha hsep hout e
  have hβ := contDiff_movingEndFarCutoff (n := 1) c a e
  exact memLp_top_of_bound (((movingEndBandChart c a e fun i _ ↦ ha i).continuous_transferCoeff hβ
    ((movingEndBandChart c a e fun i _ ↦ ha i).continuous_sqrt_chart_mul
      (isWeight_movingEndsWeight c).isOpen (isWeight_movingEndsWeight c).continuousOn hβ.continuous
      (mem_of_mem_tsupport_movingEndFarCutoff ha hsep hout e))).aestronglyMeasurable) τ
    (.of_forall hτ)

/-- **The far-end transfer of an end of a sphere with moving input ends.** Under the hypotheses of
`exists_forall_norm_transferCoeff_movingEndFarCutoff_le`, the transfer along the band chart of the
end `e` with the cutoff of the end at the height `3`, which vanishes below the height `2` and is
`1` beyond the height `4`, as a bounded operator from `W^{1,2}` of the cylinder to `W^{1,2}_0` of
the sphere minus the centers for its cylindrical weight. -/
def movingEndFarTransfer (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (e : Option ι) :
    CylinderSobolev.H1 V →L[ℝ]
      ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c) :=
  (movingEndBandChart c a e fun i _ ↦ ha i).transferH1
    (fun _ hF hFp _ hz ↦ contDiffAt_comp_movingEndBandChart_bandCoord e _ hF hFp hz)
    (contDiff_movingEndFarCutoff c a e) (mem_of_mem_tsupport_movingEndFarCutoff ha hsep hout e)
    (memLp_transferCoeff_movingEndFarCutoff ha hsep hout e)

/-- As an `L²` jet, the far-end transfer of an end is the transfer along its band chart with its
cutoff. -/
@[simp]
theorem coe_movingEndFarTransfer (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (e : Option ι)
    (x : CylinderSobolev.H1 V) :
    (movingEndFarTransfer ha hsep hout e x : Lp (V × V × V) 2
      (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})) =
      (movingEndBandChart c a e fun i _ ↦ ha i).transfer (movingEndsWeight c)
        (movingEndFarCutoff c a e) (x : Lp (V × V × V) 2 StripSobolev.stripMeasure) :=
  ConformalBandChart.coe_transferH1 _ _ _ _ _ x

variable [CompleteSpace W]

/-- **Gluing a cylinder operator into an end of an operator on a sphere with moving input ends.**
Let the discs `|w - c i| < |a i| / 2` of the input ends be pairwise disjoint and contained in the
disc `|w| ≤ 2 exp (2π)`. Let `D` be a first-order operator on the sphere minus the centers `c i`,
realized from `W^{1,2}_0` to `L²` with values in `W` through an essentially bounded coefficient
field `M` on the conformal jets of the cylindrical weight `TauCeti.Floer.movingEndsWeight c`, as
for `TauCeti.SymplecticForm.floerConformalSobolevOperator`, and let `D_N` be a first-order
operator on the cylinder `ℝ × S¹` with an essentially bounded coefficient field `N`. Suppose that
their ends match at the end `e`: read along its chart with the jet coefficient of the transfer
with the cutoff `1`, the coefficient field of `D` converges to `G(t)` as `s → +∞`, and `N(s, t)`
converges to `G(t)` as `s → -∞`, uniformly in `t`. Suppose that `D` and `D_N` have bounded linear
right inverses `Q₁` and `Q₂`.

Then for every bound `B` there are `δ > 0`, `R₀` and `C` such that for every `R ≥ R₀`, every
first-order operator `D'` on the sphere minus the centers whose coefficient field `M'` is bounded by
`B`, is within `δ` of `M` where the height on the end `e` is below `R`, and, read along the chart of
`e`, is within `δ` of the translate `N(s - 2R, t)` where `s ≥ R`, almost everywhere, has a bounded
linear right inverse of norm at most `C`. So the operators obtained by gluing the cylinder into the
end `e` along a neck of length `2R` have right inverses bounded independently of `R`. -/
theorem exists_forall_ge_exists_rightInverse_jetOperator_movingEndGluing (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (e : Option ι)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ StripSobolev.stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (movingEndChart c a e (s, t))).comp
      ((movingEndBandChart c a e fun i _ ↦ ha i).transferCoeff (movingEndsWeight c) (fun _ ↦ 1)
        (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {Q₁ : Lp W 2 (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) →L[ℝ]
      ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c)}
    (hQ₁ : ((jetOperator 2
      (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M).comp
        (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
          (movingEndsWeight c)).subtypeL).comp Q₁ = ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.H1 V}
    (hQ₂ : ((jetOperator 2 StripSobolev.stripMeasure N).comp
      (CylinderSobolev.H1 V).subtypeL).comp Q₂ = ContinuousLinearMap.id ℝ _)
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ C : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) →
      (∀ᵐ z ∂(volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}),
        ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}),
        movingEndCoord c a e z < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂StripSobolev.stripMeasure, R ≤ ζ.1 →
        ‖(M' (movingEndChart c a e ζ)).comp
            ((movingEndBandChart c a e fun i _ ↦ ha i).transferCoeff (movingEndsWeight c)
              (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∃ Q : Lp W 2 (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) →L[ℝ]
          ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
            (movingEndsWeight c),
        ((jetOperator 2
          (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M').comp
            (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
              (movingEndsWeight c)).subtypeL).comp Q = ContinuousLinearMap.id ℝ _ ∧
          ‖Q‖ ≤ C := by
  obtain ⟨τ, hτ⟩ := exists_forall_norm_transferCoeff_movingEndFarCutoff_le (V := V) ha hsep hout e
  set Φ := movingEndBandChart c a e fun i _ ↦ ha i
  have hc : Φ.chart = movingEndChart c a e := movingEndBandChart_chart e _
  have hb (z : ℝ × ℝ) : (Φ.bandCoord z).1 = movingEndCoord c a e z :=
    fst_movingEndBandChart_bandCoord e _ z
  have h := Φ.exists_forall_ge_exists_rightInverse_jetOperator_endGluing
    (coe_movingEndFarTransfer ha hsep hout e)
    (memLp_transferCoeff_movingEndFarCutoff ha hsep hout e) hτ
    (fun _ hζ ↦ transferCoeff_movingEndFarCutoff_of_four_le _ _ hζ) hM hN
    (by rwa [hc]) hNG hQ₁ hQ₂ B
  simpa only [hc, hb] using h

end Transfer

end TauCeti.Floer
