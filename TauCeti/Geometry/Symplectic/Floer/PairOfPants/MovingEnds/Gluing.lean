/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing
public import TauCeti.Analysis.Sobolev.Conformal.BandChart.MulLeft
public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Translate
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Transfer
import TauCeti.Analysis.SpecialFunctions.SmoothTransition.Radial
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Affine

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
  `TauCeti.ConformalBandChart.translate`). Its chart is the end chart
  (`TauCeti.Floer.movingEndBandChart_chart`), its first band coordinate is the longitudinal
  coordinate of the end (`TauCeti.Floer.fst_movingEndBandChart_bandCoord`), its center is the
  center of the end (`TauCeti.Floer.movingEndBandChart_center`) and its conformal scale is
  `2π |w - c_e|` at the point `w` it reaches (`TauCeti.Floer.movingEndBandChart_scale`). If the
  discs `|w - c i| < |a i| / 2` are disjoint and inside the disc `|w| ≤ 2 exp (2π)`, the weighted
  conformal scale `r √ρ` is bounded beyond the height `2` of every end
  (`TauCeti.Floer.exists_forall_movingEndBandChart_scale_mul_sqrt_le`).
* **The far-end transfer.** The cutoff of the end `e` at the height `3`
  (`TauCeti.Floer.movingEndFarCutoff`) is radial about the center of the end, vanishes below the
  height `2` and is `1` beyond the height `4` of the end. Its derivative decays like the inverse
  distance to the center, and its support avoids the other centers. So the jet coefficient of the
  transfer along the end chart with this cutoff is bounded
  (`TauCeti.Floer.exists_forall_norm_transferCoeff_movingEndFarCutoff_le`) and, beyond the height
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
  realChart_equivRealProdCLM)

namespace TauCeti.Floer

variable {ι : Type*} {c a : ι → ℂ}

/-! ### The ends as conformal band charts -/

section BandChart

/-- Almost every point of the plane lies on the sphere with moving input ends: it is off the
finitely many centers `c i`. -/
theorem ae_forall_equivRealProdCLM_symm_ne [Finite ι] (c : ι → ℂ) :
    ∀ᵐ z : ℝ × ℝ, ∀ i, Complex.equivRealProdCLM.symm z ≠ c i := by
  refine measure_mono_null (t := range fun i ↦ Complex.equivRealProdCLM (c i)) (fun z hz ↦ ?_) ?_
  · obtain ⟨i, hi⟩ := not_forall.1 hz
    exact ⟨i, by beta_reduce; rw [← not_not.1 hi, ContinuousLinearEquiv.apply_symm_apply]⟩
  · rw [Measure.volume_eq_prod]
    exact (finite_range _).measure_zero _

/-- The center of the end `e` of a sphere with moving input ends: the center `c i` of the input
end `i`, and `0` for the output end, the center of the positive end chart `φ'_∞`. -/
def movingEndCenter (c : ι → ℂ) : Option ι → ℂ
  | none => 0
  | some i => c i

@[simp]
theorem movingEndCenter_none (c : ι → ℂ) : movingEndCenter c none = 0 :=
  (rfl)

@[simp]
theorem movingEndCenter_some (c : ι → ℂ) (i : ι) : movingEndCenter c (some i) = c i :=
  (rfl)

variable [Finite ι]

/-- **The chart of an end of a sphere with moving input ends, as a conformal band chart** of the
sphere minus the centers `c i`. For the output end it is the positive end chart `φ'_∞`; for the
input end `i`, of nonzero scale, it is the positive end chart `φ'_0` of the end `0` of the pair of
pants moved by `w ↦ c i + a i w`. -/
def movingEndBandChart (c a : ι → ℂ) :
    (e : Option ι) → (∀ i, e = some i → a i ≠ 0) →
      ConformalBandChart {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
  | none, _ => { positiveEndBandChart inf with ae_mem := ae_forall_equivRealProdCLM_symm_ne c }
  | some i, ha =>
    { ((positiveEndBandChart zero).mulLeft (ha i rfl)).translate (Complex.equivRealProdCLM (c i))
      with ae_mem := ae_forall_equivRealProdCLM_symm_ne c }

/-- The chart of the band chart of an end is the chart of the end. -/
@[simp]
theorem movingEndBandChart_chart (e : Option ι) (ha : ∀ i, e = some i → a i ≠ 0) :
    (movingEndBandChart c a e ha).chart = movingEndChart c a e := by
  cases e with
  | none =>
    -- Unfold the band chart of the output end, `φ'_∞` with the domain of the sphere.
    change (positiveEndBandChart inf).chart = _
    rw [positiveEndBandChart_chart, movingEndChart_none]
  | some i =>
    funext ζ
    -- Unfold the band chart of the input end, `φ'_0` moved by `w ↦ c i + a i w`.
    change (((positiveEndBandChart zero).mulLeft (ha i rfl)).translate
      (Complex.equivRealProdCLM (c i))).chart ζ = _
    rw [ConformalBandChart.translate_chart, ConformalBandChart.mulLeft_chart,
      positiveEndBandChart_chart, movingEndChart_some, ← realChart_add_mul_positiveEndChart_zero,
      realChart_apply, realChart_apply, ← map_add, add_comm]

/-- The center of the band chart of an end is the center of the end. -/
@[simp]
theorem movingEndBandChart_center (e : Option ι) (ha : ∀ i, e = some i → a i ≠ 0) :
    (movingEndBandChart c a e ha).center = Complex.equivRealProdCLM (movingEndCenter c e) := by
  cases e with
  | none =>
    -- Unfold the band chart of the output end.
    change (positiveEndBandChart inf).center = _
    rw [positiveEndBandChart_center, endCenter_inf, movingEndCenter_none]
  | some i =>
    -- Unfold the band chart of the input end.
    change (((positiveEndBandChart zero).mulLeft (ha i rfl)).translate
      (Complex.equivRealProdCLM (c i))).center = _
    rw [ConformalBandChart.translate_center, ConformalBandChart.mulLeft_center,
      positiveEndBandChart_center, endCenter_zero, realChart_equivRealProdCLM, mul_zero, map_zero,
      zero_add, movingEndCenter_some]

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
  | none =>
    -- Unfold the band chart of the output end.
    change ((positiveEndBandChart inf).bandCoord z).1 = _
    rw [positiveEndBandChart_bandCoord, endBandCoord_apply, movingEndCoord_none]
  | some i =>
    -- Unfold the band chart of the input end.
    change ((((positiveEndBandChart zero).mulLeft (ha i rfl)).translate
      (Complex.equivRealProdCLM (c i))).bandCoord z).1 = _
    rw [ConformalBandChart.translate_bandCoord, ConformalBandChart.mulLeft_bandCoord,
      positiveEndBandChart_bandCoord, endBandCoord_apply,
      movingEndCoord_some_eq_fst_positiveEndCoord,
      realChart_apply, realChart_apply, map_sub, ContinuousLinearEquiv.symm_apply_apply]

/-- **The conformal scale of the band chart of an end** at `ζ` is `2π |w - c_e|`, for the point
`w` that the chart reaches and the center `c_e` of the end. -/
theorem movingEndBandChart_scale (e : Option ι) (ha : ∀ i, e = some i → a i ≠ 0) (ζ : ℝ × ℝ) :
    (movingEndBandChart c a e ha).scale ζ =
      2 * π * ‖Complex.equivRealProdCLM.symm (movingEndChart c a e ζ) - movingEndCenter c e‖ := by
  cases e with
  | none =>
    -- Unfold the band chart of the output end.
    change (positiveEndBandChart inf).scale ζ = _
    rw [positiveEndBandChart_scale, positiveEndChartScale_apply, movingEndChart_none, endCenter_inf,
      movingEndCenter_none]
  | some i =>
    -- Unfold the band chart of the input end.
    change (((positiveEndBandChart zero).mulLeft (ha i rfl)).translate
      (Complex.equivRealProdCLM (c i))).scale ζ = _
    rw [ConformalBandChart.translate_scale, ConformalBandChart.mulLeft_scale,
      positiveEndBandChart_scale, positiveEndChartScale_apply, movingEndChart_some,
      ← realChart_add_mul_positiveEndChart_zero, equivRealProdCLM_symm_realChart, endCenter_zero,
      sub_zero, movingEndCenter_some, add_sub_cancel_left, norm_mul]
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
    -- Unfold the band chart of the output end.
    change ContDiffAt ℝ n (F ∘ (positiveEndBandChart inf).bandCoord) z
    rw [positiveEndBandChart_bandCoord]
    exact contDiffAt_comp_endBandCoord inf hF hFp (by simpa using hz)
  | some i =>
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
    -- Unfold the band chart of the input end.
    change ContDiffAt ℝ n (F ∘ (((positiveEndBandChart zero).mulLeft (ha i rfl)).translate
      (Complex.equivRealProdCLM (c i))).bandCoord) z
    have hb : (((positiveEndBandChart zero).mulLeft (ha i rfl)).translate
        (Complex.equivRealProdCLM (c i))).bandCoord = endBandCoord zero ∘ A := by
      funext z
      rw [ConformalBandChart.translate_bandCoord, ConformalBandChart.mulLeft_bandCoord,
        positiveEndBandChart_bandCoord, comp_apply]
    rw [hb, ← comp_assoc]
    exact (contDiffAt_comp_endBandCoord zero hF hFp hAz).comp z hA.contDiffAt

variable [Fintype ι]

/-- From `|w|² ≤ K ρ⁻¹` with `ρ > 0`, the weighted length `|w| √ρ` is at most `√K`. -/
private theorem mul_sqrt_le_sqrt_of_sq_le_mul_inv {d K ρ : ℝ} (hd : 0 ≤ d) (hρ : 0 < ρ)
    (h : d ^ 2 ≤ K * ρ⁻¹) : d * √ρ ≤ √K := by
  rw [← Real.sqrt_sq hd, ← Real.sqrt_mul (sq_nonneg d)]
  refine Real.sqrt_le_sqrt ?_
  rwa [← div_eq_mul_inv, le_div_iff₀ hρ] at h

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
  cases e with
  | none =>
    refine ⟨2 * π * √(4 * Fintype.card ι + 1), fun ζ hζ ↦ ?_⟩
    have h := norm_sq_le_mul_inv_movingEndsWeight_of_two_lt_movingEndCoord_none
      (fun i ↦ (le_add_of_nonneg_right (by positivity)).trans (hout i))
      (hζ.trans_eq (hcoord ζ).symm)
    rw [movingEndBandChart_scale, movingEndCenter_none, sub_zero, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_sqrt_le_sqrt_of_sq_le_mul_inv (norm_nonneg _)
      (movingEndsWeight_pos c _) h) (by positivity)
  | some i =>
    refine ⟨2 * π * √((∑ j, (‖a i‖ / ‖a j‖) ^ 2) + ‖a i‖ ^ 2 / 4), fun ζ hζ ↦ ?_⟩
    have h := norm_sub_sq_le_mul_inv_movingEndsWeight_of_pos_movingEndCoord_some ha hsep
      ((zero_lt_two.trans hζ).trans_eq (hcoord ζ).symm)
    rw [movingEndBandChart_scale, movingEndCenter_some, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_sqrt_le_sqrt_of_sq_le_mul_inv (norm_nonneg _)
      (movingEndsWeight_pos c _) h) (by positivity)

end BandChart

/-! ### The cutoffs of the ends -/

section Cutoff

/-- The cutoff of the end `e` of a sphere with moving input ends at the height `3`: the end cutoff
`TauCeti.Floer.endCutoff ∞ 3` of the pair of pants on the output end, and on the input end `i` the
radial cutoff `ψ(2 - 4 exp (12π) |w - c i|² / |a i|²)` about its center, for the smooth transition
function `ψ`. It vanishes below the height `2` of the end and is `1` beyond the height `4`. -/
def movingEndFarCutoff (c a : ι → ℂ) : Option ι → ℝ × ℝ → ℝ
  | none => endCutoff inf 3
  | some i => (fun w : ℂ ↦ smoothTransition (2 + -(4 * Real.exp (12 * π) / ‖a i‖ ^ 2) *
      ‖w - c i‖ ^ 2)) ∘ (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)

/-- On the output end, the cutoff is the end cutoff of `∞` at the height `3`. -/
@[simp]
theorem movingEndFarCutoff_none (c a : ι → ℂ) : movingEndFarCutoff c a none = endCutoff inf 3 :=
  (rfl)

/-- On the input end `i`, the cutoff is `ψ(2 - 4 exp (12π) |w - c i|² / |a i|²)`. -/
theorem movingEndFarCutoff_some (c a : ι → ℂ) (i : ι) :
    movingEndFarCutoff c a (some i) = (fun w : ℂ ↦ smoothTransition
      (2 + -(4 * Real.exp (12 * π) / ‖a i‖ ^ 2) * ‖w - c i‖ ^ 2)) ∘
        (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) :=
  (rfl)

/-- Read in the chart of the input end, the argument of its cutoff is `2 - exp (4π (3 - s))`. -/
private theorem inputCutoff_arg_eq {c a : ℂ} (ha : a ≠ 0) (ζ : ℝ × ℝ) :
    2 + -(4 * Real.exp (12 * π) / ‖a‖ ^ 2) *
        ‖Complex.equivRealProdCLM.symm (realChart (fun z ↦ c + a * zero.cylindricalEndLift z) ζ) -
          c‖ ^ 2 =
      2 - Real.exp (4 * π * (3 - ζ.1)) := by
  have ha' : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  rw [ThricePuncturedSphere.norm_equivRealProdCLM_symm_realChart_add_mul_cylindricalEndLift_sub]
  have hexp : Real.exp (12 * π) * Real.exp (-(2 * π * ζ.1)) ^ 2 =
      Real.exp (4 * π * (3 - ζ.1)) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  have h : 4 * Real.exp (12 * π) / ‖a‖ ^ 2 * (‖a‖ * Real.exp (-(2 * π * ζ.1)) / 2) ^ 2 =
      Real.exp (12 * π) * Real.exp (-(2 * π * ζ.1)) ^ 2 := by
    field_simp
    ring
  linear_combination (-1 : ℝ) * h - hexp

/-- Below the height `2` of the input end, the argument of its cutoff is negative. -/
private theorem inputCutoff_arg_neg {c a : ℂ} (ha : a ≠ 0) {ζ : ℝ × ℝ} (hζ : ζ.1 ≤ 2) :
    2 + -(4 * Real.exp (12 * π) / ‖a‖ ^ 2) *
        ‖Complex.equivRealProdCLM.symm (realChart (fun z ↦ c + a * zero.cylindricalEndLift z) ζ) -
          c‖ ^ 2 < 0 := by
  rw [inputCutoff_arg_eq ha]
  have : Real.exp (4 * π) ≤ Real.exp (4 * π * (3 - ζ.1)) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  linarith [Real.add_one_le_exp (4 * π), Real.two_le_pi]

/-- Beyond the height `4` of the input end, the argument of its cutoff is at least one. -/
private theorem one_le_inputCutoff_arg {c a : ℂ} (ha : a ≠ 0) {ζ : ℝ × ℝ} (hζ : 4 ≤ ζ.1) :
    1 ≤ 2 + -(4 * Real.exp (12 * π) / ‖a‖ ^ 2) *
        ‖Complex.equivRealProdCLM.symm (realChart (fun z ↦ c + a * zero.cylindricalEndLift z) ζ) -
          c‖ ^ 2 := by
  rw [inputCutoff_arg_eq ha]
  have : Real.exp (4 * π * (3 - ζ.1)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  linarith

/-- The cutoffs of the ends are smooth. -/
theorem contDiff_movingEndFarCutoff (c a : ι → ℂ) (e : Option ι) {n : ℕ∞} :
    ContDiff ℝ n (movingEndFarCutoff c a e) := by
  cases e with
  | none => exact contDiff_endCutoff inf 3
  | some i =>
    rw [movingEndFarCutoff_some]
    exact smoothTransition.contDiff_add_mul_norm_sub_sq_comp _ _ _ _

/-- The cutoffs of the ends are bounded by `1` in absolute value. -/
theorem abs_movingEndFarCutoff_le_one (c a : ι → ℂ) (e : Option ι) (z : ℝ × ℝ) :
    |movingEndFarCutoff c a e z| ≤ 1 := by
  cases e with
  | none =>
    rw [movingEndFarCutoff_none, abs_of_nonneg (endCutoff_nonneg inf 3 z)]
    exact endCutoff_le_one inf 3 z
  | some i =>
    rw [movingEndFarCutoff_some]
    exact smoothTransition.abs_le_one _

/-- The cutoff of an end vanishes below the height `2` of the end. -/
theorem movingEndFarCutoff_movingEndChart_eq_zero {e : Option ι}
    (ha : ∀ i, e = some i → a i ≠ 0) {ζ : ℝ × ℝ} (hζ : ζ.1 ≤ 2) :
    movingEndFarCutoff c a e (movingEndChart c a e ζ) = 0 := by
  cases e with
  | none =>
    rw [movingEndFarCutoff_none, movingEndChart_none]
    exact endCutoff_positiveEndChart_eq_zero inf (by linarith)
  | some i =>
    rw [movingEndFarCutoff_some, movingEndChart_some, comp_apply,
      ContinuousLinearEquiv.coe_coe]
    exact smoothTransition.zero_of_nonpos (inputCutoff_arg_neg (ha i rfl) hζ).le

/-- The cutoff of an end is `1` beyond the height `4` of the end. -/
theorem movingEndFarCutoff_movingEndChart_eq_one {e : Option ι}
    (ha : ∀ i, e = some i → a i ≠ 0) {ζ : ℝ × ℝ} (hζ : 4 ≤ ζ.1) :
    movingEndFarCutoff c a e (movingEndChart c a e ζ) = 1 := by
  cases e with
  | none =>
    rw [movingEndFarCutoff_none, movingEndChart_none]
    exact endCutoff_positiveEndChart_eq_one inf (by linarith)
  | some i =>
    rw [movingEndFarCutoff_some, movingEndChart_some, comp_apply,
      ContinuousLinearEquiv.coe_coe]
    exact smoothTransition.one_of_one_le (one_le_inputCutoff_arg (ha i rfl) hζ)

/-- The derivative of the cutoff of an end vanishes beyond the height `4` of the end. -/
theorem fderiv_movingEndFarCutoff_movingEndChart_eq_zero {e : Option ι}
    (ha : ∀ i, e = some i → a i ≠ 0) {ζ : ℝ × ℝ} (hζ : 4 ≤ ζ.1) :
    fderiv ℝ (movingEndFarCutoff c a e) (movingEndChart c a e ζ) = 0 := by
  cases e with
  | none =>
    rw [movingEndFarCutoff_none, movingEndChart_none]
    exact fderiv_endCutoff_positiveEndChart_eq_zero inf (Or.inr (by linarith))
  | some i =>
    rw [movingEndFarCutoff_some, movingEndChart_some]
    exact smoothTransition.fderiv_add_mul_norm_sub_sq_comp_eq_zero _
      (Or.inr (one_le_inputCutoff_arg (ha i rfl) hζ))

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
    obtain ⟨L, hL⟩ := smoothTransition.exists_forall_norm_deriv_le
    refine ⟨2 * L * (1 + |2|) * ‖(Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)‖, fun z ↦ ?_⟩
    have h := smoothTransition.norm_sub_mul_norm_fderiv_add_mul_norm_sub_sq_comp_le hL
      (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) (c i) 2
      (-(4 * Real.exp (12 * π) / ‖a i‖ ^ 2)) z
    rw [movingEndCenter_some, movingEndFarCutoff_some]
    simpa only [ContinuousLinearEquiv.coe_coe] using h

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
    -- The support lies in the disc `|z - c i|² ≤ |a i|² / (2 exp (12π)) < |a i|² / 4`.
    have hai : 0 < ‖a i‖ := norm_pos_iff.2 (ha i)
    rw [movingEndFarCutoff_some] at hz
    have hd := smoothTransition.tsupport_add_mul_norm_sub_sq_subset _ _ _
      (tsupport_comp_subset_preimage _ Complex.equivRealProdCLM.symm.continuous hz)
    replace hd : 0 ≤ 2 + -(4 * Real.exp (12 * π) / ‖a i‖ ^ 2) *
        ‖Complex.equivRealProdCLM.symm z - c i‖ ^ 2 := hd
    have h12 : 3 ≤ Real.exp (12 * π) := by
      linarith [Real.add_one_le_exp (12 * π), Real.two_le_pi]
    set d := ‖Complex.equivRealProdCLM.symm z - c i‖
    have hlt : d < ‖a i‖ / 2 := by
      have hsq : d ^ 2 * (4 * Real.exp (12 * π)) ≤ 2 * ‖a i‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_right hd (sq_nonneg ‖a i‖)
        field_simp at this
        nlinarith
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      nlinarith [sq_nonneg d]
    intro j hj
    rcases eq_or_ne j i with rfl | hji
    · exact hzc hj
    · have h : ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖ := hsep hji.symm
      have := norm_pos_iff.2 (ha j)
      rw [← hj, norm_sub_rev] at h
      linarith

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
    exact fderiv_movingEndFarCutoff_movingEndChart_eq_zero ha hζ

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
