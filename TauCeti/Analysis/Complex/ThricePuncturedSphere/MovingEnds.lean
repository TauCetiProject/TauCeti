/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Support
public import TauCeti.Analysis.Complex.ThricePuncturedSphere.End.Coordinate
public import TauCeti.Analysis.Complex.RealChart
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Topology.Separation.Basic

/-!
# The truncation of a sphere with moving input ends

A sphere with moving input ends is the Riemann sphere with input punctures at points `c i` of `ℂ`
and an output puncture at `∞`. The input end `i` is the image of the end lift
`z ↦ c i + a i φ₀(z)` of the end of `0` of the thrice-punctured sphere, scaled by `a i ≠ 0`, and
the output end is the end lift `φ_∞` of `∞`. A point with longitudinal coordinate `s` on the input
end `i` lies at distance `‖a i‖ exp (-2πs) / 2` from `c i`
(`TauCeti.ThricePuncturedSphere.norm_add_mul_cylindricalEndLift_sub`).

This file defines the truncation `Σ_R` of such a sphere, cut along the circle `s = R` of every input
end and the circle `s = -R` of the output end. It is the compact domain over which the Floer
energy and curvature integrals of maps from a sphere with moving input ends are taken, and the
sphere minus its punctures is the increasing union of the `Σ_R`, so integrals over it are limits
as `R → ∞`. For centers `0, 1` and scales `1, -1` it is the truncation `S_R` of the
thrice-punctured sphere.

The perturbation data on such a sphere are cut off by `β(±s - 1)` on the ends, so they vanish
where `±s ≤ 1`. The file therefore places the parts `1 ≤ s ≤ R` of the input ends and
`-R ≤ s ≤ -1` of the output end in `Σ_R`, under the hypotheses that the discs
`‖w - c i‖ < ‖a i‖ / 2` are pairwise disjoint and lie in the disc `‖w‖ ≤ 2 exp (2π)`.
Conversely, a point of `Σ_R` close to `c i`, or far from `0`, lies on one of these parts, so `Σ_R`
splits into these end pieces and a core where the cut-off data vanish.

## Main definitions and results

In the namespace `TauCeti.ThricePuncturedSphere`:

* `puncturedSphereTruncation`: the truncation `Σ_R`, with `mem_puncturedSphereTruncation`,
  `isCompact_puncturedSphereTruncation` and `ne_of_mem_puncturedSphereTruncation`. It increases
  with `R` (`puncturedSphereTruncation_mono`), exhausts the sphere minus its punctures
  (`iUnion_puncturedSphereTruncation`), and specializes to the truncation of the thrice-punctured
  sphere (`puncturedSphereTruncation_eq_truncation`). For `R < R'` the truncation `Σ_R` lies in the
  interior of `Σ_R'` (`puncturedSphereTruncation_subset_interior`) and in the `Σ_R'` of all spheres
  with nearby centers and scales (`eventually_puncturedSphereTruncation_subset`).
* `hasDerivAt_add_mul_cylindricalEndLift`: the complex derivative of the end lift of an input end.
* `det_fderiv_realChart_add_mul_cylindricalEndLift`: its Jacobian in real coordinates is
  `4π² |w - c|²` at the point `w` it reaches.
* `injOn_add_mul_cylindricalEndLift` and `injOn_realChart_add_mul_cylindricalEndLift`: the end
  lift of an input end is injective on every horizontal strip of height one.
* `realChart_add_mul_cylindricalEndLift_add_one`: in real coordinates it has period one in the
  angular coordinate.
* `add_mul_cylindricalEndLift_mem_puncturedSphereTruncation` and
  `cylindricalEndLift_inf_mem_puncturedSphereTruncation`: the end pieces lie in `Σ_R`.
* `nonempty_interior_puncturedSphereTruncation`: for finitely many pairwise disjoint input discs
  with nonzero scales inside the disc `‖w‖ ≤ 2 exp (2π)`, `Σ_R` has nonempty interior for `R ≥ 1`.
* `exists_add_mul_cylindricalEndLift_eq`: the converse for the input ends; for the output end it
  is `Puncture.exists_cylindricalEndLift_inf_eq`.
* `injective_of_pairwise_add_le_norm_sub`: the centers of pairwise disjoint discs are distinct.
* `add_mul_cylindricalEndLift_ne`: a point with `s > 0` on an input end is no center, and
  `equivRealProdCLM_symm_realChart_add_mul_cylindricalEndLift_ne`: the same in real coordinates.
* `realChart_add_mul_cylindricalEndLift_endCoord`: in real coordinates, every point away from the
  center of an input end is reached by its end lift at the end coordinate.
* `norm_equivRealProdCLM_symm_realChart_add_mul_cylindricalEndLift_sub`: in real coordinates, the
  distance to the center along an input end.
* `exists_forall_comp_realChart_add_mul_cylindricalEndLift_eventuallyEq_zero` gives a height beyond
  which a field supported away from the input center vanishes locally in its chart.
* `closedBall_sdiff_iUnion_ball_eq_puncturedSphereTruncation`: `Σ_R` is a closed disc with open
  discs around the centers removed.
* `isCompact_preimage_puncturedSphereTruncation`, `preimage_puncturedSphereTruncation_subset`: in
  real coordinates `Σ_R` is compact and avoids the centers.
* `isCompact_setOf_mem_preimage_puncturedSphereTruncation`: the truncations at a fixed height of
  the spheres of a compact family form a compact set of pairs of a parameter and a point.
* `iUnion_preimage_puncturedSphereTruncation`: in real coordinates the `Σ_R` exhaust the sphere
  minus its punctures, as do their interiors
  (`iUnion_interior_preimage_puncturedSphereTruncation`), and
  `tendsto_setLIntegral_puncturedSphereTruncation`, `tendsto_setIntegral_puncturedSphereTruncation`:
  so the lower Lebesgue integrals, and the Bochner integrals of an integrable function, over them
  converge to the integral over the sphere minus its punctures.
-/

public section

open Set Real Filter
open scoped Topology

namespace TauCeti.ThricePuncturedSphere

open Puncture
open TauCeti.Complex (realChart injOn_realChart equivRealProdCLM_symm_realChart)

variable {ι : Type*} {c a : ι → ℂ} {R : ℝ}

/-- For a nonzero scale `a`, the radius `‖a‖ exp (-2π) / 2` of the disc around the center
containing the part `s ≥ 1` of an input end is strictly less than `‖a‖ / 2`. -/
theorem norm_mul_exp_neg_two_pi_div_two_lt {a : ℂ} (ha : a ≠ 0) :
    ‖a‖ * Real.exp (-(2 * π)) / 2 < ‖a‖ / 2 := by
  have := norm_pos_iff.2 ha
  have : Real.exp (-(2 * π)) < 1 := Real.exp_lt_one_iff.2 (by linarith [Real.pi_pos])
  nlinarith

/-- **The truncation of a sphere with moving input ends.** For input ends with centers `c i` and
scales `a i`, the part of the plane cut off along the circle `s = R` of every input end and the
circle `s = -R` of the output end at `∞`: the points at distance at least `‖a i‖ exp (-2πR) / 2`
from every center `c i`, in the disc `‖w‖ ≤ 2 exp (2πR)`. -/
def puncturedSphereTruncation (c a : ι → ℂ) (R : ℝ) : Set ℂ :=
  {w | (∀ i, ‖a i‖ * Real.exp (-(2 * π * R)) / 2 ≤ ‖w - c i‖) ∧ ‖w‖ ≤ 2 * Real.exp (2 * π * R)}

/-- Membership in the truncation `Σ_R` of a sphere with moving input ends. -/
@[simp]
theorem mem_puncturedSphereTruncation {w : ℂ} :
    w ∈ puncturedSphereTruncation c a R ↔
      (∀ i, ‖a i‖ * Real.exp (-(2 * π * R)) / 2 ≤ ‖w - c i‖) ∧ ‖w‖ ≤ 2 * Real.exp (2 * π * R) :=
  Iff.rfl

/-- The truncation `Σ_R` of a sphere with moving input ends is the disc `‖w‖ ≤ 2 exp (2πR)` with
the holes `‖w - c i‖ < ‖a i‖ exp (-2πR) / 2` removed. -/
theorem closedBall_sdiff_iUnion_ball_eq_puncturedSphereTruncation (R : ℝ) :
    Metric.closedBall (0 : ℂ) (2 * Real.exp (2 * π * R)) \
        ⋃ i, Metric.ball (c i) (‖a i‖ * Real.exp (-(2 * π * R)) / 2) =
      puncturedSphereTruncation c a R := by
  ext w
  simp [mem_puncturedSphereTruncation, dist_eq_norm, and_comm]

/-- The truncation of a sphere with moving input ends is compact. -/
theorem isCompact_puncturedSphereTruncation (c a : ι → ℂ) (R : ℝ) :
    IsCompact (puncturedSphereTruncation c a R) := by
  refine (isCompact_closedBall (0 : ℂ) (2 * Real.exp (2 * π * R))).of_isClosed_subset ?_
    fun w hw ↦ by simpa using hw.2
  simp only [puncturedSphereTruncation, ofPred_and, ofPred_forall]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (by fun_prop)).inter
    (isClosed_le (by fun_prop) continuous_const)

/-- The truncations of a sphere with moving input ends increase with the cutoff. -/
theorem puncturedSphereTruncation_mono : Monotone (puncturedSphereTruncation c a) :=
  fun R R' hRR' w hw ↦ ⟨fun i ↦ le_trans (by gcongr) (hw.1 i), hw.2.trans (by gcongr)⟩

/-- For finitely many input ends with nonzero scales and `R < R'`, the truncation `Σ_R` lies in the
interior of `Σ_R'`. -/
theorem puncturedSphereTruncation_subset_interior [Finite ι] (ha : ∀ i, a i ≠ 0) {R R' : ℝ}
    (hR : R < R') :
    puncturedSphereTruncation c a R ⊆ interior (puncturedSphereTruncation c a R') := by
  set U : Set ℂ := {w | (∀ i, ‖a i‖ * Real.exp (-(2 * π * R')) / 2 < ‖w - c i‖) ∧
    ‖w‖ < 2 * Real.exp (2 * π * R')}
  have hU : IsOpen U := by
    simp only [U, ofPred_and, ofPred_forall]
    exact (isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (by fun_prop)).inter
      (isOpen_lt (by fun_prop) continuous_const)
  have hUR : U ⊆ puncturedSphereTruncation c a R' := fun w hw ↦ ⟨fun i ↦ (hw.1 i).le, hw.2.le⟩
  refine fun w hw ↦ interior_maximal hUR hU
    ⟨fun i ↦ lt_of_lt_of_le ?_ (hw.1 i), hw.2.trans_lt (by gcongr)⟩
  have := norm_pos_iff.2 (ha i)
  gcongr

/-- **The truncations of nearby spheres contain each other.** Let the centers `c' x` and the scales
`a' x` of finitely many input ends tend to `c` and to nonzero scales `a`. Then, for `R < R'`, the
truncation `Σ_R` of the limit sphere is eventually contained in the truncations `Σ_R'` of the
spheres with centers `c' x` and scales `a' x`. -/
theorem eventually_puncturedSphereTruncation_subset [Finite ι] (ha : ∀ i, a i ≠ 0) {α : Type*}
    {l : Filter α} {c' a' : α → ι → ℂ} (hc' : Tendsto c' l (𝓝 c)) (ha' : Tendsto a' l (𝓝 a))
    {R R' : ℝ} (hR : R < R') :
    ∀ᶠ x in l, puncturedSphereTruncation c a R ⊆ puncturedSphereTruncation (c' x) (a' x) R' := by
  have h (i : ι) : ∀ᶠ x in l, ‖a' x i‖ * Real.exp (-(2 * π * R')) / 2 + ‖c' x i - c i‖ <
      ‖a i‖ * Real.exp (-(2 * π * R)) / 2 := by
    refine ((((tendsto_pi_nhds.1 ha' i).norm.mul_const _).div_const 2).add
      ((tendsto_pi_nhds.1 hc' i).sub_const (c i)).norm).eventually_lt_const ?_
    rw [sub_self, norm_zero, add_zero]
    have := norm_pos_iff.2 (ha i)
    gcongr
  filter_upwards [eventually_all.2 h] with x hx w hw
  refine ⟨fun i ↦ ?_, hw.2.trans (by gcongr)⟩
  linarith [hw.1 i, hx i, norm_sub_le_norm_sub_add_norm_sub w (c' x i) (c i)]

/-- For the centers `0, 1` and the scales `1, -1`, the truncation of a sphere with moving input
ends is the truncation `S_R` of the thrice-punctured sphere. -/
@[simp]
theorem puncturedSphereTruncation_eq_truncation (R : ℝ) :
    puncturedSphereTruncation ![0, 1] ![1, -1] R = truncation R := by
  ext w
  simp [truncation_eq, Fin.forall_fin_two, and_assoc]

/-- For nonzero scales, the truncation avoids the centers of the input ends. -/
theorem ne_of_mem_puncturedSphereTruncation {i : ι} (ha : a i ≠ 0) {w : ℂ}
    (hw : w ∈ puncturedSphereTruncation c a R) : w ≠ c i := by
  rintro rfl
  have h := hw.1 i
  have hpos : 0 < ‖a i‖ * Real.exp (-(2 * π * R)) / 2 := by
    have := norm_pos_iff.2 ha
    positivity
  rw [sub_self, norm_zero] at h
  linarith

/-- For finitely many input ends with nonzero scales, the truncations exhaust the sphere minus
its punctures: the plane minus the centers of the input ends. -/
theorem iUnion_puncturedSphereTruncation [Finite ι] (ha : ∀ i, a i ≠ 0) :
    ⋃ R, puncturedSphereTruncation c a R = {w | ∀ i, w ≠ c i} := by
  ext w
  simp only [mem_iUnion, mem_ofPred_eq]
  refine ⟨fun ⟨R, hR⟩ i ↦ ne_of_mem_puncturedSphereTruncation (ha i) hR, fun hw ↦ ?_⟩
  have hexp : Tendsto (fun R : ℝ ↦ 2 * π * R) atTop atTop :=
    tendsto_id.const_mul_atTop Real.two_pi_pos
  -- Near each center the radius `‖a i‖ exp (-2πR) / 2` tends to `0`, and the outer radius
  -- `2 exp (2πR)` tends to `∞`.
  have hin (i : ι) : ∀ᶠ R in atTop, ‖a i‖ * Real.exp (-(2 * π * R)) / 2 ≤ ‖w - c i‖ := by
    have h : Tendsto (fun R : ℝ ↦ ‖a i‖ * Real.exp (-(2 * π * R)) / 2) atTop (𝓝 0) := by
      simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hexp).const_mul ‖a i‖).div_const 2
    exact (h.eventually (gt_mem_nhds (norm_pos_iff.2 (sub_ne_zero.2 (hw i))))).mono
      fun _ ↦ le_of_lt
  have hout : ∀ᶠ R in atTop, ‖w‖ ≤ 2 * Real.exp (2 * π * R) :=
    ((Real.tendsto_exp_atTop.comp hexp).const_mul_atTop two_pos).eventually_ge_atTop ‖w‖
  obtain ⟨R, hR⟩ := ((eventually_all.2 hin).and hout).exists
  exact ⟨R, hR⟩

/-- A point of the input end with center `c` and scale `a`, at longitudinal coordinate `s`, lies
at distance `‖a‖ exp (-2πs) / 2` from the center. -/
theorem norm_add_mul_cylindricalEndLift_sub (c a z : ℂ) :
    ‖c + a * zero.cylindricalEndLift z - c‖ = ‖a‖ * Real.exp (-(2 * π * z.re)) / 2 := by
  have h := norm_cylindricalEndLift_sub_endCenter zero z
  rw [endRadius_def, endCenter_zero, sub_zero, endScale_zero] at h
  rw [add_sub_cancel_left, norm_mul, h]
  norm_num
  ring

/-- The end lift `z ↦ c + a φ₀(z)` of an input end has complex derivative `a φ₀'(z)`. -/
theorem hasDerivAt_add_mul_cylindricalEndLift (c a w : ℂ) :
    HasDerivAt (fun z ↦ c + a * zero.cylindricalEndLift z)
      (a * deriv zero.cylindricalEndLift w) w :=
  ((zero.hasDerivAt_cylindricalEndLift _).differentiableAt.hasDerivAt.const_mul a).const_add c

/-- The Jacobian of the end lift `z ↦ c + a φ₀(z)` of an input end, in real coordinates, is
`4π² |w - c|²` at the point `w` it reaches. -/
theorem det_fderiv_realChart_add_mul_cylindricalEndLift (c a : ℂ) (ζ : ℝ × ℝ) :
    (fderiv ℝ (realChart fun z ↦ c + a * zero.cylindricalEndLift z) ζ).det =
      4 * π ^ 2 * ‖Complex.equivRealProdCLM.symm
        (realChart (fun z ↦ c + a * zero.cylindricalEndLift z) ζ) - c‖ ^ 2 := by
  rw [TauCeti.Complex.det_fderiv_realChart (hasDerivAt_add_mul_cylindricalEndLift c a _),
    TauCeti.Complex.equivRealProdCLM_symm_realChart, add_sub_cancel_left,
    zero.deriv_cylindricalEndLift, endCenter_zero, sub_zero, Complex.normSq_eq_norm_sq]
  simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  ring

/-- If the discs `‖w - c i‖ < ‖a i‖ / 2` are pairwise disjoint and lie in the disc
`‖w‖ ≤ 2 exp (2π)`, then the part `1 ≤ s ≤ R` of every input end lies in the truncation `Σ_R`. -/
theorem add_mul_cylindricalEndLift_mem_puncturedSphereTruncation
    (hsep : Pairwise fun i j => ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {i : ι} {z : ℂ}
    (h₁ : 1 ≤ z.re) (h₂ : z.re ≤ R) :
    c i + a i * zero.cylindricalEndLift z ∈ puncturedSphereTruncation c a R := by
  set w := c i + a i * zero.cylindricalEndLift z
  have hd := norm_add_mul_cylindricalEndLift_sub (c i) (a i) z
  have hπ := Real.pi_pos
  have hR₁ : Real.exp (-(2 * π * R)) ≤ Real.exp (-(2 * π * z.re)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hR₂ : Real.exp (-(2 * π * z.re)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hR₄ : Real.exp (2 * π) ≤ Real.exp (2 * π * R) := Real.exp_le_exp.2 (by nlinarith)
  have hai := norm_nonneg (a i)
  have hdi : ‖w - c i‖ ≤ ‖a i‖ / 2 := by rw [hd]; nlinarith
  refine ⟨fun j ↦ ?_, ?_⟩
  · rcases eq_or_ne j i with rfl | hji
    · rw [hd]
      gcongr
    · have h := hsep hji.symm
      have htri : ‖c i - c j‖ ≤ ‖w - c i‖ + ‖w - c j‖ := by
        simpa [norm_sub_rev] using norm_sub_le (c i - w) (c j - w)
      have : ‖a j‖ * Real.exp (-(2 * π * R)) ≤ ‖a j‖ :=
        mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 (by nlinarith))
      linarith
  · have htri : ‖w‖ ≤ ‖c i‖ + ‖w - c i‖ := by simpa using norm_add_le (c i) (w - c i)
    linarith [hout i]

/-- If the discs `‖w - c i‖ < ‖a i‖ / 2` lie in the disc `‖w‖ ≤ 2 exp (2π)`, then the part
`-R ≤ s ≤ -1` of the output end lies in the truncation `Σ_R`. -/
theorem cylindricalEndLift_inf_mem_puncturedSphereTruncation
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {z : ℂ} (h₁ : -R ≤ z.re)
    (h₂ : z.re ≤ -1) :
    inf.cylindricalEndLift z ∈ puncturedSphereTruncation c a R := by
  have hd := norm_cylindricalEndLift_sub_endCenter inf z
  rw [endRadius_def, endCenter_inf, sub_zero, endScale_inf, Complex.norm_ofNat] at hd
  have hπ := Real.pi_pos
  have hlow : 2 * Real.exp (2 * π) ≤ ‖inf.cylindricalEndLift z‖ :=
    two_mul_exp_le_norm_cylindricalEndLift_inf (R := 1) (by linarith) |>.trans_eq' (by ring_nf)
  refine ⟨fun i ↦ ?_, ?_⟩
  · have htri : ‖inf.cylindricalEndLift z‖ ≤ ‖c i‖ + ‖inf.cylindricalEndLift z - c i‖ := by
      simpa using norm_add_le (c i) (inf.cylindricalEndLift z - c i)
    have : ‖a i‖ * Real.exp (-(2 * π * R)) ≤ ‖a i‖ :=
      mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 (by nlinarith))
    linarith [hout i]
  · rw [hd]
    gcongr
    nlinarith

/-- If the discs `‖w - c i‖ < ‖a i‖ / 2` of finitely many input ends with nonzero scales are
pairwise disjoint and lie in the disc `‖w‖ ≤ 2 exp (2π)`, then for `R ≥ 1` the truncation `Σ_R` has
nonempty interior. -/
theorem nonempty_interior_puncturedSphereTruncation [Finite ι] (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j => ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (hR : 1 ≤ R) :
    (interior (puncturedSphereTruncation c a R)).Nonempty := by
  -- The points at distance more than `‖a i‖ exp (-2πR) / 2` from every center and of modulus less
  -- than `2 exp (2πR)` form an open subset of `Σ_R`.
  set e := Real.exp (-(2 * π * R))
  set W : Set ℂ := {w | (∀ i, ‖a i‖ * e / 2 < ‖w - c i‖) ∧ ‖w‖ < 2 * Real.exp (2 * π * R)}
  have hW : IsOpen W := by
    simp only [W, ofPred_and, ofPred_forall]
    exact (isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (by fun_prop)).inter
      (isOpen_lt (by fun_prop) continuous_const)
  have hWR : W ⊆ puncturedSphereTruncation c a R := fun w hw ↦
    mem_puncturedSphereTruncation.2 ⟨fun i ↦ (hw.1 i).le, hw.2.le⟩
  refine (Nonempty.mono (interior_maximal hWR hW)) ?_
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · -- Without input ends, `0` lies in `W`.
    exact ⟨0, fun i ↦ hι.elim i, by rw [norm_zero]; positivity⟩
  -- Otherwise `W` contains `c i₀ + r a i₀`, for `r = (exp (-2πR) + 1) / 4`, so that
  -- `exp (-2πR) / 2 < r < 1 / 2`.
  have he : e < 1 := Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
  set r : ℝ := (e + 1) / 4
  have hr₀ : 0 ≤ r := by positivity
  have hr₁ : e / 2 < r := by simp only [r]; linarith
  have hr₂ : r < 1 / 2 := by simp only [r]; linarith
  have hai₀ := norm_pos_iff.2 (ha i₀)
  have hnorm : ‖a i₀ * r‖ = ‖a i₀‖ * r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀]
  refine ⟨c i₀ + a i₀ * r, fun j ↦ ?_, ?_⟩
  · rcases eq_or_ne j i₀ with rfl | hj
    · rw [add_sub_cancel_left, hnorm, mul_div_assoc]
      exact mul_lt_mul_of_pos_left hr₁ hai₀
    · have h := hsep hj.symm
      have htri : ‖c i₀ - c j‖ ≤ ‖c i₀ + a i₀ * r - c j‖ + ‖a i₀ * r‖ := by
        have := norm_sub_le (c i₀ + a i₀ * r - c j) (a i₀ * r)
        rwa [sub_right_comm, add_sub_cancel_right] at this
      have : ‖a j‖ * e ≤ ‖a j‖ := mul_le_of_le_one_right (norm_nonneg _) he.le
      have hpos := mul_pos hai₀ (sub_pos.2 hr₂)
      rw [hnorm] at htri
      nlinarith
  · have htri : ‖c i₀ + a i₀ * r‖ ≤ ‖c i₀‖ + ‖a i₀ * r‖ := norm_add_le _ _
    have h2π : Real.exp (2 * π) ≤ Real.exp (2 * π * R) :=
      Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
    have hlt := mul_lt_mul_of_pos_left hr₂ hai₀
    rw [hnorm] at htri
    linarith [hout i₀]

/-- For a nonzero scale `a`, a point at distance between `‖a‖ exp (-2πR) / 2` and
`‖a‖ exp (-2πr) / 2` from `c` is the image of a point with `r ≤ s ≤ R` and `t ∈ [-1/2, 1/2)` on the
input end with center `c` and scale `a`. -/
theorem exists_add_mul_cylindricalEndLift_eq {r : ℝ} {c a w : ℂ} (ha : a ≠ 0)
    (h₁ : ‖a‖ * Real.exp (-(2 * π * R)) / 2 ≤ ‖w - c‖)
    (h₂ : ‖w - c‖ ≤ ‖a‖ * Real.exp (-(2 * π * r)) / 2) :
    ∃ z : ℂ, z.re ∈ Icc r R ∧ z.im ∈ Ico (-1 / 2 : ℝ) (1 / 2) ∧
      c + a * zero.cylindricalEndLift z = w := by
  have hapos := norm_pos_iff.2 ha
  set ζ := (w - c) / a
  have hζn : ‖ζ‖ = ‖w - c‖ / ‖a‖ := norm_div _ _
  have hζ : ζ ≠ zero.endCenter := by
    rw [endCenter_zero]
    intro h
    rw [h, norm_zero, eq_comm, div_eq_zero_iff] at hζn
    have : 0 < ‖a‖ * Real.exp (-(2 * π * R)) / 2 := by positivity
    rcases hζn with h | h <;> linarith
  refine ⟨zero.endCoord ζ, ⟨?_, ?_⟩, zero.im_endCoord_mem_Ico ζ, ?_⟩
  · refine le_re_endCoord_of_norm_sub_endCenter_le (by decide) hζ ?_
    rw [endCenter_zero, sub_zero, hζn, div_le_iff₀ hapos]
    linarith
  · refine (re_endCoord_le_iff (by decide) hζ).2 ?_
    rw [endCenter_zero, sub_zero, hζn, le_div_iff₀ hapos]
    linarith
  · rw [cylindricalEndLift_endCoord zero hζ, mul_div_cancel₀ _ ha, add_sub_cancel]

/-- If the discs `‖w - c i‖ < ‖a i‖ / 2` of the input ends, with nonzero scales, are pairwise
disjoint, the centers are pairwise distinct. -/
theorem injective_of_pairwise_add_le_norm_sub (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j => ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖) : Function.Injective c :=
  Function.injective_iff_pairwise_ne.2 <| hsep.mono fun i j h hc ↦ by
    rw [hc, sub_self, norm_zero] at h
    linarith [half_pos (norm_pos_iff.2 (ha i)), half_pos (norm_pos_iff.2 (ha j))]

/-- If the discs `‖w - c i‖ < ‖a i‖ / 2` are pairwise disjoint, then a point with `s > 0` on an
input end with nonzero scale is not the center of any input end. -/
theorem add_mul_cylindricalEndLift_ne
    (hsep : Pairwise fun i j => ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖) {i : ι} (ha : a i ≠ 0)
    {z : ℂ} (hz : 0 < z.re) (j : ι) : c i + a i * zero.cylindricalEndLift z ≠ c j := by
  have hd := norm_add_mul_cylindricalEndLift_sub (c i) (a i) z
  have hapos := norm_pos_iff.2 ha
  have hlt : ‖a i‖ * Real.exp (-(2 * π * z.re)) / 2 < ‖a i‖ / 2 := by
    have : Real.exp (-(2 * π * z.re)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
    nlinarith
  intro h
  rcases eq_or_ne j i with rfl | hji
  · rw [h, sub_self, norm_zero] at hd
    have : 0 < ‖a j‖ * Real.exp (-(2 * π * z.re)) / 2 := by positivity
    linarith
  · rw [h] at hd
    have := hsep hji
    linarith [norm_nonneg (a j), norm_sub_rev (c j) (c i)]

/-- The end lift `z ↦ c + a φ₀(z)` of an input end with nonzero scale `a` is injective on every
horizontal strip `t₀ ≤ Im z < t₀ + 1`. -/
theorem injOn_add_mul_cylindricalEndLift {c a : ℂ} (ha : a ≠ 0) (t₀ : ℝ) :
    InjOn (fun z ↦ c + a * zero.cylindricalEndLift z) {z | z.im ∈ Ico t₀ (t₀ + 1)} :=
  fun _ hp _ hq h ↦ zero.injOn_cylindricalEndLift t₀ hp hq <| by
    simpa only [add_right_inj, mul_right_inj' ha] using h

/-- The end lift `z ↦ c + a φ₀(z)` of an input end with nonzero scale `a`, in real coordinates, is
injective on every horizontal strip `S × [t₀, t₀ + 1)`. -/
theorem injOn_realChart_add_mul_cylindricalEndLift {c a : ℂ} (ha : a ≠ 0) {S : Set ℝ} {t₀ : ℝ} :
    InjOn (realChart fun z ↦ c + a * zero.cylindricalEndLift z) (S ×ˢ Ico t₀ (t₀ + 1)) :=
  injOn_realChart <| (injOn_add_mul_cylindricalEndLift ha t₀).mono <| by
    rintro _ ⟨p, hp, rfl⟩
    simpa using hp.2

/-- The end lift `z ↦ c + a φ₀(z)` of an input end, in real coordinates, has period one in the
angular coordinate. -/
theorem realChart_add_mul_cylindricalEndLift_add_one (c a : ℂ) (s t : ℝ) :
    realChart (fun z ↦ c + a * zero.cylindricalEndLift z) (s, t + 1) =
      realChart (fun z ↦ c + a * zero.cylindricalEndLift z) (s, t) := by
  have h := zero.periodic_cylindricalEndLift s t
  simp only [Complex.ofReal_add, Complex.ofReal_one] at h
  rw [TauCeti.Complex.realChart_mk, TauCeti.Complex.realChart_mk, Complex.ofReal_add,
    Complex.ofReal_one, h]

/-- In real coordinates, a point `z` away from the center `c` is reached by the end lift
`w ↦ c + a φ₀(w)` of the input end with nonzero scale `a` at the end coordinate of `(z - c) / a`. -/
theorem realChart_add_mul_cylindricalEndLift_endCoord {c a : ℂ} (ha : a ≠ 0) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ c) :
    realChart (fun w ↦ c + a * zero.cylindricalEndLift w)
      (Complex.equivRealProdCLM (zero.endCoord ((Complex.equivRealProdCLM.symm z - c) / a))) =
      z := by
  have hv : (Complex.equivRealProdCLM.symm z - c) / a ≠ zero.endCenter := by
    rw [endCenter_zero]
    exact div_ne_zero (sub_ne_zero.2 hz) ha
  rw [TauCeti.Complex.realChart_apply, ContinuousLinearEquiv.symm_apply_apply,
    zero.cylindricalEndLift_endCoord hv, mul_div_cancel₀ _ ha, add_sub_cancel,
    ContinuousLinearEquiv.apply_symm_apply]

/-- In real coordinates, a point of the input end with center `c` and scale `a`, at longitudinal
coordinate `s`, lies at distance `‖a‖ exp (-2πs) / 2` from the center. -/
theorem norm_equivRealProdCLM_symm_realChart_add_mul_cylindricalEndLift_sub (c a : ℂ)
    (ζ : ℝ × ℝ) :
    ‖Complex.equivRealProdCLM.symm (realChart (fun z ↦ c + a * zero.cylindricalEndLift z) ζ) - c‖ =
      ‖a‖ * Real.exp (-(2 * π * ζ.1)) / 2 := by
  rw [equivRealProdCLM_symm_realChart, norm_add_mul_cylindricalEndLift_sub,
    Complex.equivRealProdCLM_symm_apply_re]

/-- A field that vanishes near the center of an input chart vanishes locally throughout the
chart beyond some height, since the chart approaches the center exponentially. -/
theorem exists_forall_comp_realChart_add_mul_cylindricalEndLift_eventuallyEq_zero
    {W : Type*} [Zero W]
    {f : ℝ × ℝ → W} {c : ℂ} (a : ℂ) (hc : Complex.equivRealProdCLM c ∉ tsupport f) :
    ∃ N, ∀ ζ : ℝ × ℝ, N < ζ.1 →
      f ∘ realChart (fun z ↦ c + a * zero.cylindricalEndLift z) =ᶠ[𝓝 ζ] 0 := by
  have hzero := Complex.equivRealProdCLM.continuous.continuousAt.preimage_mem_nhds
    (notMem_tsupport_iff_eventuallyEq.mp hc)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hzero
  have hexp : Tendsto (fun s : ℝ ↦ Real.exp (-(2 * π * s))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop (show 0 < 2 * π by positivity)))
  have hdist : Tendsto (fun s : ℝ ↦ ‖a‖ * Real.exp (-(2 * π * s)) / 2) atTop (𝓝 0) := by
    simpa using (hexp.const_mul ‖a‖).div_const 2
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hdist.eventually_lt_const hr)
  refine ⟨N, fun ζ hζ ↦ ?_⟩
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hζ] with w hw
  let z := realChart (fun z ↦ c + a * zero.cylindricalEndLift z) w
  have hz : Complex.equivRealProdCLM.symm z ∈ Metric.ball c r := by
    rw [Metric.mem_ball, dist_eq_norm,
      norm_equivRealProdCLM_symm_realChart_add_mul_cylindricalEndLift_sub]
    exact hN _ hw.le
  simpa only [mem_preimage, mem_ofPred_eq, ContinuousLinearEquiv.apply_symm_apply,
    Function.comp_apply, Pi.zero_apply, z] using hball hz

/-- The truncation of a sphere with moving input ends is compact in real coordinates. -/
theorem isCompact_preimage_puncturedSphereTruncation (c a : ι → ℂ) (R : ℝ) :
    IsCompact (Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R) :=
  Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2
    (isCompact_puncturedSphereTruncation c a R)

/-- **The truncations of a compact family of spheres form a compact set.** For centers and scales
which are continuous in a parameter `p` on a compact set `A`, the pairs `(p, z)` of a parameter
`p ∈ A` and a point `z` of the truncation `Σ_R` of the sphere at `p` form a compact set. -/
theorem isCompact_setOf_mem_preimage_puncturedSphereTruncation {P : Type*} [TopologicalSpace P]
    {A : Set P} (hA : IsCompact A) {c a : P → ι → ℂ} (hc : ContinuousOn c A)
    (ha : ContinuousOn a A) (R : ℝ) :
    IsCompact {q : P × (ℝ × ℝ) | q.1 ∈ A ∧
      q.2 ∈ Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation (c q.1) (a q.1) R} := by
  set D : Set (P × (ℝ × ℝ)) :=
    A ×ˢ (Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (2 * Real.exp (2 * π * R)))
  have hD : IsCompact D := hA.prod
    (Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _))
  -- Over `A` the conditions at the input ends are closed.
  have hcl (i : ι) : ∃ t : Set (P × (ℝ × ℝ)), IsClosed t ∧
      {q : P × (ℝ × ℝ) | ‖a q.1 i‖ * Real.exp (-(2 * π * R)) / 2 ≤
        ‖Complex.equivRealProdCLM.symm q.2 - c q.1 i‖} ∩ D = t ∩ D := by
    have hc' : ContinuousOn (fun q : P × (ℝ × ℝ) ↦ c q.1 i) D :=
      (continuousOn_pi.1 hc i).comp continuousOn_fst fun q hq ↦ hq.1
    have ha' : ContinuousOn (fun q : P × (ℝ × ℝ) ↦ a q.1 i) D :=
      (continuousOn_pi.1 ha i).comp continuousOn_fst fun q hq ↦ hq.1
    have hf : ContinuousOn (fun q : P × (ℝ × ℝ) ↦ ‖Complex.equivRealProdCLM.symm q.2 - c q.1 i‖ -
        ‖a q.1 i‖ * Real.exp (-(2 * π * R)) / 2) D :=
      ((Complex.equivRealProdCLM.symm.continuous.comp continuous_snd).continuousOn.sub hc').norm.sub
        ((ha'.norm.mul continuousOn_const).div_const 2)
    obtain ⟨t, ht, h⟩ := continuousOn_iff_isClosed.1 hf (Ici 0) isClosed_Ici
    refine ⟨t, ht, h ▸ ?_⟩
    ext q
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ici, sub_nonneg]
  choose t ht hteq using hcl
  convert hD.inter_right (isClosed_iInter ht) using 1
  ext q
  have h (i : ι) := Set.ext_iff.1 (hteq i) q
  simp only [mem_inter_iff, mem_ofPred_eq] at h
  simp only [mem_ofPred_eq, mem_preimage, mem_puncturedSphereTruncation, mem_inter_iff, mem_iInter]
  constructor
  · rintro ⟨hq, hin, hout⟩
    have hqD : q ∈ D := ⟨hq, by simpa using hout⟩
    exact ⟨hqD, fun i ↦ ((h i).1 ⟨hin i, hqD⟩).1⟩
  · rintro ⟨hqD, hq⟩
    exact ⟨hqD.1, fun i ↦ ((h i).2 ⟨hq i, hqD⟩).1, by simpa using hqD.2⟩

/-- For nonzero scales, the truncation in real coordinates lies in the plane minus the centers. -/
theorem preimage_puncturedSphereTruncation_subset (ha : ∀ i, a i ≠ 0) (R : ℝ) :
    Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R ⊆
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} :=
  fun _ hz i ↦ ne_of_mem_puncturedSphereTruncation (ha i) hz

/-- For finitely many input ends with nonzero scales, the truncations `Σ_R` read in real
coordinates exhaust the sphere minus its punctures: the points of the plane other than the centers
of the input ends. -/
theorem iUnion_preimage_puncturedSphereTruncation [Finite ι] (ha : ∀ i, a i ≠ 0) :
    ⋃ R : ℝ, Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R =
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} := by
  rw [← preimage_iUnion, iUnion_puncturedSphereTruncation ha, preimage_ofPred_eq]

/-- For finitely many input ends with nonzero scales, the interiors of the truncations `Σ_R`, read
in real coordinates, already exhaust the sphere minus its punctures. -/
theorem iUnion_interior_preimage_puncturedSphereTruncation [Finite ι] (ha : ∀ i, a i ≠ 0) :
    ⋃ R : ℝ, interior (Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R) =
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} := by
  rw [← iUnion_preimage_puncturedSphereTruncation ha]
  refine (iUnion_mono fun R ↦ interior_subset).antisymm (iUnion_subset fun R z hz ↦ ?_)
  exact mem_iUnion.2 ⟨R + 1, preimage_interior_subset_interior_preimage
    Complex.equivRealProdCLM.symm.continuous
    (puncturedSphereTruncation_subset_interior ha (lt_add_one R) hz)⟩

/-- **Integrals over the truncations of a sphere with moving input ends.** In the real coordinates,
for finitely many input ends with nonzero scales and any measure `μ`, the lower Lebesgue integrals
of a function `f : ℝ × ℝ → ℝ≥0∞` over the truncations `Σ_R` tend to its integral over the sphere
minus its punctures, the points of the plane other than the centers, as `R → ∞`. -/
theorem tendsto_setLIntegral_puncturedSphereTruncation [Finite ι] (ha : ∀ i, a i ≠ 0)
    (μ : MeasureTheory.Measure (ℝ × ℝ)) (f : ℝ × ℝ → ENNReal) :
    Tendsto
      (fun R ↦ ∫⁻ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R, f z ∂μ)
      atTop (𝓝 (∫⁻ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, f z ∂μ)) := by
  have h := MeasureTheory.tendsto_measure_iUnion_atTop (μ := μ.withDensity f)
    (s := fun R ↦ Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R)
    fun _ _ hR ↦ preimage_mono (puncturedSphereTruncation_mono hR)
  rw [iUnion_preimage_puncturedSphereTruncation ha, MeasureTheory.withDensity_apply f
    (isOpen_forall_ne Complex.equivRealProdCLM.symm.continuous).measurableSet] at h
  exact h.congr fun R ↦ MeasureTheory.withDensity_apply f
    (isCompact_preimage_puncturedSphereTruncation c a R).isClosed.measurableSet

/-- **Bochner integrals over the truncations of a sphere with moving input ends.** For finitely many
input ends with nonzero scales, the integrals over the truncations `Σ_R`, read in the real
coordinates, of a function `f` which is integrable on the sphere minus its punctures tend to its
integral there as `R → ∞`. -/
theorem tendsto_setIntegral_puncturedSphereTruncation {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Finite ι] (ha : ∀ i, a i ≠ 0) {μ : MeasureTheory.Measure (ℝ × ℝ)}
    {f : ℝ × ℝ → F} (hf : MeasureTheory.IntegrableOn f
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} μ) :
    Tendsto
      (fun R ↦ ∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R, f z ∂μ)
      atTop (𝓝 (∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, f z ∂μ)) := by
  rw [← iUnion_preimage_puncturedSphereTruncation ha] at hf ⊢
  exact MeasureTheory.tendsto_setIntegral_of_monotone
    (fun R ↦ (isCompact_preimage_puncturedSphereTruncation c a R).isClosed.measurableSet)
    (fun _ _ hR ↦ preimage_mono (puncturedSphereTruncation_mono hR)) hf

/-- If the discs `‖w - c i‖ < ‖a i‖ / 2` are pairwise disjoint, then a point with `s > 0` of the
chart `ψ_i = realChart (z ↦ c i + a i φ₀(z))` of an input end with nonzero scale is not the
center of any input end. -/
theorem equivRealProdCLM_symm_realChart_add_mul_cylindricalEndLift_ne
    (hsep : Pairwise fun i j => ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖) {i : ι} (ha : a i ≠ 0)
    {ζ : ℝ × ℝ} (hζ : 0 < ζ.1) (j : ι) :
    Complex.equivRealProdCLM.symm
      (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) ≠ c j := by
  rw [TauCeti.Complex.equivRealProdCLM_symm_realChart]
  exact add_mul_cylindricalEndLift_ne hsep ha (by simpa using hζ) j

end TauCeti.ThricePuncturedSphere
