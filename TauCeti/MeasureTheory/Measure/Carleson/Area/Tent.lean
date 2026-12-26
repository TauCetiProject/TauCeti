/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Carleson.Area.Functional
public import TauCeti.MeasureTheory.Measure.Carleson.Tent
import TauCeti.MeasureTheory.Function.LpSeminorm.Support

/-!
# Functions supported in a tent

Let `F` be a function on `X × ℝ` that vanishes almost everywhere outside the tent `T(O)` over a set
`O ⊆ X`. If `α ≤ 1`, a cone `Γ_α(x)` with vertex `x ∉ O` does not meet `T(O)`, so the area
functional `A_α(F)` vanishes outside `O`. Let moreover `X` be second countable with measurable open
sets, and let `μ` be finite on balls. For `0 < α` the identity
`‖A_α(F)‖_{L²(μ)} = ‖F‖_{L²(dμ dt / t)}` holds
(`MeasureTheory.Measure.lintegral_areaFunctional_sq`), and for `α ≤ 0` the area functional is zero
(`MeasureTheory.Measure.areaFunctional_of_nonpos`). With Hölder's inequality on `O` this bounds the
`L^p` norm of `A_α(F)` for `α ≤ 1` and `p ≤ 2`. If `O` is bounded, then for every aperture `α` the
vertices of the cones that meet `T(O)` form a bounded set, so `A_α(F)` lies in `L^p` for `p ≤ 2` if
`F` has finite `L²(dμ dt / t)` norm.

## Main results

* `TauCeti.Carleson.isBounded_setOf_not_disjoint_tent_coneAt`: the vertices of the cones of a given
  aperture that meet the tent over a bounded set form a bounded set.
* `MeasureTheory.Measure.areaFunctional_eq_zero_of_disjoint`: if `‖F ·‖ₑ` vanishes a.e. outside a
  set that does not meet `Γ_α(x)`, then `A_α(F)(x) = 0`.
* `MeasureTheory.Measure.areaFunctional_eq_zero_of_notMem`: if `‖F ·‖ₑ` vanishes a.e. outside
  `T(O)` and `α ≤ 1`, then `A_α(F)` vanishes outside `O`.
* `MeasureTheory.Measure.eLpNorm_areaFunctional_le_mul_measure_rpow`: for `p ≤ 2`, the `L^p` norm
  of `A_α(F)` is at most `(∫ ‖F‖ₑ² dμ dt / t)^(1/2) * μ(O)^(1/p - 1/2)`.
* `MeasureTheory.Measure.lintegral_areaFunctional_le_mul_measure_rpow`: the case `p = 1`.
* `MeasureTheory.Measure.memLp_areaFunctional_of_tent`: if `‖F ·‖ₑ` vanishes a.e. outside the tent
  over a bounded set and `∫ ‖F‖ₑ² dμ dt / t < ∞`, then `A_α(F)` lies in `L^p` for `p ≤ 2` and every
  aperture `α`.
* `TauCeti.IsDoubling.lintegral_areaFunctional_le_of_carlesonBox`: for a doubling measure with
  constant `D`, the bound `D^(1/2) * (∫ ‖F‖ₑ² dμ dt / t)^(1/2) * μ(B(c, r))^(1/2)` for the integral
  of `A_α(F)`, if `‖F ·‖ₑ` vanishes a.e. outside the Carleson box over `B(c, r)`.

## References

* R. R. Coifman, Y. Meyer, E. M. Stein, *Some new function spaces and their applications to
  harmonic analysis*, J. Funct. Anal. **62** (1985), 304–335.
-/

public section

open MeasureTheory Metric Set TauCeti.Carleson
open scoped ENNReal NNReal

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [ENorm E] {μ : Measure X} {α : ℝ}
  {F : X × ℝ → E}

/-- Let `O` be bounded. Then the vertices `x` of the cones `Γ_α(x)` that meet the tent over `O` form
a bounded set, for every aperture `α`. If `O` is not the whole space, the heights of the points of
the tent are bounded, by the distances to a point outside `O`. -/
theorem TauCeti.Carleson.isBounded_setOf_not_disjoint_tent_coneAt {X : Type*} [PseudoMetricSpace X]
    {O : Set X} (hO : Bornology.IsBounded O) (α : ℝ) :
    Bornology.IsBounded {x | ¬Disjoint (tent O) (coneAt α x)} := by
  rcases eq_or_ne O univ with rfl | hne
  · exact hO.subset (subset_univ _)
  obtain ⟨z, hz⟩ := (ne_univ_iff_exists_notMem O).1 hne
  obtain ⟨R, hR⟩ := hO.subset_closedBall z
  refine (isBounded_closedBall (x := z) (r := |α| * R + R)).subset fun x hx => ?_
  obtain ⟨p, hpO, hpx⟩ := not_disjoint_iff.1 hx
  obtain ⟨hp0, hpb⟩ := mem_tent.1 hpO
  have hpz : dist p.1 z ≤ R := mem_closedBall.1 (hR (hpb (mem_ball_self hp0)))
  have hpR : p.2 ≤ R := (not_lt.1 fun h => hz (hpb (mem_ball'.2 h))).trans hpz
  have hxp : dist x p.1 < α * p.2 := mem_ball.1 (mem_coneAt_iff_mem_ball.1 hpx)
  have hαp : α * p.2 ≤ |α| * R :=
    mul_le_mul (le_abs_self α) hpR hp0.le (abs_nonneg α)
  exact mem_closedBall.2 ((dist_triangle x p.1 z).trans (by linarith))

namespace MeasureTheory.Measure

/-- If `‖F ·‖ₑ` vanishes `μ.upperHalfSpaceMeasure`-almost everywhere outside a set `S` that does not
meet the cone `Γ_α(x)`, then the area functional `A_α(F)` vanishes at `x`. Neither `F` nor `S` nor
the open subsets of `X` need to be measurable. -/
theorem areaFunctional_eq_zero_of_disjoint {S : Set (X × ℝ)}
    (hF : ∀ᵐ p ∂μ.upperHalfSpaceMeasure, p ∉ S → ‖F p‖ₑ = 0) {x : X}
    (hx : Disjoint S (coneAt α x)) : μ.areaFunctional α F x = 0 := by
  have h : ∫⁻ p in coneAt α x, ‖F p‖ₑ ^ 2 / μ (ball p.1 (α * p.2)) ∂μ.upperHalfSpaceMeasure ≤
      ∫⁻ _ in coneAt α x, 0 ∂μ.upperHalfSpaceMeasure :=
    setLIntegral_mono_ae aemeasurable_const (hF.mono fun p hp hpx => by
      simp [hp fun hpS => hx.notMem_of_mem_left hpS hpx])
  rw [areaFunctional_def, nonpos_iff_eq_zero.1 (h.trans_eq lintegral_zero),
    ENNReal.zero_rpow_of_pos (by norm_num)]

/-- Let `α ≤ 1`, and let `‖F ·‖ₑ` vanish `μ.upperHalfSpaceMeasure`-almost everywhere outside the
tent over `O`. Then the area functional `A_α(F)` vanishes at every point outside `O`. Neither `F`
nor `O` nor the open subsets of `X` need to be measurable. -/
theorem areaFunctional_eq_zero_of_notMem (hα : α ≤ 1) {O : Set X}
    (hF : ∀ᵐ p ∂μ.upperHalfSpaceMeasure, p ∉ tent O → ‖F p‖ₑ = 0) {x : X} (hx : x ∉ O) :
    μ.areaFunctional α F x = 0 :=
  areaFunctional_eq_zero_of_disjoint hF <| disjoint_left.2 fun _ hpO hpx =>
    hx <| (mem_tent.1 hpO).2 <| ball_subset_ball
      (mul_le_of_le_one_left (mem_tent.1 hpO).1.le hα) (mem_coneAt_iff_mem_ball.1 hpx)

variable [OpensMeasurableSpace X] [SecondCountableTopology X]

/-- **The `L^p` norm of the area functional of a function supported in a tent.** Let `X` be second
countable with measurable open sets, let `μ` be finite on balls, and let `α ≤ 1`. If `‖F ·‖ₑ`
vanishes `μ.upperHalfSpaceMeasure`-almost everywhere outside the tent over `O`, then for `p ≤ 2` the
`L^p` norm of `A_α(F)` is at most `(∫ ‖F‖ₑ²)^(1/2) * μ(O)^(1/p - 1/2)`, where the integral is with
respect to `μ.upperHalfSpaceMeasure`. Neither `F` nor `O` needs to be measurable. -/
theorem eLpNorm_areaFunctional_le_mul_measure_rpow (hfin : ∀ (x : X) (r : ℝ), μ (ball x r) ≠ ∞)
    (hα : α ≤ 1) {O : Set X}
    (hF : ∀ᵐ p ∂μ.upperHalfSpaceMeasure, p ∉ tent O → ‖F p‖ₑ = 0) {p : ℝ≥0∞} (hp : p ≤ 2) :
    eLpNorm (μ.areaFunctional α F) p μ ≤
      (∫⁻ q, ‖F q‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure) ^ (1 / 2 : ℝ) *
        μ O ^ (1 / p.toReal - 1 / 2) := by
  rcases le_or_gt α 0 with hα0 | hα0
  · simp [areaFunctional_of_nonpos μ hα0 F]
  have : IsLocallyFiniteMeasure μ :=
    isLocallyFiniteMeasure_of_forall_measure_ball_ne_top one_pos fun x => hfin x 1
  have hA : AEStronglyMeasurable (μ.areaFunctional α F) μ :=
    (measurable_areaFunctional measurable_dist α F).aestronglyMeasurable
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_of_ae_compl_eq_zero hp hA
    (ae_of_all _ fun _ hx => areaFunctional_eq_zero_of_notMem hα hF hx)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hA] at h
  simpa only [eNorm_eq_self, ENNReal.toReal_ofNat, ENNReal.rpow_two,
    lintegral_areaFunctional_sq hfin hα0 F] using h

/-- **The integral of the area functional of a function supported in a tent.** Let `X` be second
countable with measurable open sets, let `μ` be finite on balls, and let `α ≤ 1`. If `‖F ·‖ₑ`
vanishes `μ.upperHalfSpaceMeasure`-almost everywhere outside the tent over `O`, then the integral of
`A_α(F)` is at most `(∫ ‖F‖ₑ²)^(1/2) * μ(O)^(1/2)`, where the integral of `‖F ·‖ₑ²` is with respect
to `μ.upperHalfSpaceMeasure`. Neither `F` nor `O` needs to be measurable. -/
theorem lintegral_areaFunctional_le_mul_measure_rpow (hfin : ∀ (x : X) (r : ℝ), μ (ball x r) ≠ ∞)
    (hα : α ≤ 1) {O : Set X}
    (hF : ∀ᵐ p ∂μ.upperHalfSpaceMeasure, p ∉ tent O → ‖F p‖ₑ = 0) :
    ∫⁻ x, μ.areaFunctional α F x ∂μ ≤
      (∫⁻ p, ‖F p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure) ^ (1 / 2 : ℝ) * μ O ^ (1 / 2 : ℝ) := by
  have : IsLocallyFiniteMeasure μ :=
    isLocallyFiniteMeasure_of_forall_measure_ball_ne_top one_pos fun x => hfin x 1
  have h := eLpNorm_areaFunctional_le_mul_measure_rpow hfin hα hF one_le_two
  rw [eLpNorm_one_eq_lintegral_eNorm
    (measurable_areaFunctional measurable_dist α F).aestronglyMeasurable,
    show 1 / (1 : ℝ≥0∞).toReal - 1 / 2 = 1 / 2 by norm_num] at h
  simpa only [eNorm_eq_self] using h

/-- **Functions supported in the tent over a bounded set.** Let `X` be second countable with
measurable open sets, and let `μ` be finite on balls. If `‖F ·‖ₑ` vanishes
`μ.upperHalfSpaceMeasure`-almost everywhere outside the tent over a bounded set `O`, and the
integral of `‖F ·‖ₑ²` with respect to `μ.upperHalfSpaceMeasure` is finite, then `A_α(F)` lies in
`L^p(μ)` for every `p ≤ 2` and every aperture `α`. Neither `F` nor `O` needs to be measurable. -/
theorem memLp_areaFunctional_of_tent (hfin : ∀ (x : X) (r : ℝ), μ (ball x r) ≠ ∞) (α : ℝ)
    {O : Set X} (hO : Bornology.IsBounded O)
    (hF : ∀ᵐ p ∂μ.upperHalfSpaceMeasure, p ∉ tent O → ‖F p‖ₑ = 0)
    (hint : ∫⁻ q, ‖F q‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure ≠ ∞) {p : ℝ≥0∞} (hp : p ≤ 2) :
    MemLp (μ.areaFunctional α F) p μ := by
  rcases le_or_gt α 0 with hα0 | hα0
  · simp [hα0]
  have : IsLocallyFiniteMeasure μ :=
    isLocallyFiniteMeasure_of_forall_measure_ball_ne_top one_pos fun x => hfin x 1
  have hA : AEStronglyMeasurable (μ.areaFunctional α F) μ :=
    (measurable_areaFunctional measurable_dist α F).aestronglyMeasurable
  have h2 : MemLp (μ.areaFunctional α F) 2 μ := by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hA]
    simp only [eNorm_eq_self, ENNReal.toReal_ofNat, ENNReal.rpow_two,
      lintegral_areaFunctional_sq hfin hα0 F]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hint
  refine h2.mono_exponent_of_measure_support_ne_top
    (s := {x | ¬Disjoint (tent O) (coneAt α x)})
    (fun x hx => areaFunctional_eq_zero_of_disjoint hF (not_not.1 hx)) ?_ hp
  rcases isEmpty_or_nonempty X with hX | ⟨⟨c⟩⟩
  · simp [Subsingleton.elim μ 0]
  obtain ⟨R, hR⟩ := (isBounded_setOf_not_disjoint_tent_coneAt hO α).subset_ball c
  exact measure_ne_top_of_subset hR (hfin c R)

end MeasureTheory.Measure

/-- **The integral of the area functional of a function supported in a Carleson box.** Let open
subsets of `X` be measurable, let `μ` be a locally finite doubling measure with constant `D`, and
let `α ≤ 1`. If `‖F ·‖ₑ` vanishes `μ.upperHalfSpaceMeasure`-almost everywhere outside the Carleson
box over `B(c, r)`, then the integral of `A_α(F)` is at most
`D^(1/2) * ((∫ ‖F‖ₑ²)^(1/2) * μ(B(c, r))^(1/2))`, where the integral of `‖F ·‖ₑ²` is with respect to
`μ.upperHalfSpaceMeasure`. The function `F` need not be measurable. -/
theorem TauCeti.IsDoubling.lintegral_areaFunctional_le_of_carlesonBox [OpensMeasurableSpace X]
    [IsLocallyFiniteMeasure μ] {D : ℝ≥0} (hD : IsDoubling μ D)
    (hα : α ≤ 1) {c : X} {r : ℝ}
    (hF : ∀ᵐ p ∂μ.upperHalfSpaceMeasure, p ∉ carlesonBox c r → ‖F p‖ₑ = 0) :
    ∫⁻ x, μ.areaFunctional α F x ∂μ ≤ (D : ℝ≥0∞) ^ (1 / 2 : ℝ) *
      ((∫⁻ p, ‖F p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure) ^ (1 / 2 : ℝ) * μ (ball c r) ^ (1 / 2 : ℝ)) := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  have : μ.IsOpenPosMeasure := hD.isOpenPosMeasure hμ
  have : SecondCountableTopology X := secondCountableTopology_of_isDoubling hD
  refine (Measure.lintegral_areaFunctional_le_mul_measure_rpow hD.measure_ball_ne_top hα
    (hF.mono fun p hp hpT => hp fun h => hpT (carlesonBox_subset_tent_ball c r h))).trans ?_
  rw [mul_left_comm, ← ENNReal.mul_rpow_of_nonneg (D : ℝ≥0∞) _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  gcongr
  exact hD.measure_ball_two_mul_le c r
