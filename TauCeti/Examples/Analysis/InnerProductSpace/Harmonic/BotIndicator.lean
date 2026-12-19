/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic

/-!
# A function equal to `-∞` on a set is not subharmonic near its frontier

Upper semicontinuous subharmonic functions (`TauCeti.ESubharmonicOn`) take values in `[-∞, ∞)`.
Their means over spheres are extended-real integrals `MeasureTheory.erealIntegral`, which are `-∞`
as soon as the negative part has infinite integral. This file checks that this convention matters.

Let `u` be `-∞` on a set `V` and `0` off `V`. When `V` is open, `u` is upper semicontinuous and
never `+∞`, and its mean over any sphere meeting `V` is `-∞`
(`TauCeti.Examples.BotIndicator.erealIntegral_toSphere_indicator_bot`), because the sphere meets
`V` in a relatively open set, which has positive surface measure. So `u` is not subharmonic on any
neighbourhood of a frontier point `x` of `V`
(`TauCeti.Examples.BotIndicator.not_eSubharmonicOn_indicator_bot`): `u x = 0`, but the mean of `u`
over a small sphere about `x` meeting `V` is `-∞`. This holds for every `V`, since upper
semicontinuity forces `V` to be relatively open in the domain. If the value `-∞` were instead
sent to `0` before averaging, every such mean would be `0` and `u` would satisfy the
sub-mean-value inequality on every sphere
(`TauCeti.Examples.BotIndicator.mul_le_integral_toReal_toSphere`).

For `V` the open unit ball the function is `0` on `{‖x‖ ≥ 1}` and `-∞` on `{‖x‖ < 1}`. Its mean
over each sphere of radius `r ∈ (0, 2)` centred on the unit sphere is `-∞`, and it is not
subharmonic on any neighbourhood of a point of the unit sphere
(`TauCeti.Examples.BotIndicator.upperSemicontinuous_and_not_eSubharmonicOn_indicator_ball_bot`).

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4,
  Theorem-Definition 4.12.
-/

public section

namespace TauCeti.Examples.BotIndicator

open MeasureTheory Metric Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {U V : Set E}

/-- The mean of `-∞` on an open set `V` and `0` off `V` over a sphere of positive radius meeting
`V` is `-∞`. -/
theorem erealIntegral_toSphere_indicator_bot (hV : IsOpen V) {x : E} {r : ℝ} (hr : 0 < r)
    (hxV : (sphere x r ∩ V).Nonempty) :
    erealIntegral (volume : Measure E).toSphere
      (fun θ ↦ V.indicator (fun _ ↦ (⊥ : EReal)) (x + r • (θ : E))) = ⊥ := by
  have hφ : Continuous fun θ : sphere (0 : E) 1 ↦ x + r • (θ : E) := by fun_prop
  refine erealIntegral_eq_bot_of_measure_ne_zero
    ((measurable_const.indicator hV.measurableSet).comp hφ.measurable).aemeasurable ?_
  -- The points of the unit sphere sent into `V` form a nonempty open set.
  obtain ⟨y, hy, hyV⟩ := hxV
  have hθ : r⁻¹ • (y - x) ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_iff_norm] at hy
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, hy,
      inv_mul_cancel₀ hr.ne']
  have hset : {θ : sphere (0 : E) 1 | V.indicator (fun _ ↦ (⊥ : EReal)) (x + r • (θ : E)) = ⊥} =
      (fun θ : sphere (0 : E) 1 ↦ x + r • (θ : E)) ⁻¹' V := by
    ext θ
    by_cases h : x + r • (θ : E) ∈ V <;> simp [h]
  rw [hset]
  refine (hV.preimage hφ).measure_ne_zero _ ⟨⟨_, hθ⟩, ?_⟩
  simpa [smul_smul, mul_inv_cancel₀ hr.ne'] using hyV

/-- A function equal to `-∞` on a set `V` and to `0` off `V` is not subharmonic on any
neighbourhood of a frontier point of `V`: its value there is `0`, while its mean over a small
sphere about that point meeting `V` is `-∞`. No openness of `V` is assumed: upper semicontinuity
makes `V = {u < 0}` relatively open in the domain. -/
theorem not_eSubharmonicOn_indicator_bot {x : E} (hx : x ∈ frontier V) (hU : U ∈ 𝓝 x) :
    ¬ESubharmonicOn (V.indicator fun _ ↦ (⊥ : EReal)) U := by
  intro hu
  obtain ⟨ε, hε, hεU⟩ := nhds_basis_ball.mem_iff.1 hU
  -- Upper semicontinuity on `U` makes `V = {u < 0}` agree on `U` with an open set `O`, so on
  -- `ball x ε` it agrees with the open set `W = O ∩ ball x ε`.
  obtain ⟨O, hO, hUO⟩ := upperSemicontinuousOn_iff_preimage_Iio.1 hu.upperSemicontinuousOn 0
  have hlt (y : E) : V.indicator (fun _ ↦ (⊥ : EReal)) y < 0 ↔ y ∈ V := by
    by_cases hy : y ∈ V <;> simp [hy]
  have hW (y : E) (hy : y ∈ ball x ε) : y ∈ V ↔ y ∈ O ∩ ball x ε := by
    simpa [hεU hy, hlt, hy] using Set.ext_iff.1 hUO y
  have hxV : x ∉ V := fun h ↦ hx.2 (mem_interior.2 ⟨O ∩ ball x ε,
    fun y hy ↦ (hW y hy.2).2 hy, hO.inter isOpen_ball, (hW x (mem_ball_self hε)).1 h⟩)
  obtain ⟨y, hyV, hxy⟩ := Metric.mem_closure_iff.1 (frontier_subset_closure hx) ε hε
  have hy : y ∈ ball x ε := mem_ball.2 (dist_comm x y ▸ hxy)
  set r := dist y x
  have hr : 0 < r := dist_pos.2 fun h ↦ hxV (h ▸ hyV)
  -- Along the sphere of radius `r` about `x`, `u` is the `-∞` indicator of `W`.
  have hint : (fun θ : sphere (0 : E) 1 ↦ V.indicator (fun _ ↦ (⊥ : EReal)) (x + r • (θ : E))) =
      fun θ : sphere (0 : E) 1 ↦ (O ∩ ball x ε).indicator (fun _ ↦ ⊥) (x + r • (θ : E)) := by
    funext θ
    have hp : x + r • (θ : E) ∈ ball x ε := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le,
        norm_eq_of_mem_sphere θ, mul_one]
      exact mem_ball.1 hy
    by_cases h : x + r • (θ : E) ∈ V
    · rw [indicator_of_mem h, indicator_of_mem ((hW _ hp).1 h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt (hW _ hp).2 h)]
  have hle := hu.mul_le_erealIntegral_toSphere x r hr
    ((closedBall_subset_ball (mem_ball.1 hy)).trans hεU)
  rw [hint, erealIntegral_toSphere_indicator_bot (hO.inter isOpen_ball) hr
      ⟨y, mem_sphere.2 rfl, (hW y hy).1 hyV⟩,
    indicator_of_notMem hxV, mul_zero, le_bot_iff] at hle
  exact EReal.zero_ne_bot hle

/-- If the value `-∞` is sent to `0` before averaging, a function equal to `-∞` on a set `V` and
to `0` off `V` satisfies the sub-mean-value inequality on every sphere: each such mean is `0`, and
the function is at most `0`. -/
theorem mul_le_integral_toReal_toSphere (x : E) (r : ℝ) :
    ((volume : Measure E).toSphere.real univ : EReal) * V.indicator (fun _ ↦ ⊥) x ≤
      ((∫ θ : sphere (0 : E) 1,
        (V.indicator (fun _ ↦ (⊥ : EReal)) (x + r • (θ : E))).toReal ∂(volume : Measure E).toSphere
          : ℝ) : EReal) := by
  have h (y : E) : (V.indicator (fun _ ↦ (⊥ : EReal)) y).toReal = 0 := by
    by_cases hy : y ∈ V <;> simp [hy]
  simp only [h, integral_zero, EReal.coe_zero]
  by_cases hx : x ∈ V
  · rw [indicator_of_mem hx]
    rcases (measureReal_nonneg (μ := (volume : Measure E).toSphere) (s := univ)).eq_or_lt
      with h0 | hpos
    · simp [← h0]
    · rw [EReal.coe_mul_bot_of_pos hpos]
      exact bot_le
  · simp [hx]

/-- **The `-∞` indicator of the unit ball.** The function equal to `0` on `{‖x‖ ≥ 1}` and to `-∞`
on the open unit ball is upper semicontinuous and never `+∞`. Its mean over every sphere of radius
`r ∈ (0, 2)` centred on the unit sphere is `-∞`, and it is not subharmonic on any neighbourhood of
a point of the unit sphere. -/
theorem upperSemicontinuous_and_not_eSubharmonicOn_indicator_ball_bot :
    UpperSemicontinuous ((ball (0 : E) 1).indicator fun _ ↦ (⊥ : EReal)) ∧
      (∀ y, (ball (0 : E) 1).indicator (fun _ ↦ (⊥ : EReal)) y ≠ ⊤) ∧
      (∀ x ∈ sphere (0 : E) 1, ∀ r ∈ Ioo (0 : ℝ) 2, erealIntegral (volume : Measure E).toSphere
        (fun θ ↦ (ball (0 : E) 1).indicator (fun _ ↦ (⊥ : EReal)) (x + r • (θ : E))) = ⊥) ∧
      ∀ x ∈ sphere (0 : E) 1, ∀ U ∈ 𝓝 x,
        ¬ESubharmonicOn ((ball (0 : E) 1).indicator fun _ ↦ (⊥ : EReal)) U := by
  refine ⟨isOpen_ball.upperSemicontinuous_indicator bot_le, fun y ↦ ?_, fun x hx r hr ↦ ?_,
    fun x hx U hU ↦ not_eSubharmonicOn_indicator_bot (by rwa [frontier_ball _ one_ne_zero]) hU⟩
  · by_cases hy : y ∈ ball (0 : E) 1 <;> simp [hy]
  · -- The point `(1 - r) • x` lies on the sphere of radius `r` about `x` and in the unit ball.
    rw [mem_sphere_zero_iff_norm] at hx
    refine erealIntegral_toSphere_indicator_bot isOpen_ball hr.1 ⟨(1 - r) • x, ?_, ?_⟩
    · rw [mem_sphere_iff_norm, sub_smul, one_smul, sub_sub_cancel_left, norm_neg, norm_smul, hx,
        mul_one, Real.norm_of_nonneg hr.1.le]
    · rw [mem_ball_zero_iff, norm_smul, hx, mul_one, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [hr.1, hr.2]

end TauCeti.Examples.BotIndicator
