/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Euclidean.IntegralGeometry.ConvexRing
public import TauCeti.Probability.RandomClosedSet.Invariance
import TauCeti.Probability.RandomClosedSet.Operations

/-!
# The specific volume of a stationary random closed set

Let `Z` be a random closed set in a Euclidean space of dimension `d`. Its **specific intrinsic
volume** `v_j(Z)` is the limit of `E V_j(Z ∩ B_r) / V_d(B_r)` as `r → ∞`, where `B_r` is the closed
ball of radius `r` about the origin and `V_j` is the additive extension of the `j`-th intrinsic
volume to finite unions of convex bodies.

This file defines it and computes the top one: if `Z` is stationary and almost surely locally
polyconvex, that is `Z ∩ K` is a finite union of convex bodies for every compact convex set `K`,
then `v_d(Z)` is the **volume fraction** `P(x ∈ Z)`, which does not depend on the point `x`. Local
polyconvexity cannot be omitted, since the extension of `V_d` is `0` off the finite unions of
convex bodies.

By Fubini's theorem, the mean measure `E μ(Z ∩ W)` is the integral of `P(x ∈ Z)` over `x ∈ W`
(Robbins' theorem). For a stationary `Z` the integrand is constant, so
`E μ(Z ∩ W) = P(0 ∈ Z) μ(W)` for every window `W`. For the volume and the windows `B_r` this shows
that the quotient that defines `v_d(Z)` is constant in `r > 0`.

## Main definitions

* `TauCeti.RandomClosedSet.specificIntrinsicVolume P Z j`: the specific intrinsic volume `v_j(Z)`,
  a limit along balls. The limit is a junk value when it does not exist.

## Main results

* `TauCeti.RandomClosedSet.measurable_fell_measure_inter`: `μ(F ∩ W)` is a measurable function of
  the closed set `F`.
* `TauCeti.RandomClosedSet.lintegral_measure_inter`: Robbins' theorem.
* `TauCeti.RandomClosedSet.IsStationary.measure_setOf_mem_eq`: for a stationary random closed set
  the probability `P(x ∈ Z)` does not depend on `x`.
* `TauCeti.RandomClosedSet.IsStationary.lintegral_measure_inter`,
  `TauCeti.RandomClosedSet.IsStationary.integral_measureReal_inter`: then
  `E μ(Z ∩ W) = P(x ∈ Z) μ(W)`.
* `TauCeti.RandomClosedSet.IsStationary.integral_convexRingExtension_intrinsicVolume_finrank`:
  the mean of `V_d(Z ∩ W)` when `Z ∩ W` is almost surely polyconvex.
* `TauCeti.RandomClosedSet.specificIntrinsicVolume_top`: the specific volume is the volume
  fraction.
* `TauCeti.RandomClosedSet.specificIntrinsicVolume_eq_zero_of_finrank_lt`: `v_j(Z) = 0` for `j > d`.

## References

* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, (9.16), p. 397, and
  Theorem 9.2.1, p. 398.
* M. Kiderlen, *Introduction into integral geometry and stereology*, in E. Spodarev (ed.),
  *Stochastic Geometry, Spatial Statistics and Random Fields: Asymptotic Methods*, Lecture Notes in
  Mathematics 2068, Springer, 2013, (2.9), p. 36, and Exercise 2.8, p. 37.
-/

public section

open MeasureTheory Set Filter Metric Module TopologicalSpace Topology

open scoped ENNReal

attribute [local instance] TauCeti.fellMeasurableSpace

namespace TauCeti.RandomClosedSet

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### Robbins' theorem -/

section Fubini

variable {E : Type*} [TopologicalSpace E] [LocallyCompactSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

omit [LocallyCompactSpace E] [SecondCountableTopology E] in
/-- The section at a closed set `F` of the relation `x ∈ F` has measure `μ (F ∩ W)` for the
restriction of `μ` to `W`. -/
private theorem restrict_preimage_prodMk_setOf_mem (μ : Measure E) (W : Set E) (F : Closeds E) :
    μ.restrict W (Prod.mk F ⁻¹' {p : Closeds E × E | p.2 ∈ p.1}) = μ (F ∩ W) := by
  have h : Prod.mk F ⁻¹' {p : Closeds E × E | p.2 ∈ p.1} = F := by
    ext x
    simp
  rw [h, Measure.restrict_apply F.isClosed.measurableSet]

/-- The measure of the part of a closed set in a window `W` is a measurable function of the closed
set for the Fell σ-algebra. The set `W` need not be measurable. -/
theorem measurable_fell_measure_inter (μ : Measure E) [SFinite μ] (W : Set E) :
    Measurable fun F : Closeds E ↦ μ (F ∩ W) := by
  simpa only [restrict_preimage_prodMk_setOf_mem] using
    measurable_measure_prodMk_left (ν := μ.restrict W) (measurableSet_fell_setOf_mem (X := E))

/-- **Robbins' theorem.** The mean measure `E μ(Z ∩ W)` of the part of a random closed set `Z` in a
window `W` is the integral of `P(x ∈ Z)` over `x ∈ W`. The set `W` need not be measurable. -/
theorem lintegral_measure_inter [SFinite P] {Z : Ω → Closeds E} (hZ : AEMeasurable Z P)
    (μ : Measure E) [SFinite μ] (W : Set E) :
    ∫⁻ ω, μ (Z ω ∩ W) ∂P = ∫⁻ x in W, P {ω | x ∈ Z ω} ∂μ := by
  have hS := measurableSet_fell_setOf_mem (X := E)
  have hx (x : E) : (P.map Z) ((fun F ↦ (F, x)) ⁻¹' {p : Closeds E × E | p.2 ∈ p.1}) =
      P {ω | x ∈ Z ω} := by
    rw [Measure.map_apply_of_aemeasurable hZ (measurable_prodMk_right hS)]
    simp only [preimage_ofPred_eq]
  calc ∫⁻ ω, μ (Z ω ∩ W) ∂P = ∫⁻ F, μ (F ∩ W) ∂(P.map Z) :=
        (lintegral_map' (measurable_fell_measure_inter μ W).aemeasurable hZ).symm
    _ = ((P.map Z).prod (μ.restrict W)) {p : Closeds E × E | p.2 ∈ p.1} := by
        simp only [Measure.prod_apply hS, restrict_preimage_prodMk_setOf_mem]
    _ = ∫⁻ x in W, P {ω | x ∈ Z ω} ∂μ := by
        simp only [Measure.prod_apply_symm hS, hx]

end Fubini

/-- The probability that a stationary random closed set contains a point does not depend on the
point. -/
theorem IsStationary.measure_setOf_mem_eq {E : Type*} [TopologicalSpace E] [AddGroup E]
    [IsTopologicalAddGroup E] {Z : Ω → Closeds E} (hs : IsStationary P Z) (hZ : AEMeasurable Z P)
    (x y : E) : P {ω | x ∈ Z ω} = P {ω | y ∈ Z ω} := by
  have hmeas (z : E) : MeasurableSet {F : Closeds E | z ∈ F} := by
    simpa only [compl_ofPred, disjoint_singleton_right, SetLike.mem_coe, not_not] using
      (measurableSet_fell_setOf_disjoint (isCompact_singleton (x := z))).compl
  have hpre : AEMeasurable (fun ω ↦ (Z ω).preimage (continuous_sub_right (-x + y))) P :=
    (measurable_fell_preimage (continuous_sub_right (-x + y))).comp_aemeasurable hZ
  have h := congrArg (fun ν : Measure (Closeds E) ↦ ν {F : Closeds E | y ∈ F})
    (isStationary_iff.1 hs (-x + y))
  simp only [Measure.map_apply_of_aemeasurable hpre (hmeas y),
    Measure.map_apply_of_aemeasurable hZ (hmeas y)] at h
  simpa [← SetLike.mem_coe, sub_eq_add_neg] using h

section Stationary

variable {E : Type*} [TopologicalSpace E] [AddGroup E] [IsTopologicalAddGroup E]
  [LocallyCompactSpace E] [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {Z : Ω → Closeds E}

/-- For a stationary random closed set `Z` and every point `x`, the mean measure of `Z ∩ W` is
`P(x ∈ Z) μ(W)`. The measure `μ` need not be translation invariant. -/
theorem IsStationary.lintegral_measure_inter [SFinite P] (hs : IsStationary P Z)
    (hZ : AEMeasurable Z P) (μ : Measure E) [SFinite μ] (W : Set E) (x : E) :
    ∫⁻ ω, μ (Z ω ∩ W) ∂P = P {ω | x ∈ Z ω} * μ W := by
  rw [RandomClosedSet.lintegral_measure_inter hZ μ W,
    lintegral_congr fun y ↦ hs.measure_setOf_mem_eq hZ y x, setLIntegral_const]

/-- For a stationary random closed set `Z` and every point `x`, the mean measure of `Z ∩ W` is
`P(x ∈ Z) μ(W)`, as real numbers, if `Z ∩ W` almost surely has finite measure. If `μ(W)` is
infinite, both sides are `0`. -/
theorem IsStationary.integral_measureReal_inter [SFinite P] (hs : IsStationary P Z)
    (hZ : AEMeasurable Z P) (μ : Measure E) [SFinite μ] {W : Set E}
    (hfin : ∀ᵐ ω ∂P, μ (Z ω ∩ W) ≠ ∞) (x : E) :
    ∫ ω, μ.real (Z ω ∩ W) ∂P = P.real {ω | x ∈ Z ω} * μ.real W := by
  have hmeas : AEMeasurable (fun ω ↦ μ (Z ω ∩ W)) P :=
    (measurable_fell_measure_inter μ W).comp_aemeasurable hZ
  simp only [measureReal_def]
  rw [integral_toReal hmeas (hfin.mono fun ω hω ↦ hω.lt_top),
    hs.lintegral_measure_inter hZ μ W x, ENNReal.toReal_mul]

end Stationary

/-! ### Specific intrinsic volumes -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Z : Ω → Closeds E}

/-- The **specific intrinsic volume** `v_j(Z)` of a random closed set `Z` in a Euclidean space of
dimension `d`: the limit of `E V_j(Z ∩ B_r) / V_d(B_r)` along the closed balls `B_r` about the
origin as `r → ∞`, for the additive extension of `V_j` to polyconvex sets. It is a junk value when
the limit does not exist. -/
noncomputable def specificIntrinsicVolume (P : Measure Ω) (Z : Ω → Closeds E) (j : ℕ) : ℝ :=
  limUnder atTop fun r : ℝ ↦
    (∫ ω, convexRingExtension (intrinsicVolume j) (Z ω ∩ closedBall (0 : E) r) ∂P) /
      volume.real (closedBall (0 : E) r)

/-- Unfolding `specificIntrinsicVolume`. -/
theorem specificIntrinsicVolume_def (P : Measure Ω) (Z : Ω → Closeds E) (j : ℕ) :
    specificIntrinsicVolume P Z j = limUnder atTop fun r : ℝ ↦
      (∫ ω, convexRingExtension (intrinsicVolume j) (Z ω ∩ closedBall (0 : E) r) ∂P) /
        volume.real (closedBall (0 : E) r) :=
  (rfl)

/-- The mean volume of a stationary random closed set `Z` in a window `W` for which
`Z ∩ W` is almost surely polyconvex, for every point `x`: `E V_d(Z ∩ W) = P(x ∈ Z) V_d(W)`, where
`V_d` is the additive extension of the top intrinsic volume. -/
theorem IsStationary.integral_convexRingExtension_intrinsicVolume_finrank [SFinite P]
    (hs : IsStationary P Z) (hZ : AEMeasurable Z P) {W : Set E}
    (hpoly : ∀ᵐ ω ∂P, IsPolyconvex (Z ω ∩ W : Set E)) (x : E) :
    ∫ ω, convexRingExtension (intrinsicVolume (finrank ℝ E)) (Z ω ∩ W) ∂P =
      P.real {ω | x ∈ Z ω} * volume.real W := by
  rw [← hs.integral_measureReal_inter hZ volume
    (hpoly.mono fun ω hω ↦ hω.isCompact.measure_lt_top.ne) x]
  refine integral_congr_ae (hpoly.mono fun ω hω ↦ ?_)
  simp only [funext (intrinsicVolume_top (E := E)), convexRingExtension_measureReal volume hω]

/-- **The specific volume is the volume fraction.** Let `Z` be a stationary random closed set in a
Euclidean space of dimension `d` that is almost surely locally polyconvex: almost surely `Z ∩ K` is
a finite union of convex bodies for every compact convex set `K`. Then `v_d(Z) = P(x ∈ Z)` for
every point `x`. -/
theorem specificIntrinsicVolume_top [SFinite P] (hZ : AEMeasurable Z P) (hs : IsStationary P Z)
    (hpoly : ∀ᵐ ω ∂P, ∀ K, IsCompact K → Convex ℝ K → IsPolyconvex (Z ω ∩ K : Set E)) (x : E) :
    specificIntrinsicVolume P Z (finrank ℝ E) = P.real {ω | x ∈ Z ω} := by
  rw [specificIntrinsicVolume_def]
  refine (tendsto_const_nhds.congr' ?_).limUnder_eq
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hball : volume.real (closedBall (0 : E) r) ≠ 0 :=
    (measureReal_ne_zero_iff measure_closedBall_lt_top.ne).2
      (measure_closedBall_pos volume 0 hr).ne'
  rw [hs.integral_convexRingExtension_intrinsicVolume_finrank hZ
    (hpoly.mono fun ω hω ↦ hω _ (isCompact_closedBall 0 r) (convex_closedBall 0 r)) x,
    mul_div_cancel_right₀ _ hball]

/-- The specific intrinsic volumes of index above the dimension vanish. -/
theorem specificIntrinsicVolume_eq_zero_of_finrank_lt (P : Measure Ω) (Z : Ω → Closeds E) {j : ℕ}
    (hj : finrank ℝ E < j) : specificIntrinsicVolume P Z j = 0 := by
  have h₀ : intrinsicVolume j = (0 : Measure E).real :=
    funext fun K ↦ by simp [intrinsicVolume_eq_zero_of_finrank_lt hj K]
  have h (K : Set E) : convexRingExtension (intrinsicVolume j) K = 0 := by
    by_cases hK : IsPolyconvex K
    · rw [h₀, convexRingExtension_measureReal 0 hK, measureReal_zero_apply]
    · exact convexRingExtension_of_not_isPolyconvex _ hK
  simp only [specificIntrinsicVolume_def, h, integral_zero, zero_div]
  exact tendsto_const_nhds.limUnder_eq

end TauCeti.RandomClosedSet
