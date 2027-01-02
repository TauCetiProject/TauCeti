/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Euclidean.IntegralGeometry.ConvexRing
public import TauCeti.Probability.RandomClosedSet.MeanMeasure

/-!
# The specific volume of a stationary random closed set

Let `Z` be a random closed set in a Euclidean space of dimension `d`. Its **specific intrinsic
volume** `v_j(Z)` is the limit of `E V_j(Z ∩ B_r) / V_d(B_r)` as `r → ∞`, where `B_r` is the closed
ball of radius `r` about the origin and `V_j` is the additive extension of the `j`-th intrinsic
volume to finite unions of convex bodies.

For an s-finite measure `P`, suppose `Z` is stationary and almost surely locally polyconvex, meaning
that almost surely `Z ∩ K` is a finite union of convex bodies for every compact convex set `K`.
Then `v_d(Z) = P.real {ω | x ∈ Z ω}` for every point `x`. Here `P.real` converts infinite mass to
zero. When `P` is a probability measure, this value is the **volume fraction**, the probability
that `Z` covers `x`. Local polyconvexity cannot be omitted, since the extension of `V_d` is `0` off
the finite unions of convex bodies.

For s-finite `P` and `μ`, the extended nonnegative integral `E μ(Z ∩ W)` is the integral of
`P(x ∈ Z)` over `x ∈ W` (Robbins' theorem). For stationary `Z` the integrand is constant, so
`E μ(Z ∩ W) = P(0 ∈ Z) μ(W)` for every window `W`. For the volume and the windows `B_r` this shows
that the quotient that defines `v_d(Z)` is constant in `r > 0`.

## Main definitions

* `TauCeti.RandomClosedSet.specificIntrinsicVolume P Z j`: the specific intrinsic volume `v_j(Z)`,
  a limit along balls. The limit is a junk value when it does not exist.

## Main results

* `TauCeti.RandomClosedSet.IsStationary.integral_convexRingExtension_intrinsicVolume_finrank`:
  the mean of `V_d(Z ∩ W)` for stationary `Z` when `Z ∩ W` is almost surely polyconvex.
* `TauCeti.RandomClosedSet.specificIntrinsicVolume_top`: for stationary, almost surely locally
  polyconvex `Z` under s-finite `P`, the specific volume equals `P.real {ω | x ∈ Z ω}`.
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

/-- For s-finite `P` and stationary `Z`, if `Z ∩ W` is almost surely polyconvex, the integral of
`V_d(Z ∩ W)` against `P` equals `P.real {ω | x ∈ Z ω} * volume.real W` for every point `x`.
Here `V_d` is the additive extension of the top intrinsic volume and `volume` is Lebesgue measure.
Both real-valued measures assign zero to sets of infinite measure. The window `W` itself need
not be polyconvex. -/
theorem IsStationary.integral_convexRingExtension_intrinsicVolume_finrank [SFinite P]
    (hs : IsStationary P Z) (hZ : AEMeasurable Z P) {W : Set E}
    (hpoly : ∀ᵐ ω ∂P, IsPolyconvex (Z ω ∩ W : Set E)) (x : E) :
    ∫ ω, convexRingExtension (intrinsicVolume (finrank ℝ E)) (Z ω ∩ W) ∂P =
      P.real {ω | x ∈ Z ω} * volume.real W := by
  rw [← hs.integral_measureReal_inter hZ volume
    (hpoly.mono fun ω hω ↦ hω.isCompact.measure_lt_top.ne) x]
  refine integral_congr_ae (hpoly.mono fun ω hω ↦ ?_)
  simp only [funext (intrinsicVolume_top (E := E)), convexRingExtension_measureReal volume hω]

/-- Let `Z` be a stationary random closed set under an s-finite measure `P` in a Euclidean space
of dimension `d`. Suppose that almost surely `Z ∩ K` is a finite union of convex bodies for every
compact convex set `K`. Then `v_d(Z) = P.real {ω | x ∈ Z ω}` for every point `x`, with infinite
mass converted to zero. For a probability measure `P`, this is the **volume fraction**. -/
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
