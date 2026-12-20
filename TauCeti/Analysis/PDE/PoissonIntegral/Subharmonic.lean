/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Poisson.Integral
public import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic
public import TauCeti.Analysis.PDE.PoissonIntegral.Rescaled
import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic.Integrability
import TauCeti.Analysis.PDE.PoissonIntegral.Superharmonic
import TauCeti.MeasureTheory.Integral.HaarToSphere.Complex

/-!
# The Poisson integral of a subharmonic function minus the function

Let `u : ℝⁿ → EReal` be subharmonic on the ball `ball c R` in the sense of functions with values
in `[-∞, ∞)` (`TauCeti.ESubharmonicOn`), and finite somewhere in the ball. Write
`P_{c,R}[u] = TauCeti.rescaledBallPoissonIntegral c R (fun y ↦ (u y).toReal)` for the Poisson
integral of the restriction of `u` to the sphere `sphere c R`. This file shows that

`P_{c,R}[u] - u`

is superharmonic on `ball c R`
(`TauCeti.ESubharmonicOn.isSuperharmonicOn_rescaledBallPoissonIntegral_sub`): the Poisson
integral is harmonic in the ball (`TauCeti.harmonicOnNhd_rescaledBallPoissonIntegral`), and a
harmonic function minus a subharmonic function finite somewhere on each connected component is
superharmonic (`TauCeti.ESubharmonicOn.isSuperharmonicOn_sub`).

In the Riesz representation `u = P_{c,R}[u] - ∫ G_{c,R}(·, y) dμ_u(y)` of a subharmonic function on
a ball, both `P_{c,R}[u] - u` and the Green potential `∫ G_{c,R}(·, y) dμ_u(y)` are superharmonic
on the ball. Two superharmonic functions that agree almost everywhere on an open set agree
everywhere (`TauCeti.IsSuperharmonicOn.eqOn_of_ae_eq`), so this superharmonicity is what turns the
representation almost everywhere into the representation at every point of the ball.

The file also shows that the Poisson integrals of functions `w i` squeezed between `u` and a
constant on the unit sphere, and tending to `u` there, converge to the Poisson integral `P[u]` of
`u` (`TauCeti.ESubharmonicOn.tendsto_ballPoissonIntegral_of_le`), for `u` subharmonic on an open
set containing the closed unit ball and finite somewhere on each connected component. Then `-u` is
superharmonic, so `u` is finite almost everywhere on the unit sphere and integrable there
(`TauCeti.IsSuperharmonicOn.integrable_toReal_sphere`). Mollifications of `u` by radial kernels are
such approximations, and this is the step that passes the Poisson integrals of the mollifications
to the limit in the Riesz representation of `u`.

Poisson integrals of approximations from above also converge on a disc `closedBall c R` of `ℂ`,
for the planar Poisson integral `TauCeti.planarPoissonIntegral`
(`TauCeti.ESubharmonicOn.tendsto_planarPoissonIntegral_of_le`). This is the Poisson integral of
Green's representation on a disc
(`TauCeti.eq_planarPoissonIntegral_sub_setIntegral_planarGreenKernelDisk_mul_laplacian`), whose
Green kernel is `TauCeti.planarGreenKernelDisk`, so it is the step of the Riesz representation in
dimension two. It suffices that `u` be subharmonic on an open `U` containing the closed disc and
finite somewhere on the connected component of `c`, since the real part of `u` is then integrable
on the circle
(`TauCeti.ESubharmonicOn.circleIntegrable_toReal`, from
`TauCeti.ESubharmonicOn.erealIntegral_toSphere_eq_integral_toReal` and the identification of the
surface measure of the circle with arc length,
`TauCeti.erealIntegral_toSphere_eq_erealIntegral_circleMap`).

## Main declarations

* `TauCeti.ESubharmonicOn.isSuperharmonicOn_rescaledBallPoissonIntegral_sub`: `P_{c,R}[u] - u` is
  superharmonic on `ball c R`.
* `TauCeti.ESubharmonicOn.tendsto_ballPoissonIntegral_of_le`: Poisson integrals of approximations
  of `u` from above converge to `P[u]`.
* `TauCeti.ESubharmonicOn.circleIntegrable_toReal`: on a disc of `ℂ`, the real part of `u` is
  integrable on the circle.
* `TauCeti.ESubharmonicOn.tendsto_planarPoissonIntegral_of_le`: on a disc of `ℂ`, planar Poisson
  integrals of approximations of `u` from above converge to that of `u`.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4, Proposition 4.22.
-/

public section

namespace TauCeti

open InnerProductSpace MeasureTheory Metric Set Filter Topology

variable {n : ℕ}

/-- **The Poisson integral of a subharmonic function minus the function is superharmonic.** Let
`u` be subharmonic on `ball c R` in `ℝⁿ`, in the sense of functions with values in `[-∞, ∞)`, and
finite at some point of the ball. Then `P_{c,R}[u] - u` is superharmonic on `ball c R`, where
`P_{c,R}[u]` is the Poisson integral of the ball of the real part of `u`. -/
theorem ESubharmonicOn.isSuperharmonicOn_rescaledBallPoissonIntegral_sub
    {u : EuclideanSpace ℝ (Fin n) → EReal} {c : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hu : ESubharmonicOn u (ball c R)) (hfin : ∃ y ∈ ball c R, u y ≠ ⊥) :
    IsSuperharmonicOn
      (fun x ↦ (rescaledBallPoissonIntegral c R (fun y ↦ (u y).toReal) x : EReal) - u x)
      (ball c R) :=
  hu.isSuperharmonicOn_sub
    (fun x hx ↦ harmonicOnNhd_rescaledBallPoissonIntegral c (pos_of_mem_ball hx).le _ x
      (mem_ball.1 hx).ne)
    isOpen_ball fun x hx ↦ by
      -- The ball is connected, so `u` is finite somewhere on the component of each point.
      rw [(convex_ball c R).isPreconnected.connectedComponentIn hx]
      exact hfin

/-- **Poisson integrals of approximations from above.** Let `u` be subharmonic on an open `U`
containing the closed unit ball, in the sense of functions with values in `[-∞, ∞)`, and finite
somewhere on each connected component of `U`. If functions `w i`, measurable on the unit sphere,
satisfy `u ≤ w i ≤ M` there and tend to `u` at each point of the sphere where `u` is finite, then
`P[w i](x) → P[u](x)` at every `x`. -/
theorem ESubharmonicOn.tendsto_ballPoissonIntegral_of_le {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → EReal} (hn0 : n ≠ 0) (hu : ESubharmonicOn u U)
    (hU : IsOpen U) (hfin : ∀ x ∈ U, ∃ y ∈ connectedComponentIn U x, u y ≠ ⊥)
    (hUb : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ U) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {w : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hwm : ∀ᶠ i in l, AEStronglyMeasurable
      (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ w i y) volume.toSphere)
    (hle : ∀ᶠ i in l, ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u y ≤ w i y) {M : ℝ}
    (hM : ∀ᶠ i in l, ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, w i y ≤ M)
    (hlim : ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u y ≠ ⊥ →
      Tendsto (fun i ↦ w i y) l (𝓝 (u y).toReal))
    (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun i ↦ ballPoissonIntegral
        (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ w i y) x) l
      (𝓝 (ballPoissonIntegral (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (u y).toReal)
        x)) := by
  have hs := hu.isSuperharmonicOn_neg hfin
  -- A point of the open ball where `u` is finite: `u ≠ ⊥` almost everywhere on `U`.
  obtain ⟨x₀, hx₀, hx₀u⟩ : ∃ x₀ ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, (-u) x₀ ≠ ⊤ := by
    have : (ae (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1))).NeBot :=
      ae_restrict_neBot.2 (measure_ball_pos volume 0 one_pos).ne'
    exact (((ae_restrict_mem measurableSet_ball).and (ae_restrict_of_ae_restrict_of_subset
      (ball_subset_closedBall.trans hUb) (hs.ae_ne_top hU)))).exists
  -- On the sphere `u` is integrable and finite almost everywhere, which gives the domination
  -- `|w i| ≤ |u| + |M|`.
  have hint : Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (u y).toReal)
      volume.toSphere := by
    convert (hs.integrable_toReal_sphere hn0 hUb hx₀ hx₀u).neg using 1
    ext y
    simp
  refine tendsto_ballPoissonIntegral_of_dominated (bound := fun y ↦ |(u y).toReal| + |M|) hwm ?_
    (hint.abs.add (integrable_const _)) ?_ x
  · filter_upwards [hle, hM] with i hi hiM
    filter_upwards [hs.ae_ne_top_sphere hn0 hUb hx₀ hx₀u] with y hy
    have hlo := hi y y.property
    rw [← EReal.coe_toReal (hu.ne_top y (hUb (sphere_subset_closedBall y.property)))
      (by simpa [EReal.neg_eq_top_iff] using hy), EReal.coe_le_coe_iff] at hlo
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [neg_abs_le (u y).toReal, abs_nonneg (u y).toReal, le_abs_self M,
      abs_nonneg M, hiM y y.property]
  · filter_upwards [hs.ae_ne_top_sphere hn0 hUb hx₀ hx₀u] with y hy
    exact hlim y y.property (by simpa [EReal.neg_eq_top_iff] using hy)

/-! ### Discs of `ℂ` -/

section Disc

open Real
open scoped Interval

variable {U : Set ℂ} {u : ℂ → EReal} {c : ℂ} {R : ℝ}

/-- On the circle of radius `R > 0` about `c`, `θ ↦ u (circleMap c R θ)` is upper semicontinuous
when `closedBall c R ⊆ U`, hence measurable. -/
private theorem ESubharmonicOn.measurable_comp_circleMap (hu : ESubharmonicOn u U) (hR : 0 < R)
    (hcR : closedBall c R ⊆ U) : Measurable fun θ ↦ u (circleMap c R θ) :=
  (upperSemicontinuousOn_univ_iff.1 ((hu.upperSemicontinuousOn.mono hcR).comp
    (continuous_circleMap c R).continuousOn fun θ _ ↦
      sphere_subset_closedBall (circleMap_mem_sphere c hR.le θ))).measurable

/-- Along the parametrization `θ ↦ circleMap c R θ` of the circle over one period, the
extended-real integral of a subharmonic function is the integral of its real part over the unit
sphere; in particular it is finite. -/
private theorem ESubharmonicOn.erealIntegral_circleMap_eq (hu : ESubharmonicOn u U) (hU : IsOpen U)
    (hfin : ∃ y ∈ connectedComponentIn U c, u y ≠ ⊥) (hR : 0 < R) (hcR : closedBall c R ⊆ U) :
    erealIntegral (volume.restrict (Ioc 0 (2 * π))) (fun θ ↦ u (circleMap c R θ)) =
      ((∫ θ, (u (c + R • (θ : ℂ))).toReal ∂(volume : Measure ℂ).toSphere : ℝ) : EReal) := by
  rw [← hu.erealIntegral_toSphere_eq_integral_toReal hU hfin hR hcR,
    erealIntegral_toSphere_eq_erealIntegral_circleMap fun z ↦ u (c + R • z)]
  simp [circleMap, Complex.real_smul]

/-- **A subharmonic function is integrable on circles.** Let `u` be subharmonic on an open
`U ⊆ ℂ` and finite somewhere on the connected component of `c` in `U`. Then on every circle of
radius `R > 0` about `c` whose closed disc lies in `U`, the real part of `u` is circle
integrable. -/
theorem ESubharmonicOn.circleIntegrable_toReal (hu : ESubharmonicOn u U) (hU : IsOpen U)
    (hfin : ∃ y ∈ connectedComponentIn U c, u y ≠ ⊥) (hR : 0 < R) (hcR : closedBall c R ⊆ U) :
    CircleIntegrable (fun z ↦ (u z).toReal) c R := by
  have h := hu.erealIntegral_circleMap_eq hU hfin hR hcR
  rw [circleIntegrable_def, intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le]
  exact integrable_toReal_of_erealIntegral_ne_bot_of_ne_top
    (hu.measurable_comp_circleMap hR hcR).aemeasurable (h ▸ EReal.coe_ne_bot _)
    (h ▸ EReal.coe_ne_top _)

/-- **Planar Poisson integrals of approximations from above.** Let `u` be subharmonic on an open
`U ⊆ ℂ` containing the closed disc `closedBall c R`, `0 < R`, in the sense of functions with values
in `[-∞, ∞)`, and finite somewhere on the connected component of `c` in `U`. If functions `w i`,
measurable along the circle, satisfy `u ≤ w i ≤ M` on the circle and tend to `u` at each point of
the circle where `u` is finite, then their planar Poisson integrals converge to that of `u` at
every point `z` off the circle. -/
theorem ESubharmonicOn.tendsto_planarPoissonIntegral_of_le (hu : ESubharmonicOn u U)
    (hU : IsOpen U) (hfin : ∃ y ∈ connectedComponentIn U c, u y ≠ ⊥) (hR : 0 < R)
    (hcR : closedBall c R ⊆ U) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {w : ι → ℂ → ℝ}
    (hwm : ∀ᶠ i in l, AEStronglyMeasurable (fun θ ↦ w i (circleMap c R θ))
      (volume.restrict (Ioc 0 (2 * π))))
    (hle : ∀ᶠ i in l, ∀ y ∈ sphere c R, u y ≤ w i y) {M : ℝ}
    (hM : ∀ᶠ i in l, ∀ y ∈ sphere c R, w i y ≤ M)
    (hlim : ∀ y ∈ sphere c R, u y ≠ ⊥ → Tendsto (fun i ↦ w i y) l (𝓝 (u y).toReal))
    {z : ℂ} (hz : z ∉ sphere c R) :
    Tendsto (fun i ↦ planarPoissonIntegral (w i) c R z) l
      (𝓝 (planarPoissonIntegral (fun y ↦ (u y).toReal) c R z)) := by
  have hmem (θ : ℝ) : circleMap c R θ ∈ sphere c R := circleMap_mem_sphere c hR.le θ
  have hI : Ι 0 (2 * π) = Ioc 0 (2 * π) := uIoc_of_le two_pi_pos.le
  -- The Poisson kernel with pole `z` is continuous, hence bounded, on the circle.
  have hK : Continuous fun θ ↦ poissonKernel c z (circleMap c R θ) :=
    (continuousOn_poissonKernel hz).comp_continuous (continuous_circleMap c R) hmem
  obtain ⟨K, hKb⟩ := (isCompact_sphere c R).exists_bound_of_continuousOn
    (continuousOn_poissonKernel (c := c) hz)
  -- `u` is finite at almost every point of the circle, and its real part is integrable there.
  have hbot : ∀ᵐ θ, θ ∈ Ι 0 (2 * π) → u (circleMap c R θ) ≠ ⊥ := by
    rw [hI, ← ae_restrict_iff' measurableSet_Ioc]
    exact ae_ne_bot_of_erealIntegral_ne_bot (hu.measurable_comp_circleMap hR hcR).aemeasurable
      (hu.erealIntegral_circleMap_eq hU hfin hR hcR ▸ EReal.coe_ne_bot _)
  have hint := (circleIntegrable_def _ c R).1 (hu.circleIntegrable_toReal hU hfin hR hcR)
  -- Dominated convergence along the parametrization of the circle over one period.
  have hconv : Tendsto (fun i ↦ ∫ θ in 0..2 * π,
      poissonKernel c z (circleMap c R θ) * w i (circleMap c R θ)) l
      (𝓝 (∫ θ in 0..2 * π,
        poissonKernel c z (circleMap c R θ) * (u (circleMap c R θ)).toReal)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun θ ↦ K * (|(u (circleMap c R θ)).toReal| + |M|)) ?_ ?_
      ((hint.abs.add intervalIntegrable_const).const_mul K) ?_
    · filter_upwards [hwm] with i hi
      rw [hI]
      exact hK.aestronglyMeasurable.mul hi
    · -- On the circle `u ≤ w i ≤ M`, so `|w i| ≤ |u| + |M|` wherever `u` is finite.
      filter_upwards [hle, hM] with i hi hiM
      filter_upwards [hbot] with θ hθ hθI
      have hlo := hi _ (hmem θ)
      rw [← EReal.coe_toReal (hu.ne_top _ (hcR (sphere_subset_closedBall (hmem θ)))) (hθ hθI),
        EReal.coe_le_coe_iff] at hlo
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_mul (by simpa using hKb _ (hmem θ)) (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _)
        ((abs_nonneg _).trans (by simpa using hKb _ (hmem θ)))
      · linarith [neg_abs_le (u (circleMap c R θ)).toReal, abs_nonneg M]
      · linarith [hiM _ (hmem θ), le_abs_self M, abs_nonneg (u (circleMap c R θ)).toReal]
    · filter_upwards [hbot] with θ hθ hθI
      exact (hlim _ (hmem θ) (hθ hθI)).const_mul _
  simpa only [planarPoissonIntegral_def, circleAverage_def, Pi.smul_apply, Pi.mul_apply,
    smul_eq_mul] using
    hconv.const_smul (2 * π)⁻¹

end Disc

end TauCeti
