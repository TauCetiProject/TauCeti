/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic
public import TauCeti.Analysis.PDE.PoissonIntegral.Rescaled
import TauCeti.Analysis.PDE.PoissonIntegral.Superharmonic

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

## Main declarations

* `TauCeti.ESubharmonicOn.isSuperharmonicOn_rescaledBallPoissonIntegral_sub`: `P_{c,R}[u] - u` is
  superharmonic on `ball c R`.
* `TauCeti.ESubharmonicOn.tendsto_ballPoissonIntegral_of_le`: Poisson integrals of approximations
  of `u` from above converge to `P[u]`.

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

end TauCeti
