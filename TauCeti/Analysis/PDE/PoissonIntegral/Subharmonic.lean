/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic
public import TauCeti.Analysis.PDE.PoissonIntegral.Rescaled

/-!
# The Poisson integral of a subharmonic function minus the function

Let `u : ℝⁿ → EReal` be subharmonic, in the sense of functions with values in `[-∞, ∞)`
(`TauCeti.ESubharmonicOn`), on an open set `U` containing the ball `ball c R`, and finite somewhere
on each connected component of `U` (for `U = ball c R`: finite somewhere in the ball). Write
`P_{c,R}[u] = TauCeti.rescaledBallPoissonIntegral c R (fun y ↦ (u y).toReal)` for the Poisson
integral of the restriction of `u` to the sphere `sphere c R`. This file shows that

`P_{c,R}[u] - u`

is superharmonic on `ball c R`, and more generally so is `P_{c,R}[g] - u` for any boundary data `g`
(`TauCeti.ESubharmonicOn.isSuperharmonicOn_rescaledBallPoissonIntegral_sub`): the Poisson
integral is harmonic in the ball (`TauCeti.harmonicOnNhd_rescaledBallPoissonIntegral`), hence
superharmonic, `-u` is superharmonic on `U` (`TauCeti.ESubharmonicOn.isSuperharmonicOn_neg`) and
so on the open subset `ball c R` (`TauCeti.IsSuperharmonicOn.mono`), and the sum of two
superharmonic functions is superharmonic (`TauCeti.IsSuperharmonicOn.add`).

In the Riesz representation `u = P_{c,R}[u] - ∫ G_{c,R}(·, y) dμ_u(y)` of a subharmonic function on
a ball, both `P_{c,R}[u] - u` and the Green potential `∫ G_{c,R}(·, y) dμ_u(y)` are superharmonic
on the ball. Two superharmonic functions that agree almost everywhere on an open set agree
everywhere (`TauCeti.IsSuperharmonicOn.eqOn_of_ae_eq`), so this superharmonicity is what turns the
representation almost everywhere into the representation at every point of the ball.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4, Proposition 4.22.
-/

public section

namespace TauCeti

open InnerProductSpace Metric

variable {n : ℕ}

/-- **The Poisson integral of a subharmonic function minus the function is superharmonic.** Let
`u` be subharmonic on an open set `U` of `ℝⁿ` containing the ball `ball c R`, in the sense of
functions with values in `[-∞, ∞)`, and finite somewhere on each connected component of `U`. Then
the Poisson integral of `ball c R` of any boundary data `g`, minus `u`, is superharmonic on
`ball c R`. The Poisson remainder `P_{c,R}[u] - u` is the case `g = fun y ↦ (u y).toReal`; for
`U = ball c R`, which is connected, the component condition says that `u` is finite at some point
of the ball. -/
theorem ESubharmonicOn.isSuperharmonicOn_rescaledBallPoissonIntegral_sub
    {u : EuclideanSpace ℝ (Fin n) → EReal} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hu : ESubharmonicOn u U) (hU : IsOpen U)
    (hfin : ∀ x ∈ U, ∃ y ∈ connectedComponentIn U x, u y ≠ ⊥) {c : EuclideanSpace ℝ (Fin n)}
    {R : ℝ} (hsub : ball c R ⊆ U) (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsSuperharmonicOn (fun x ↦ (rescaledBallPoissonIntegral c R g x : EReal) - u x)
      (ball c R) :=
  (HarmonicOnNhd.isSuperharmonicOn (fun x hx ↦
      harmonicOnNhd_rescaledBallPoissonIntegral c (pos_of_mem_ball hx).le g x
        (mem_ball.1 hx).ne)).add
    ((hu.isSuperharmonicOn_neg hfin).mono hU isOpen_ball hsub) isOpen_ball |>.congr
    fun _ _ ↦ (sub_eq_add_neg _ _).symm

end TauCeti
