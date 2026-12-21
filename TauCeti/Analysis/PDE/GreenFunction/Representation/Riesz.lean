/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.GreenFunction.Representation.Ball.Subharmonic
public import TauCeti.Analysis.PDE.GreenFunction.Superharmonic
public import TauCeti.Analysis.PDE.PoissonIntegral.Subharmonic

/-!
# The Riesz representation on a ball holds at every point

Let `B = B(c, R)` be a ball in `ℝⁿ`, `n ≥ 3` (for `n = 1` see the last section), and let
`u : ℝⁿ → [-∞, ∞)` be subharmonic on `B` (`TauCeti.ESubharmonicOn`). Write `P[u]` for the
Poisson integral `TauCeti.rescaledBallPoissonIntegral c R (fun y ↦ (u y).toReal)` of the
boundary values of `u`, `G_{c,R}` for the real Green kernel `TauCeti.rescaledBallGreenKernel n c R`
and `G = TauCeti.greenFunction B` for the Green function with values in `[0, ∞]`, equal to `⊤` on
the diagonal. Let `ν` be a measure with `ν(B) < ∞`.

The Riesz representation `u(x) = P[u](x) - ∫_B G_{c,R}(x, y) dν(y)`, with `ν = Δu` the Riesz
measure of `u`, is obtained by approximating `u` with smooth subharmonic functions, and the limit
gives it only for almost every `x ∈ B`. This file shows that the almost-everywhere identity
already forces the representation

`u(x) = P[u](x) - ∫_B G(x, y) dν(y)` for every `x ∈ B`,

an identity in `[-∞, ∞)` in which the Green potential may be `⊤`; this is
`TauCeti.ESubharmonicOn.eq_rescaledBallPoissonIntegral_sub_setLIntegral_greenFunction_ball_of_ae_eq`
and it holds because both `P[u] - u`
(`TauCeti.ESubharmonicOn.isSuperharmonicOn_rescaledBallPoissonIntegral_sub`) and the Green
potential (`TauCeti.isSuperharmonicOn_setLIntegral_greenFunction_ball`) are superharmonic on `B`,
and two superharmonic functions equal almost everywhere on an open set are equal
(`TauCeti.IsSuperharmonicOn.eqOn_of_ae_eq`).

Consequently `u(x) = -∞` exactly where the Green potential of `ν` is infinite
(`TauCeti.ESubharmonicOn.eq_bot_iff_setLIntegral_greenFunction_ball_eq_top_of_ae_eq`), and at
every point where `u` is finite, `ν` has no atom and the real formula holds
(`TauCeti.ESubharmonicOn.eq_rescaledBallPoissonIntegral_sub_setIntegral_of_ae_eq`).
In particular the polar set `{u = -∞} ∩ B` is determined by `ν`; it contains every atom of `ν`
in `B`, where the Green potential is infinite because `G(x, x) = ⊤`.

## Dimension one

On the line the Green kernel `G_{c,R}` of the interval `B(c, R)` is continuous, the diagonal
included, so the Green potential `x ↦ ∫_B G_{c,R}(x, y) dν(y)` is a continuous real function,
superharmonic on `B` (`TauCeti.isSuperharmonicOn_setIntegral_rescaledBallGreenKernel_of_le_two`).
The same argument then gives the real representation at every point of `B`, with no polar set:
`TauCeti.ESubharmonicOn.eq_rescaledBallPoissonIntegral_sub_setIntegral_of_ae_eq_one`. Combined with
the almost-everywhere representation on the unit ball
(`TauCeti.ESubharmonicOn.ae_eq_ballPoissonIntegral_sub_setIntegral_ballGreenKernel`), this proves
the Riesz representation `u(x) = P[u](x) - ∫_B G(x, t) dν(t)` at every point `x` of the unit ball
of `ℝ¹`, for `ν` the Riesz measure of `u`
(`TauCeti.ESubharmonicOn.eq_ballPoissonIntegral_sub_setIntegral_ballGreenKernel_one`).

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4,
  Proposition 4.22 a).
-/

public section

namespace TauCeti

open Laplacian MeasureTheory Metric Set Filter
open scoped ENNReal Distributions

variable {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → EReal} {c x : EuclideanSpace ℝ (Fin n)} {R : ℝ}
  {ν : Measure (EuclideanSpace ℝ (Fin n))}

/-- **The Riesz representation on a ball holds at every point.** Let `n ≥ 3`, let `u` be
subharmonic on the ball `B = B(c, R)` in the sense of functions with values in `[-∞, ∞)`, and let
`ν(B) < ∞`. If `u(y) = P[u](y) - ∫_B G_{c,R}(y, z) dν(z)` for almost every `y ∈ B`, with
`G_{c,R}` the real Green kernel, then for every `x ∈ B`

`u(x) = P[u](x) - ∫_B G(x, z) dν(z)`,

in `[-∞, ∞)`, where `G` is the Green function of `B` with values in `[0, ∞]`. -/
theorem ESubharmonicOn.eq_rescaledBallPoissonIntegral_sub_setLIntegral_greenFunction_ball_of_ae_eq
    (hn : 3 ≤ n) (hu : ESubharmonicOn u (ball c R)) (hν : ν (ball c R) ≠ ∞)
    (hae : ∀ᵐ y, y ∈ ball c R → u y =
      ((rescaledBallPoissonIntegral c R (fun z ↦ (u z).toReal) y -
        ∫ z in ball c R, rescaledBallGreenKernel n c R y z ∂ν : ℝ) : EReal))
    (hx : x ∈ ball c R) :
    u x = (rescaledBallPoissonIntegral c R (fun z ↦ (u z).toReal) x : EReal) -
      ((∫⁻ z in ball c R, greenFunction (ball c R) x z ∂ν : ℝ≥0∞) : EReal) := by
  set P := rescaledBallPoissonIntegral c R fun z ↦ (u z).toReal
  have hae' := (ae_restrict_iff' measurableSet_ball).2 hae
  -- The identity at a single point of the ball shows that `u` is finite somewhere on it.
  have : (ae (volume.restrict (ball c R))).NeBot :=
    ae_restrict_neBot.2 (measure_ball_pos volume c (pos_of_mem_ball hx)).ne'
  obtain ⟨y, hy, hyu⟩ := ((ae_restrict_mem measurableSet_ball).and hae').exists
  have hs := hu.isSuperharmonicOn_rescaledBallPoissonIntegral_sub ⟨y, hy, hyu ▸ EReal.coe_ne_bot _⟩
  have ht := isSuperharmonicOn_setLIntegral_greenFunction_ball hn hν
  -- `P[u] - u` and the Green potential are superharmonic and agree almost everywhere: where the
  -- potential is finite, `ν` has no atom and the potential is the integral of the real kernel.
  have heq := hs.eqOn_of_ae_eq ht isOpen_ball <| by
    filter_upwards [ae_restrict_mem measurableSet_ball, hae', ht.ae_ne_top isOpen_ball]
      with y hy hyu hyt
    replace hyt := EReal.coe_ennreal_eq_top_iff.not.1 hyt
    rw [hyu, ← EReal.coe_sub, sub_sub_cancel,
      setIntegral_rescaledBallGreenKernel_eq_toReal_setLIntegral_greenFunction_ball (by omega) hy
        (measure_singleton_eq_zero_of_setLIntegral_greenFunction_ball_ne_top (by omega)
          (by omega) hy hyt),
      EReal.coe_ennreal_toReal hyt]
  -- Solve `P[u](x) - u(x) = ∫_B G(x, z) dν(z)` for `u(x)`, which is not `⊤`.
  have hx' : (P x : EReal) - u x =
      ((∫⁻ z in ball c R, greenFunction (ball c R) x z ∂ν : ℝ≥0∞) : EReal) := heq hx
  induction hux : u x using EReal.rec with
  | bot => rw [hux, EReal.coe_sub_bot] at hx'; rw [← hx', EReal.sub_top]
  | coe r => rw [hux] at hx'; rw [← hx', ← EReal.coe_sub, ← EReal.coe_sub, sub_sub_cancel]
  | top => exact absurd hux (hu.ne_top x hx)

/-- **The polar set of a subharmonic function in its Riesz representation.** Let `n ≥ 3`, let `u`
be subharmonic on the ball `B = B(c, R)`, and let `ν(B) < ∞`. If the real Riesz representation
`u(y) = P[u](y) - ∫_B G_{c,R}(y, z) dν(z)` holds for almost every `y ∈ B`, then a point `x` of the
ball has `u(x) = -∞` exactly when the Green potential `∫_B G(x, z) dν(z)` is infinite. -/
theorem ESubharmonicOn.eq_bot_iff_setLIntegral_greenFunction_ball_eq_top_of_ae_eq
    (hn : 3 ≤ n) (hu : ESubharmonicOn u (ball c R)) (hν : ν (ball c R) ≠ ∞)
    (hae : ∀ᵐ y, y ∈ ball c R → u y =
      ((rescaledBallPoissonIntegral c R (fun z ↦ (u z).toReal) y -
        ∫ z in ball c R, rescaledBallGreenKernel n c R y z ∂ν : ℝ) : EReal))
    (hx : x ∈ ball c R) :
    u x = ⊥ ↔ ∫⁻ z in ball c R, greenFunction (ball c R) x z ∂ν = ∞ := by
  rw [hu.eq_rescaledBallPoissonIntegral_sub_setLIntegral_greenFunction_ball_of_ae_eq hn hν hae hx]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, EReal.coe_ennreal_top, EReal.sub_top]⟩
  by_contra hfin
  rw [← EReal.coe_ennreal_toReal hfin, ← EReal.coe_sub] at h
  exact EReal.coe_ne_bot _ h

/-- **The real Riesz representation at every point where the function is finite.** Let `n ≥ 3`,
let `u` be subharmonic on the ball `B = B(c, R)`, and let `ν(B) < ∞`. If
`u(y) = P[u](y) - ∫_B G_{c,R}(y, z) dν(z)` for almost every `y ∈ B`, then this identity holds at
every `x ∈ B` with `u(x) ≠ -∞`. -/
theorem ESubharmonicOn.eq_rescaledBallPoissonIntegral_sub_setIntegral_of_ae_eq
    (hn : 3 ≤ n) (hu : ESubharmonicOn u (ball c R)) (hν : ν (ball c R) ≠ ∞)
    (hae : ∀ᵐ y, y ∈ ball c R → u y =
      ((rescaledBallPoissonIntegral c R (fun z ↦ (u z).toReal) y -
        ∫ z in ball c R, rescaledBallGreenKernel n c R y z ∂ν : ℝ) : EReal))
    (hx : x ∈ ball c R) (hux : u x ≠ ⊥) :
    u x = ((rescaledBallPoissonIntegral c R (fun z ↦ (u z).toReal) x -
      ∫ z in ball c R, rescaledBallGreenKernel n c R x z ∂ν : ℝ) : EReal) := by
  have hfin :=
    (hu.eq_bot_iff_setLIntegral_greenFunction_ball_eq_top_of_ae_eq hn hν hae hx).not.1 hux
  rw [hu.eq_rescaledBallPoissonIntegral_sub_setLIntegral_greenFunction_ball_of_ae_eq hn hν hae hx,
    setIntegral_rescaledBallGreenKernel_eq_toReal_setLIntegral_greenFunction_ball (by omega) hx
      (measure_singleton_eq_zero_of_setLIntegral_greenFunction_ball_ne_top (by omega) (by omega)
        hx hfin),
    EReal.coe_sub, EReal.coe_ennreal_toReal hfin]

/-! ### Dimension one -/

/-- **The Riesz representation on an interval holds at every point.** Let `u` be subharmonic on
the ball `B = B(c, R)` of `ℝ¹` in the sense of functions with values in `[-∞, ∞)`, and let
`ν(B) < ∞`. If `u(y) = P[u](y) - ∫_B G_{c,R}(y, z) dν(z)` for almost every `y ∈ B`, with
`G_{c,R}` the Green kernel of the interval `B`, then this identity holds at every `x ∈ B`. In
particular `u` is finite on `B`. -/
theorem ESubharmonicOn.eq_rescaledBallPoissonIntegral_sub_setIntegral_of_ae_eq_one
    {u : EuclideanSpace ℝ (Fin 1) → EReal} {c x : EuclideanSpace ℝ (Fin 1)}
    {ν : Measure (EuclideanSpace ℝ (Fin 1))} (hu : ESubharmonicOn u (ball c R))
    (hν : ν (ball c R) ≠ ∞)
    (hae : ∀ᵐ y, y ∈ ball c R → u y =
      ((rescaledBallPoissonIntegral c R (fun z ↦ (u z).toReal) y -
        ∫ z in ball c R, rescaledBallGreenKernel 1 c R y z ∂ν : ℝ) : EReal))
    (hx : x ∈ ball c R) :
    u x = ((rescaledBallPoissonIntegral c R (fun z ↦ (u z).toReal) x -
      ∫ z in ball c R, rescaledBallGreenKernel 1 c R x z ∂ν : ℝ) : EReal) := by
  set P := rescaledBallPoissonIntegral c R fun z ↦ (u z).toReal
  have hae' := (ae_restrict_iff' measurableSet_ball).2 hae
  -- The identity at a single point of the ball shows that `u` is finite somewhere on it.
  have : (ae (volume.restrict (ball c R))).NeBot :=
    ae_restrict_neBot.2 (measure_ball_pos volume c (pos_of_mem_ball hx)).ne'
  obtain ⟨y, hy, hyu⟩ := ((ae_restrict_mem measurableSet_ball).and hae').exists
  have hs := hu.isSuperharmonicOn_rescaledBallPoissonIntegral_sub ⟨y, hy, hyu ▸ EReal.coe_ne_bot _⟩
  -- `P[u] - u` and the real Green potential are superharmonic and agree almost everywhere.
  have heq := hs.eqOn_of_ae_eq
    (isSuperharmonicOn_setIntegral_rescaledBallGreenKernel_of_le_two (by norm_num) hν)
    isOpen_ball <| by
      filter_upwards [hae'] with y hyu
      rw [hyu, ← EReal.coe_sub, sub_sub_cancel]
  -- Solve `P[u](x) - u(x) = ∫_B G_{c,R}(x, z) dν(z)` for `u(x)`, which is neither `⊥` nor `⊤`.
  have hx' : (P x : EReal) - u x =
      ((∫ z in ball c R, rescaledBallGreenKernel 1 c R x z ∂ν : ℝ) : EReal) := heq hx
  induction hux : u x using EReal.rec with
  | bot => rw [hux, EReal.coe_sub_bot] at hx'; exact absurd hx'.symm (EReal.coe_ne_top _)
  | coe r => rw [hux, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hx'; rw [← hx', sub_sub_cancel]
  | top => exact absurd hux (hu.ne_top x hx)

/-- **The Riesz representation on the unit interval.** Let `u` be subharmonic on an open
`Ω ⊆ ℝ¹` containing the closed unit ball, in the sense of functions with values in `[-∞, ∞)`, and
finite somewhere on each connected component of `Ω`. Let `ν` be a measure on `Ω`, finite on
compact sets, representing the distributional Laplacian of `u` on `Ω`. Then for every `x` in the
unit ball `B`, `u x = P[u](x) - ∫_B G(x, t) dν(t)`, with `P[u]` the Poisson integral of the values
of `u` on the unit sphere and `G` the Green kernel of `B`. In particular `u` is finite on `B`. -/
theorem ESubharmonicOn.eq_ballPoissonIntegral_sub_setIntegral_ballGreenKernel_one
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1))} {u : EuclideanSpace ℝ (Fin 1) → EReal}
    {ν : Measure Ω} [IsFiniteMeasureOnCompacts ν] (hu : ESubharmonicOn u Ω)
    (hfin : ∀ x ∈ Ω, ∃ y ∈ connectedComponentIn Ω x, u y ≠ ⊥)
    (huν : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x • (u x).toReal =
      ∫ t, (φ : EuclideanSpace ℝ (Fin 1) → ℝ) t ∂ν)
    (hΩ : closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 ⊆ Ω) {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    u x = ((ballPoissonIntegral
          (fun y : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦ (u y).toReal) x -
        ∫ t in ((↑) : Ω → EuclideanSpace ℝ (Fin 1)) ⁻¹' ball 0 1, ballGreenKernel 1 x t ∂ν : ℝ) :
          EReal) := by
  -- Push `ν` forward to `ℝ¹`, where it is finite on the unit ball.
  have he : MeasurableEmbedding ((↑) : Ω → EuclideanSpace ℝ (Fin 1)) :=
    .subtypeVal Ω.isOpen.measurableSet
  have hG (y : EuclideanSpace ℝ (Fin 1)) :
      ∫ z in ball 0 1, rescaledBallGreenKernel 1 0 1 y z ∂ν.map (↑) =
        ∫ t in ((↑) : Ω → EuclideanSpace ℝ (Fin 1)) ⁻¹' ball 0 1, ballGreenKernel 1 y t ∂ν := by
    rw [he.setIntegral_map]
    simp only [rescaledBallGreenKernel_zero_one]
  have hν : ν.map ((↑) : Ω → EuclideanSpace ℝ (Fin 1)) (ball 0 1) ≠ ∞ := by
    have hK : IsCompact (((↑) : Ω → EuclideanSpace ℝ (Fin 1)) ⁻¹' closedBall 0 1) := by
      rw [Subtype.isCompact_iff, image_preimage_eq_of_subset fun y hy ↦ ⟨⟨y, hΩ hy⟩, rfl⟩]
      exact isCompact_closedBall 0 1
    rw [Measure.map_apply he.measurable measurableSet_ball]
    exact ne_top_of_le_ne_top hK.measure_lt_top.ne
      (measure_mono (preimage_mono ball_subset_closedBall))
  have hae := hu.ae_eq_ballPoissonIntegral_sub_setIntegral_ballGreenKernel (by norm_num)
    (by norm_num) hfin huν hΩ
  have hP : rescaledBallPoissonIntegral 0 1 (fun z ↦ (u z).toReal) =
      ballPoissonIntegral (fun y : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦ (u y).toReal) :=
    rescaledBallPoissonIntegral_zero_one _
  rw [← hG, ← hP]
  refine (hu.mono (ball_subset_closedBall.trans hΩ))
    |>.eq_rescaledBallPoissonIntegral_sub_setIntegral_of_ae_eq_one hν ?_ hx
  rw [← ae_restrict_iff' measurableSet_ball]
  filter_upwards [hae] with y hy
  rw [hy, hG, hP]

end TauCeti
