/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic.RieszMeasure
public import TauCeti.Analysis.PDE.GreenFunction.Representation.Ball.Subharmonic
public import TauCeti.Analysis.PDE.GreenFunction.Representation.Pointwise
public import TauCeti.Analysis.PDE.GreenFunction.Superharmonic
public import TauCeti.Analysis.PDE.PoissonIntegral.Subharmonic
import TauCeti.MeasureTheory.Measure.Map.Basic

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

## The representation at every point

For `u` subharmonic on an open `Ω ⊇ closedBall c R` and finite somewhere on each connected
component of `Ω`, the almost-everywhere identity holds for every measure `ν` on `Ω`, finite on
compact sets, that represents the distributional Laplacian of `u`
(`ESubharmonicOn.ae_eq_rescaledBallPoissonIntegral_sub_setIntegral_rescaledBallGreenKernel`).
Combined with the passage to every point above, this gives the Riesz representation

`u(x) = P[u](x) - ∫_B G(x, y) dν(y)` for every `x ∈ B`

(`TauCeti.ESubharmonicOn.eq_rescaledBallPoissonIntegral_sub_setLIntegral_greenFunction_ball`).
In particular `u(x) = -∞` exactly where the Green potential of `ν` is infinite
(`TauCeti.ESubharmonicOn.eq_bot_iff_setLIntegral_greenFunction_ball_eq_top`), and the real formula
`u(x) = P[u](x) - ∫_B G_{c,R}(x, y) dν(y)` holds at every point of `B` where `u` is finite
(`TauCeti.ESubharmonicOn.eq_rescaledBallPoissonIntegral_sub_setIntegral_rescaledBallGreenKernel`).
The real part of `u` is weakly subharmonic on `Ω`, so its distributional Laplacian is the Riesz
measure `μ_u = TauCeti.rieszMeasure volume Ω (fun y ↦ (u y).toReal)`, and the representation holds
with `ν = μ_u`
(`ESubharmonicOn.eq_rescaledBallPoissonIntegral_sub_setLIntegral_greenFunction_ball_rieszMeasure`).

## Dimension one

On the line the Green kernel `G_{c,R}` of the interval `B(c, R)` is continuous, the diagonal
included, so the almost-everywhere representation holds at every point of `B` with the real
Green potential and no polar set
(`TauCeti.ESubharmonicOn.eqOn_coe_sub_setIntegral_rescaledBallGreenKernel_one_of_ae_eq`).
Combined with the almost-everywhere representation on `B(c, R)`
(`ESubharmonicOn.ae_eq_rescaledBallPoissonIntegral_sub_setIntegral_rescaledBallGreenKernel`), this
proves the Riesz representation `u(x) = P[u](x) - ∫_B G_{c,R}(x, t) dν(t)` at every point `x` of
every interval `B(c, R)` whose closure lies in the domain `Ω` of `u`, for every measure `ν` on `Ω`,
finite on compact sets, representing the distributional Laplacian of `u`
(`ESubharmonicOn.eq_rescaledBallPoissonIntegral_sub_setIntegral_rescaledBallGreenKernel_one`;
on the unit ball, with the kernels of the unit ball,
`TauCeti.ESubharmonicOn.eq_ballPoissonIntegral_sub_setIntegral_ballGreenKernel_one`). In
particular it holds for the Riesz measure `μ_u` of `u`, by the last theorem of this file, named
`ESubharmonicOn.eq_rescaledBallPoissonIntegral_sub_setIntegral_rescaledBallGreenKernel_one`
followed by the suffix `_rieszMeasure` (the full name is longer than a line).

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

/-! ### The representation at every point -/

/-- The Riesz representation of a subharmonic function `u` by a measure `ν` on an open
`Ω ⊇ closedBall c R` representing its distributional Laplacian, almost everywhere on `B(c, R)`,
restated for the pushforward of `ν` to `ℝⁿ`, which is finite on the ball. -/
private theorem ESubharmonicOn.map_ball_ne_top_and_ae_eq
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {ν : Measure Ω}
    [IsFiniteMeasureOnCompacts ν] (hn : 3 ≤ n) (hu : ESubharmonicOn u Ω)
    (hfin : ∀ y ∈ Ω, ∃ z ∈ connectedComponentIn Ω y, u z ≠ ⊥)
    (huν : ∀ φ : 𝓓(Ω, ℝ), ∫ y, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y • (u y).toReal =
      ∫ t, (φ : EuclideanSpace ℝ (Fin n) → ℝ) t ∂ν)
    (hΩ : closedBall c R ⊆ Ω) :
    ν.map (↑) (ball c R) ≠ ∞ ∧ ∀ᵐ y, y ∈ ball c R → u y =
      ((rescaledBallPoissonIntegral c R (fun z ↦ (u z).toReal) y -
        ∫ z in ball c R, rescaledBallGreenKernel n c R y z ∂ν.map (↑) : ℝ) : EReal) := by
  -- Push `ν` forward to `ℝⁿ`, where it is finite on the ball, whose closure is a compact subset
  -- of `Ω`.
  have he : MeasurableEmbedding ((↑) : Ω → EuclideanSpace ℝ (Fin n)) :=
    .subtypeVal Ω.isOpen.measurableSet
  refine ⟨((measure_mono ball_subset_closedBall).trans_lt
    ((isCompact_closedBall c R).measure_map_subtypeVal_lt_top fun _ hy ↦ hΩ hy)).ne, ?_⟩
  rw [← ae_restrict_iff' measurableSet_ball]
  filter_upwards [hu.ae_eq_rescaledBallPoissonIntegral_sub_setIntegral_rescaledBallGreenKernel
    (by omega) (by omega) hfin huν hΩ] with y hy
  rw [hy, he.setIntegral_map]

/-- **The Riesz representation on a ball, at every point.** Let `n ≥ 3`, and let `u` be
subharmonic on an open `Ω` containing the closed ball `closedBall c R`, in the sense of functions
with values in `[-∞, ∞)`, and finite somewhere on each connected component of `Ω` (for instance,
`Ω` connected and `u ≢ -∞`). Let `ν` be a measure on `Ω`, finite on compact sets, representing the
distributional Laplacian of `u` on `Ω`. Then for every `x` in `B = B(c, R)`,

`u(x) = P[u](x) - ∫_B G(x, t) dν(t)`,

in `[-∞, ∞)`, with `P[u]` the Poisson integral of the values of `u` on `sphere c R` and
`G = TauCeti.greenFunction B` the Green function of `B`, valued in `[0, ∞]`; both sides are `⊥`
where the Green potential is infinite. -/
theorem ESubharmonicOn.eq_rescaledBallPoissonIntegral_sub_setLIntegral_greenFunction_ball
    (hn : 3 ≤ n) {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {ν : Measure Ω}
    [IsFiniteMeasureOnCompacts ν] (hu : ESubharmonicOn u Ω)
    (hfin : ∀ y ∈ Ω, ∃ z ∈ connectedComponentIn Ω y, u z ≠ ⊥)
    (huν : ∀ φ : 𝓓(Ω, ℝ), ∫ y, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y • (u y).toReal =
      ∫ t, (φ : EuclideanSpace ℝ (Fin n) → ℝ) t ∂ν)
    (hΩ : closedBall c R ⊆ Ω) (hx : x ∈ ball c R) :
    u x = (rescaledBallPoissonIntegral c R (fun z ↦ (u z).toReal) x : EReal) -
      ((∫⁻ t in ((↑) : Ω → EuclideanSpace ℝ (Fin n)) ⁻¹' ball c R,
        greenFunction (ball c R) x t ∂ν : ℝ≥0∞) : EReal) := by
  have he : MeasurableEmbedding ((↑) : Ω → EuclideanSpace ℝ (Fin n)) :=
    .subtypeVal Ω.isOpen.measurableSet
  obtain ⟨hν, hae⟩ := hu.map_ball_ne_top_and_ae_eq hn hfin huν hΩ
  have hB := hu.mono (ball_subset_closedBall.trans hΩ)
  rw [hB.eq_rescaledBallPoissonIntegral_sub_setLIntegral_greenFunction_ball_of_ae_eq hn hν hae hx,
    he.restrict_map, he.lintegral_map]

/-- **The polar set of a subharmonic function in its Riesz representation on a ball.** Let
`n ≥ 3`, let `u` be subharmonic on an open `Ω ⊇ closedBall c R`, finite somewhere on each
connected component of `Ω`, and let `ν` be a measure on `Ω`, finite on compact sets, representing
the distributional Laplacian of `u` on `Ω`. Then a point `x` of `B = B(c, R)` has `u(x) = -∞`
exactly when the Green potential `∫_B G(x, t) dν(t)` is infinite. -/
theorem ESubharmonicOn.eq_bot_iff_setLIntegral_greenFunction_ball_eq_top
    (hn : 3 ≤ n) {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {ν : Measure Ω}
    [IsFiniteMeasureOnCompacts ν] (hu : ESubharmonicOn u Ω)
    (hfin : ∀ y ∈ Ω, ∃ z ∈ connectedComponentIn Ω y, u z ≠ ⊥)
    (huν : ∀ φ : 𝓓(Ω, ℝ), ∫ y, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y • (u y).toReal =
      ∫ t, (φ : EuclideanSpace ℝ (Fin n) → ℝ) t ∂ν)
    (hΩ : closedBall c R ⊆ Ω) (hx : x ∈ ball c R) :
    u x = ⊥ ↔ ∫⁻ t in ((↑) : Ω → EuclideanSpace ℝ (Fin n)) ⁻¹' ball c R,
      greenFunction (ball c R) x t ∂ν = ∞ := by
  have he : MeasurableEmbedding ((↑) : Ω → EuclideanSpace ℝ (Fin n)) :=
    .subtypeVal Ω.isOpen.measurableSet
  obtain ⟨hν, hae⟩ := hu.map_ball_ne_top_and_ae_eq hn hfin huν hΩ
  have hB := hu.mono (ball_subset_closedBall.trans hΩ)
  rw [hB.eq_bot_iff_setLIntegral_greenFunction_ball_eq_top_of_ae_eq hn hν hae hx,
    he.restrict_map, he.lintegral_map]

/-- **The real Riesz representation on a ball at every point where the function is finite.** Let
`n ≥ 3`, let `u` be subharmonic on an open `Ω ⊇ closedBall c R`, finite somewhere on each
connected component of `Ω`, and let `ν` be a measure on `Ω`, finite on compact sets, representing
the distributional Laplacian of `u` on `Ω`. Then `u(x) = P[u](x) - ∫_B G_{c,R}(x, t) dν(t)`, with
`G_{c,R}` the real Green kernel of `B = B(c, R)`, at every `x ∈ B` with `u(x) ≠ -∞`, and not
only almost everywhere. -/
theorem ESubharmonicOn.eq_rescaledBallPoissonIntegral_sub_setIntegral_rescaledBallGreenKernel
    (hn : 3 ≤ n) {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {ν : Measure Ω}
    [IsFiniteMeasureOnCompacts ν] (hu : ESubharmonicOn u Ω)
    (hfin : ∀ y ∈ Ω, ∃ z ∈ connectedComponentIn Ω y, u z ≠ ⊥)
    (huν : ∀ φ : 𝓓(Ω, ℝ), ∫ y, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y • (u y).toReal =
      ∫ t, (φ : EuclideanSpace ℝ (Fin n) → ℝ) t ∂ν)
    (hΩ : closedBall c R ⊆ Ω) (hx : x ∈ ball c R) (hux : u x ≠ ⊥) :
    u x = ((rescaledBallPoissonIntegral c R (fun z ↦ (u z).toReal) x -
      ∫ t in ((↑) : Ω → EuclideanSpace ℝ (Fin n)) ⁻¹' ball c R,
        rescaledBallGreenKernel n c R x t ∂ν : ℝ) : EReal) := by
  have he : MeasurableEmbedding ((↑) : Ω → EuclideanSpace ℝ (Fin n)) :=
    .subtypeVal Ω.isOpen.measurableSet
  obtain ⟨hν, hae⟩ := hu.map_ball_ne_top_and_ae_eq hn hfin huν hΩ
  have hB := hu.mono (ball_subset_closedBall.trans hΩ)
  rw [hB.eq_rescaledBallPoissonIntegral_sub_setIntegral_of_ae_eq hn hν hae hx hux,
    he.setIntegral_map]

/-- **The Riesz representation on a ball with the Riesz measure, at every point.** Let `n ≥ 3`,
and let `u` be subharmonic on an open `Ω` containing the closed ball `closedBall c R`, in the sense
of functions with values in `[-∞, ∞)`, and finite somewhere on each connected component of `Ω`
(for instance, `Ω` connected and `u ≢ -∞`). Then for every `x` in `B = B(c, R)`,

`u(x) = P[u](x) - ∫_B G(x, t) dμ_u(t)`,

in `[-∞, ∞)`, with `P[u]` the Poisson integral of the values of `u` on `sphere c R`,
`G = TauCeti.greenFunction B` the Green function of `B`, valued in `[0, ∞]`, and
`μ_u = TauCeti.rieszMeasure volume Ω (fun y ↦ (u y).toReal)` the Riesz measure of `u`, its
distributional Laplacian on `Ω`. -/
theorem
    ESubharmonicOn.eq_rescaledBallPoissonIntegral_sub_setLIntegral_greenFunction_ball_rieszMeasure
    (hn : 3 ≤ n) {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hu : ESubharmonicOn u Ω) (hfin : ∀ y ∈ Ω, ∃ z ∈ connectedComponentIn Ω y, u z ≠ ⊥)
    (hΩ : closedBall c R ⊆ Ω) (hx : x ∈ ball c R) :
    u x = (rescaledBallPoissonIntegral c R (fun z ↦ (u z).toReal) x : EReal) -
      ((∫⁻ t in ((↑) : Ω → EuclideanSpace ℝ (Fin n)) ⁻¹' ball c R, greenFunction (ball c R) x t
        ∂rieszMeasure volume Ω (fun y ↦ (u y).toReal) : ℝ≥0∞) : EReal) :=
  hu.eq_rescaledBallPoissonIntegral_sub_setLIntegral_greenFunction_ball hn hfin
    (fun φ ↦ by simpa only [smul_eq_mul] using
      hu.weaklySubharmonicOn_toReal.integral_laplacian_mul_eq_integral_rieszMeasure φ) hΩ hx

/-! ### Dimension one -/

/-- **The Riesz representation on an interval.** Let `u` be subharmonic on an open `Ω ⊆ ℝ¹`
containing the closed ball `closedBall c R`, in the sense of functions with values in `[-∞, ∞)`, and
finite somewhere on each connected component of `Ω`. Let `ν` be a measure on `Ω`, finite on compact
sets, representing the distributional Laplacian of `u` on `Ω`. Then for every `x` in the interval
`B = B(c, R)`, `u x = P_{c,R}[u](x) - ∫_B G_{c,R}(x, t) dν(t)`, with `P_{c,R}[u]` the Poisson
integral of the values of `u` at the two endpoints and `G_{c,R}` the Green kernel of `B`. In
particular `u` is finite on `B`. -/
theorem ESubharmonicOn.eq_rescaledBallPoissonIntegral_sub_setIntegral_rescaledBallGreenKernel_one
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1))} {u : EuclideanSpace ℝ (Fin 1) → EReal}
    {ν : Measure Ω} [IsFiniteMeasureOnCompacts ν] (hu : ESubharmonicOn u Ω)
    (hfin : ∀ x ∈ Ω, ∃ y ∈ connectedComponentIn Ω x, u y ≠ ⊥)
    (huν : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x • (u x).toReal =
      ∫ t, (φ : EuclideanSpace ℝ (Fin 1) → ℝ) t ∂ν)
    {c : EuclideanSpace ℝ (Fin 1)} {R : ℝ} (hΩ : closedBall c R ⊆ Ω)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ ball c R) :
    u x = ((rescaledBallPoissonIntegral c R (fun y ↦ (u y).toReal) x -
        ∫ t in ((↑) : Ω → EuclideanSpace ℝ (Fin 1)) ⁻¹' ball c R,
          rescaledBallGreenKernel 1 c R x t ∂ν : ℝ) : EReal) := by
  -- Push `ν` forward to `ℝ¹`, where it is finite on the ball.
  have he : MeasurableEmbedding ((↑) : Ω → EuclideanSpace ℝ (Fin 1)) :=
    .subtypeVal Ω.isOpen.measurableSet
  have hG (y : EuclideanSpace ℝ (Fin 1)) :
      ∫ z in ball c R, rescaledBallGreenKernel 1 c R y z ∂ν.map (↑) =
        ∫ t in ((↑) : Ω → EuclideanSpace ℝ (Fin 1)) ⁻¹' ball c R,
          rescaledBallGreenKernel 1 c R y t ∂ν :=
    he.setIntegral_map _ _
  have hν : ν.map ((↑) : Ω → EuclideanSpace ℝ (Fin 1)) (ball c R) ≠ ∞ :=
    ((measure_mono ball_subset_closedBall).trans_lt
      ((isCompact_closedBall _ _).measure_map_subtypeVal_lt_top fun _ hx => hΩ hx)).ne
  have hae := hu.ae_eq_rescaledBallPoissonIntegral_sub_setIntegral_rescaledBallGreenKernel
    (by norm_num) (by norm_num) hfin huν hΩ
  rw [← hG]
  refine (hu.mono (ball_subset_closedBall.trans hΩ))
    |>.eqOn_coe_sub_setIntegral_rescaledBallGreenKernel_one_of_ae_eq
      (fun y hy ↦ harmonicOnNhd_rescaledBallPoissonIntegral c (pos_of_mem_ball hy).le _ y
        (mem_ball.1 hy).ne) hν ?_ hx
  rw [← ae_restrict_iff' measurableSet_ball]
  filter_upwards [hae] with y hy
  rw [hy, hG]

/-- **The Riesz representation on the unit interval.** The case `B(0, 1)` of
`TauCeti.ESubharmonicOn.eq_rescaledBallPoissonIntegral_sub_setIntegral_rescaledBallGreenKernel_one`,
written with the Poisson integral `TauCeti.ballPoissonIntegral` of the values of `u` on the unit
sphere and the Green kernel `TauCeti.ballGreenKernel` of the unit ball: for every `x` in the unit
ball `B`, `u x = P[u](x) - ∫_B G(x, t) dν(t)`. -/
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
  simpa only [rescaledBallPoissonIntegral_zero_one, rescaledBallGreenKernel_zero_one] using
    hu.eq_rescaledBallPoissonIntegral_sub_setIntegral_rescaledBallGreenKernel_one hfin huν hΩ hx

namespace ESubharmonicOn

/-- **The Riesz representation on an interval with the Riesz measure.** Let `u` be subharmonic on
an open `Ω ⊆ ℝ¹` containing the closed ball `closedBall c R`, in the sense of functions with values
in `[-∞, ∞)`, and finite somewhere on each connected component of `Ω` (for instance, `Ω` connected
and `u ≢ -∞`). Then for every `x` in the interval `B = B(c, R)`,

`u(x) = P_{c,R}[u](x) - ∫_B G_{c,R}(x, t) dμ_u(t)`,

with `P_{c,R}[u]` the Poisson integral of the values of `u` at the two endpoints, `G_{c,R}` the
Green kernel of `B` and `μ_u = TauCeti.rieszMeasure volume Ω (fun y ↦ (u y).toReal)` the Riesz
measure of `u`, its distributional Laplacian on `Ω`. In particular `u` is finite on `B`. -/
theorem eq_rescaledBallPoissonIntegral_sub_setIntegral_rescaledBallGreenKernel_one_rieszMeasure
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1))} {u : EuclideanSpace ℝ (Fin 1) → EReal}
    (hu : ESubharmonicOn u Ω) (hfin : ∀ x ∈ Ω, ∃ y ∈ connectedComponentIn Ω x, u y ≠ ⊥)
    {c : EuclideanSpace ℝ (Fin 1)} {R : ℝ} (hΩ : closedBall c R ⊆ Ω)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ ball c R) :
    u x = ((rescaledBallPoissonIntegral c R (fun y ↦ (u y).toReal) x -
        ∫ t in ((↑) : Ω → EuclideanSpace ℝ (Fin 1)) ⁻¹' ball c R,
          rescaledBallGreenKernel 1 c R x t ∂rieszMeasure volume Ω (fun y ↦ (u y).toReal) : ℝ) :
        EReal) :=
  hu.eq_rescaledBallPoissonIntegral_sub_setIntegral_rescaledBallGreenKernel_one hfin
    (fun φ ↦ by simpa only [smul_eq_mul] using
      hu.weaklySubharmonicOn_toReal.integral_laplacian_mul_eq_integral_rieszMeasure φ) hΩ hx

end ESubharmonicOn

end TauCeti
