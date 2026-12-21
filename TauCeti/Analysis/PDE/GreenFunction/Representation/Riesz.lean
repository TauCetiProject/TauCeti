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

Let `B = B(c, R)` be a ball in `ℝⁿ`, `n ≥ 3`, and let `u : ℝⁿ → [-∞, ∞)` be subharmonic on `B`
(`TauCeti.ESubharmonicOn`). Write `P[u]` for the Poisson integral
`TauCeti.rescaledBallPoissonIntegral c R (fun y ↦ (u y).toReal)` of the boundary values of `u`,
`G_{c,R}` for the real Green kernel `TauCeti.rescaledBallGreenKernel n c R` and
`G = TauCeti.greenFunction B` for the Green function with values in `[0, ∞]`, equal to `⊤` on the
diagonal. Let `ν` be a measure with `ν(B) < ∞`.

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

## The Riesz measure

Let `u` be subharmonic on an open `Ω ⊇ closedBall c R`, finite somewhere on each connected
component of `Ω`, and let `ν` be a measure on `Ω`, finite on compact sets, with
`∫ Δφ u = ∫ φ dν` for every test function `φ` on `Ω`; for instance the Riesz measure
`TauCeti.rieszMeasure volume Ω (fun x ↦ (u x).toReal)`
(`TauCeti.ESubharmonicOn.weaklySubharmonicOn_toReal`,
`TauCeti.WeaklySubharmonicOn.integral_laplacian_mul_eq_integral_rieszMeasure`). Then the
almost-everywhere identity holds
(`ESubharmonicOn.ae_eq_rescaledBallPoissonIntegral_sub_setIntegral_rescaledBallGreenKernel`),
and `ν` is finite on the ball. So the Riesz representation of `u` on `B` by its Riesz measure holds
at every point of `B`
(`TauCeti.ESubharmonicOn.eq_rescaledBallPoissonIntegral_sub_setLIntegral_greenFunction_ball`),
`u(x) = -∞` exactly where the Green potential of `ν` is infinite
(`TauCeti.ESubharmonicOn.eq_bot_iff_setLIntegral_greenFunction_ball_eq_top`), and the real formula
holds at every point where `u` is finite
(`TauCeti.ESubharmonicOn.eq_rescaledBallPoissonIntegral_sub_setIntegral_rescaledBallGreenKernel`).

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4,
  Proposition 4.22 a).
-/

public section

namespace TauCeti

open Laplacian MeasureTheory Metric Set Filter TopologicalSpace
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

/-! ### The Riesz measure -/

/-- The Riesz representation of a subharmonic function `u` by a measure `ν` on an open
`Ω ⊇ closedBall c R` representing its distributional Laplacian, almost everywhere on `B(c, R)`,
restated for the pushforward of `ν` to `ℝⁿ`, which is finite on the ball. -/
private theorem ESubharmonicOn.map_ball_ne_top_and_ae_eq {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {ν : Measure Ω} [IsFiniteMeasureOnCompacts ν] (hn : 3 ≤ n) (hu : ESubharmonicOn u Ω)
    (hfin : ∀ y ∈ Ω, ∃ z ∈ connectedComponentIn Ω y, u z ≠ ⊥)
    (huν : ∀ φ : 𝓓(Ω, ℝ), ∫ y, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y • (u y).toReal =
      ∫ t, (φ : EuclideanSpace ℝ (Fin n) → ℝ) t ∂ν)
    (hΩ : closedBall c R ⊆ Ω) :
    ν.map (↑) (ball c R) ≠ ∞ ∧ ∀ᵐ y, y ∈ ball c R → u y =
      ((rescaledBallPoissonIntegral c R (fun z ↦ (u z).toReal) y -
        ∫ z in ball c R, rescaledBallGreenKernel n c R y z ∂ν.map (↑) : ℝ) : EReal) := by
  have he : MeasurableEmbedding ((↑) : Ω → EuclideanSpace ℝ (Fin n)) :=
    .subtypeVal Ω.isOpen.measurableSet
  refine ⟨?_, ?_⟩
  · -- The preimage of the closed ball in `Ω` is compact, so it has finite `ν`-measure.
    have hK : IsCompact (((↑) : Ω → EuclideanSpace ℝ (Fin n)) ⁻¹' closedBall c R) :=
      Topology.IsInducing.subtypeVal.isCompact_preimage' (isCompact_closedBall c R)
        (by rwa [Subtype.range_coe])
    rw [he.map_apply]
    exact ((measure_mono (preimage_mono ball_subset_closedBall)).trans_lt hK.measure_lt_top).ne
  rw [← ae_restrict_iff' measurableSet_ball]
  filter_upwards [hu.ae_eq_rescaledBallPoissonIntegral_sub_setIntegral_rescaledBallGreenKernel
    (by omega) (by omega) hfin huν hΩ] with y hy
  rw [hy, he.setIntegral_map]

/-- **The Riesz representation on a ball by the Riesz measure, at every point.** Let `n ≥ 3`, and
let `u` be subharmonic on an open `Ω` containing the closed ball `closedBall c R`, in the sense of
functions with values in `[-∞, ∞)`, and finite somewhere on each connected component of `Ω`. Let
`ν` be a measure on `Ω`, finite on compact sets, representing the distributional Laplacian of `u`
on `Ω`. Then for every `x` in `B = B(c, R)`,

`u(x) = P[u](x) - ∫_B G(x, t) dν(t)`,

in `[-∞, ∞)`, where `P[u]` is the Poisson integral of the values of `u` on `sphere c R` and `G` is
the Green function of `B` with values in `[0, ∞]`. -/
theorem ESubharmonicOn.eq_rescaledBallPoissonIntegral_sub_setLIntegral_greenFunction_ball
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {ν : Measure Ω} [IsFiniteMeasureOnCompacts ν]
    (hn : 3 ≤ n) (hu : ESubharmonicOn u Ω)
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

/-- **The polar set of a subharmonic function in its Riesz representation by the Riesz
measure.** Let `n ≥ 3`, let `u` be subharmonic on an open `Ω ⊇ closedBall c R`, finite somewhere
on each connected component of `Ω`, and let `ν` be a measure on `Ω`, finite on compact sets,
representing the distributional Laplacian of `u` on `Ω`. Then a point `x` of `B = B(c, R)` has
`u(x) = -∞` exactly when the Green potential `∫_B G(x, t) dν(t)` is infinite. -/
theorem ESubharmonicOn.eq_bot_iff_setLIntegral_greenFunction_ball_eq_top
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {ν : Measure Ω} [IsFiniteMeasureOnCompacts ν]
    (hn : 3 ≤ n) (hu : ESubharmonicOn u Ω)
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

/-- **The real Riesz representation by the Riesz measure at every point where the function is
finite.** Let `n ≥ 3`, let `u` be subharmonic on an open `Ω ⊇ closedBall c R`, finite somewhere on
each connected component of `Ω`, and let `ν` be a measure on `Ω`, finite on compact sets,
representing the distributional Laplacian of `u` on `Ω`. Then
`u(x) = P[u](x) - ∫_B G_{c,R}(x, t) dν(t)`, with `G_{c,R}` the real Green kernel of
`B = B(c, R)`, at every `x ∈ B` with `u(x) ≠ -∞`, and not only almost everywhere. -/
theorem ESubharmonicOn.eq_rescaledBallPoissonIntegral_sub_setIntegral_rescaledBallGreenKernel
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {ν : Measure Ω} [IsFiniteMeasureOnCompacts ν]
    (hn : 3 ≤ n) (hu : ESubharmonicOn u Ω)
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

end TauCeti
