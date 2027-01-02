/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import
  TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Uniform
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Bound

/-!
# Normal balls with a uniform radius and a uniform curvature bound

Comparison arguments on a Riemannian manifold, such as the Riemannian monotonicity formula for
varifolds, work on a normal ball `B_ρ₀(y)` on which the sectional curvatures are at most `κ`, with
`√κ ρ₀ ≤ π / 2`. This file shows that such balls exist about all the points near a given point,
with one radius and one curvature bound: normal balls have a uniform radius near each point
(`TauCeti.Manifold.exists_mem_nhds_forall_isNormalDomain_ball`), and the sectional curvatures are
bounded above on compact sets (`CovariantDerivative.exists_sectionalCurvature_le_of_isCompact`).

Here `M` carries an extended distance compatible with its topology, and `B_ρ₀(y)` is
`Metric.eball y (ENNReal.ofReal ρ₀)`; for a Riemannian manifold this is the geodesic ball.

## Main results

* `TauCeti.Manifold.exists_eventually_isNormalDomain_ball_forall_sectionalCurvature_le`: near
  every point, the normal balls of one radius `ρ₀ ≤ ε` carry one sectional curvature bound `κ`
  with `√κ ρ₀ ≤ π / 2`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Metric Set
open scoped ContDiff Manifold Real Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Normal balls with a uniform radius and a uniform curvature bound.** Every point `x` has a
neighbourhood whose points `y` are the centres of normal balls `B_ρ₀(y)` of one radius
`0 < ρ₀ ≤ ε`, on which the sectional curvatures of the Levi-Civita connection are at most one `κ`
with `√κ ρ₀ ≤ π / 2`. -/
theorem exists_eventually_isNormalDomain_ball_forall_sectionalCurvature_le (x : M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ₀ κ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ ε ∧ √κ * ρ₀ ≤ π / 2 ∧ ∀ᶠ y in 𝓝 x,
      IsNormalDomain I M y (ball 0 ρ₀) ∧
      ∀ q ∈ eball y (.ofReal ρ₀), ∀ a b : TangentSpace I q, LinearIndependent ℝ ![a, b] →
        (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I) q
          a b ≤ κ := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  -- A uniform normal radius `r` near `x`, and a curvature bound `κ` on a compact
  -- neighbourhood `K ⊇ B_d(x)` of `x`.
  obtain ⟨r, hr, W, hW, hWn⟩ := exists_mem_nhds_forall_isNormalDomain_ball (I := I) x
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
  obtain ⟨κ, -, hsec⟩ := exists_sectionalCurvature_le_of_isCompact
    (isMetricCompatible_leviCivitaConnection I) hK
  obtain ⟨e, he, heK⟩ := EMetric.mem_nhds_iff.1 hKx
  obtain ⟨d, -, hd, hde⟩ := ENNReal.lt_iff_exists_real_btwn.1 he
  have hd0 : 0 < d := ENNReal.ofReal_pos.1 hd
  set ρ₀ := min (min r ε) (min (d / 2) (π / 2 / (√κ + 1)))
  have hρ₀ : 0 < ρ₀ := lt_min (lt_min hr hε) (lt_min (half_pos hd0) (by positivity))
  have hs : 0 ≤ √κ := Real.sqrt_nonneg κ
  refine ⟨ρ₀, κ, hρ₀, (min_le_left _ _).trans (min_le_right _ _), ?_, ?_⟩
  · calc √κ * ρ₀ ≤ √κ * (π / 2 / (√κ + 1)) := by
          gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
      _ ≤ π / 2 := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [Real.pi_pos, hs]
  filter_upwards [hW, eball_mem_nhds x (ENNReal.ofReal_pos.2 (half_pos hd0))] with y hyW hy
  refine ⟨(hWn y hyW).1.ball (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))) hρ₀,
    fun q hq ↦ hsec q (heK ?_)⟩
  -- The point `q` lies within `ρ₀ + d / 2 ≤ d` of `x`.
  calc edist q x ≤ edist q y + edist y x := edist_triangle _ _ _
    _ < .ofReal ρ₀ + .ofReal (d / 2) := ENNReal.add_lt_add hq hy
    _ ≤ .ofReal (d / 2) + .ofReal (d / 2) := by
        gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
    _ = .ofReal d := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    _ < e := hde

end TauCeti.Manifold
