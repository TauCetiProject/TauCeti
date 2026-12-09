/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.InjectivityRadius.Basic
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Lower semicontinuity of the injectivity radius

Any positive radius strictly below the injectivity radius at a point remains
a lower bound over a neighbourhood of the point. The pointwise injectivity
radius is therefore lower semicontinuous as an extended nonnegative function
and attains its minimum on any nonempty compact set.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapter 6.
* E. Mäder-Baumdicker and J. Seidel, *The Injectivity Radius of Souls of Alexandrov Spaces*,
  Proposition 4.20, https://arxiv.org/abs/2310.03369v3.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Bundle Filter Set
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [I.Boundaryless] [T2Space M]

/-- A strictly smaller positive radius gives a normal tangent ball at all nearby centres. -/
theorem eventually_isNormalDomain_ball_of_lt_injectivityRadiusAt {p : M} {r : ℝ}
    (hr : 0 < r) (h : ENNReal.ofReal r < injectivityRadiusAt I M p) :
    ∀ᶠ q in 𝓝 p, IsNormalDomain I M q (Metric.ball 0 r) := by
  obtain ⟨R, -, hrR, hR⟩ := ENNReal.lt_iff_exists_real_btwn.1 h
  have hrR' : r < R := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le).1 hrR
  exact IsNormalDomain.eventually_isNormalDomain_ball
    (isNormalDomain_ball_of_lt_injectivityRadiusAt (hr.trans hrR') hR) hr hrR'

/-- The pointwise injectivity radius is lower semicontinuous. -/
theorem lowerSemicontinuous_injectivityRadiusAt :
    LowerSemicontinuous (injectivityRadiusAt I M) := by
  intro p a ha
  obtain ⟨r, -, har, hr⟩ := ENNReal.lt_iff_exists_real_btwn.1 ha
  have hr' : 0 < r := ENNReal.ofReal_pos.1 (zero_le.trans_lt har)
  filter_upwards [eventually_isNormalDomain_ball_of_lt_injectivityRadiusAt hr' hr] with q hq
  exact har.trans_le hq.ofReal_le_injectivityRadiusAt

/-- On a nonempty compact set, the pointwise injectivity radius attains its minimum. -/
theorem _root_.IsCompact.exists_isMinOn_injectivityRadiusAt {K : Set M}
    (hK : IsCompact K) (hne : K.Nonempty) : ∃ p ∈ K, IsMinOn (injectivityRadiusAt I M) K p := by
  have hs : LowerSemicontinuousOn (injectivityRadiusAt I M) K :=
    (lowerSemicontinuous_injectivityRadiusAt (I := I) (M := M)).lowerSemicontinuousOn K
  exact LowerSemicontinuousOn.exists_isMinOn hne hK hs

end TauCeti.Manifold
