/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.DirectedMetric.ContinuousGeodesic
public import TauCeti.Topology.MetricSpace.DirectedMetric.Network

/-!
# The geodesic network for elapsed time

When the cost is just the time increment, partition sums telescope independently
of the spatial path. On the real line even continuous geodesics fill the entire open strip.
-/

public section

open Set TauCeti

namespace Real

/-- For `s < r < t`, a continuous real elapsed-time geodesic passes through
`(x, s)`, `(z, r)` and `(y, t)`. -/
theorem exists_continuous_isDirectedGeodesic_elapsedTime (x y z : ℝ) {s r t : ℝ}
    (hr : r ∈ Ioo s t) :
    ∃ γ : ℝ → ℝ, Continuous γ ∧ γ s = x ∧ γ t = y ∧ γ r = z ∧
      IsDirectedGeodesic (fun p q => ((q.2 - p.2 : ℝ) : EReal)) γ s t :=
  x.exists_continuous_isDirectedGeodesic_of_forall y z hr
    (fun γ _ _ _ => isDirectedGeodesic_sub Prod.snd γ (hr.1.trans hr.2))

end Real

namespace TauCeti

/-- For `s < t`, the elapsed-time network consists of the two endpoints and the whole open
strip between their times. -/
theorem directedGeodesicNetwork_elapsedTime {X : Type*} (x y : X) {s t : ℝ} (hst : s < t) :
    directedGeodesicNetwork (fun p q => ((q.2 - p.2 : ℝ) : EReal)) (x, s) (y, t) =
      insert (x, s) (insert (y, t) (univ ×ˢ Ioo s t)) :=
  directedGeodesicNetwork_eq_of_forall x y hst
    (fun γ _ _ => isDirectedGeodesic_sub Prod.snd γ hst)

end TauCeti
