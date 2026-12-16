/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Projection.MetricProj
public import TauCeti.Topology.MetricSpace.SetConvergence

/-!
# Kuratowski convergence through nearest points

In a proper real inner product space, in particular a finite-dimensional one, convergence
of eventually nonempty closed sets to a nonempty closed convex set can be tested by projecting each
point of the ambient space. Convexity of the limit makes its nearest points unique.
The approximating sets may have ties.

* `TauCeti.isKuratowskiLimit_iff_tendsto_metricProj` tests pointwise convergence of the
  projections chosen by `TauCeti.metricProj`.
* `TauCeti.isKuratowskiLimit_iff_tendsto_nearestPoints` allows arbitrary choices of nearest
  points, so it applies directly to minimizers given by membership and distance equalities.

## References

* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren 317, Springer, 1998,
  Proposition 4.9 (p. 114), for sequences of closed convex sets in Euclidean space.
-/

public section

open Filter Set Topology

namespace TauCeti

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  {l : Filter ι} {C : ι → Set E} {D : Set E}

/-- **Metric projection criterion.** Eventually nonempty closed sets converge in the sense
of Kuratowski to a nonempty closed convex set exactly when the metric projections converge
pointwise to the projection onto that set. -/
theorem isKuratowskiLimit_iff_tendsto_metricProj
    (hC : ∀ᶠ i in l, IsClosed (C i) ∧ (C i).Nonempty)
    (hD : IsClosed D) (hDc : Convex ℝ D) (hDn : D.Nonempty) :
    IsKuratowskiLimit l C D ↔ ∀ x, Tendsto (fun i ↦ metricProj (C i) x) l (𝓝 (metricProj D x)) := by
  have hp (x : E) : ∀ᶠ i in l, metricProj (C i) x ∈ nearestPoints (C i) x :=
    hC.mono fun _ hi ↦ hi.1.metricProj_mem_nearestPoints hi.2 x
  constructor
  · exact fun h x ↦ h.tendsto_of_mem_nearestPoints (hp x)
      (nearestPoints_eq_singleton_metricProj hDn hD.isComplete hDc x)
  · exact fun h ↦ isKuratowskiLimit_of_tendsto_nearestPoints hD fun x ↦
      ⟨_, _, hp x, hD.metricProj_mem_nearestPoints hDn x, h x⟩

/-- **Nearest-point criterion.** Eventually nonempty closed sets converge in the sense of
Kuratowski to a nonempty closed convex set `D` exactly when, for every `x`, every family `p` with
`p i` eventually nearest to `x` in `C i` converges to the point of `D` nearest to `x`. -/
theorem isKuratowskiLimit_iff_tendsto_nearestPoints
    (hC : ∀ᶠ i in l, IsClosed (C i) ∧ (C i).Nonempty)
    (hD : IsClosed D) (hDc : Convex ℝ D) (hDn : D.Nonempty) :
    IsKuratowskiLimit l C D ↔ ∀ (x : E) (p : ι → E) (q : E),
      (∀ᶠ i in l, p i ∈ nearestPoints (C i) x) → q ∈ nearestPoints D x → Tendsto p l (𝓝 q) := by
  constructor
  · intro h x p q hp hq
    have huniq := nearestPoints_eq_singleton_metricProj hDn hD.isComplete hDc x
    rw [huniq, mem_singleton_iff] at hq
    rw [hq]
    exact h.tendsto_of_mem_nearestPoints hp huniq
  · intro h
    refine (isKuratowskiLimit_iff_tendsto_metricProj hC hD hDc hDn).2 fun x ↦
      h x _ _ ?_ (hD.metricProj_mem_nearestPoints hDn x)
    exact hC.mono fun _ hi ↦ hi.1.metricProj_mem_nearestPoints hi.2 x

end TauCeti
