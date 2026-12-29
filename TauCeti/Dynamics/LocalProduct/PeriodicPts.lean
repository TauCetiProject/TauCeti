/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.LocalProduct.Shadowing
public import TauCeti.Dynamics.NonwanderingSet

/-!
# Periodic points of homeomorphisms with hyperbolic local product structure

For a homeomorphism `f` of a compact metric space with hyperbolic local product structure
(Bowen's axioms (A2) and (A3), `Homeomorph.HasHyperbolicLocalProductStructure`), the closing
lemma turns every near return of an orbit into a nearby periodic orbit. Since a non-wandering
point has near returns of points arbitrarily close to it, the non-wandering set `Ω(f)` is the
closure of the set of periodic points.

If moreover `f` is topologically transitive in forward time, every point is non-wandering, so the
periodic points of `f` are dense: `f` satisfies Bowen's axiom (A1), and with (A2) and (A3) it
satisfies Axiom A*. Dense periodic points are the starting point of spectral decomposition, in
which the global unstable sets of periodic points cut `X` into finitely many pieces.

Forward time matters: a homeomorphism with hyperbolic local product structure whose `ℤ`-action is
transitive may have only finitely many periodic points, as for the shift on nondecreasing
two-sided sequences of `0`s and `1`s.

## Main results

* `Homeomorph.HasHyperbolicLocalProductStructure.nonwanderingSet_eq_closure_periodicPts`: the
  non-wandering set is the closure of the set of periodic points.
* `Homeomorph.HasHyperbolicLocalProductStructure.dense_periodicPts`: if `f` is topologically
  transitive in forward time, its periodic points are dense.

## References

* R. Bowen, *Periodic points and measures for Axiom A diffeomorphisms*, Trans. Amer. Math. Soc.
  154 (1971), 377–397, Section 2: the axioms (A1)–(A3) and the closing property 2.5.
* R. Bowen, *Equilibrium states and the ergodic theory of Anosov diffeomorphisms*, Lecture Notes
  in Mathematics 470, Springer (1975), Chapter 3: `Ω(f)` is the closure of the periodic points.
-/

public section

open Function Set TauCeti

namespace Homeomorph.HasHyperbolicLocalProductStructure

variable {X : Type*} [MetricSpace X] [CompactSpace X] {f : X ≃ₜ X}

/-- For a homeomorphism `f` of a compact metric space with hyperbolic local product structure,
the non-wandering set is the closure of the set of periodic points. -/
theorem nonwanderingSet_eq_closure_periodicPts (hf : f.HasHyperbolicLocalProductStructure) :
    nonwanderingSet f = closure (periodicPts f) := by
  refine Subset.antisymm (fun x hx ↦ Metric.mem_closure_iff.2 fun ε hε ↦ ?_)
    (closure_subset_nonwanderingSet periodicPts_subset_nonwanderingSet)
  -- A point `y` near `x` returns near `x` at a positive time `n`; closing that return gives a
  -- point of period `n` near `y`.
  obtain ⟨η, hη, hclose⟩ := hf.exists_isPeriodicPt_forall_dist_iterate_le (half_pos hε)
  have hr : 0 < min η ε / 2 := half_pos (lt_min hη hε)
  obtain ⟨n, hn, y, hy, hny⟩ :=
    mem_nonwanderingSet_iff_exists_iterate_mem.1 hx _ (Metric.ball_mem_nhds x hr)
  rw [Metric.mem_ball] at hy hny
  have hmin := min_le_left η ε
  have hmin' := min_le_right η ε
  obtain ⟨z, hz, hzy⟩ := hclose y n (by linarith [dist_triangle_right (f^[n] y) y x])
  have hzy₀ : dist z y ≤ ε / 2 := by simpa using hzy 0 n.zero_le
  exact ⟨z, mk_mem_periodicPts hn hz, by linarith [dist_triangle_right x z y, dist_comm x y]⟩

/-- **Density of periodic points.** A homeomorphism `f` of a compact metric space with hyperbolic
local product structure that is topologically transitive in forward time has dense periodic
points, so it satisfies Bowen's Axiom A*. -/
theorem dense_periodicPts (hf : f.HasHyperbolicLocalProductStructure)
    [MulAction.IsTopologicallyTransitive (IterateMulAct ⇑f) X] : Dense (periodicPts f) := by
  rw [dense_iff_closure_eq, ← hf.nonwanderingSet_eq_closure_periodicPts]
  exact f.continuous.nonwanderingSet_eq_univ_of_isTopologicallyTransitive f.surjective.denseRange

end Homeomorph.HasHyperbolicLocalProductStructure
