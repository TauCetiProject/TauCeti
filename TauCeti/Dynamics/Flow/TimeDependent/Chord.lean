/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.TimeDependent

/-!
# Chords of time-dependent vector fields through isolated intersection points

Let `v` be a time-dependent vector field on a Banach space `E` whose suspension is globally
Lipschitz, so that its evolution `TauCeti.timeDependentFlow v hv s s'` from time `s` to time `s'`
is defined, and let `L₀` and `L₁` be subsets of `E`. A *chord* from `L₀` to `L₁` on `[s, s']` is a
solution `x` of `x' = v(t, x)` on `[s, s']`, with one-sided derivatives at the end points, such
that `x(s) ∈ L₀` and `x(s') ∈ L₁`. By uniqueness of solutions on an interval, a chord is the
evolution of its initial point, so the chords correspond to the points `p ∈ L₀` whose evolution
lies in `L₁`, the intersection of the image of `L₀` under the evolution with `L₁`.

This file shows that a chord through an isolated point of this intersection is isolated among the
chords: every chord whose initial point is close enough to that of `x` is `x` itself on `[s, s']`
(`TauCeti.exists_pos_forall_eqOn_of_eventually_not_mem`). For Lagrangian submanifolds `L₀` and `L₁`
and a Hamiltonian vector field, the intersection points of the image of `L₀` with `L₁` are
isolated when the chords are nondegenerate, that is, when this intersection is transverse
(`TauCeti.IsNondegenerateChord.eventually_timeDependentFlowOf_apply_ne_apply`, for the chords of a
field on a manifold defined for all time). This is the chord counterpart, for solutions on an
interval, of `TauCeti.exists_pos_forall_periodic_eq_of_eventually_not_isFixedPt` for periodic
solutions and the fixed points of the return map.

## References

* D. McDuff, D. Salamon, *J-holomorphic curves and symplectic topology*, the chapter on Floer
  homology, for the Hamiltonian chords of a pair of Lagrangian submanifolds.
-/

public section

open Filter Set
open scoped NNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {v : ℝ → E → E} {K : ℝ≥0}

/-- **Chords through isolated intersection points are isolated.** Let `x` be a solution of
`x' = v(t, x)` on `[s, s']`. If `x(s)` is isolated among the points `p ∈ L₀` whose evolution from
time `s` to time `s'` lies in `L₁`, then every solution `y` on `[s, s']` with `y(s) ∈ L₀`,
`y(s') ∈ L₁` and `y(s)` close enough to `x(s)` agrees with `x` on `[s, s']`. -/
theorem exists_pos_forall_eqOn_of_eventually_not_mem
    (hv : LipschitzWith K (timeDependentSuspension v)) {L₀ L₁ : Set E} {s s' : ℝ} {x : ℝ → E}
    (hx : ∀ t ∈ Icc s s', HasDerivWithinAt x (v t (x t)) (Icc s s') t)
    (hiso : ∀ᶠ p in 𝓝[≠] x s, ¬(p ∈ L₀ ∧ timeDependentFlow v hv s s' p ∈ L₁)) :
    ∃ ε > 0, ∀ y : ℝ → E, y s ∈ L₀ → y s' ∈ L₁ →
      (∀ t ∈ Icc s s', HasDerivWithinAt y (v t (y t)) (Icc s s') t) →
      dist (y s) (x s) < ε → EqOn y x (Icc s s') := by
  -- A solution on `[s, s']` is the evolution of its value at `s`.
  have hvc (p : E) : Continuous (v · p) := by
    simpa [Function.comp_def] using continuous_snd.comp
      (hv.continuous.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ p)))
  have hflow {y : ℝ → E} (hy : ∀ t ∈ Icc s s', HasDerivWithinAt y (v t (y t)) (Icc s s') t)
      {t : ℝ} (ht : t ∈ Icc s s') : y t = timeDependentFlow v hv s t (y s) := by
    rw [timeDependentFlow_eq_nonautonomousSolution v hv hvc
      (lipschitzWith_of_lipschitzWith_timeDependentSuspension v hv)]
    exact ODE.eqOn_nonautonomousSolution_of_hasDerivWithinAt v hvc _ ordConnected_Icc
      (left_mem_Icc.2 (ht.1.trans ht.2)) hy ht
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hiso)
  refine ⟨ε, hε, fun y hy₀ hy₁ hy hyx t ht ↦ ?_⟩
  -- The initial point `y(s)` lies in `L₀` and evolves into `L₁`, so it is `x(s)`.
  have hys : y s = x s := by
    by_contra hne
    exact h hyx hne ⟨hy₀, hflow hy (right_mem_Icc.2 (ht.1.trans ht.2)) ▸ hy₁⟩
  rw [hflow hy ht, hflow hx ht, hys]

end TauCeti
