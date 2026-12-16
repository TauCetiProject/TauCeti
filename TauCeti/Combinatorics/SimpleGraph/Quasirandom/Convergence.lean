/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Quasirandom.Codegree

/-!
# Convergence of densities implies discrepancy

If the edge and 4-cycle densities of a family of finite graphs converge to `p` and `p⁴`,
respectively, then the graphs eventually satisfy DISC with every positive tolerance. The
vertex types may vary with the index, and no regularity assumption is needed.

This is the limit form of C4 implies CODEG implies DISC in the theorem of Chung, Graham and
Wilson. It turns almost-sure convergence of two random homomorphism densities into
almost-sure quasirandomness.

## References

* Y. Zhao, *Graph Theory and Additive Combinatorics: Exploring Structure and Randomness*,
  Cambridge University Press, 2023, Theorem 3.1.1, pp. 96–97.
-/

public section

open Filter SimpleGraph TauCeti.DenseGraphLimits
open scoped Topology unitInterval

namespace TauCeti

/-- Convergence of the edge and 4-cycle homomorphism densities to `p` and `p⁴` implies eventual
DISC with every positive tolerance, for a family of graphs on possibly varying finite vertex
types. -/
theorem eventually_isDisc_of_tendsto_homDensityFin
    {ι : Type*} {l : Filter ι} {V : ι → Type*} [∀ i, Fintype (V i)]
    (Gs : (i : ι) → SimpleGraph (V i))
    [∀ i, DecidableRel (Gs i).Adj] {p : I}
    (h₂ : Tendsto (fun i ↦ homDensityFin (⊤ : SimpleGraph (Fin 2)) (Gs i)) l (𝓝 (p : ℝ)))
    (h₄ : Tendsto (fun i ↦ homDensityFin (cycleGraph 4) (Gs i)) l (𝓝 ((p : ℝ) ^ 4))) :
    ∀ ε > 0, ∀ᶠ i in l, (Gs i).IsDisc p ε := by
  classical
  let δ (i : ι) := max |homDensityFin (⊤ : SimpleGraph (Fin 2)) (Gs i) - p|
    |homDensityFin (cycleGraph 4) (Gs i) - (p : ℝ) ^ 4|
  have hδ : Tendsto δ l (𝓝 0) := by
    have h₂' := (tendsto_sub_nhds_zero_iff.2 h₂).abs
    have h₄' := (tendsto_sub_nhds_zero_iff.2 h₄).abs
    simpa only [abs_zero, max_self, δ] using h₂'.max h₄'
  -- Enlarge the codegree tolerance so that it also controls the edge-density error.
  let η (i : ι) := max (δ i) (Real.sqrt (5 * δ i))
  have hη : Tendsto η l (𝓝 0) := by
    simpa [η] using hδ.max (hδ.const_mul 5).sqrt
  have htol : Tendsto (fun i ↦ Real.sqrt (η i + 2 * Real.sqrt (3 * η i))) l (𝓝 0) := by
    simpa using (hη.add ((hη.const_mul 3).sqrt.const_mul 2)).sqrt
  have hedge (i : ι) : (p : ℝ) - δ i ≤ homDensityFin (⊤ : SimpleGraph (Fin 2)) (Gs i) := by
    have := le_max_left |homDensityFin (⊤ : SimpleGraph (Fin 2)) (Gs i) - p|
      |homDensityFin (cycleGraph 4) (Gs i) - (p : ℝ) ^ 4|
    linarith [neg_abs_le (homDensityFin (⊤ : SimpleGraph (Fin 2)) (Gs i) - (p : ℝ))]
  have hcycle (i : ι) : homDensityFin (cycleGraph 4) (Gs i) ≤ (p : ℝ) ^ 4 + δ i := by
    exact sub_le_iff_le_add'.1 ((le_abs_self _).trans (le_max_right _ _))
  intro ε hε
  filter_upwards [htol.eventually (gt_mem_nhds hε)] with i hi
  have hcodeg := isCodeg_of_cycleGraph_four (Gs i) (hedge i) (hcycle i)
  have hedge' : (p : ℝ) - η i ≤ homDensityFin (⊤ : SimpleGraph (Fin 2)) (Gs i) := by
    have := le_max_left (δ i) (Real.sqrt (5 * δ i))
    linarith [hedge i]
  exact (isDisc_of_isCodeg (Gs i) hedge' (hcodeg.mono (le_max_right _ _))).mono hi.le

end TauCeti
