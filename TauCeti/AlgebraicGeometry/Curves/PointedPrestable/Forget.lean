/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.DualGraph.Forget
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Stable
import TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.Genus

/-!
# Forgetting a marking of a stable pointed family of curves

Let `P` be an `(n + 1)`-pointed prestable family over a scheme `S`. Reindexing its markings along
an injection `e : Fin n ↪ Fin (n + 1)`
(`TauCeti.AlgebraicGeometry.PointedPrestableFamily.reindex`) keeps the curve and forgets the
marking outside the image of `e`. The log-canonical degree `2g_E - 2 + val(E) + n(E)` of a
component `E` of a geometric fibre drops by one on the component carrying the forgotten marking
and is unchanged elsewhere. Hence forgetting one marking of a stable pointed family leaves a
semistable pointed family, the fibrewise statement that the dualizing sheaf twisted by the
remaining markings is nef.

For a stable `(n + 1)`-pointed curve `P` over an algebraically closed field, forgetting one marking
leaves at most one component of log-canonical degree zero, the component carrying the
forgotten marking; the curve stays stable exactly when that component has log-canonical degree
other than one; and when `2g - 2 + n > 0`, where `g = dim H¹` of the structure sheaf, the dual
graph becomes stable after at most one stabilization step, the contraction of that component, a
rational tail with one remaining marking or a rational bridge with none
(`TauCeti.DualGraph.isRationalTail_or_isRationalBridge_of_logCanonicalDegree_eq_zero`).

For instance, forgetting the `i`-th marking and keeping the order of the others is reindexing along
`Fin.succAboveEmb i`; for the last marking this embedding is `Fin.castSuccEmb`.

## Main results

In the namespace `TauCeti.AlgebraicGeometry.PointedPrestableFamily`:

* `IsStable.subsingleton_logCanonicalDegree_dualGraph_reindex_eq_zero`: over an algebraically closed
  field, at most one component then has log-canonical degree zero.
* `IsStable.isStable_reindex_iff`: the curve stays stable exactly when the component carrying the
  forgotten marking does not have log-canonical degree one.
* `IsStable.isStable_of_stabilizationStep_dualGraph_reindex`: a stabilization step of the dual graph
  then yields a stable graph.
* `IsStable.exists_reflGen_stabilizationStep_dualGraph_reindex_isStable`: for `2g - 2 + n > 0`, at
  most one stabilization step makes the dual graph stable again.

## References

* F. F. Knudsen, *The projectivity of the moduli space of stable curves, II: The stacks
  `M_{g,n}`*, Math. Scand. 52 (1983), 161–199, §1 and Proposition 2.1 (p. 174), for the
  contraction forgetting one marking.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

namespace PointedPrestableFamily

variable {n : ℕ} {K : Type u} [Field K] [IsAlgClosed K]
  {P : PointedPrestableFamily (Spec (.of K)) (n + 1)}

/-- After forgetting one marking of a stable pointed curve over an algebraically closed field, at
most one component of the normalization has log-canonical degree zero. -/
theorem IsStable.subsingleton_logCanonicalDegree_dualGraph_reindex_eq_zero (h : P.IsStable)
    (e : Fin n ↪ Fin (n + 1)) :
    {v : (P.reindex e).dualGraph.Vertex |
      (P.reindex e).dualGraph.logCanonicalDegree v = 0}.Subsingleton := by
  rw [dualGraph_reindex]
  exact ((isStable_iff_isStable_dualGraph P).mp
    h).subsingleton_logCanonicalDegree_reindex_eq_zero e.injective (by simp)

/-- A stable pointed curve over an algebraically closed field stays stable after forgetting the
marking `i`, by reindexing along an embedding that misses `i`, exactly when the component carrying
`i` does not have log-canonical degree one. -/
theorem IsStable.isStable_reindex_iff (h : P.IsStable) (e : Fin n ↪ Fin (n + 1))
    {i : Fin (n + 1)} (hi : i ∉ Set.range e) :
    (P.reindex e).IsStable ↔ P.dualGraph.logCanonicalDegree (P.dualGraph.marking i) ≠ 1 := by
  rw [isStable_iff_isStable_dualGraph, dualGraph_reindex]
  refine ((isStable_iff_isStable_dualGraph P).mp h).isStable_reindex_iff e.injective ?_
  -- the image of `e` lies in the complement of `i`, and both have `n` elements
  refine Set.eq_of_subset_of_ncard_le (Set.subset_compl_singleton_iff.mpr hi) ?_
  rw [Set.ncard_compl, Set.ncard_range_of_injective e.injective]
  simp

/-- After forgetting one marking of a stable pointed curve over an algebraically closed field, a
stabilization step of the dual graph yields a stable graph. -/
theorem IsStable.isStable_of_stabilizationStep_dualGraph_reindex (h : P.IsStable)
    (e : Fin n ↪ Fin (n + 1))
    {H : DualGraph.{u} (Fin n)} (hH : DualGraph.StabilizationStep (P.reindex e).dualGraph H) :
    H.IsStable := by
  rw [dualGraph_reindex] at hH
  exact ((isStable_iff_isStable_dualGraph P).mp
    h).isStable_of_stabilizationStep_reindex e.injective (by simp) hH

/-- **Stabilization after forgetting a marking takes at most one step.** Let `P` be a stable
`(n + 1)`-pointed curve over an algebraically closed field `K` with `2g - 2 + n > 0`, where
`g = dim_K H¹` of its structure sheaf. After forgetting one marking, the dual graph is stable or
becomes stable after a single stabilization step. -/
theorem IsStable.exists_reflGen_stabilizationStep_dualGraph_reindex_isStable (h : P.IsStable)
    (e : Fin n ↪ Fin (n + 1))
    (hrange : 0 < 2 * (Module.finrank K
      (Cohomology (InvertibleSheaf.trivial P.total).obj 1) : ℤ) - 2 + n) :
    ∃ H, Relation.ReflGen DualGraph.StabilizationStep (P.reindex e).dualGraph H ∧ H.IsStable := by
  rw [dualGraph_reindex]
  refine ((isStable_iff_isStable_dualGraph P).mp
    h).exists_reflGen_stabilizationStep_reindex_isStable e.injective (by simp) ?_
  rwa [← P.total.genus_eq_arithmeticGenus_dualGraph, Scheme.genus_def, Fintype.card_fin]

end PointedPrestableFamily

end TauCeti.AlgebraicGeometry
