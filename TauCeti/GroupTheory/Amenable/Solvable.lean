/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Solvable
public import TauCeti.GroupTheory.Amenable.Basic
import TauCeti.Analysis.Convex.MarkovKakutani
import TauCeti.GroupTheory.Amenable.FixedPoint

/-!
# Solvable groups are amenable

Every solvable group is amenable, whatever its group topology
(`TauCeti.Amenable.of_isSolvable`). A topological group acts on its means, a nonempty compact
convex subset of the weak-* dual of `TauCeti.UCB G`, by continuous affine maps, and its fixed
points there are the left-invariant means (`TauCeti.amenable_iff_exists_forall_smul_eq`). The
Markov–Kakutani theorem for solvable groups (`TauCeti.exists_forall_smul_eq_of_isSolvable`)
provides such a fixed point. It uses only that each element acts continuously, not that the action
map is jointly continuous.

This extends the amenability of commutative groups (`TauCeti.Amenable.of_commGroup`), which are
solvable.

## References

* B. Bekka, P. de la Harpe, A. Valette, *Kazhdan's Property (T)*, Appendix G.
* M. M. Day, *Fixed-point theorems for compact convex sets*, Illinois J. Math. 5 (1961).
-/

public section

namespace TauCeti

/-- **Solvable groups are amenable**, with every group topology. -/
instance (priority := 100) Amenable.of_isSolvable {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group.IsSolvable G] : Amenable G :=
  amenable_iff_exists_forall_smul_eq.2 <|
    exists_forall_smul_eq_of_isSolvable Mean.isCompact_range_toWeakDual
      Mean.convex_range_toWeakDual (Set.range_nonempty _)
      fun g x y _ _ ha hb hab => Mean.coe_smul_add_smul g x y ha hb hab

end TauCeti
