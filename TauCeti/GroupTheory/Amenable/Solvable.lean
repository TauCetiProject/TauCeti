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

Every solvable group is amenable, for every group topology (`TauCeti.Amenable.of_isSolvable`).
The group acts on its means, a nonempty compact convex subset of the weak-* dual of `UCB G`, by
continuous affine maps (`TauCeti.Mean.coe_smul_add_smul`). A solvable group acting in this way on
a nonempty compact convex set has a fixed point (`TauCeti.exists_forall_smul_eq_of_isSolvable`),
and the fixed points of this action are the left-invariant means
(`TauCeti.amenable_iff_exists_forall_smul_eq`).

## References

* M. M. Day, *Fixed-point theorems for compact convex sets*, Illinois J. Math. 5 (1961).
* B. Bekka, P. de la Harpe, A. Valette, *Kazhdan's Property (T)*, Appendix G.
-/

public section

namespace TauCeti

/-- Every solvable topological group is amenable, with no restriction on its topology. -/
instance (priority := 100) Amenable.of_isSolvable {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group.IsSolvable G] : Amenable G :=
  amenable_iff_exists_forall_smul_eq.2 <|
    exists_forall_smul_eq_of_isSolvable Mean.isCompact_range_toWeakDual
      Mean.convex_range_toWeakDual (Set.range_nonempty _)
      fun g x y _ _ ha hb hab => Mean.coe_smul_add_smul g x y ha hb hab

end TauCeti
