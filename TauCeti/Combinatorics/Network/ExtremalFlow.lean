/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.ShortestAugmentation

/-!
# Extremal bounded flows as residual maximum flows

Starting from any feasible bounded terminal assignment, maximizing its value is an ordinary
maximum-flow problem in the forward residual direction. Minimizing its value is the corresponding
maximum-flow problem with the terminals exchanged. The resulting augmentation and diminution add
or subtract the residual-flow value, respectively.

These reductions let results about ordinary maximum flows be applied to networks with signed lower
and upper bounds without first normalizing the bounds.

## References

* J. Bang-Jensen and G. Gutin, *Digraphs: Theory, Algorithms and Applications*, Theorem 3.4.2.
* D. P. Bertsekas, *Linear Network Optimization*, Section 1.1.3.
-/

public section

namespace TauCeti

universe u v w

variable {V : Type u} {Q : V → V → Type v} {K : Type w}
variable [Fintype V] [∀ x y, Fintype (Q x y)] [AddCommGroup K]

namespace BoundedFlow

variable {lo hi : Assignment Q K} {s t : V}

section LinearOrder

variable [LinearOrder K] [IsOrderedAddMonoid K]

/-- A maximum bounded assignment is obtained by augmenting any feasible starting assignment by a
maximum ordinary flow in its residual network. -/
theorem exists_isMaximum_augment (f : BoundedFlow lo hi s t) :
    ∃ r : Flow (residualCapacity lo hi f.toFun) s t,
      r.IsMaximum ∧ (f.augment r).IsMaximum := by
  obtain ⟨r, hr⟩ := Flow.exists_isMaximum (residualCapacity_nonneg f.mem_Icc)
  exact ⟨r, hr, (isMaximum_augment_iff f r).2 hr⟩

/-- A minimum bounded assignment is obtained by diminishing any feasible starting assignment by a
maximum ordinary flow from sink to source in its residual network. -/
theorem exists_isMinimum_diminish (f : BoundedFlow lo hi s t) :
    ∃ r : Flow (residualCapacity lo hi f.toFun) t s,
      r.IsMaximum ∧ (f.diminish r).IsMinimum := by
  obtain ⟨r, hr⟩ := Flow.exists_isMaximum (residualCapacity_nonneg f.mem_Icc)
  exact ⟨r, hr, (isMinimum_diminish_iff f r).2 hr⟩

end LinearOrder

end BoundedFlow

end TauCeti
