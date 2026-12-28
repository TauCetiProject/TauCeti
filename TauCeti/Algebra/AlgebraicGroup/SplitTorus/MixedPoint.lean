/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.MixedPoint
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic

/-!
# Mixed points of split tori

A point `g` of a diagonalizable group is mixed relative to `q` (`TauCeti.HopfAlgebra.IsMixedPoint`)
exactly when the values at `g` of all characters are Weil `q`-numbers of integer weights
(`TauCeti.DiagonalizableGroup.isMixedPoint_iff`). For a split torus and `q > 1`, it suffices to
test the coordinates of `g`, because the Weil `q`-numbers of integer weight form a group. The index
set of the coordinates may be infinite.

## Main results

* `TauCeti.SplitTorus.isMixedPoint_iff`: a point of a split torus is mixed exactly when its
  coordinates are Weil `q`-numbers of integer weights.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §2.3, Definition 2.5.
-/

public section

open WithConv TauCeti.HopfAlgebra

namespace TauCeti

universe u v w

variable {k : Type u} {K : Type w} [Field k] [Field K] [Algebra k K] [Algebra ℚ K] {q : ℝ}

/-- **Mixed points of a split torus.** For `q > 1`, a point of the split torus with coordinates
indexed by an arbitrary set `σ` is mixed relative to `q` exactly when each of its coordinates is a
Weil `q`-number of some integer weight. -/
theorem SplitTorus.isMixedPoint_iff {σ : Type v} (hq : 1 < q)
    {g : WithConv (MonoidAlgebra k (Multiplicative (σ →₀ ℤ)) →ₐ[k] K)} :
    IsMixedPoint q g ↔ ∀ i, ∃ n : ℤ, IsWeilNumber q n (pointsMulEquiv g i : K) := by
  rw [DiagonalizableGroup.isMixedPoint_iff]
  refine ⟨fun h i ↦ ?_, fun h x ↦ ?_⟩
  · simpa [pointsMulEquiv_eq_freeAbelianCharEquiv] using h (.ofAdd (.single i 1))
  · refine exists_isWeilNumber_of_mem_closure (S := Set.range (pointsMulEquiv g)) hq
      (Set.forall_mem_range.mpr h) (u := DiagonalizableGroup.pointsMulEquiv g x) ?_
    obtain ⟨m, rfl⟩ := Multiplicative.ofAdd.surjective x
    rw [← freeAbelianCharEquiv.symm_apply_apply (DiagonalizableGroup.pointsMulEquiv g),
      freeAbelianCharEquiv_symm_apply_ofAdd, ← pointsMulEquiv_eq_freeAbelianCharEquiv]
    exact prod_mem fun i _ ↦ zpow_mem (Subgroup.subset_closure (Set.mem_range_self i)) _

end TauCeti
