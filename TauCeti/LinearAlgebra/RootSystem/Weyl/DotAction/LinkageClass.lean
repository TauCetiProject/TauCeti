/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.DotAction.Lattice

/-!
# Linkage classes of weights

Let `P` be a finite root pairing over a commutative ring of characteristic zero, with base `b`,
weight space `M` and Weyl group `W`, and let `T` be a subgroup of `M`. The **linkage class** of a
weight `x` is the set of the weights `w ⬝ x + t` with `w ∈ W` and `t ∈ T`, for the dot action
`RootPairing.latticeDotAction`, which does not need the Weyl vector to be a weight. If `T` is stable
under `W`, it is the orbit of `x` under the dot action of `W ⋉ T`, and the linkage classes are a
partition of `M`.

For a root datum and `T` the lattice spanned by the multiples `ℓ_β β` of the roots, the linkage
classes are the dot orbits of the level-`ℓ` affine Weyl group on the weight lattice
(`RootPairing.mem_linkageClass_levelLattice_iff`).

## Main definitions

* `RootPairing.linkageClass`: the linkage class of a weight.

## Main results

* `RootPairing.latticeDotAction_mem_linkageClass`: a linkage class is stable under the dot action of
  the Weyl group, if `T` is stable under the Weyl group.
* `RootPairing.mem_linkageClass_comm`, `RootPairing.mem_linkageClass_trans`: under the same
  condition, linkage is symmetric and transitive.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, Part II, 6.1 and 7.1.
-/

public section

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [CharZero R] (b : P.Base) (T : AddSubgroup M)

/-- The **linkage class** of a weight `x` for a subgroup `T` of the weights: the set of the weights
congruent modulo `T` to a translate `w ⬝ x`. If `T` is stable under the Weyl group `W`, it is the
orbit of `x` under the dot action of `W ⋉ T`. -/
def linkageClass (x : M) : Set M := {y | ∃ w : P.weylGroup, latticeDotAction P b w x - y ∈ T}

variable {P b T} {x y z : M}

/-- Membership in a linkage class, unfolded. -/
theorem mem_linkageClass_iff :
    y ∈ linkageClass P b T x ↔ ∃ w : P.weylGroup, latticeDotAction P b w x - y ∈ T := Iff.rfl

/-- A weight lies in its own linkage class. -/
@[simp]
theorem self_mem_linkageClass : x ∈ linkageClass P b T x := ⟨1, by simp⟩

variable (hT : ∀ (w : P.weylGroup), ∀ t ∈ T, w • t ∈ T)
include hT

/-- A linkage class is stable under the dot action of the Weyl group. -/
theorem latticeDotAction_mem_linkageClass (v : P.weylGroup) (h : y ∈ linkageClass P b T x) :
    latticeDotAction P b v y ∈ linkageClass P b T x := by
  obtain ⟨w, hw⟩ := h
  refine ⟨v * w, ?_⟩
  have h := latticeDotAction_add P b v y (latticeDotAction P b w x - y)
  rw [add_sub_cancel, ← latticeDotAction_mul] at h
  rw [h, add_sub_cancel_left]
  exact hT v _ hw

/-- Linkage is transitive. -/
theorem mem_linkageClass_trans (h : y ∈ linkageClass P b T x) (h' : z ∈ linkageClass P b T y) :
    z ∈ linkageClass P b T x := by
  obtain ⟨v, hv⟩ := h'
  obtain ⟨w, hw⟩ := latticeDotAction_mem_linkageClass hT v h
  exact ⟨w, by simpa using add_mem hw hv⟩

/-- Linkage is symmetric. -/
theorem mem_linkageClass_comm : y ∈ linkageClass P b T x ↔ x ∈ linkageClass P b T y := by
  suffices key : ∀ {x y : M}, y ∈ linkageClass P b T x → x ∈ linkageClass P b T y from ⟨key, key⟩
  rintro x y ⟨w, hw⟩
  refine ⟨w⁻¹, ?_⟩
  have h := latticeDotAction_add P b w⁻¹ y (latticeDotAction P b w x - y)
  rw [add_sub_cancel, latticeDotAction_inv_latticeDotAction] at h
  rw [h, sub_add_cancel_left]
  exact neg_mem (hT _ _ hw)

end RootPairing
