/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.Linear.Basic
public import TauCeti.LinearAlgebra.AffineSpace.Homogenization

/-!
# The affine matroid of a family of points

The affine matroid of a family `p : ι → P` of points of an affine space over a division ring `K`
is the linear matroid of the family of vectors `Homogenization.ofPoint (p i)` in the homogenization
of `P`. If `P` is a vector space, the homogenization is canonically isomorphic to `P × K`, and
this is the linear matroid of the vectors `(p i, 1)`.

Closure in this matroid is affine span, and its flats are the preimages of the affine subspaces of
`P`, among them the empty one.

## Main results

* `Matroid.IsLinearMatroid.closure_ofPoint_eq`: the closure of `A` in the affine matroid of `p`
  consists of the `i` for which `p i` is in the affine span of the points of `A`.
* `TauCeti.isLinearMatroid_ofPoint_iff`: in a vector space the affine matroid of `p` is the linear
  matroid of the vectors `(p i, 1)`.
* `Matroid.IsLinearMatroid.isFlat_ofPoint_iff`: the flats of the affine matroid of `p` are the
  preimages of affine subspaces, and `Matroid.IsLinearMatroid.isFlat_affine_iff`: the same for the
  vectors `(p i, 1)`.

## References

* Richard P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Cambridge University
  Press, 2012, §3.3 (the lattice of the intersections of a finite set of points with affine
  subspaces).
-/

public section

open Set Homogenization

variable {K V P ι : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddTorsor V P]
  {M : Matroid ι} {F : Set ι}

/-- The affine matroid of a family of points `v i` of a vector space `V` is the linear matroid of
the vectors `(v i, 1)` of `V × K`. -/
theorem TauCeti.isLinearMatroid_ofPoint_iff {v : ι → V} :
    (M.IsLinearMatroid K fun i ↦ ofPoint (R := K) (v i)) ↔
      M.IsLinearMatroid K fun i ↦ (v i, (1 : K)) := by
  rw [← LinearMap.isLinearMatroid_comp_iff (toProd (R := K) (V := V)).toLinearMap
    toProd.injective.injOn]
  simp [Function.comp_def]

namespace Matroid.IsLinearMatroid

/-- **Closure is affine span**: the closure of `A` in the affine matroid of `p` is the preimage of
the affine span of the points of `A`. -/
theorem closure_ofPoint_eq {p : ι → P}
    (h : M.IsLinearMatroid K fun i ↦ ofPoint (R := K) (p i)) (A : Set ι) :
    M.closure A = p ⁻¹' affineSpan K (p '' A) := by
  ext i
  rw [h.mem_closure_iff, ← image_image, ofPoint_mem_span_image_iff, mem_preimage, SetLike.mem_coe]

/-- **The flats of an affine matroid** are the preimages of the affine subspaces, including the
empty one. -/
theorem isFlat_ofPoint_iff {p : ι → P} (h : M.IsLinearMatroid K fun i ↦ ofPoint (R := K) (p i)) :
    M.IsFlat F ↔ ∃ U : AffineSubspace K P, F = p ⁻¹' U := by
  rw [isFlat_iff_closure_eq, h.closure_ofPoint_eq, eq_comm]
  exact ((Set.image_preimage (f := p)).compose (AffineSubspace.gi K V P).gc |>.exists_eq_u F).symm

/-- **The flats of an affine matroid** of a family of points `v i` of a vector space, as the linear
matroid of the vectors `(v i, 1)`: they are the preimages of the affine subspaces, including the
empty one. -/
theorem isFlat_affine_iff {v : ι → V} (h : M.IsLinearMatroid K fun i ↦ (v i, (1 : K))) :
    M.IsFlat F ↔ ∃ U : AffineSubspace K V, F = v ⁻¹' U :=
  isFlat_ofPoint_iff (TauCeti.isLinearMatroid_ofPoint_iff.2 h)

end Matroid.IsLinearMatroid
