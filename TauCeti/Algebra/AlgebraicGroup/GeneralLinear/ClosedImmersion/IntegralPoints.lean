/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ClosedImmersion
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# The integral points of a faithful matrix representation

Let `G` be an affine group over a commutative ring `K`, with a closed immersion `G → GL_N`, that is,
a faithful matrix representation. For a ring `A` with a map to `K`, the group `G(K) ∩ GL_N(A)`
consists of the points of `G(K)` whose matrix comes from an invertible matrix over `A`. When `K` is
a number field and `A` its ring of integers, this is the usual group of integral points of `G` in
the representation; it depends on the representation.

## Main definitions

* `TauCeti.GeneralLinear.ClosedImmersion.integralPoints`: the group `G(K) ∩ GL_N(A)`.

## Main results

* `TauCeti.GeneralLinear.ClosedImmersion.mem_integralPoints_iff_forall`: for a subring `A` of `K`,
  membership is integrality of the entries of the matrix and of its inverse.
-/

public section

open Matrix

namespace TauCeti.GeneralLinear.ClosedImmersion

variable {K H : Type*} [CommRing K] [CommRing H] [HopfAlgebra K H] (e : ClosedImmersion K H)
  (A : Type*) [CommRing A] [Algebra A K]

/-- The **integral points** `G(K) ∩ GL_N(A)` of an affine group `G` over `K` in a faithful matrix
representation `e : G → GL_N`: the points whose matrix comes from an invertible matrix over
`A`. -/
noncomputable def integralPoints : Subgroup (WithConv (H →ₐ[K] K)) :=
  (GeneralLinearGroup.map (n := Fin e.dim) (algebraMap A K)).range.comap (e.onPoints K)

variable {A}

/-- A point of `G(K)` is integral exactly when its matrix comes from an invertible matrix over
`A`. -/
@[simp]
theorem mem_integralPoints_iff {g : WithConv (H →ₐ[K] K)} :
    g ∈ e.integralPoints A ↔
      ∃ M : GL (Fin e.dim) A, GeneralLinearGroup.map (algebraMap A K) M = e.onPoints K g :=
  Iff.rfl

/-- When `A` is a subring of `K`, a point is integral exactly when the entries of its
matrix and of the inverse matrix lie in `A`. -/
theorem mem_integralPoints_iff_forall [FaithfulSMul A K] {g : WithConv (H →ₐ[K] K)} :
    g ∈ e.integralPoints A ↔
      (∀ i j, (e.onPoints K g).val i j ∈ (algebraMap A K).range) ∧
        ∀ i j, (e.onPoints K g)⁻¹.val i j ∈ (algebraMap A K).range :=
  GeneralLinearGroup.mem_range_map_iff_of_injective (FaithfulSMul.algebraMap_injective A K)

/-- The integral points only depend on the image of `A` in `K`. -/
theorem integralPoints_eq_of_range_eq {B : Type*} [CommRing B] [Algebra B K] [FaithfulSMul A K]
    [FaithfulSMul B K] (h : (algebraMap A K).range = (algebraMap B K).range) :
    e.integralPoints A = e.integralPoints B := by
  ext g
  rw [mem_integralPoints_iff_forall, mem_integralPoints_iff_forall, h]

end TauCeti.GeneralLinear.ClosedImmersion
