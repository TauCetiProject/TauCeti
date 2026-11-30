/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.Stiefel.OrientedGrassmannian.Basic
public import TauCeti.Geometry.Manifold.Instances.Stiefel.OrientedSpan
import Mathlib.Order.Setoid.Basic

/-!
# Intrinsic oriented subspaces and the Stiefel quotient

The quotient of frames by rotations identifies with the subspaces equipped with an orientation.
-/

public section

noncomputable section

open Matrix Topology

namespace TauCeti.orientedGrassmannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℕ+}

/-- The Stiefel quotient identifies intrinsically with the rank-`r` subspaces equipped with
an orientation. -/
def orientedSubspaceEquiv : orientedGrassmannian E r ≃ OrientedSubspace ℝ E r :=
  have : NeZero (r : ℕ) := ⟨r.ne_zero⟩
  (Quotient.congrRight fun _ _ ↦
    MulAction.orbitRel_apply.trans <| MulAction.mem_orbit_symm.trans
      stiefel.orientedSpan_eq_iff.symm).trans
    (Setoid.quotientKerEquivOfSurjective stiefel.orientedSpan stiefel.surjective_orientedSpan)

/-- The oriented subspace represented by a frame is its span with the frame's orientation. -/
@[simp]
theorem orientedSubspaceEquiv_ofFrame (v : stiefel E r) :
    orientedSubspaceEquiv (ofFrame v) = stiefel.orientedSpan v := by
  rw [congrFun ofFrame_eq_quotientMk v]
  rfl

/-- An oriented span corresponds to the quotient class of its frame. -/
@[simp]
theorem orientedSubspaceEquiv_symm_orientedSpan (v : stiefel E r) :
    orientedSubspaceEquiv.symm (stiefel.orientedSpan v) = ofFrame v :=
  orientedSubspaceEquiv.symm_apply_eq.2 (orientedSubspaceEquiv_ofFrame v).symm

end TauCeti.orientedGrassmannian
