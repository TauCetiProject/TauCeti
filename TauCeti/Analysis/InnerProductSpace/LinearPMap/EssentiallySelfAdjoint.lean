/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SymmetricSpectrum
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjointMaximal
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

/-!
# Essential self-adjointness and deficiency subspaces

A densely defined symmetric partial linear map `S` on a Hilbert space is *essentially
self-adjoint* when its closure is self-adjoint. This file proves von Neumann's criterion in that
form: `S` is essentially self-adjoint exactly when its deficiency subspaces
`N_z(S) = ker (S† - z)` (`LinearPMap.deficiencySubspace`) vanish at one point `z` of the open upper
half-plane and one point `w` of the open lower half-plane. Over `ℂ`, with `z = i` and `w = -i`,
these are the classical deficiency spaces `N₊` and `N₋`, and the criterion says that the
deficiency indices of `S` are `(0, 0)`.

The closed case is von Neumann's criterion in `LinearPMap.IsFormalAdjoint`,
`isSelfAdjoint_iff_deficiencySubspace_eq_bot_and_deficiencySubspace_eq_bot`. Taking closures
preserves formal adjointness (`LinearPMap.IsFormalAdjoint.closure`), so the closure of a symmetric
operator is symmetric, and does not change deficiency subspaces
(`LinearPMap.deficiencySubspace_closure`), so the closed criterion applies to the closure. Both
facts hold because the graph of the closure lies in the closure of the graph, and the identities
involved are closed conditions on graph points.

An essentially self-adjoint operator has exactly one self-adjoint extension, its closure
(`LinearPMap.eq_closure_of_le_of_isSelfAdjoint`). The existence of some self-adjoint extension
does not suffice: different extensions can differ.

## Main results

* `LinearPMap.IsFormalAdjoint.isSelfAdjoint_closure_iff`: a densely defined symmetric operator is
  essentially self-adjoint exactly when its deficiency subspaces at one point of each open
  half-plane vanish.
* `LinearPMap.eq_closure_of_le_of_isSelfAdjoint`: an essentially self-adjoint operator has its
  closure as its only self-adjoint extension.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Section VIII.2, corollary to Theorem VIII.3.
-/

public section

namespace LinearPMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {S : E →ₗ.[𝕜] E}

/-- **Von Neumann's criterion for essential self-adjointness.** A densely defined symmetric
operator `S` on a Hilbert space has self-adjoint closure exactly when its deficiency subspaces
`N_z(S)` and `N_w(S)` vanish, for any `z` in the open upper half-plane and `w` in the open lower
half-plane. Over `ℂ`, for `z = i` and `w = -i`, this says that the deficiency indices of `S` are
`(0, 0)`. -/
theorem IsFormalAdjoint.isSelfAdjoint_closure_iff (hS : S.IsFormalAdjoint S)
    (hd : Dense (S.domain : Set E)) {z w : 𝕜} (hz : 0 < RCLike.im z) (hw : RCLike.im w < 0) :
    IsSelfAdjoint S.closure ↔ S.deficiencySubspace z = ⊥ ∧ S.deficiencySubspace w = ⊥ := by
  rw [hS.closure.isSelfAdjoint_iff_deficiencySubspace_eq_bot_and_deficiencySubspace_eq_bot
    (hS.isClosable hd).closure_isClosed hz hw, deficiencySubspace_closure,
    deficiencySubspace_closure]

/-- **An essentially self-adjoint operator has a unique self-adjoint extension.** If the closure
of `S` is self-adjoint, then every self-adjoint extension of `S` is that closure: a self-adjoint
extension is closed, so it contains the closure, and a self-adjoint operator has no proper
self-adjoint extension. -/
theorem eq_closure_of_le_of_isSelfAdjoint {B : E →ₗ.[𝕜] E} (hS : IsSelfAdjoint S.closure)
    (hSB : S ≤ B) (hB : IsSelfAdjoint B) : B = S.closure := by
  refine (eq_of_le_of_isSelfAdjoint hS hB ?_).symm
  rw [← hB.isClosed.closure_eq]
  exact hB.isClosed.isClosable.closure_mono hSB

end LinearPMap
