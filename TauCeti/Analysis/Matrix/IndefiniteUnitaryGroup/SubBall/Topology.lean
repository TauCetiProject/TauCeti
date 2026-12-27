/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.SubBall.Basic
import TauCeti.Analysis.Normed.Lp.PiLp.Topology
import TauCeti.Topology.Algebra.Affine.Span

/-!
# Topology of sub-balls

Let `B` be the open unit ball of `EuclideanSpace 𝕜 q`, over `𝕜 = ℝ` or `ℂ`. The sub-ball of a
subspace `W` of `Fin 1 ⊕ q → 𝕜` is the preimage of `W` under the continuous map `w ↦ (1, w)`, so it
is closed in `B`. A sub-ball of dimension less than the dimension of `B` is the intersection of `B`
with a proper affine subspace, so it has empty interior.

## Main results

* `TauCeti.isClosed_subBall`, `TauCeti.IsSubBall.isClosed`: sub-balls are closed.
* `TauCeti.IsSubBall.interior_eq_empty`: proper sub-balls have empty interior.

## References

* G. Baldi and E. Ullmo, *Special subvarieties of non-arithmetic ball quotients and Hodge theory*,
  Ann. of Math. 197 (2023), Section 2.
-/

public section

open Matrix Metric Module Set
open TauCeti.Matrix

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {q : Type*} [Fintype q]

/-- The sub-ball of a subspace is closed in the ball. -/
theorem isClosed_subBall (W : Submodule 𝕜 (Fin 1 ⊕ q → 𝕜)) : IsClosed (subBall W) := by
  have h : subBall W = (fun w : ball (0 : EuclideanSpace 𝕜 q) 1 ↦
      (Sum.elim (1 : Fin 1 → 𝕜) (w : EuclideanSpace 𝕜 q).ofLp)) ⁻¹' W := by
    ext w
    simp
  rw [h]
  exact W.isClosed_of_finiteDimensional.preimage
    ((PiLp.continuous_sumElim_ofLp 1).comp continuous_subtypeVal)

/-- A sub-ball is closed. -/
theorem IsSubBall.isClosed [DecidableEq q] {m : ℕ} {S : Set (ball (0 : EuclideanSpace 𝕜 q) 1)}
    (h : IsSubBall m S) : IsClosed S := by
  obtain ⟨-, W, -, rfl⟩ := isSubBall_iff.1 h
  exact isClosed_subBall W

/-- A sub-ball of dimension less than the dimension of the ball has empty interior. -/
theorem IsSubBall.interior_eq_empty [DecidableEq q] {m : ℕ}
    {S : Set (ball (0 : EuclideanSpace 𝕜 q) 1)} (h : IsSubBall m S) (hm : m < Fintype.card q) :
    interior S = ∅ := by
  obtain ⟨A, hA, rfl⟩ := h.exists_affineSubspace_ne_top hm
  rw [← not_nonempty_iff_eq_empty]
  -- the image of the interior in `EuclideanSpace 𝕜 q` is open and lies in `A`
  refine fun hne ↦ hA (top_unique ?_)
  have hopen := isOpen_ball.isOpenMap_subtypeVal _ (isOpen_interior
    (s := ((↑) ⁻¹' (A : Set (EuclideanSpace 𝕜 q)) : Set (ball (0 : EuclideanSpace 𝕜 q) 1))))
  rw [← affineSpan_eq_top_of_interior_nonempty 𝕜 (hopen.interior_eq.symm ▸ hne.image _),
    affineSpan_le]
  exact (image_mono interior_subset).trans (image_preimage_subset _ _)

end TauCeti
