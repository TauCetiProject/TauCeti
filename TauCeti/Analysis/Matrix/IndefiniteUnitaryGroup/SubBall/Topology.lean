/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.SubBall.Basic

/-!
# Topology of sub-balls

Let `B` be the open unit ball of `EuclideanSpace 𝕜 q`, over `𝕜 = ℝ` or `ℂ`. The sub-ball of a
subspace `W` of `Fin 1 ⊕ q → 𝕜` is the preimage of `W` under the continuous map `w ↦ (1, w)`, so it
is closed in `B`. It has empty interior unless `W` is the whole space.

## Main results

* `TauCeti.isClosed_subBall`, `TauCeti.IsSubBall.isClosed`: sub-balls are closed.
* `TauCeti.interior_subBall_eq_empty`, `TauCeti.IsSubBall.interior_eq_empty`: proper sub-balls have
  empty interior.

## References

* G. Baldi and E. Ullmo, *Special subvarieties of non-arithmetic ball quotients and Hodge theory*,
  Ann. of Math. 197 (2023), Section 2.
-/

public section

open Matrix Metric Module Set
open TauCeti.Matrix

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {q : Type*} [Fintype q]

/-- The map `w ↦ (1, w)` from the ball to the space with the form of signature `(1, q)` is
continuous. -/
@[fun_prop]
theorem continuous_sumElim_one : Continuous fun w : ball (0 : EuclideanSpace 𝕜 q) 1 ↦
    (Sum.elim (1 : Fin 1 → 𝕜) (w : EuclideanSpace 𝕜 q).ofLp) := by
  refine continuous_pi fun i ↦ ?_
  rcases i with i | i
  · exact continuous_const
  · exact (EuclideanSpace.proj i : EuclideanSpace 𝕜 q →L[𝕜] 𝕜).continuous.comp continuous_subtypeVal

/-- The sub-ball of a subspace is closed in the ball. -/
theorem isClosed_subBall (W : Submodule 𝕜 (Fin 1 ⊕ q → 𝕜)) : IsClosed (subBall W) := by
  have h : subBall W = (fun w : ball (0 : EuclideanSpace 𝕜 q) 1 ↦
      (Sum.elim (1 : Fin 1 → 𝕜) (w : EuclideanSpace 𝕜 q).ofLp)) ⁻¹' W := by
    ext w
    simp
  rw [h]
  exact W.isClosed_of_finiteDimensional.preimage continuous_sumElim_one

/-- A sub-ball is closed. -/
theorem IsSubBall.isClosed [DecidableEq q] {m : ℕ} {S : Set (ball (0 : EuclideanSpace 𝕜 q) 1)}
    (h : IsSubBall m S) : IsClosed S := by
  obtain ⟨-, W, -, rfl⟩ := isSubBall_iff.1 h
  exact isClosed_subBall W

/-- The sub-ball of a proper subspace has empty interior in the ball. -/
theorem interior_subBall_eq_empty {W : Submodule 𝕜 (Fin 1 ⊕ q → 𝕜)} (hW : W ≠ ⊤) :
    interior (subBall W) = ∅ := by
  rw [← not_nonempty_iff_eq_empty]
  rintro ⟨w, hw⟩
  obtain ⟨D, rfl⟩ := exists_affineSectionSubspace_eq (mem_subBall_iff.1 (interior_subset hw))
  refine hW ?_
  -- the image of the interior in `EuclideanSpace 𝕜 q`, translated by `-w`, lies in `D`
  have hD : D = ⊤ := by
    refine D.eq_top_of_nonempty_interior' ⟨0, mem_interior.2
      ⟨(· + (w : EuclideanSpace 𝕜 q)) ⁻¹' ((↑) '' interior (subBall _)), fun d hd ↦ ?_,
        (isOpen_ball.isOpenMap_subtypeVal _ isOpen_interior).preimage (by fun_prop),
        ⟨w, hw, (zero_add _).symm⟩⟩⟩
    obtain ⟨w', hw', h⟩ := hd
    have := interior_subset hw'
    rw [subBall_affineSectionSubspace, mem_preimage, SetLike.mem_coe, AffineSubspace.mem_mk',
      vsub_eq_sub] at this
    rwa [h, add_sub_cancel_right] at this
  rw [eq_top_iff]
  intro z _
  rw [mem_affineSectionSubspace_iff, hD]
  exact Submodule.mem_top

/-- A sub-ball of dimension less than the dimension of the ball has empty interior. -/
theorem IsSubBall.interior_eq_empty [DecidableEq q] {m : ℕ}
    {S : Set (ball (0 : EuclideanSpace 𝕜 q) 1)} (h : IsSubBall m S) (hm : m < Fintype.card q) :
    interior S = ∅ := by
  obtain ⟨-, W, hW, rfl⟩ := isSubBall_iff.1 h
  refine interior_subBall_eq_empty fun htop ↦ ?_
  rw [htop, finrank_top, finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at hW
  omega

end TauCeti
