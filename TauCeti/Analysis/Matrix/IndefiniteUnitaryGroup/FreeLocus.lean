/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.ProperAction
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.SubBall.Basic
public import TauCeti.Topology.Algebra.GroupAction.FreeLocus
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Classification.Basic
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.FixedPoints
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.SubBall.Topology
import TauCeti.Topology.Algebra.ConstMulAction

/-!
# The free locus of a discrete subgroup of `PU(1, q)`

Let `B` be the open unit ball of `EuclideanSpace 𝕜 q`, over `𝕜 = ℝ` or `ℂ`. If `g ∈ U(1, q)` fixes a
point `w` of `B`, then `(1, w)` is an eigenvector of `g`, for an eigenvalue `d` of modulus `1`. The
eigenvalues at two fixed points in `B` are equal, so the set of fixed points of `g` in `B` is the
sub-ball of the eigenspace of `d`. It is a proper sub-ball unless `g` is a scalar.

For a discrete subgroup `Γ` of `PU(1, q)`, the points of `B` with nontrivial stabilizer therefore
form a locally finite union of proper sub-balls. A proper sub-ball is closed with empty interior, so
the free locus of `Γ` is open and dense.

## Main results

* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.fixedBy_ball_mk_eq_subBall`: the fixed points
  form the sub-ball of an eigenspace.
* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.exists_isSubBall_fixedBy_ball`: the fixed points
  of `γ ≠ 1` form a proper sub-ball, unless there are none.
* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.dense_freeLocus_ball`: the free locus of a
  discrete subgroup is dense. It is open by `TauCeti.isOpen_freeLocus`, and its complement is the
  locally finite union of the sets of fixed points of the elements `γ ≠ 1` by
  `TauCeti.compl_freeLocus_eq_iUnion_fixedBy` and `TauCeti.locallyFinite_fixedBy`.

## References

* D. Witte Morris, *Introduction to Arithmetic Groups*, Deductive Press, 2015, Appendix B.
* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Oxford University
  Press (1999).
-/

public section

open LieAlgebra.Orthogonal Matrix Metric Module MulAction Set
open Matrix.GeneralLinearGroup TauCeti.Matrix

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {q : Type*} [Fintype q]

namespace Matrix.ProjectiveIndefiniteUnitaryGroup

variable [DecidableEq q]

/-! ### Fixed points -/

/-- **The fixed points in the ball form a sub-ball**: if `g ∈ U(1, q)` fixes the point `w` of the
ball, the fixed points of `g` in the ball are the points of the sub-ball of the eigenspace of `g`
for its eigenvalue at `w`. -/
theorem fixedBy_ball_mk_eq_subBall {g : indefiniteUnitaryGroup (Fin 1) q 𝕜}
    {w : ball (0 : EuclideanSpace 𝕜 q) 1} (hw : ballMap (g : GL (Fin 1 ⊕ q) 𝕜) w = w) :
    fixedBy (ball (0 : EuclideanSpace 𝕜 q) 1)
        (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) =
      subBall (End.eigenspace (g : GL (Fin 1 ⊕ q) 𝕜).val.mulVecLin
        (ballMapDenom (g : GL (Fin 1 ⊕ q) 𝕜) w)) := by
  have hd (w : ball (0 : EuclideanSpace 𝕜 q) 1) :
      ballMapDenom (g : GL (Fin 1 ⊕ q) 𝕜) (w : EuclideanSpace 𝕜 q) ≠ 0 :=
    ballMapDenom_ne_zero g.property (mem_ball_zero_iff.1 w.property).le
  ext w'
  rw [mem_fixedBy_ball_mk, mem_subBall_iff, End.mem_eigenspace_iff, mulVecLin_apply]
  refine ⟨fun hw' ↦ ?_, fun h ↦ (ballMap_eq_of_mulVec_eq (hd w) h).1⟩
  -- the eigenvalues at two fixed points in the ball agree
  suffices h : ballMapDenom (g : GL (Fin 1 ⊕ q) 𝕜) (w' : EuclideanSpace 𝕜 q) =
      ballMapDenom (g : GL (Fin 1 ⊕ q) 𝕜) w by
    rw [← h]
    exact (ballMap_eq_self_iff_mulVec_eq (hd w')).1 hw'
  rcases eq_or_ne (w : EuclideanSpace 𝕜 q) w' with h | h
  · rw [h]
  have h1 := conj_ballMapDenom_mul_ballMapDenom_eq_one g.property
    (mem_ball_zero_iff.1 w.property).le (mem_ball_zero_iff.1 w'.property).le h hw hw'
  have h2 : ballMapDenom (g : GL (Fin 1 ⊕ q) 𝕜) (w : EuclideanSpace 𝕜 q) *
      (starRingEnd 𝕜) (ballMapDenom (g : GL (Fin 1 ⊕ q) 𝕜) (w : EuclideanSpace 𝕜 q)) = 1 := by
    rw [RCLike.mul_conj, norm_ballMapDenom_eq_one g.property (mem_ball_zero_iff.1 w.property) hw]
    simp
  exact (left_inv_eq_right_inv h2 h1).symm

/-- **The fixed points of an element `γ ≠ 1` of `PU(1, q)` in the ball form a proper sub-ball**,
that is, one of dimension less than the dimension of the ball, unless there are none. -/
theorem exists_isSubBall_fixedBy_ball {γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜}
    (hγ : γ ≠ 1) (h : (fixedBy (ball (0 : EuclideanSpace 𝕜 q) 1) γ).Nonempty) :
    ∃ m < Fintype.card q, IsSubBall m (fixedBy (ball (0 : EuclideanSpace 𝕜 q) 1) γ) := by
  obtain ⟨w, hw⟩ := h
  induction γ using QuotientGroup.induction_on with
  | H g =>
    have hW := fixedBy_ball_mk_eq_subBall (mem_fixedBy_ball_mk.1 hw)
    set W := End.eigenspace (g : GL (Fin 1 ⊕ q) 𝕜).val.mulVecLin
      (ballMapDenom (g : GL (Fin 1 ⊕ q) 𝕜) (w : EuclideanSpace 𝕜 q))
    have hpos : 0 < finrank 𝕜 W := by
      rw [hW, mem_subBall_iff] at hw
      have : Nontrivial W := ⟨⟨_, hw⟩, 0, fun h ↦ Sum.elim_one_ne_zero _ (congrArg Subtype.val h)⟩
      exact finrank_pos
    have hm : IsSubBall (finrank 𝕜 W - 1)
        (fixedBy (ball (0 : EuclideanSpace 𝕜 q) 1)
          (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜)) :=
      isSubBall_iff.2 ⟨⟨w, hw⟩, W, by omega, hW.symm⟩
    refine ⟨_, hm.le_card.lt_of_ne fun hcard ↦ hγ ?_, hm⟩
    rw [hcard, isSubBall_card_iff] at hm
    refine FaithfulSMul.eq_of_smul_eq_smul (α := ball (0 : EuclideanSpace 𝕜 q) 1) fun x ↦ ?_
    rw [one_smul]
    exact mem_fixedBy.1 (hm.ge (mem_univ x))

/-- The set of fixed points of an element `γ ≠ 1` of `PU(1, q)` in the ball has empty interior. -/
theorem interior_fixedBy_ball_eq_empty {γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜}
    (hγ : γ ≠ 1) : interior (fixedBy (ball (0 : EuclideanSpace 𝕜 q) 1) γ) = ∅ := by
  rcases (fixedBy (ball (0 : EuclideanSpace 𝕜 q) 1) γ).eq_empty_or_nonempty with h | h
  · rw [h, interior_empty]
  obtain ⟨m, hm, hS⟩ := exists_isSubBall_fixedBy_ball hγ h
  exact hS.interior_eq_empty hm

/-! ### The free locus -/

/-- **The free locus of a discrete subgroup of `PU(1, q)` is dense in the ball.** -/
theorem dense_freeLocus_ball (Γ : Subgroup (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜))
    [DiscreteTopology Γ] :
    Dense (freeLocus Γ (ball (0 : EuclideanSpace 𝕜 q) 1) :
      Set (ball (0 : EuclideanSpace 𝕜 q) 1)) := by
  have : Countable Γ := countable_of_Lindelof_of_discrete
  have h : (freeLocus Γ (ball (0 : EuclideanSpace 𝕜 q) 1) :
      Set (ball (0 : EuclideanSpace 𝕜 q) 1)) =
      ⋂ γ : {γ : Γ // γ ≠ 1}, (fixedBy (ball (0 : EuclideanSpace 𝕜 q) 1) (γ : Γ))ᶜ := by
    rw [← compl_iUnion, ← compl_freeLocus_eq_iUnion_fixedBy, compl_compl]
  rw [h]
  -- the action of an element of `Γ` is by definition the action of its image in `PU(1, q)`
  exact dense_iInter_of_isOpen
    (fun γ ↦
      (isClosed_fixedBy (γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜)).isOpen_compl)
    fun γ ↦ interior_eq_empty_iff_dense_compl.1 <|
      interior_fixedBy_ball_eq_empty fun h ↦ γ.property (Subtype.ext h)

end Matrix.ProjectiveIndefiniteUnitaryGroup

end TauCeti
