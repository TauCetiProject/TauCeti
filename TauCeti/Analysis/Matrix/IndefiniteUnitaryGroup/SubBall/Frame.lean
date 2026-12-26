/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.SubBall.Stabilizer
import TauCeti.Analysis.Normed.Lp.PiLp.Topology
import TauCeti.LinearAlgebra.GeneralLinearGroup.SubmoduleOrbit
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MulVec
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SubspaceOrbit

/-!
# Coordinates on sub-balls

Let `W` be a subspace of `V = Fin 1 ⊕ q → 𝕜`, over `𝕜 = ℝ` or `ℂ`, on which the form of signature
`(1, q)` has signature `(1, m)`. A *frame* of `W` is a linear isometry of the standard space
`Fin 1 ⊕ r → 𝕜` of signature `(1, r)` onto `W`, where `r` has `m` elements. It identifies the
positive lines of the standard space with those of `W`, so it induces a homeomorphism of the open
unit ball of `EuclideanSpace 𝕜 r` onto the sub-ball `subBall W`.

An element `g` of `U(1, q)` carries a frame of `W` to a frame of `g W`, and the two homeomorphisms
differ by the action of the class of `g` in `PU(1, q)`.

## Main definitions

* `TauCeti.SubBallFrame r W`: the frames of `W`.
* `TauCeti.SubBallFrame.smul`: the image of a frame under an element of `U(1, q)`.
* `TauCeti.SubBallFrame.homeomorphSubBall`: the homeomorphism of the unit ball of
  `EuclideanSpace 𝕜 r` with the sub-ball of `W`.

## Main results

* `TauCeti.nonempty_subBallFrame_iff`: frames exist exactly for the subspaces of signature `(1, m)`.
* `TauCeti.SubBallFrame.homeomorphSubBall_eq_iff`: the point with coordinates `w` is the positive
  line spanned by the image of `(1, w)`.
* `TauCeti.SubBallFrame.coe_homeomorphSubBall_smul`: compatibility with the action.

## References

* G. Baldi and E. Ullmo, *Special subvarieties of non-arithmetic ball quotients and Hodge theory*,
  arXiv:2005.03524.
-/

public section

open LieAlgebra.Orthogonal Matrix Metric Module Set
open Matrix.GeneralLinearGroup TauCeti.Matrix
open scoped Pointwise

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {q r : Type*} [Fintype q] [DecidableEq q] [Fintype r]
  [DecidableEq r] {W : Submodule 𝕜 (Fin 1 ⊕ q → 𝕜)}

/-! ### Points of the ball given by positive vectors -/

omit [DecidableEq q] in
/-- Two points `w`, `w'` of the ball are equal when a nonzero multiple of `(1, w)` is a multiple of
`(1, w')`. -/
private theorem eq_of_smul_sumElim_one_eq {w w' : ball (0 : EuclideanSpace 𝕜 q) 1} {a b : 𝕜}
    (ha : a ≠ 0) (h : a • (Sum.elim (1 : Fin 1 → 𝕜) (w : EuclideanSpace 𝕜 q).ofLp) =
      b • Sum.elim (1 : Fin 1 → 𝕜) (w' : EuclideanSpace 𝕜 q).ofLp) : w = w' := by
  have hab : a = b := by simpa using congrFun h (Sum.inl 0)
  subst hab
  ext i
  simpa [ha] using congrFun h (Sum.inr i)

/-- The point `z' / z₀` of the ball given by a positive vector `z = (z₀, z')`. -/
private noncomputable def ofPositive (z : Fin 1 ⊕ q → 𝕜)
    (hz : 0 < RCLike.re (indefiniteForm (Fin 1) q 𝕜 z z)) : ball (0 : EuclideanSpace 𝕜 q) 1 :=
  ⟨WithLp.toLp 2 fun i ↦ z (Sum.inr i) / z (Sum.inl 0), by
    obtain ⟨h0, w, hw⟩ := exists_ball_smul_sumElim_one_eq hz
    have h : (WithLp.toLp 2 fun i ↦ z (Sum.inr i) / z (Sum.inl 0)) = (w : EuclideanSpace 𝕜 q) := by
      ext i
      rw [PiLp.toLp_apply, div_eq_iff h0, mul_comm]
      simpa using (congrFun hw (Sum.inr i)).symm
    rw [h]
    exact w.property⟩

private theorem smul_sumElim_one_ofPositive (z : Fin 1 ⊕ q → 𝕜)
    (hz : 0 < RCLike.re (indefiniteForm (Fin 1) q 𝕜 z z)) :
    z (Sum.inl 0) • Sum.elim (1 : Fin 1 → 𝕜) (ofPositive z hz : EuclideanSpace 𝕜 q).ofLp = z := by
  have h0 := (exists_ball_smul_sumElim_one_eq hz).1
  exact (congrArg _ (EuclideanSpace.sumElim_one_toLp_div h0)).trans (smul_inv_smul₀ h0 z)

private theorem continuous_ofPositive {X : Type*} [TopologicalSpace X] {f : X → Fin 1 ⊕ q → 𝕜}
    (hf : Continuous f) (hpos : ∀ x, 0 < RCLike.re (indefiniteForm (Fin 1) q 𝕜 (f x) (f x))) :
    Continuous fun x ↦ ofPositive (f x) (hpos x) := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) _
  exact ((continuous_apply _).comp hf).div ((continuous_apply _).comp hf)
    fun x ↦ (exists_ball_smul_sumElim_one_eq (hpos x)).1

/-! ### Frames -/

variable (r W) in
/-- A **frame** of a subspace `W` of `Fin 1 ⊕ q → 𝕜`: a linear isometry of the standard space
`Fin 1 ⊕ r → 𝕜` of signature `(1, r)` onto `W`, for the restriction to `W` of the form of signature
`(1, q)`. For `r = Fin m` it exists exactly when the form has signature `(1, m)` on `W`
(`TauCeti.nonempty_subBallFrame_iff`). -/
structure SubBallFrame where
  /-- The linear equivalence underlying a frame. -/
  toLinearEquiv : (Fin 1 ⊕ r → 𝕜) ≃ₗ[𝕜] W
  /-- A frame preserves the forms. -/
  indefiniteForm_toLinearEquiv (x y : Fin 1 ⊕ r → 𝕜) :
    indefiniteForm (Fin 1) q 𝕜 (toLinearEquiv x) (toLinearEquiv y) = indefiniteForm (Fin 1) r 𝕜 x y

/-- **Existence of frames**: a subspace has a frame indexed by `Fin m` exactly when the form of
signature `(1, q)` has signature `(1, m)` on it. -/
theorem nonempty_subBallFrame_iff {m : ℕ} :
    Nonempty (SubBallFrame (Fin m) W) ↔
      ((indefiniteForm (Fin 1) q 𝕜).domRestrict₁₂ W W).HasSignature 1 m := by
  rw [LinearMap.hasSignature_iff_exists_linearEquiv]
  exact ⟨fun ⟨F⟩ ↦ ⟨F.toLinearEquiv, F.indefiniteForm_toLinearEquiv⟩, fun ⟨e, he⟩ ↦ ⟨⟨e, he⟩⟩⟩

namespace SubBallFrame

@[ext]
theorem ext {F F' : SubBallFrame r W} (h : ∀ x, F.toLinearEquiv x = F'.toLinearEquiv x) :
    F = F' := by
  cases F
  cases F'
  congr
  exact LinearEquiv.ext h

/-- The sub-ball of a subspace with a frame is nonempty. -/
theorem subBall_nonempty (F : SubBallFrame r W) : (subBall W).Nonempty := by
  let w : ball (0 : EuclideanSpace 𝕜 r) 1 := ⟨0, mem_ball_self one_pos⟩
  refine subBall_nonempty_iff.2
    ⟨_, (F.toLinearEquiv (Sum.elim 1 (w : EuclideanSpace 𝕜 r).ofLp)).property, ?_⟩
  rw [F.indefiniteForm_toLinearEquiv]
  exact re_indefiniteForm_sumElim_one_self_pos w

/-- A subspace with a frame indexed by `r` has dimension `card r + 1`. -/
theorem finrank_eq (F : SubBallFrame r W) : finrank 𝕜 W = Fintype.card r + 1 := by
  rw [← F.toLinearEquiv.finrank_eq, finrank_fintype_fun_eq_card, Fintype.card_sum,
    Fintype.card_fin, add_comm]

/-- The sub-ball of a subspace with a frame indexed by `r` is a sub-ball of dimension `card r`. -/
theorem isSubBall (F : SubBallFrame r W) : IsSubBall (Fintype.card r) (subBall W) :=
  isSubBall_iff.2 ⟨F.subBall_nonempty, W, F.finrank_eq, rfl⟩

/-- **The image of a frame under an element `g` of `U(1, q)`**: a frame of `g W`. -/
noncomputable def smul (g : indefiniteUnitaryGroup (Fin 1) q 𝕜) (F : SubBallFrame r W) :
    SubBallFrame r ((g : GL (Fin 1 ⊕ q) 𝕜) • W) where
  toLinearEquiv := F.toLinearEquiv.trans <|
    LinearEquiv.ofSubmodules (GeneralLinearGroup.toLin (g : GL (Fin 1 ⊕ q) 𝕜)).toLinearEquiv W _
      (by rw [← Submodule.units_smul_eq_map_toLinearEquiv, toLin_smul_submodule])
  indefiniteForm_toLinearEquiv x y := by
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.ofSubmodules_apply,
      LinearEquiv.ofSubmodules_apply, GeneralLinearGroup.toLinearEquiv_toLin_apply,
      GeneralLinearGroup.toLinearEquiv_toLin_apply,
      indefiniteUnitaryGroup.indefiniteForm_mulVec_mulVec, F.indefiniteForm_toLinearEquiv]

/-- The image of a frame under `g` is the frame followed by `g`. -/
@[simp]
theorem coe_smul_toLinearEquiv (g : indefiniteUnitaryGroup (Fin 1) q 𝕜) (F : SubBallFrame r W)
    (x : Fin 1 ⊕ r → 𝕜) :
    ((F.smul g).toLinearEquiv x : Fin 1 ⊕ q → 𝕜) =
      (g : GL (Fin 1 ⊕ q) 𝕜).val *ᵥ (F.toLinearEquiv x : Fin 1 ⊕ q → 𝕜) := by
  rw [smul, LinearEquiv.trans_apply, LinearEquiv.ofSubmodules_apply,
    GeneralLinearGroup.toLinearEquiv_toLin_apply]

/-! ### The homeomorphism with the sub-ball -/

private theorem re_toLinearEquiv_pos (F : SubBallFrame r W) (w : ball (0 : EuclideanSpace 𝕜 r) 1) :
    0 < RCLike.re (indefiniteForm (Fin 1) q 𝕜
      (F.toLinearEquiv (Sum.elim (1 : Fin 1 → 𝕜) (w : EuclideanSpace 𝕜 r).ofLp))
      (F.toLinearEquiv (Sum.elim (1 : Fin 1 → 𝕜) (w : EuclideanSpace 𝕜 r).ofLp))) := by
  rw [F.indefiniteForm_toLinearEquiv]
  exact re_indefiniteForm_sumElim_one_self_pos w

private theorem re_toLinearEquiv_symm_pos (F : SubBallFrame r W) (v : subBall W) :
    0 < RCLike.re (indefiniteForm (Fin 1) r 𝕜
      (F.toLinearEquiv.symm ⟨_, mem_subBall_iff.1 v.property⟩)
      (F.toLinearEquiv.symm ⟨_, mem_subBall_iff.1 v.property⟩)) := by
  rw [← F.indefiniteForm_toLinearEquiv, LinearEquiv.apply_symm_apply]
  exact re_indefiniteForm_sumElim_one_self_pos (v : ball (0 : EuclideanSpace 𝕜 q) 1)

private theorem ofPositive_toLinearEquiv_mem (F : SubBallFrame r W)
    (w : ball (0 : EuclideanSpace 𝕜 r) 1) :
    ofPositive _ (F.re_toLinearEquiv_pos w) ∈ subBall W := by
  have h := smul_sumElim_one_ofPositive _ (F.re_toLinearEquiv_pos w)
  rw [mem_subBall_iff, ← W.smul_mem_iff
    (exists_ball_smul_sumElim_one_eq (F.re_toLinearEquiv_pos w)).1, h]
  exact Subtype.property _

/-- The map underlying `homeomorphSubBall`. -/
private noncomputable def toSubBall (F : SubBallFrame r W) (w : ball (0 : EuclideanSpace 𝕜 r) 1) :
    subBall W :=
  ⟨ofPositive _ (F.re_toLinearEquiv_pos w), F.ofPositive_toLinearEquiv_mem w⟩

/-- The inverse of the map underlying `homeomorphSubBall`. -/
private noncomputable def ofSubBall (F : SubBallFrame r W) (v : subBall W) :
    ball (0 : EuclideanSpace 𝕜 r) 1 :=
  ofPositive _ (F.re_toLinearEquiv_symm_pos v)

private theorem ofSubBall_toSubBall (F : SubBallFrame r W) (w : ball (0 : EuclideanSpace 𝕜 r) 1) :
    F.ofSubBall (F.toSubBall w) = w := by
  have hv := F.re_toLinearEquiv_pos w
  have hu := F.re_toLinearEquiv_symm_pos (F.toSubBall w)
  refine eq_of_smul_sumElim_one_eq (b := 1) (mul_ne_zero
    (exists_ball_smul_sumElim_one_eq hv).1 (exists_ball_smul_sumElim_one_eq hu).1) ?_
  rw [mul_smul, ofSubBall, smul_sumElim_one_ofPositive _ hu, ← map_smul, one_smul,
    LinearEquiv.symm_apply_eq]
  exact Subtype.ext (smul_sumElim_one_ofPositive _ hv)

private theorem toSubBall_ofSubBall (F : SubBallFrame r W) (v : subBall W) :
    F.toSubBall (F.ofSubBall v) = v := by
  have hw := F.re_toLinearEquiv_symm_pos v
  have hv := F.re_toLinearEquiv_pos (F.ofSubBall v)
  refine Subtype.ext (eq_of_smul_sumElim_one_eq (b := 1) (mul_ne_zero
    (exists_ball_smul_sumElim_one_eq hw).1 (exists_ball_smul_sumElim_one_eq hv).1) ?_)
  rw [mul_smul, toSubBall, smul_sumElim_one_ofPositive _ hv, ← Submodule.coe_smul, ← map_smul,
    ofSubBall, smul_sumElim_one_ofPositive _ hw, LinearEquiv.apply_symm_apply, one_smul]

private theorem continuous_toSubBall (F : SubBallFrame r W) : Continuous F.toSubBall :=
  (continuous_ofPositive (continuous_subtypeVal.comp
    (F.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional.comp
      ((PiLp.continuous_sumElim_ofLp 1).comp continuous_subtypeVal)))
    F.re_toLinearEquiv_pos).subtype_mk F.ofPositive_toLinearEquiv_mem

private theorem continuous_ofSubBall (F : SubBallFrame r W) : Continuous F.ofSubBall :=
  continuous_ofPositive (F.toLinearEquiv.symm.toLinearMap.continuous_of_finiteDimensional.comp
    (((PiLp.continuous_sumElim_ofLp 1).comp
      (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk
      fun v : subBall W ↦ mem_subBall_iff.1 v.property)) F.re_toLinearEquiv_symm_pos

/-- **The homeomorphism of the unit ball with a sub-ball** attached to a frame of `W`. It sends `w`
to the point `v` of `subBall W` such that `(1, v)` is proportional to the image of `(1, w)` under
the frame (`TauCeti.SubBallFrame.homeomorphSubBall_eq_iff`). -/
noncomputable def homeomorphSubBall (F : SubBallFrame r W) :
    ball (0 : EuclideanSpace 𝕜 r) 1 ≃ₜ subBall W where
  toFun := F.toSubBall
  invFun := F.ofSubBall
  left_inv := F.ofSubBall_toSubBall
  right_inv := F.toSubBall_ofSubBall
  continuous_toFun := F.continuous_toSubBall
  continuous_invFun := F.continuous_ofSubBall

/-- **The characterization of `homeomorphSubBall`**: the point with coordinates `w` is the positive
line spanned by the image of `(1, w)` under the frame. -/
theorem homeomorphSubBall_eq_iff (F : SubBallFrame r W) {w : ball (0 : EuclideanSpace 𝕜 r) 1}
    {v : subBall W} :
    F.homeomorphSubBall w = v ↔ ∃ c : 𝕜, c ≠ 0 ∧
      (F.toLinearEquiv (Sum.elim (1 : Fin 1 → 𝕜) (w : EuclideanSpace 𝕜 r).ofLp) :
        Fin 1 ⊕ q → 𝕜) =
        c • Sum.elim (1 : Fin 1 → 𝕜)
          ((v : ball (0 : EuclideanSpace 𝕜 q) 1) : EuclideanSpace 𝕜 q).ofLp := by
  have h := smul_sumElim_one_ofPositive _ (F.re_toLinearEquiv_pos w)
  have h0 := (exists_ball_smul_sumElim_one_eq (F.re_toLinearEquiv_pos w)).1
  constructor
  · rintro rfl
    exact ⟨_, h0, h.symm⟩
  · rintro ⟨c, -, hv⟩
    exact Subtype.ext (eq_of_smul_sumElim_one_eq h0 (h.trans hv))

/-- **Compatibility with the action of `PU(1, q)`**: the point of the sub-ball of `g W` with
coordinates `w` in the image of the frame `F` under `g` is the image under `[g]` of the point of
the sub-ball of `W` with coordinates `w` in `F`. -/
theorem coe_homeomorphSubBall_smul (F : SubBallFrame r W)
    (g : indefiniteUnitaryGroup (Fin 1) q 𝕜) (w : ball (0 : EuclideanSpace 𝕜 r) 1) :
    ((F.smul g).homeomorphSubBall w : ball (0 : EuclideanSpace 𝕜 q) 1) =
      (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) •
        (F.homeomorphSubBall w : ball (0 : EuclideanSpace 𝕜 q) 1) := by
  obtain ⟨c, -, h⟩ := F.homeomorphSubBall_eq_iff.1 (rfl : F.homeomorphSubBall w = _)
  obtain ⟨c', hc', h'⟩ :=
    (F.smul g).homeomorphSubBall_eq_iff.1 (rfl : (F.smul g).homeomorphSubBall w = _)
  have hd := ballMapDenom_ne_zero g.property (w := ((F.homeomorphSubBall w :
    ball (0 : EuclideanSpace 𝕜 q) 1) : EuclideanSpace 𝕜 q))
    (mem_ball_zero_iff.1 (Subtype.property _)).le
  refine eq_of_smul_sumElim_one_eq hc' (b := c * ballMapDenom (g : GL (Fin 1 ⊕ q) 𝕜)
    ((F.homeomorphSubBall w : ball (0 : EuclideanSpace 𝕜 q) 1) : EuclideanSpace 𝕜 q)) ?_
  rw [← h', coe_smul_toLinearEquiv, h, mulVec_smul, mul_smul,
    ProjectiveIndefiniteUnitaryGroup.coe_mk_smul_ball, sumElim_one_ballMap hd, smul_inv_smul₀ hd]

end SubBallFrame

end TauCeti
