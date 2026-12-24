/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Pointwise.Stabilizer
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.HomogeneousSpace
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.SubBall.Basic
public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup.OrthogonalSum
import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Orthogonal.Basic

/-!
# Stabilizers of sub-balls

Let `W` be a subspace of `V = Fin 1 ⊕ q → 𝕜`, over `𝕜 = ℝ` or `ℂ`, containing a positive vector for
the form of signature `(1, q)`, and let `Wᗮ` be its orthogonal complement for the form. The form is
negative definite on `Wᗮ` and `V = W ⊕ Wᗮ`. So the elements `g` of `U(1, q)` with `g W = W` are the
pairs of an isometry of `W` and an isometry of `Wᗮ`. Since `subBall W` determines `W`
(`TauCeti.subBall_inj`), the stabilizer of `subBall W` in `PU(1, q)` is the image of
`U(W) × U(Wᗮ)`. For `W` of dimension one this is a conjugate of the stabilizer of the centre.

## Main definitions

* `TauCeti.unitaryProdHom`: the homomorphism `U(W) × U(Wᗮ) → U(1, q)`.

## Main results

* `TauCeti.re_indefiniteForm_self_neg_of_apply_eq_zero`: a nonzero vector orthogonal to a positive
  vector is negative.
* `TauCeti.isCompl_orthogonalBilin_indefiniteForm`: `V = W ⊕ Wᗮ`.
* `TauCeti.mk_mem_stabilizer_subBall_iff`: `[g]` stabilizes `subBall W` exactly when `g W = W`.
* `TauCeti.stabilizer_subBall_eq_map`: the stabilizer of `subBall W` in `PU(1, q)` is the image of
  `U(W) × U(Wᗮ)`.
* `TauCeti.IsSubBall.exists_stabilizer_eq_map_conj`: the stabilizers of the sub-balls of each
  dimension are conjugate.
* `TauCeti.IsSubBall.exists_stabilizer_eq_map_conj_originStabilizer`: the stabilizer of a sub-ball
  of dimension `0` is conjugate to the stabilizer `K` of the centre.

## References

* G. Baldi and E. Ullmo, *Special subvarieties of non-arithmetic ball quotients and Hodge theory*,
  arXiv:2005.03524.
-/

public section

open LieAlgebra.Orthogonal Matrix Metric Module Set
open Matrix.GeneralLinearGroup TauCeti.Matrix
open scoped Pointwise

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {q : Type*} [Fintype q] [DecidableEq q]
  {W : Submodule 𝕜 (Fin 1 ⊕ q → 𝕜)}

/-! ### The orthogonal complement of a subspace of signature `(1, m)` -/

/-- **A nonzero vector orthogonal to a positive vector is negative**, for the form of signature
`(1, q)`. -/
theorem re_indefiniteForm_self_neg_of_apply_eq_zero {p z : Fin 1 ⊕ q → 𝕜}
    (hp : 0 < RCLike.re (indefiniteForm (Fin 1) q 𝕜 p p)) (h : indefiniteForm (Fin 1) q 𝕜 p z = 0)
    (hz : z ≠ 0) : RCLike.re (indefiniteForm (Fin 1) q 𝕜 z z) < 0 := by
  obtain ⟨h0, w, hw⟩ := exists_ball_smul_sumElim_one_eq hp
  let z' : EuclideanSpace 𝕜 q := WithLp.toLp 2 fun i ↦ z (Sum.inr i)
  -- Up to scaling `p = (1, w)`, so that `z₀ = ⟪w, z'⟫` with `‖w‖ < 1`.
  have hz0 : z (Sum.inl 0) = inner 𝕜 (w : EuclideanSpace 𝕜 q) z' := by
    rw [← hw, LinearMap.map_smulₛₗ₂, smul_eq_mul, mul_eq_zero, map_eq_zero, or_iff_right h0,
      indefiniteForm_apply_eq_sum, sub_eq_zero] at h
    simpa [z', PiLp.inner_apply, mul_comm] using h
  have hz' : 0 < ‖z'‖ := by
    refine norm_pos_iff.2 fun h' ↦ hz (funext fun i ↦ ?_)
    rcases i with i | i
    · rw [Fin.fin_one_eq_zero i, hz0, h', inner_zero_right, Pi.zero_apply]
    · exact congrArg (fun x : EuclideanSpace 𝕜 q ↦ x i) h'
  have hlt : ‖z (Sum.inl 0)‖ < ‖z'‖ := by
    rw [hz0]
    calc _ ≤ ‖(w : EuclideanSpace 𝕜 q)‖ * ‖z'‖ := norm_inner_le_norm _ _
      _ < 1 * ‖z'‖ := by
        gcongr
        exact mem_ball_zero_iff.1 w.property
      _ = ‖z'‖ := one_mul _
  rw [indefiniteForm_apply, star_dotProduct_indefiniteDiagonal_mulVec_self, RCLike.ofReal_re,
    Fin.sum_univ_one, sub_neg]
  calc ‖z (Sum.inl 0)‖ ^ 2 < ‖z'‖ ^ 2 := by gcongr
    _ = _ := EuclideanSpace.norm_sq_eq z'

/-- The form of signature `(1, q)` is negative definite on the orthogonal complement of a subspace
containing a positive vector. -/
theorem re_indefiniteForm_self_neg_of_mem_orthogonalBilin (hW : (subBall W).Nonempty)
    {z : Fin 1 ⊕ q → 𝕜} (hz : z ∈ W.orthogonalBilin (indefiniteForm (Fin 1) q 𝕜)) (h0 : z ≠ 0) :
    RCLike.re (indefiniteForm (Fin 1) q 𝕜 z z) < 0 := by
  obtain ⟨p, hp, hpos⟩ := subBall_nonempty_iff.1 hW
  exact re_indefiniteForm_self_neg_of_apply_eq_zero hpos (hz p hp) h0

/-- **A subspace containing a positive vector is a direct summand**, with complement its orthogonal
complement for the form of signature `(1, q)`. -/
theorem isCompl_orthogonalBilin_indefiniteForm (hW : (subBall W).Nonempty) :
    IsCompl W (W.orthogonalBilin (indefiniteForm (Fin 1) q 𝕜)) := by
  refine (indefiniteHermitianSpace (Fin 1) q 𝕜).isCompl_orthogonalBilin
    (((indefiniteHermitianSpace (Fin 1) q 𝕜).separatingLeft_domRestrict_iff W).2 ?_)
  refine Submodule.disjoint_def.2 fun z hz hz' ↦ ?_
  by_contra h0
  have h := re_indefiniteForm_self_neg_of_mem_orthogonalBilin hW hz' h0
  rw [hz' z hz, map_zero] at h
  exact h.false

/-! ### The stabilizer -/

/-- **The homomorphism `U(W) × U(Wᗮ) → U(1, q)`**, for a subspace `W` containing a positive vector:
a pair of an isometry of `W` and an isometry of `Wᗮ` acts on `W ⊕ Wᗮ` componentwise. -/
noncomputable def unitaryProdHom (hW : (subBall W).Nonempty) :
    ((indefiniteForm (Fin 1) q 𝕜).domRestrict₁₂ W W).isometryGroup ×
        ((indefiniteForm (Fin 1) q 𝕜).domRestrict₁₂
          (W.orthogonalBilin (indefiniteForm (Fin 1) q 𝕜))
          (W.orthogonalBilin (indefiniteForm (Fin 1) q 𝕜))).isometryGroup →*
      indefiniteUnitaryGroup (Fin 1) q 𝕜 :=
  (unitaryGroupOf.equivIsometryGroup (indefiniteDiagonal (Fin 1) q 𝕜)).symm.toMonoidHom.comp
    (LinearMap.isometryGroupProdHom isRefl_indefiniteForm
      (isCompl_orthogonalBilin_indefiniteForm hW))

/-- The matrix of a pair `(e, e')` sends `x + x'`, for `x ∈ W` and `x' ∈ Wᗮ`, to `e x + e' x'`. -/
theorem unitaryProdHom_mulVec_add (hW : (subBall W).Nonempty)
    (p : ((indefiniteForm (Fin 1) q 𝕜).domRestrict₁₂ W W).isometryGroup ×
      ((indefiniteForm (Fin 1) q 𝕜).domRestrict₁₂
        (W.orthogonalBilin (indefiniteForm (Fin 1) q 𝕜))
        (W.orthogonalBilin (indefiniteForm (Fin 1) q 𝕜))).isometryGroup)
    (x : W) (x' : W.orthogonalBilin (indefiniteForm (Fin 1) q 𝕜)) :
    (unitaryProdHom hW p : GL (Fin 1 ⊕ q) 𝕜).val *ᵥ (x + x') =
      (p.1 : W ≃ₗ[𝕜] W) x +
        (p.2 : W.orthogonalBilin (indefiniteForm (Fin 1) q 𝕜) ≃ₗ[𝕜]
          W.orthogonalBilin (indefiniteForm (Fin 1) q 𝕜)) x' := by
  rw [← unitaryGroupOf.equivIsometryGroup_apply, unitaryProdHom, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply, LinearMap.isometryGroupProdHom_apply_add]

/-- The homomorphism `U(W) × U(Wᗮ) → U(1, q)` is injective. -/
theorem unitaryProdHom_injective (hW : (subBall W).Nonempty) :
    Function.Injective (unitaryProdHom hW) :=
  (unitaryGroupOf.equivIsometryGroup (indefiniteDiagonal (Fin 1) q 𝕜)).symm.injective.comp
    (LinearMap.isometryGroupProdHom_injective isRefl_indefiniteForm
      (isCompl_orthogonalBilin_indefiniteForm hW))

/-- An element `g` of `U(1, q)` comes from `U(W) × U(Wᗮ)` exactly when `g W = W`. -/
theorem mem_range_unitaryProdHom_iff (hW : (subBall W).Nonempty)
    {g : indefiniteUnitaryGroup (Fin 1) q 𝕜} :
    g ∈ (unitaryProdHom hW).range ↔ GeneralLinearGroup.toLin (g : GL (Fin 1 ⊕ q) 𝕜) • W = W := by
  have hg : W.map ((unitaryGroupOf.equivIsometryGroup (indefiniteDiagonal (Fin 1) q 𝕜) g :
      (Fin 1 ⊕ q → 𝕜) ≃ₗ[𝕜] (Fin 1 ⊕ q → 𝕜)) : (Fin 1 ⊕ q → 𝕜) →ₗ[𝕜] (Fin 1 ⊕ q → 𝕜)) =
        GeneralLinearGroup.toLin (g : GL (Fin 1 ⊕ q) 𝕜) • W := by
    rw [Units.smul_def, Submodule.pointwise_smul_def]
    exact congrArg (W.map ·) (LinearMap.ext fun x ↦ unitaryGroupOf.equivIsometryGroup_apply _ g x)
  rw [← hg, ← LinearMap.mem_range_isometryGroupProdHom_iff isRefl_indefiniteForm
    (isCompl_orthogonalBilin_indefiniteForm hW)]
  simp only [MonoidHom.mem_range, unitaryProdHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_eq]

/-- The class of `g ∈ U(1, q)` stabilizes the sub-ball of `W` exactly when `g W = W`. -/
theorem mk_mem_stabilizer_subBall_iff (hW : (subBall W).Nonempty)
    {g : indefiniteUnitaryGroup (Fin 1) q 𝕜} :
    (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) ∈ MulAction.stabilizer _ (subBall W) ↔
      GeneralLinearGroup.toLin (g : GL (Fin 1 ⊕ q) 𝕜) • W = W := by
  rw [MulAction.mem_stabilizer_iff, mk_smul_subBall,
    subBall_inj ((nonempty_subBall_toLin_smul_iff g).2 hW)]

/-- **The stabilizer of a sub-ball** in `PU(1, q)` is the image of `U(W) × U(Wᗮ)`. -/
theorem stabilizer_subBall_eq_map (hW : (subBall W).Nonempty) :
    MulAction.stabilizer (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) (subBall W) =
      (unitaryProdHom hW).range.map (QuotientGroup.mk' _) := by
  ext γ
  induction γ using QuotientGroup.induction_on with
  | H g =>
    rw [mk_mem_stabilizer_subBall_iff hW, ← mem_range_unitaryProdHom_iff hW]
    refine ⟨fun h ↦ ⟨g, h, rfl⟩, ?_⟩
    rintro ⟨g', hg', h⟩
    rw [SetLike.mem_coe, mem_range_unitaryProdHom_iff, ← mk_mem_stabilizer_subBall_iff hW] at hg'
    rwa [mem_range_unitaryProdHom_iff, ← mk_mem_stabilizer_subBall_iff hW, ← h]

variable {m : ℕ} {S S' : Set (ball (0 : EuclideanSpace 𝕜 q) 1)}

/-- The stabilizers of two sub-balls of the same dimension are conjugate in `PU(1, q)`. -/
theorem IsSubBall.exists_stabilizer_eq_map_conj (h : IsSubBall m S) (h' : IsSubBall m S') :
    ∃ γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜, MulAction.stabilizer _ S' =
      (MulAction.stabilizer _ S).map (MulAut.conj γ).toMonoidHom := by
  obtain ⟨γ, rfl⟩ := h.exists_smul_eq h'
  exact ⟨γ, MulAction.stabilizer_smul_eq_stabilizer_map_conj γ S⟩

/-- The stabilizer of a sub-ball of dimension `0` is conjugate to the stabilizer `K` of the centre
of the ball. -/
theorem IsSubBall.exists_stabilizer_eq_map_conj_originStabilizer (h : IsSubBall 0 S) :
    ∃ γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜, MulAction.stabilizer _ S =
      (ProjectiveIndefiniteUnitaryGroup.originStabilizer 𝕜 q).map (MulAut.conj γ).toMonoidHom := by
  have h0 : IsSubBall 0 {(indefiniteUnitaryGroup.origin : ball (0 : EuclideanSpace 𝕜 q) 1)} :=
    isSubBall_zero_iff.2 ⟨_, rfl⟩
  simpa only [MulAction.stabilizer_singleton] using h0.exists_stabilizer_eq_map_conj h

end TauCeti
