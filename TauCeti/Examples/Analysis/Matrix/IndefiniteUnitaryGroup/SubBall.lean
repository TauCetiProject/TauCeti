/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.SubBall.Stabilizer

/-!
# Examples of sub-balls

These examples check the description of the sub-balls of the unit ball by subspaces of signature
`(1, m)`.

* For `m = 0` a sub-ball is a point, whose stabilizer is a conjugate of the stabilizer of the
  centre, and `PU(1, 0)` is trivial.
* In the ball of dimension two, `{w | w₁ = 1/2}` is the sub-ball of the subspace `z₁ = z₀ / 2`, on
  which the form is `(3/4) ‖z₀‖² - ‖z₂‖²`, of signature `(1, 1)`. It does not contain the centre of
  the ball.
* The span of `(1, 1, 0)`, on which the form is degenerate, and the hyperplane `z₀ = 0`, on which it
  is negative definite, contain no point of the ball, and the form does not have signature `(1, m)`
  on them for any `m`.
-/

public section

open LieAlgebra.Orthogonal Matrix Metric Module Set
open TauCeti TauCeti.Matrix

namespace TauCeti.SubBallExamples

/-! ### Dimension zero -/

/-- A point of the ball is a sub-ball of dimension zero. -/
example {𝕜 q : Type*} [RCLike 𝕜] [Fintype q] [DecidableEq q]
    (w : ball (0 : EuclideanSpace 𝕜 q) 1) : IsSubBall 0 {w} :=
  isSubBall_zero_iff.2 ⟨w, rfl⟩

/-- The stabilizer of a point of the ball is conjugate to the stabilizer of the centre. -/
example {𝕜 q : Type*} [RCLike 𝕜] [Fintype q] [DecidableEq q]
    (w : ball (0 : EuclideanSpace 𝕜 q) 1) :
    ∃ γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜, MulAction.stabilizer _ w =
      (ProjectiveIndefiniteUnitaryGroup.originStabilizer 𝕜 q).map (MulAut.conj γ).toMonoidHom := by
  simpa only [MulAction.stabilizer_singleton] using
    (isSubBall_zero_iff.2 ⟨w, rfl⟩).exists_stabilizer_eq_map_conj_originStabilizer

/-- The group `PU(1, 0)` is trivial: it acts faithfully on a ball with one point. -/
example {𝕜 : Type*} [RCLike 𝕜] :
    Subsingleton (ProjectiveIndefiniteUnitaryGroup (Fin 1) (Fin 0) 𝕜) :=
  ⟨fun _ _ ↦ FaithfulSMul.eq_of_smul_eq_smul
    fun _ : ball (0 : EuclideanSpace 𝕜 (Fin 0)) 1 ↦ Subsingleton.elim _ _⟩

/-! ### A sub-ball which is not centred at the origin -/

/-- The subspace `z₁ = z₀ / 2`. -/
def offCenterPlane : Submodule ℂ (Fin 1 ⊕ Fin 2 → ℂ) where
  carrier := {z | z (Sum.inr 0) = z (Sum.inl 0) / 2}
  add_mem' {x y} hx hy := by
    rw [mem_ofPred_eq] at hx hy ⊢
    rw [Pi.add_apply, Pi.add_apply, hx, hy, add_div]
  zero_mem' := by simp
  smul_mem' c x hx := by
    rw [mem_ofPred_eq] at hx ⊢
    rw [Pi.smul_apply, Pi.smul_apply, hx, smul_eq_mul, smul_eq_mul, mul_div_assoc]

theorem mem_offCenterPlane_iff {z : Fin 1 ⊕ Fin 2 → ℂ} :
    z ∈ offCenterPlane ↔ z (Sum.inr 0) = z (Sum.inl 0) / 2 :=
  Iff.rfl

/-- The form is `(3/4) ‖z₀‖² - ‖z₂‖²` on the subspace `z₁ = z₀ / 2`. -/
theorem re_indefiniteForm_self_of_mem_offCenterPlane {z : Fin 1 ⊕ Fin 2 → ℂ}
    (hz : z ∈ offCenterPlane) :
    RCLike.re (indefiniteForm (Fin 1) (Fin 2) ℂ z z) =
      3 / 4 * ‖z (Sum.inl 0)‖ ^ 2 - ‖z (Sum.inr 1)‖ ^ 2 := by
  rw [indefiniteForm_apply, star_dotProduct_indefiniteDiagonal_mulVec_self, RCLike.ofReal_re,
    Fin.sum_univ_one, Fin.sum_univ_two, mem_offCenterPlane_iff.1 hz, norm_div, Complex.norm_ofNat]
  ring

theorem subBall_offCenterPlane :
    subBall offCenterPlane = {w : ball (0 : EuclideanSpace ℂ (Fin 2)) 1 |
      (w : EuclideanSpace ℂ (Fin 2)) 0 = 1 / 2} := by
  ext w
  simp [mem_offCenterPlane_iff]

theorem finrank_offCenterPlane : finrank ℂ offCenterPlane = 2 := by
  let e : offCenterPlane ≃ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun z := ![(z : Fin 1 ⊕ Fin 2 → ℂ) (Sum.inl 0), (z : Fin 1 ⊕ Fin 2 → ℂ) (Sum.inr 1)]
      invFun c := ⟨Sum.elim (fun _ ↦ c 0) ![c 0 / 2, c 1], by simp [mem_offCenterPlane_iff]⟩
      map_add' x y := by ext i; fin_cases i <;> simp
      map_smul' c x := by ext i; fin_cases i <;> simp
      left_inv z := by
        ext (i | i)
        · simp [Fin.fin_one_eq_zero i]
        · fin_cases i
          · simpa using (mem_offCenterPlane_iff.1 z.property).symm
          · simp
      right_inv c := by ext i; fin_cases i <;> simp }
  rw [e.finrank_eq, finrank_fin_fun]

/-- The form has signature `(1, 1)` on the subspace `z₁ = z₀ / 2`. -/
theorem hasSignature_offCenterPlane :
    ((indefiniteForm (Fin 1) (Fin 2) ℂ).domRestrict₁₂
      offCenterPlane offCenterPlane).HasSignature 1 1 := by
  refine hasSignature_domRestrict₁₂_indefiniteForm_one_iff.2 ⟨subBall_nonempty_iff.2
    ⟨Sum.elim (1 : Fin 1 → ℂ) ![1 / 2, 0], by simp [mem_offCenterPlane_iff], ?_⟩,
    finrank_offCenterPlane⟩
  rw [re_indefiniteForm_self_of_mem_offCenterPlane (by simp [mem_offCenterPlane_iff])]
  norm_num

/-- The section `{w₁ = 1/2}` of the ball of dimension two is a sub-ball of dimension one. -/
theorem isSubBall_apply_zero_eq_half :
    IsSubBall 1 {w : ball (0 : EuclideanSpace ℂ (Fin 2)) 1 |
      (w : EuclideanSpace ℂ (Fin 2)) 0 = 1 / 2} := by
  rw [← subBall_offCenterPlane, isSubBall_subBall_iff]
  exact hasSignature_offCenterPlane

/-- The sub-ball `{w₁ = 1/2}` does not contain the centre of the ball. -/
example : indefiniteUnitaryGroup.origin ∉ {w : ball (0 : EuclideanSpace ℂ (Fin 2)) 1 |
    (w : EuclideanSpace ℂ (Fin 2)) 0 = 1 / 2} := by
  simp

/-! ### Subspaces without positive vectors -/

/-- The span of the null vector `(1, 1, 0)` contains no point of the ball. -/
theorem subBall_span_null :
    subBall (ℂ ∙ (Sum.elim (1 : Fin 1 → ℂ) ![1, 0] : Fin 1 ⊕ Fin 2 → ℂ)) = ∅ := by
  refine subBall_eq_empty_iff.2 fun z hz ↦ ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rw [indefiniteForm_apply, star_dotProduct_indefiniteDiagonal_mulVec_self, RCLike.ofReal_re]
  simp

/-- The form does not have signature `(1, m)` on the span of the null vector `(1, 1, 0)`. -/
example (m : ℕ) : ¬ ((indefiniteForm (Fin 1) (Fin 2) ℂ).domRestrict₁₂
    (ℂ ∙ (Sum.elim (1 : Fin 1 → ℂ) ![1, 0] : Fin 1 ⊕ Fin 2 → ℂ))
    (ℂ ∙ (Sum.elim (1 : Fin 1 → ℂ) ![1, 0] : Fin 1 ⊕ Fin 2 → ℂ))).HasSignature 1 m :=
  fun h ↦ (hasSignature_domRestrict₁₂_indefiniteForm_one_iff.1 h).1.ne_empty subBall_span_null

/-- The hyperplane `z₀ = 0`, on which the form is negative definite, contains no point of the
ball. -/
theorem subBall_ker_proj :
    subBall (LinearMap.ker (LinearMap.proj (Sum.inl 0) : (Fin 1 ⊕ Fin 2 → ℂ) →ₗ[ℂ] ℂ)) = ∅ := by
  ext w
  simp

/-- The form does not have signature `(1, m)` on the hyperplane `z₀ = 0`. -/
example (m : ℕ) : ¬ ((indefiniteForm (Fin 1) (Fin 2) ℂ).domRestrict₁₂
    (LinearMap.ker (LinearMap.proj (Sum.inl 0) : (Fin 1 ⊕ Fin 2 → ℂ) →ₗ[ℂ] ℂ))
    (LinearMap.ker (LinearMap.proj (Sum.inl 0) : (Fin 1 ⊕ Fin 2 → ℂ) →ₗ[ℂ] ℂ))).HasSignature 1 m :=
  fun h ↦ (hasSignature_domRestrict₁₂_indefiniteForm_one_iff.1 h).1.ne_empty subBall_ker_proj

end TauCeti.SubBallExamples
