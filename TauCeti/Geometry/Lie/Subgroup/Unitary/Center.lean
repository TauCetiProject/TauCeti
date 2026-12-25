/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.CenterProjection
public import TauCeti.Geometry.Lie.Subgroup.Unitary.Determinant
import TauCeti.Algebra.Lie.Unitary.Killing
import TauCeti.Geometry.Lie.MaurerCartan.Circle

/-!
# The centre of the Lie algebra of the unitary group `U(n)`

The Lie algebra of the compact Lie group `U(n) = Matrix.unitaryGroup n ℂ` splits as
`𝔲(n) = 𝔷 ⊕ 𝔰𝔲(n)`, where the centre `𝔷 = iℝ · 1` consists of the imaginary scalar matrices and the
derived algebra `𝔰𝔲(n)` of the trace-free ones. This file computes the projection `p_𝔷` of
`TauCeti.Geometry.Lie.Adjoint.CenterProjection` for `U(n)`, under the identification
`TauCeti.unitaryLieAlgebraEquiv` of the Lie algebra with the skew-Hermitian matrices.

* The central part of `X` is `(tr X / n) · 1`
  (`TauCeti.coe_unitaryLieAlgebraEquiv_centerProjection`).
* The central part of `X` vanishes exactly when the weight `Im (tr X)` of the determinant character
  does (`TauCeti.centerProjection_unitaryGroup_eq_zero_iff`): the derived algebra is the kernel of
  the differential of `det : U(n) → U(1)`
  (`TauCeti.centerProjection_unitaryGroup_eq_zero_iff_groupLieAlgebraMap`).
* For `n ≠ 0` the centre is a line (`TauCeti.finrank_centerSubmodule_unitaryGroup`).

## References

* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd edition, Graduate Texts in
  Mathematics 222, Springer, 2015, §7.1.
-/

public section

noncomputable section

open Matrix Module
open Matrix.UnitaryGroup (detCircle detCircleSmoothHom)
open scoped Manifold Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix of a central element of the Lie algebra of `U(n)` is a scalar matrix. -/
private theorem exists_coe_unitaryLieAlgebraEquiv_eq_smul_one
    {ξ : GroupLieAlgebra (Unitary.model (Matrix n n ℂ)) (unitary (Matrix n n ℂ))}
    (hξ : ξ ∈ LieAlgebra.center ℝ
      (GroupLieAlgebra (Unitary.model (Matrix n n ℂ)) (unitary (Matrix n n ℂ)))) :
    ∃ c : ℂ, (unitaryLieAlgebraEquiv n ξ : Matrix n n ℂ) = c • 1 := by
  have h : unitaryLieAlgebraEquiv n ξ ∈ LieAlgebra.center ℝ (unitaryLieAlgebra n) := by
    rw [LieModule.mem_maxTrivSubmodule] at hξ ⊢
    intro Y
    rw [← (unitaryLieAlgebraEquiv n).apply_symm_apply Y, ← LieEquiv.map_lie, hξ, map_zero]
  obtain ⟨t, ht⟩ := mem_center_unitaryLieAlgebra_iff.1 h
  exact ⟨_, ht⟩

/-- **The derived algebra of the Lie algebra of `U(n)`** consists of the elements with trace-free
matrix. -/
theorem mem_derivedSeries_one_groupLieAlgebra_unitaryGroup_iff
    {ξ : GroupLieAlgebra (Unitary.model (Matrix n n ℂ)) (unitary (Matrix n n ℂ))} :
    ξ ∈ LieAlgebra.derivedSeries ℝ
        (GroupLieAlgebra (Unitary.model (Matrix n n ℂ)) (unitary (Matrix n n ℂ))) 1 ↔
      trace (unitaryLieAlgebraEquiv n ξ : Matrix n n ℂ) = 0 := by
  rw [← mem_derivedSeries_one_unitaryLieAlgebra_iff]
  refine ⟨fun h ↦ LieIdeal.derivedSeries_map_le (f := (unitaryLieAlgebraEquiv n).toLieHom) 1
    (LieIdeal.mem_map h), fun h ↦ ?_⟩
  have h' := LieIdeal.derivedSeries_map_le (f := (unitaryLieAlgebraEquiv n).symm.toLieHom) 1
    (LieIdeal.mem_map h)
  rwa [LieEquiv.coe_toLieHom, LieEquiv.symm_apply_apply] at h'

/-- **The central part of a skew-Hermitian matrix** `X` in `𝔲(n) = 𝔷 ⊕ 𝔰𝔲(n)` is the scalar matrix
`(tr X / n) · 1`. -/
theorem coe_unitaryLieAlgebraEquiv_centerProjection
    (ξ : GroupLieAlgebra (Unitary.model (Matrix n n ℂ)) (unitary (Matrix n n ℂ))) :
    (unitaryLieAlgebraEquiv n
        (Lie.centerProjection (Unitary.model (Matrix n n ℂ)) (unitary (Matrix n n ℂ)) ξ) :
      Matrix n n ℂ) =
      (trace (unitaryLieAlgebraEquiv n ξ : Matrix n n ℂ) / Fintype.card n) • 1 := by
  obtain ⟨c, hc⟩ := exists_coe_unitaryLieAlgebraEquiv_eq_smul_one
    (Lie.centerProjection_apply_mem_center ξ)
  -- `ξ - p_𝔷 ξ` is trace-free, so `ξ` has the trace `n c` of its central part.
  have h : trace (unitaryLieAlgebraEquiv n (ξ - Lie.centerProjection
      (Unitary.model (Matrix n n ℂ)) (unitary (Matrix n n ℂ)) ξ) : Matrix n n ℂ) = 0 :=
    mem_derivedSeries_one_groupLieAlgebra_unitaryGroup_iff.1 <|
      Lie.centerProjection_apply_eq_zero_iff.1 <| by
        rw [map_sub, Lie.centerProjection_centerProjection, sub_self]
  rw [map_sub, AddSubgroupClass.coe_sub, trace_sub, hc, trace_smul, trace_one, sub_eq_zero] at h
  rcases isEmpty_or_nonempty n with hn | hn
  · exact Subsingleton.elim _ _
  · rw [hc, h, smul_eq_mul, mul_div_cancel_right₀ _ (by simp)]

/-- **The central part vanishes exactly when the weight of the determinant does**: the derived
algebra `𝔰𝔲(n)` is the kernel of the differential of `det : U(n) → U(1)`. -/
theorem centerProjection_unitaryGroup_eq_zero_iff
    {ξ : GroupLieAlgebra (Unitary.model (Matrix n n ℂ)) (unitary (Matrix n n ℂ))} :
    Lie.centerProjection (Unitary.model (Matrix n n ℂ)) (unitary (Matrix n n ℂ)) ξ = 0 ↔
      (ContinuousMonoidHom.ofClass (detCircleSmoothHom (n := n))).groupLieAlgebraWeight
        (Unitary.model (Matrix n n ℂ)) ξ = 0 := by
  rw [Lie.centerProjection_apply_eq_zero_iff,
    mem_derivedSeries_one_groupLieAlgebra_unitaryGroup_iff,
    Matrix.UnitaryGroup.groupLieAlgebraWeight_ofClass_detCircleSmoothHom]
  refine ⟨fun h ↦ by rw [h, Complex.zero_im], fun h ↦ Complex.ext ?_ h⟩
  -- The trace of a skew-Hermitian matrix is imaginary.
  have hs := congrArg (fun M ↦ (trace M).re)
    (conjTranspose_coe_unitaryLieAlgebra (unitaryLieAlgebraEquiv n ξ))
  simp only [trace_conjTranspose, trace_neg, Complex.neg_re, Complex.star_def,
    Complex.conj_re] at hs
  rw [Complex.zero_re]
  linarith

/-- **The central part vanishes exactly when the differential of `det : U(n) → U(1)` does.** -/
theorem centerProjection_unitaryGroup_eq_zero_iff_groupLieAlgebraMap
    {ξ : GroupLieAlgebra (Unitary.model (Matrix n n ℂ)) (unitary (Matrix n n ℂ))} :
    Lie.centerProjection (Unitary.model (Matrix n n ℂ)) (unitary (Matrix n n ℂ)) ξ = 0 ↔
      (detCircle : unitaryGroup n ℂ →* Circle).groupLieAlgebraMap
        (Unitary.model (Matrix n n ℂ)) (𝓡 1) ξ = 0 := by
  have hχ : ((ContinuousMonoidHom.ofClass (detCircleSmoothHom (n := n)) :
      unitaryGroup n ℂ →ₜ* Circle) : unitaryGroup n ℂ →* Circle) = detCircle :=
    MonoidHom.ext fun _ ↦ by simp
  rw [centerProjection_unitaryGroup_eq_zero_iff, ContinuousMonoidHom.groupLieAlgebraWeight_apply,
    hχ, imCircleLieAlgebra_apply_eq_circleGroupLieAlgebraEquiv]
  exact circleGroupLieAlgebraEquiv.map_eq_zero_iff

/-- **The centre of the Lie algebra of `U(n)` is a line** for `n ≠ 0`: it is `iℝ · 1`. -/
theorem finrank_centerSubmodule_unitaryGroup [Nonempty n] :
    finrank ℝ (Lie.centerSubmodule (Unitary.model (Matrix n n ℂ)) (unitary (Matrix n n ℂ))) =
      1 := by
  -- The weight of the determinant is injective on the centre, and nonzero on `i · 1`.
  let L := ((ContinuousMonoidHom.ofClass (detCircleSmoothHom (n := n))).groupLieAlgebraWeight
    (Unitary.model (Matrix n n ℂ))).toLinearMap.domRestrict
      (Lie.centerSubmodule (Unitary.model (Matrix n n ℂ)) (unitary (Matrix n n ℂ)))
  have hL : Function.Injective L := (injective_iff_map_eq_zero _).2 fun ξ hξ ↦ Subtype.ext <|
    (Lie.centerProjection_apply_eq_self_iff.2 ((Lie.mem_centerSubmodule
      (I := Unitary.model (Matrix n n ℂ)) (G := unitary (Matrix n n ℂ))).1 ξ.property)).symm.trans
        (centerProjection_unitaryGroup_eq_zero_iff.2 hξ)
  have hle := (LinearMap.finrank_le_finrank_of_injective hL).trans_eq (finrank_self ℝ)
  have hi : (Complex.I • 1 : Matrix n n ℂ) ∈ unitaryLieAlgebra n := by
    simp [mem_unitaryLieAlgebra_iff]
  let ξ := (unitaryLieAlgebraEquiv n).symm ⟨_, hi⟩
  have hξ : Lie.centerProjection (Unitary.model (Matrix n n ℂ)) (unitary (Matrix n n ℂ)) ξ ≠ 0 := by
    rw [Ne, centerProjection_unitaryGroup_eq_zero_iff,
      Matrix.UnitaryGroup.groupLieAlgebraWeight_ofClass_detCircleSmoothHom,
      LieEquiv.apply_symm_apply]
    simp [trace_smul]
  have hpos : 0 < finrank ℝ
      (Lie.centerSubmodule (Unitary.model (Matrix n n ℂ)) (unitary (Matrix n n ℂ))) :=
    finrank_pos_iff_exists_ne_zero.2
      ⟨⟨_, Lie.mem_centerSubmodule.2 (Lie.centerProjection_apply_mem_center ξ)⟩,
        fun h ↦ hξ (congrArg Subtype.val h)⟩
  exact le_antisymm hle hpos

end TauCeti
