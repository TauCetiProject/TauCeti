/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.CenterProjection
public import TauCeti.Geometry.Lie.Subgroup.Unitary.Determinant
import TauCeti.Algebra.Lie.Solvable.Basic
import TauCeti.Algebra.Lie.Unitary.Killing
import TauCeti.Geometry.Lie.Functor
import TauCeti.Geometry.Lie.MaurerCartan.Circle
import TauCeti.Geometry.Lie.Tangent.ContinuousMulEquiv
import TauCeti.Topology.Algebra.ContinuousMulEquiv

/-!
# The centre of the Lie algebra of the unitary group `U(n)`

The Lie algebra of the compact Lie group `U(n) = Matrix.unitaryGroup n ℂ` splits as
`𝔲(n) = 𝔷 ⊕ 𝔰𝔲(n)`, where the centre `𝔷 = iℝ · 1` consists of the imaginary scalar matrices and the
derived algebra `𝔰𝔲(n)` of the trace-free ones. This file computes the projection `p_𝔷` of
`TauCeti.Geometry.Lie.Adjoint.CenterProjection` for `U(n)`, under the identification
`TauCeti.unitaryLieAlgebraEquiv` of the Lie algebra with the skew-Hermitian matrices.

* The centre consists of the imaginary scalar matrices
  (`TauCeti.mem_center_groupLieAlgebra_unitaryGroup_iff`), and the derived algebra of the trace-free
  ones (`TauCeti.mem_derivedSeries_one_groupLieAlgebra_unitaryGroup_iff`).
* The central part of `X` is `(tr X / n) · 1`
  (`TauCeti.coe_unitaryLieAlgebraEquiv_centerProjection`).
* The central part of `X` vanishes exactly when the weight `Im (tr X)` of the determinant character
  does (`TauCeti.centerProjection_unitaryGroup_eq_zero_iff`): the derived algebra is the kernel of
  the differential of `det : U(n) → U(1)`
  (`TauCeti.centerProjection_unitaryGroup_eq_zero_iff_groupLieAlgebraMap`). In particular its
  exponentials have determinant `1`
  (`TauCeti.detCircle_mulInvariantExp_eq_one_of_centerProjection_eq_zero`).
* For `n ≠ 0` the centre is a line (`TauCeti.finrank_centerSubmodule_unitaryGroup`).

The descriptions by matrices are for the standard smooth structure `Unitary.model (Matrix n n ℂ)`.
The last three results hold for every structure of a finite-dimensional real Lie group on the
topological group `U(n)`.

## References

* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd edition, Graduate Texts in
  Mathematics 222, Springer, 2015, §7.1.
-/

public section

noncomputable section

open Matrix Module
open Matrix.UnitaryGroup (detCircle detCircleSmoothHom)
open scoped ContDiff Manifold Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The centre of the Lie algebra of `U(n)`** consists of the elements whose matrix is an
imaginary scalar matrix. -/
theorem mem_center_groupLieAlgebra_unitaryGroup_iff
    {ξ : GroupLieAlgebra (Unitary.model (Matrix n n ℂ)) (unitary (Matrix n n ℂ))} :
    ξ ∈ LieAlgebra.center ℝ
        (GroupLieAlgebra (Unitary.model (Matrix n n ℂ)) (unitary (Matrix n n ℂ))) ↔
      ∃ t : ℝ, (unitaryLieAlgebraEquiv n ξ : Matrix n n ℂ) = (t * Complex.I) • 1 :=
  (unitaryLieAlgebraEquiv n).apply_mem_center_iff.symm.trans mem_center_unitaryLieAlgebra_iff

/-- **The derived algebra of the Lie algebra of `U(n)`** consists of the elements with trace-free
matrix. -/
theorem mem_derivedSeries_one_groupLieAlgebra_unitaryGroup_iff
    {ξ : GroupLieAlgebra (Unitary.model (Matrix n n ℂ)) (unitary (Matrix n n ℂ))} :
    ξ ∈ LieAlgebra.derivedSeries ℝ
        (GroupLieAlgebra (Unitary.model (Matrix n n ℂ)) (unitary (Matrix n n ℂ))) 1 ↔
      trace (unitaryLieAlgebraEquiv n ξ : Matrix n n ℂ) = 0 :=
  ((unitaryLieAlgebraEquiv n).apply_mem_derivedSeries_iff 1).symm.trans
    mem_derivedSeries_one_unitaryLieAlgebra_iff

/-- **The central part of a skew-Hermitian matrix** `X` in `𝔲(n) = 𝔷 ⊕ 𝔰𝔲(n)` is the scalar matrix
`(tr X / n) · 1`. -/
theorem coe_unitaryLieAlgebraEquiv_centerProjection
    (ξ : GroupLieAlgebra (Unitary.model (Matrix n n ℂ)) (unitary (Matrix n n ℂ))) :
    (unitaryLieAlgebraEquiv n
        (Lie.centerProjection (Unitary.model (Matrix n n ℂ)) (unitary (Matrix n n ℂ)) ξ) :
      Matrix n n ℂ) =
      (trace (unitaryLieAlgebraEquiv n ξ : Matrix n n ℂ) / Fintype.card n) • 1 := by
  obtain ⟨c, hc⟩ := mem_center_groupLieAlgebra_unitaryGroup_iff.1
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
  exact ⟨fun h ↦ by rw [h, Complex.zero_im],
    fun h ↦ Complex.ext (re_trace_coe_unitaryLieAlgebra _) h⟩

/-- The central part vanishes exactly when the differential of `det : U(n) → U(1)` does, for the
standard smooth structure. -/
private theorem centerProjection_model_eq_zero_iff_groupLieAlgebraMap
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

/-- The centre of the Lie algebra of `U(n)` is a line, for the standard smooth structure. -/
private theorem finrank_centerSubmodule_model [Nonempty n] :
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

/-! ### Other Lie group structures

The last three statements do not mention matrices, and hold for every structure of a
finite-dimensional real Lie group on the topological group `U(n)`: the identity of `U(n)` identifies
its Lie algebra with the standard one. For instance the model space can carry an `Ad`-invariant
inner product, whereas that of `Unitary.model (Matrix n n ℂ)` carries the operator norm. -/

variable
  {EU : Type*} [NormedAddCommGroup EU] [NormedSpace ℝ EU] [FiniteDimensional ℝ EU]
  {HU : Type*} [TopologicalSpace HU] {IU : ModelWithCorners ℝ EU HU}
  [ChartedSpace HU (unitaryGroup n ℂ)] [LieGroup IU ∞ (unitaryGroup n ℂ)]

/-- **The central part vanishes exactly when the differential of `det : U(n) → U(1)` does**, for
every Lie group structure on `U(n)`. -/
theorem centerProjection_unitaryGroup_eq_zero_iff_groupLieAlgebraMap
    {ξ : GroupLieAlgebra IU (unitaryGroup n ℂ)} :
    Lie.centerProjection IU (unitaryGroup n ℂ) ξ = 0 ↔
      (detCircle : unitaryGroup n ℂ →* Circle).groupLieAlgebraMap IU (𝓡 1) ξ = 0 := by
  let e := (ContinuousMulEquiv.refl (unitaryGroup n ℂ)).groupLieAlgebraLieEquiv IU
    (Unitary.model (Matrix n n ℂ))
  -- The determinant is unchanged by the identity of `U(n)`.
  have he : (detCircle : unitaryGroup n ℂ →* Circle).groupLieAlgebraMap
      (Unitary.model (Matrix n n ℂ)) (𝓡 1) (e ξ) =
        (detCircle : unitaryGroup n ℂ →* Circle).groupLieAlgebraMap IU (𝓡 1) ξ := by
    rw [ContinuousMulEquiv.groupLieAlgebraLieEquiv_apply, ContinuousMulEquiv.toMonoidHom_refl,
      ← ContinuousLinearMap.comp_apply, ← MonoidHom.groupLieAlgebraMap_comp _ _
        ((Matrix.UnitaryGroup.contMDiff_detCircle 1).mdifferentiableAt (by simp))
        ((Lie.contMDiff_of_continuous_monoidHom (MonoidHom.id _) continuous_id 1).mdifferentiableAt
          (by simp)), MonoidHom.comp_id]
  rw [← he, ← centerProjection_model_eq_zero_iff_groupLieAlgebraMap,
    Lie.centerProjection_apply_eq_zero_iff, Lie.centerProjection_apply_eq_zero_iff,
    e.apply_mem_derivedSeries_iff]

/-- **Exponentials without central part have determinant `1`**, for every Lie group structure on
`U(n)`: if `p_𝔷 ξ = 0` then `det (exp ξ) = 1`. -/
theorem detCircle_mulInvariantExp_eq_one_of_centerProjection_eq_zero [IU.Boundaryless]
    {ξ : GroupLieAlgebra IU (unitaryGroup n ℂ)}
    (hξ : Lie.centerProjection IU (unitaryGroup n ℂ) ξ = 0) :
    detCircle (mulInvariantExp (I := IU) ξ) = 1 := by
  rw [MonoidHom.map_mulInvariantExp (I := IU) (I' := 𝓡 1) detCircle
    Matrix.UnitaryGroup.contMDiff_detCircle,
    centerProjection_unitaryGroup_eq_zero_iff_groupLieAlgebraMap.1 hξ, mulInvariantExp_zero]

/-- **The centre of the Lie algebra of `U(n)` is a line** for `n ≠ 0`, for every Lie group structure
on `U(n)`: in terms of matrices it is `iℝ · 1`. -/
theorem finrank_centerSubmodule_unitaryGroup [Nonempty n] :
    finrank ℝ (Lie.centerSubmodule IU (unitaryGroup n ℂ)) = 1 :=
  (Lie.finrank_centerSubmodule_eq_of_lieEquiv
    ((ContinuousMulEquiv.refl (unitaryGroup n ℂ)).groupLieAlgebraLieEquiv IU
      (Unitary.model (Matrix n n ℂ)))).trans finrank_centerSubmodule_model

end TauCeti
