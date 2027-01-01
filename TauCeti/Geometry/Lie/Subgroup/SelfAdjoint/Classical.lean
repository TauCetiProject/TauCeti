/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Reindex
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup
import TauCeti.Analysis.Matrix.GeneralLinearGroup.Components
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
import TauCeti.Analysis.Matrix.SymplecticGroup.Connected
import TauCeti.Geometry.Lie.Subgroup.SpecialLinear
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.GeneralLinearGroup
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Unitary
import TauCeti.Topology.Algebra.Matrix.Realify
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic
import TauCeti.Topology.Algebra.SymplecticGroup
import TauCeti.Topology.ConnectedComponents

/-!
# The classical self-adjoint linear groups

A subgroup of `GL m ℝ` cut out by polynomial equations in the matrix entries is closed and has
finitely many connected components
(`Matrix.GeneralLinearGroup.isClosed_of_forall_eval_eq_zero`,
`Matrix.GeneralLinearGroup.finite_connectedComponents_of_forall_eval_eq_zero`). So a
transpose-stable subgroup of this kind is a self-adjoint linear group
(`Subgroup.IsSelfAdjointLinearGroup.of_forall_eval_eq_zero`). The realification of a closed subgroup
of `GL m ℂ`, stable under the conjugate transpose and with finitely many connected components, is a
self-adjoint linear group as well (`Subgroup.isSelfAdjointLinearGroup_map_realify`). This file
applies these two criteria to the classical groups:

* `GL m ℝ` (`Subgroup.isSelfAdjointLinearGroup_top`), and `GL m ℂ`, embedded in the real matrices
  of twice the size by `Matrix.GeneralLinearGroup.realify`
  (`Subgroup.isSelfAdjointLinearGroup_range_realify`);
* `SL m ℝ`, as the range of `Matrix.SpecialLinearGroup.toGL`
  (`Subgroup.isSelfAdjointLinearGroup_range_toGL`), whose Lie algebra consists of the matrices of
  trace zero (`Subgroup.mem_linearLieAlgebra_range_toGL_iff`);
* the group `{g | gᵀ A g = A}` for `A * A = 1` (`Subgroup.isSelfAdjointLinearGroup_unitaryGroupOf`),
  and in particular `O(p, q)`, for `A = diag(1, …, 1, -1, …, -1)`;
* `Sp(2n, ℝ)`, as the subgroup `TauCeti.GLSymplecticFin n ℝ` of `GL (Fin (n + n)) ℝ`
  (`Subgroup.isSelfAdjointLinearGroup_GLSymplecticFin`);
* `U(p, q)` and `SU(p, q)`, embedded in the real matrices of twice the size by
  `Matrix.GeneralLinearGroup.realify`
  (`Subgroup.isSelfAdjointLinearGroup_map_realify_unitaryGroupOf`,
  `Subgroup.isSelfAdjointLinearGroup_map_realify_indefiniteUnitaryGroup_inf_ker_det`).

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, 2002, Ch. VII §2.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup TauCeti

open TauCeti.Matrix (indefiniteUnitaryGroup)

open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

variable {m : Type*} [Fintype m] [DecidableEq m]

namespace Subgroup

/-! ### Subgroups cut out by polynomial equations -/

/-- A transpose-stable subgroup of `GL m ℝ` cut out by polynomial equations in the matrix entries
is a self-adjoint linear group. The family of equations may be infinite. -/
theorem IsSelfAdjointLinearGroup.of_forall_eval_eq_zero {G : Subgroup (GL m ℝ)} {ι : Type*}
    (p : ι → MvPolynomial (m × m) ℝ)
    (h : ∀ g : GL m ℝ, g ∈ G ↔
      ∀ i, MvPolynomial.eval (fun x ↦ (g : Matrix m m ℝ) x.1 x.2) (p i) = 0)
    (hstar : ∀ g ∈ G, star g ∈ G) : G.IsSelfAdjointLinearGroup :=
  ⟨isClosed_of_forall_eval_eq_zero p h, hstar,
    finite_connectedComponents_of_forall_eval_eq_zero p h⟩

/-! ### The general and special linear groups -/

variable (m) in
/-- `GL m ℝ` is a self-adjoint linear group. -/
theorem isSelfAdjointLinearGroup_top : (⊤ : Subgroup (GL m ℝ)).IsSelfAdjointLinearGroup :=
  .of_forall_eval_eq_zero (ι := Empty) Empty.elim (by simp) fun _ _ ↦ mem_top _

/-- The realification of a closed subgroup of `GL m 𝕜`, for `𝕜 = ℝ` or `ℂ`, which is stable under
the conjugate transpose and has finitely many connected components, is a self-adjoint linear
group. -/
theorem isSelfAdjointLinearGroup_map_realify {𝕜 : Type*} [RCLike 𝕜] {G : Subgroup (GL m 𝕜)}
    (hG : IsClosed (G : Set (GL m 𝕜))) (hstar : ∀ g ∈ G, star g ∈ G)
    (hfin : Finite (ConnectedComponents G)) :
    (G.map (realify m 𝕜)).IsSelfAdjointLinearGroup where
  isClosed := by
    rw [coe_map]
    exact (isClosedEmbedding_realify m 𝕜).isClosedMap _ hG
  star_mem := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨star g, hstar g hg, Units.ext (by simp [coe_realify, realify_star])⟩
  finite_connectedComponents :=
    have hc : Continuous ((realify m 𝕜).subgroupMap G) :=
      ((isClosedEmbedding_realify m 𝕜).continuous.comp continuous_subtypeVal).subtype_mk _
    hc.finite_connectedComponents_of_surjective ((realify m 𝕜).subgroupMap_surjective G)

variable (m) in
/-- The realification of `GL m 𝕜`, for `𝕜 = ℝ` or `ℂ`, is a self-adjoint linear group. -/
theorem isSelfAdjointLinearGroup_range_realify (𝕜 : Type*) [RCLike 𝕜] :
    (realify m 𝕜).range.IsSelfAdjointLinearGroup := by
  rw [MonoidHom.range_eq_map]
  exact isSelfAdjointLinearGroup_map_realify isClosed_univ (fun _ _ ↦ mem_top _)
    (topContinuousMulEquiv.symm.continuous.finite_connectedComponents_of_surjective
      topContinuousMulEquiv.symm.surjective)

variable (m) in
/-- `SL m ℝ`, the range of `Matrix.SpecialLinearGroup.toGL`, is a self-adjoint linear group. -/
theorem isSelfAdjointLinearGroup_range_toGL :
    (SpecialLinearGroup.toGL (n := m) (R := ℝ)).range.IsSelfAdjointLinearGroup := by
  have hmem (g : GL m ℝ) : g ∈ (SpecialLinearGroup.toGL (n := m) (R := ℝ)).range ↔
      (g : Matrix m m ℝ).det = 1 := by
    rw [SpecialLinearGroup.range_toGL_eq_ker_det, MonoidHom.mem_ker, Units.ext_iff, val_det_apply,
      Units.val_one]
  refine .of_forall_eval_eq_zero (ι := Unit) (fun _ ↦ (mvPolynomialX m m ℝ).det - 1)
    (fun g ↦ ?_) fun g hg ↦ ?_
  · have h : (Matrix.of fun i j ↦ (g : Matrix m m ℝ) i j) = g := Matrix.ext fun _ _ ↦ rfl
    simp only [hmem, map_sub, eval_det_mvPolynomialX, h, map_one, sub_eq_zero, forall_const]
  · rw [hmem] at hg ⊢
    rw [Units.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      det_transpose, hg]

/-- The Lie algebra of `SL m ℝ` consists of the matrices of trace zero. -/
@[simp]
theorem mem_linearLieAlgebra_range_toGL_iff {X : Matrix m m ℝ} :
    X ∈ (SpecialLinearGroup.toGL (n := m) (R := ℝ)).range.linearLieAlgebra ↔ X.trace = 0 := by
  rw [← LieAlgebra.SpecialLinear.mem_sl_iff, ← forall_det_exp_smul_eq_one_iff_mem_sl,
    mem_linearLieAlgebra_iff]
  simp only [SpecialLinearGroup.range_toGL_eq_ker_det, MonoidHom.mem_ker, Units.ext_iff,
    val_det_apply, expUnit_coe, Units.val_one]

/-! ### Orthogonal groups of bilinear forms and symplectic groups -/

/-- For `A * A = 1`, the group `{g | gᵀ A g = A}` is a self-adjoint linear group. -/
theorem isSelfAdjointLinearGroup_unitaryGroupOf {A : Matrix m m ℝ} (hA : A * A = 1) :
    (unitaryGroupOf A).IsSelfAdjointLinearGroup :=
  ⟨isClosed_unitaryGroupOf A, fun _ ↦ (star_mem_unitaryGroupOf_iff_of_mul_self_eq_one hA).2,
    finite_connectedComponents_unitaryGroupOf A⟩

/-- `O(p, q)`, the group of the `g` with `gᵀ J g = J` for `J = diag(1, …, 1, -1, …, -1)`, is a
self-adjoint linear group. -/
theorem isSelfAdjointLinearGroup_indefiniteUnitaryGroup (p q : Type*) [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] :
    (indefiniteUnitaryGroup p q ℝ).IsSelfAdjointLinearGroup :=
  isSelfAdjointLinearGroup_unitaryGroupOf
    LieAlgebra.Orthogonal.indefiniteDiagonal_mul_indefiniteDiagonal

/-- `Sp(2n, ℝ)`, in the coordinates `Fin (n + n)`, is a self-adjoint linear group. -/
theorem isSelfAdjointLinearGroup_GLSymplecticFin (n : ℕ) :
    (GLSymplecticFin n ℝ).IsSelfAdjointLinearGroup :=
  ⟨isClosed_GLSymplecticFin ℝ n, fun _ ↦ star_mem_GLSymplecticFin, inferInstance⟩

/-! ### Realified unitary groups -/

/-- For a complex matrix `A` with `A * A = 1`, the group `{g | gᴴ A g = A}`, embedded in the
real matrices of twice the size, is a self-adjoint linear group. -/
theorem isSelfAdjointLinearGroup_map_realify_unitaryGroupOf {A : Matrix m m ℂ} (hA : A * A = 1) :
    ((unitaryGroupOf A).map (realify m ℂ)).IsSelfAdjointLinearGroup := by
  have hmem (g : GL (m ⊕ m) ℝ) : g ∈ (unitaryGroupOf A).map (realify m ℂ) ↔
      Commute (J m ℝ) (g : Matrix (m ⊕ m) (m ⊕ m) ℝ) ∧ g ∈ unitaryGroupOf A.realify := by
    rw [← mem_range_realify_iff]
    have key (B : GL m ℂ) : B ∈ unitaryGroupOf A ↔ realify m ℂ B ∈ unitaryGroupOf A.realify := by
      rw [mem_unitaryGroupOf_iff, mem_unitaryGroupOf_iff, coe_realify, ← Matrix.realify_star,
        ← Matrix.realify_mul, ← Matrix.realify_mul, Matrix.realify_injective.eq_iff]
    constructor
    · rintro ⟨B, hB, rfl⟩
      exact ⟨⟨B, rfl⟩, (key B).1 hB⟩
    · rintro ⟨⟨B, rfl⟩, hB⟩
      exact ⟨B, (key B).2 hB, rfl⟩
  let P : (m ⊕ m) × (m ⊕ m) → MvPolynomial ((m ⊕ m) × (m ⊕ m)) ℝ := fun x ↦
    ∑ k, MvPolynomial.C (J m ℝ x.1 k) * MvPolynomial.X (k, x.2) -
      ∑ k, MvPolynomial.X (x.1, k) * MvPolynomial.C (J m ℝ k x.2)
  have hP (g : Matrix (m ⊕ m) (m ⊕ m) ℝ) (x) :
      MvPolynomial.eval (fun x ↦ g x.1 x.2) (P x) = (J m ℝ * g - g * J m ℝ) x.1 x.2 := by
    simp only [P, Matrix.sub_apply, Matrix.mul_apply, map_sub, map_sum, map_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_X]
  obtain ⟨Q, hQ⟩ := exists_mvPolynomial_forall_mem_unitaryGroupOf_iff A.realify
  refine .of_forall_eval_eq_zero (Sum.elim P Q) (fun g ↦ ?_) ?_
  · rw [hmem, hQ, Sum.forall]
    refine and_congr ?_ Iff.rfl
    simp only [Sum.elim_inl, hP, Prod.forall]
    rw [commute_iff_eq, ← sub_eq_zero, ← Matrix.ext_iff]
    simp only [Matrix.zero_apply]
  · rintro _ ⟨B, hB, rfl⟩
    exact ⟨star B, (star_mem_unitaryGroupOf_iff_of_mul_self_eq_one hA).2 hB,
      Units.ext (by simp [Matrix.realify_star])⟩

/-- The special unitary group `SU(p, q)`. -/
local notation "SU(" p ", " q ")" =>
  indefiniteUnitaryGroup p q ℂ ⊓ MonoidHom.ker (GeneralLinearGroup.det : GL (p ⊕ q) ℂ →* ℂˣ)

/-- `SU(p, q)`, the group of elements of `U(p, q)` of determinant `1`, embedded in the real
matrices of twice the size, is a self-adjoint linear group. -/
theorem isSelfAdjointLinearGroup_map_realify_indefiniteUnitaryGroup_inf_ker_det (p q : Type*)
    [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] :
    ((SU(p, q)).map
      (realify (p ⊕ q) ℂ)).IsSelfAdjointLinearGroup := by
  have he := isClosedEmbedding_realify (p ⊕ q) ℂ
  have hU := isSelfAdjointLinearGroup_map_realify_unitaryGroupOf (A :=
    LieAlgebra.Orthogonal.indefiniteDiagonal p q ℂ)
    LieAlgebra.Orthogonal.indefiniteDiagonal_mul_indefiniteDiagonal
  refine isSelfAdjointLinearGroup_map_realify ((isClosed_unitaryGroupOf _).inter
    (isClosed_singleton.preimage GeneralLinearGroup.continuous_det)) (fun B hB ↦ ?_) ?_
  · refine ⟨(star_mem_unitaryGroupOf_iff_of_mul_self_eq_one
      LieAlgebra.Orthogonal.indefiniteDiagonal_mul_indefiniteDiagonal).2 hB.1, ?_⟩
    have h := congrArg Units.val (MonoidHom.mem_ker.1 hB.2)
    refine MonoidHom.mem_ker.2 (Units.ext ?_)
    rw [val_det_apply, Units.val_one] at h ⊢
    rw [Units.coe_star, star_eq_conjTranspose, det_conjTranspose, h, star_one]
  · have := hU.finite_connectedComponents
    have hinv : Continuous ((indefiniteUnitaryGroup p q ℂ).equivMapOfInjective _
        he.injective).symm := by
      refine continuous_induced_rng.2 (he.isEmbedding.continuous_iff.2 ?_)
      convert continuous_subtypeVal using 1
      ext1 g
      rw [Function.comp_apply, Function.comp_apply,
        ← coe_equivMapOfInjective_apply _ _ he.injective, MulEquiv.apply_symm_apply]
    have := hinv.finite_connectedComponents_of_surjective (MulEquiv.surjective _)
    exact
      TauCeti.Matrix.finite_connectedComponents_indefiniteUnitaryGroup_inf_ker_det_of_finite this

end Subgroup
