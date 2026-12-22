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
(`Subgroup.IsSelfAdjointLinearGroup.of_forall_eval_eq_zero`). This file applies this criterion to
the classical groups:

* `GL m ℝ` (`Subgroup.isSelfAdjointLinearGroup_top`);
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
  · have h : MvPolynomial.eval (fun x : m × m ↦ (g : Matrix m m ℝ) x.1 x.2)
        (mvPolynomialX m m ℝ).det = (g : Matrix m m ℝ).det := by
      rw [RingHom.map_det]
      exact congrArg Matrix.det (mvPolynomialX_mapMatrix_eval (g : Matrix m m ℝ))
    simp only [hmem, map_sub, h, map_one, sub_eq_zero, forall_const]
  · rw [hmem] at hg ⊢
    rw [Units.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      det_transpose, hg]

/-- The Lie algebra of `SL m ℝ` consists of the matrices of trace zero. -/
theorem mem_linearLieAlgebra_range_toGL_iff {X : Matrix m m ℝ} :
    X ∈ (SpecialLinearGroup.toGL (n := m) (R := ℝ)).range.linearLieAlgebra ↔ X.trace = 0 := by
  rw [← LieAlgebra.SpecialLinear.mem_sl_iff, ← forall_det_exp_smul_eq_one_iff_mem_sl,
    mem_linearLieAlgebra_iff]
  simp only [SpecialLinearGroup.range_toGL_eq_ker_det, MonoidHom.mem_ker, Units.ext_iff,
    val_det_apply, expUnit_coe, Units.val_one]

/-! ### Orthogonal groups of bilinear forms and symplectic groups -/

/-- The entries of `gᵀ A g - A`, as polynomials in the entries of `g`. -/
private def formPolynomial (A : Matrix m m ℝ) (x : m × m) : MvPolynomial (m × m) ℝ :=
  ∑ l, (∑ k, MvPolynomial.X (k, x.1) * MvPolynomial.C (A k l)) * MvPolynomial.X (l, x.2) -
    MvPolynomial.C (A x.1 x.2)

omit [DecidableEq m] in
private theorem eval_formPolynomial (A g : Matrix m m ℝ) (x : m × m) :
    MvPolynomial.eval (fun x ↦ g x.1 x.2) (formPolynomial A x) = (gᵀ * A * g - A) x.1 x.2 := by
  simp [formPolynomial, Matrix.mul_apply]

private theorem mem_unitaryGroupOf_iff_eval (A : Matrix m m ℝ) (g : GL m ℝ) :
    g ∈ unitaryGroupOf A ↔
      ∀ x, MvPolynomial.eval (fun x ↦ (g : Matrix m m ℝ) x.1 x.2) (formPolynomial A x) = 0 := by
  simp only [eval_formPolynomial, mem_unitaryGroupOf_iff, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, Prod.forall]
  rw [← sub_eq_zero, ← Matrix.ext_iff]
  simp only [Matrix.zero_apply]

/-- The group `{g | gᵀ A g = A}` of isometries of a real bilinear form has finitely many connected
components. -/
theorem finite_connectedComponents_unitaryGroupOf (A : Matrix m m ℝ) :
    Finite (ConnectedComponents (unitaryGroupOf A)) :=
  finite_connectedComponents_of_forall_eval_eq_zero _ (mem_unitaryGroupOf_iff_eval A)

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
  refine .of_forall_eval_eq_zero (Sum.elim P (formPolynomial A.realify)) (fun g ↦ ?_) ?_
  · rw [hmem, mem_unitaryGroupOf_iff_eval, Sum.forall]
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
  refine ⟨?_, ?_, ?_⟩
  · rw [coe_map]
    refine he.isClosedMap _ ((isClosed_unitaryGroupOf _).inter ?_)
    exact isClosed_singleton.preimage GeneralLinearGroup.continuous_det
  · rintro _ ⟨B, hB, rfl⟩
    refine ⟨star B, ⟨(star_mem_unitaryGroupOf_iff_of_mul_self_eq_one
      LieAlgebra.Orthogonal.indefiniteDiagonal_mul_indefiniteDiagonal).2 hB.1, ?_⟩,
      Units.ext (by simp [Matrix.realify_star])⟩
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
    have := TauCeti.Matrix.finite_connectedComponents_indefiniteUnitaryGroup_inf_ker_det this
    have hc : Continuous ((SU(p, q)).equivMapOfInjective _
        he.injective) := (he.continuous.comp continuous_subtypeVal).subtype_mk _
    exact hc.finite_connectedComponents_of_surjective (MulEquiv.surjective _)

end Subgroup
