/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.Geometry.Lie.RealReductive.Basic
public import TauCeti.Geometry.Lie.SpecialLinear.Basic
public import TauCeti.Geometry.Lie.Subgroup.SpecialLinear
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Matrix.GeneralLinearGroup.Components
import TauCeti.Geometry.Lie.Exponential.Classification
import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialLinear
import TauCeti.Geometry.Lie.Exponential.OneParameter
import TauCeti.Geometry.Lie.Exponential.Units.Compatibility

/-!
# `SL(n, ℝ)` as a real reductive group

The group `SL(n, ℝ)` is real reductive, for any Lie group structure on the topological group
(`TauCeti.Lie.isRealReductive_specialLinearGroup`). For the datum
`TauCeti.Lie.CartanInvolution.specialLinear`, given by the inclusion of `SL(n, ℝ)` into `GL(n, ℝ)`,
the Cartan involution is `θ g = (gᵀ)⁻¹`, the differential of the inclusion is an isomorphism from
the Lie algebra of `SL(n, ℝ)` to the trace-zero matrices
(`TauCeti.Lie.specialLinearLieEquiv`), and `𝔨` and `𝔭` are the skew-symmetric and symmetric
trace-zero matrices.

The group `SL(n, ℝ)` is path connected, being a retract of `GL⁺(n, ℝ)` by
`g ↦ (det g)^(-1/n) • g` (`Matrix.SpecialLinearGroup.pathConnectedSpace_real`).

## Main definitions

* `TauCeti.FiniteCartanMatrixModel.specialLinear`: the matrix model of `SL(n, ℝ)` in `GL(n, ℝ)`.
* `TauCeti.Lie.CartanInvolution.specialLinear`: the Cartan involution datum of `SL(n, ℝ)`.
* `TauCeti.Lie.specialLinearLieEquiv`: the Lie algebra of `SL(n, ℝ)` is `𝔰𝔩(n, ℝ)`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI.
-/

public noncomputable section

open Matrix
open scoped ContDiff Manifold

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Matrix.SpecialLinearGroup

/-- **`SL(n, ℝ)` is path connected**: it is a retract of `GL⁺(n, ℝ)`. -/
theorem pathConnectedSpace_real (n : ℕ) : PathConnectedSpace (SpecialLinearGroup (Fin n) ℝ) := by
  let c : GLPos (Fin n) ℝ → ℝ := fun g ↦
    ((g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det ^ (-(n : ℝ)⁻¹)
  have hpos (g : GLPos (Fin n) ℝ) :
      0 < ((g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det := g.property
  let r : GLPos (Fin n) ℝ → SpecialLinearGroup (Fin n) ℝ := fun g ↦
    ⟨c g • ((g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ), by
      rcases n.eq_zero_or_pos with rfl | hn
      · simp
      · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        rw [det_smul, Fintype.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul (hpos g).le,
          neg_mul, inv_mul_cancel₀ hn', Real.rpow_neg_one, inv_mul_cancel₀ (hpos g).ne']⟩
  have hdet : Continuous fun g : GLPos (Fin n) ℝ ↦
      ((g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) :=
    Units.continuous_val.comp continuous_subtypeVal
  have hr : Continuous r := by
    have hc : Continuous c := hdet.matrix_det.rpow_const fun g ↦ .inl (hpos g).ne'
    exact (hc.smul hdet).subtype_mk _
  refine Function.Surjective.pathConnectedSpace (f := r) (fun g ↦ ⟨⟨toGL g, ?_⟩, ?_⟩) hr
  · simp [GLPos]
  · exact Subtype.ext (by simp [r, c])

end Matrix.SpecialLinearGroup

namespace TauCeti

open Matrix.SpecialLinearGroup

/-- **The matrix model of `SL(n, ℝ)`** given by its inclusion into `GL(n, ℝ)`. It is reducible so
that `(specialLinear n).N` is `n` for instance search and coercions. -/
@[expose, reducible]
def FiniteCartanMatrixModel.specialLinear (n : ℕ) :
    FiniteCartanMatrixModel (SpecialLinearGroup (Fin n) ℝ) :=
  have := SpecialLinearGroup.pathConnectedSpace_real n
  let e := ContinuousMonoidHom.equivRangeOfIsEmbedding
    ⟨(SpecialLinearGroup.toGL : SpecialLinearGroup (Fin n) ℝ →* GL (Fin n) ℝ), continuous_toGL⟩
    isEmbedding_toGL
  ofContinuousMulEquiv e Lie.isClosed_range_toGL
    (by
      rintro _ ⟨g, rfl⟩
      exact ⟨g.transpose, Units.ext (by simp [star_eq_conjTranspose])⟩)
    (Finite.of_surjective _ <| e.continuous.connectedComponentsMap_surjective e.surjective)

/-- The covering homomorphism of the model of `SL(n, ℝ)` is the inclusion into `GL(n, ℝ)`. -/
theorem FiniteCartanMatrixModel.coe_specialLinear_π (n : ℕ) (g : SpecialLinearGroup (Fin n) ℝ) :
    ((specialLinear n).π g : GL (Fin n) ℝ) = SpecialLinearGroup.toGL g :=
  congrArg Subtype.val (ContinuousMonoidHom.equivRangeOfIsEmbedding_apply _ _ g)

namespace Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {HE : Type*} [TopologicalSpace HE] (I : ModelWithCorners ℝ E HE) (n : ℕ)
  [ChartedSpace HE (SpecialLinearGroup (Fin n) ℝ)] [LieGroup I ∞ (SpecialLinearGroup (Fin n) ℝ)]

namespace CartanInvolution

/-- The Cartan involution datum of `SL(n, ℝ)`, with `θ g = (gᵀ)⁻¹`, for any Lie group structure on
it. -/
def specialLinear : CartanInvolution I (SpecialLinearGroup (Fin n) ℝ) :=
  ofModel I (FiniteCartanMatrixModel.specialLinear n)

/-- The Cartan involution of `SL(n, ℝ)` is the transpose-inverse. -/
@[simp]
theorem specialLinear_θ_apply (g : SpecialLinearGroup (Fin n) ℝ) :
    (specialLinear I n).θ g = g.transpose⁻¹ := by
  refine toGL_injective ?_
  rw [specialLinear, ofModel_θ_apply, ← FiniteCartanMatrixModel.coe_specialLinear_π,
    (FiniteCartanMatrixModel.specialLinear n).map_cartanInvolution,
    Subgroup.coe_restrictStarInv_apply, FiniteCartanMatrixModel.coe_specialLinear_π, map_inv]
  exact congrArg _ (Units.ext (by simp [star_eq_conjTranspose]))

/-- The fixed subgroup of the Cartan involution of `SL(n, ℝ)` is `SO(n)`: it consists of the
matrices of determinant one which are orthogonal. -/
theorem mem_fixedSubgroup_specialLinear {g : SpecialLinearGroup (Fin n) ℝ} :
    g ∈ (specialLinear I n).fixedSubgroup ↔
      (g : Matrix (Fin n) (Fin n) ℝ) ∈ orthogonalGroup (Fin n) ℝ := by
  rw [mem_fixedSubgroup, specialLinear_θ_apply, inv_eq_iff_mul_eq_one, mem_orthogonalGroup_iff',
    SpecialLinearGroup.ext_iff, ← Matrix.ext_iff]
  simp

end CartanInvolution

/-- **`SL(n, ℝ)` is real reductive**, for any Lie group structure on it. -/
theorem isRealReductive_specialLinearGroup :
    IsRealReductive I (SpecialLinearGroup (Fin n) ℝ) :=
  isRealReductive_iff_nonempty_cartanInvolution.2 ⟨.specialLinear I n⟩

section LieAlgebra

open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal
attribute [local instance] ContMDiffMul.boundarylessManifold

variable [FiniteDimensional ℝ E]

/-- The differential of the inclusion of `SL(n, ℝ)` into `GL(n, ℝ)` has the trace-zero matrices as
its range. -/
private theorem range_lieHom_specialLinear :
    ((FiniteCartanMatrixModel.specialLinear n).lieHom I).range =
      LieAlgebra.SpecialLinear.sl (Fin n) ℝ := by
  have := I.t2Space_of_lieGroup (G := SpecialLinearGroup (Fin n) ℝ) ∞
  ext A
  rw [LieHom.mem_range, ← Matrix.forall_det_exp_smul_eq_one_iff_mem_sl]
  constructor
  · rintro ⟨X, rfl⟩ t
    rw [FiniteCartanMatrixModel.exp_smul_lieHom, FiniteCartanMatrixModel.coe_specialLinear_π]
    exact (lieExp (t • X)).det_coe
  · intro hA
    let φ : Multiplicative ℝ →ₜ* SpecialLinearGroup (Fin n) ℝ :=
      { toFun t := ⟨NormedSpace.exp (t.toAdd • A), hA _⟩
        map_one' := Subtype.ext (by simp)
        map_mul' s t := Subtype.ext <| (congrArg NormedSpace.exp (add_smul _ _ A)).trans <|
          NormedSpace.exp_add_of_commute (((Commute.refl A).smul_left _).smul_right _)
        continuous_toFun := (NormedSpace.exp_continuous.comp
          (continuous_toAdd.smul continuous_const)).subtype_mk _ }
    obtain ⟨X, hX, -⟩ := existsUnique_eq_oneParameterSubgroup (I := I) φ
    refine ⟨X, eq_of_forall_exp_smul_eq fun t ↦ ?_⟩
    rw [FiniteCartanMatrixModel.exp_smul_lieHom, FiniteCartanMatrixModel.coe_specialLinear_π,
      ← oneParameterSubgroup_apply, ← hX]
    -- the coercion of `φ (ofAdd t)` to matrices is `exp (t • A)` by definition of `φ`
    rfl

/-- **The Lie algebra of `SL(n, ℝ)` is `𝔰𝔩(n, ℝ)`**, for any Lie group structure on `SL(n, ℝ)`: the
isomorphism is the differential of the inclusion into `GL(n, ℝ)`, and is determined by
`TauCeti.Lie.exp_specialLinearLieEquiv`. For the native Lie group structure it is
`Matrix.SpecialLinearGroup.realLieAlgebraLieEquiv`, by
`TauCeti.Lie.specialLinearLieEquiv_eq_realLieAlgebraLieEquiv`. -/
def specialLinearLieEquiv : LeftInvariantDerivation I (SpecialLinearGroup (Fin n) ℝ) ≃ₗ⁅ℝ⁆
    LieAlgebra.SpecialLinear.sl (Fin n) ℝ :=
  (LieEquiv.ofInjective ((FiniteCartanMatrixModel.specialLinear n).lieHom I)
    (FiniteCartanMatrixModel.specialLinear n).lieHom_injective).trans
      (LieEquiv.ofEq _ _ (congrArg _ (range_lieHom_specialLinear I n)))

private theorem coe_specialLinearLieEquiv
    (X : LeftInvariantDerivation I (SpecialLinearGroup (Fin n) ℝ)) :
    (specialLinearLieEquiv I n X : Matrix (Fin n) (Fin n) ℝ) =
      (FiniteCartanMatrixModel.specialLinear n).lieHom I X :=
  rfl

variable {n}

/-- The exponential of `SL(n, ℝ)` is the matrix exponential. -/
theorem exp_specialLinearLieEquiv
    (X : LeftInvariantDerivation I (SpecialLinearGroup (Fin n) ℝ)) :
    NormedSpace.exp (specialLinearLieEquiv I n X : Matrix (Fin n) (Fin n) ℝ) = lieExp X :=
  ((FiniteCartanMatrixModel.specialLinear n).exp_lieHom X).trans
    (congrArg Units.val (FiniteCartanMatrixModel.coe_specialLinear_π n (lieExp X)))

/-- The matrix of `exp X` in `SL(n, ℝ)`, for a trace-zero matrix `X`. -/
@[simp]
theorem coe_lieExp_specialLinearLieEquiv_symm
    (X : LieAlgebra.SpecialLinear.sl (Fin n) ℝ) :
    ((lieExp ((specialLinearLieEquiv I n).symm X) : SpecialLinearGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) =
      NormedSpace.exp (X : Matrix (Fin n) (Fin n) ℝ) := by
  rw [← exp_specialLinearLieEquiv, LieEquiv.apply_symm_apply]

namespace CartanInvolution

/-- For `SL(n, ℝ)`, `𝔭 = ker (dθ + 1)` consists of the symmetric trace-zero matrices. -/
theorem mem_cartanP_differential_specialLinear_iff
    {X : LeftInvariantDerivation I (SpecialLinearGroup (Fin n) ℝ)} :
    X ∈ (specialLinear I n).differential.cartanP ↔
      (specialLinearLieEquiv I n X : Matrix (Fin n) (Fin n) ℝ).IsSymm := by
  rw [mem_cartanP_differential_iff_isSelfAdjoint, specialLinear, ofModel_model,
    ← Matrix.isHermitian_iff_isSymm, ← Matrix.isHermitian_iff_isSelfAdjoint,
    coe_specialLinearLieEquiv]

/-- For `SL(n, ℝ)`, `dθ X = -Xᵀ`. -/
@[simp]
theorem coe_specialLinearLieEquiv_differential
    (X : LeftInvariantDerivation I (SpecialLinearGroup (Fin n) ℝ)) :
    (specialLinearLieEquiv I n ((specialLinear I n).differential X) :
      Matrix (Fin n) (Fin n) ℝ) = -(specialLinearLieEquiv I n X : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  rw [coe_specialLinearLieEquiv, coe_specialLinearLieEquiv, ← conjTranspose_eq_transpose_of_trivial]
  exact FiniteCartanMatrixModel.lieHom_lieEquiv (M := FiniteCartanMatrixModel.specialLinear n)
    (θ := (specialLinear I n).θ) (fun g ↦ by
      rw [specialLinear, ofModel_θ_apply, FiniteCartanMatrixModel.map_cartanInvolution]) X

/-- For `SL(n, ℝ)`, `𝔨 = ker (dθ - 1)` consists of the skew-symmetric matrices. -/
theorem mem_fixedSubalgebra_differential_specialLinear_iff
    {X : LeftInvariantDerivation I (SpecialLinearGroup (Fin n) ℝ)} :
    X ∈ (specialLinear I n).differential.toLieHom.fixedSubalgebra ↔
      (specialLinearLieEquiv I n X : Matrix (Fin n) (Fin n) ℝ)ᵀ =
        -(specialLinearLieEquiv I n X : Matrix (Fin n) (Fin n) ℝ) := by
  rw [LieHom.mem_fixedSubalgebra, LieEquiv.coe_toLieHom,
    ← EmbeddingLike.apply_eq_iff_eq (specialLinearLieEquiv I n), ← Subtype.val_inj,
    coe_specialLinearLieEquiv_differential, neg_eq_iff_eq_neg]

end CartanInvolution

end LieAlgebra

section Native

open scoped Matrix.Norms.Operator

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- For the native Lie group structure of `SL(n, ℝ)`, `TauCeti.Lie.specialLinearLieEquiv` is the
isomorphism `Matrix.SpecialLinearGroup.realLieAlgebraLieEquiv`. -/
theorem specialLinearLieEquiv_eq_realLieAlgebraLieEquiv :
    specialLinearLieEquiv 𝓘(ℝ, Model (Fin n) ℝ) n = realLieAlgebraLieEquiv (Fin n) := by
  have hexp (X) : NormedSpace.exp (realLieAlgebraLieEquiv (Fin n) X : Matrix (Fin n) (Fin n) ℝ) =
      lieExp X := by
    have h : toGLRealSmoothHom (Fin n) ℝ (lieExp X) = lieExp _ :=
      map_lieExp (toGLRealSmoothHom (Fin n) ℝ) X
    rw [toGLRealSmoothHom_apply, lieExp_eq_expUnit, ← unitsLieAlgebraLieEquiv_apply] at h
    rw [coe_realLieAlgebraLieEquiv_apply, ← expUnit_coe, ← h]
    rfl
  refine LieEquiv.ext fun X ↦ Subtype.ext (eq_of_forall_exp_smul_eq fun t ↦ ?_)
  have h₁ := exp_specialLinearLieEquiv 𝓘(ℝ, Model (Fin n) ℝ) (t • X)
  have h₂ := hexp (t • X)
  rw [map_smul] at h₁ h₂
  exact h₁.trans h₂.symm

end Native

end Lie

end TauCeti
