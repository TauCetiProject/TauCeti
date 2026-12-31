/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EuclideanLin
import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.ZpowInjective
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.Topology.Algebra.Star.Unitary

/-!
# The unitary group of Euclidean space in the general linear group

Over `𝕜 = ℝ` or `ℂ`, the matrix in the standard basis of a unitary operator on
`EuclideanSpace 𝕜 ι` is invertible. This gives an injective group homomorphism
`TauCeti.unitaryEuclideanToGL` from the unitary group of `EuclideanSpace 𝕜 ι` to `GL ι 𝕜`. It is a
closed embedding (`TauCeti.isClosedEmbedding_unitaryEuclideanToGL`), and its range is the group of
unitary matrices (`TauCeti.range_unitaryEuclideanToGL`).

Over `ℂ`, suppose that the diagonal unitary matrices act by unitary matrices, and through characters
in some basis. Then basis vectors with different characters are orthogonal
(`Matrix.GeneralLinearGroup.weight_eq_of_conjTranspose_mul_self_apply_ne_zero`).
-/

public section

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator

namespace TauCeti

variable {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

variable (ι 𝕜) in
/-- The inclusion of the unitary group of `EuclideanSpace 𝕜 ι` into `GL ι 𝕜`: the matrix of a
unitary operator in the standard basis. -/
def unitaryEuclideanToGL : unitary (EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) →* GL ι 𝕜 :=
  Unitary.toUnits.comp (matrixUnitaryContinuousMulEquivEuclidean ι 𝕜).symm.toMonoidHom

/-- The matrix of `unitaryEuclideanToGL ι 𝕜 u` is the matrix of `u` in the standard basis. -/
@[simp]
theorem coe_unitaryEuclideanToGL (u : unitary (EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι)) :
    (unitaryEuclideanToGL ι 𝕜 u : Matrix ι ι 𝕜) =
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜)).symm u := by
  rw [unitaryEuclideanToGL, MonoidHom.comp_apply, Unitary.val_toUnits_apply]
  exact coe_matrixUnitaryContinuousMulEquivEuclidean_symm u

/-- The matrix of a unitary operator acts on coordinate vectors as the operator. -/
theorem unitaryEuclideanToGL_mulVec
    (u : unitary (EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι)) (w : ι → 𝕜) :
    (unitaryEuclideanToGL ι 𝕜 u : Matrix ι ι 𝕜) *ᵥ w =
      ((u : EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) (WithLp.toLp 2 w)).ofLp := by
  rw [coe_unitaryEuclideanToGL, ← Matrix.ofLp_toEuclideanCLM, StarAlgEquiv.apply_symm_apply]

/-- A unitary operator is determined by its matrix. -/
theorem unitaryEuclideanToGL_injective : Function.Injective (unitaryEuclideanToGL ι 𝕜) :=
  Unitary.toUnits_injective.comp (matrixUnitaryContinuousMulEquivEuclidean ι 𝕜).symm.injective

/-- The matrix of a unitary operator depends continuously on the operator, as an invertible
matrix. -/
theorem continuous_unitaryEuclideanToGL : Continuous (unitaryEuclideanToGL ι 𝕜) :=
  Unitary.continuous_toUnits.comp (matrixUnitaryContinuousMulEquivEuclidean ι 𝕜).symm.continuous

/-- The inclusion of the unitary group of `EuclideanSpace 𝕜 ι` into `GL ι 𝕜` is a closed
embedding. -/
theorem isClosedEmbedding_unitaryEuclideanToGL :
    Topology.IsClosedEmbedding (unitaryEuclideanToGL ι 𝕜) := by
  have : CompactSpace (unitary (EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι)) :=
    (matrixUnitaryContinuousMulEquivEuclidean ι 𝕜).toHomeomorph.compactSpace
  exact continuous_unitaryEuclideanToGL.isClosedEmbedding unitaryEuclideanToGL_injective

/-- The matrices of the unitary operators on `EuclideanSpace 𝕜 ι` are the unitary matrices. -/
theorem range_unitaryEuclideanToGL :
    (unitaryEuclideanToGL ι 𝕜).range = unitarySubgroup (GL ι 𝕜) := by
  -- The inclusion of the unitary elements into the units is an isomorphism onto the unitary
  -- subgroup, followed by the inclusion of that subgroup.
  have h : (Unitary.toUnits : unitary (Matrix ι ι 𝕜) →* GL ι 𝕜) =
      (unitarySubgroup (GL ι 𝕜)).subtype.comp unitarySubgroupUnitsEquiv.symm.toMonoidHom :=
    MonoidHom.ext fun u ↦ (coe_unitarySubgroupUnitsEquiv_symm_apply u).symm
  rw [unitaryEuclideanToGL, MonoidHom.range_comp_of_surjective _ _
    (matrixUnitaryContinuousMulEquivEuclidean ι 𝕜).symm.surjective, h,
    MonoidHom.range_comp_of_surjective _ _ unitarySubgroupUnitsEquiv.symm.surjective,
    Subgroup.range_subtype]

end TauCeti

namespace Matrix.GeneralLinearGroup

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Suppose that the diagonal unitary matrices act by unitary matrices through the characters
`t ↦ ∏ j, t j ^ d i j` in the basis given by the columns of `R`. Then columns belonging to different
characters are orthogonal: if columns `i` and `j` are not orthogonal, then `d i = d j`. -/
theorem weight_eq_of_conjTranspose_mul_self_apply_ne_zero {R : GL κ ℂ} {d : κ → ι → ℤ}
    (hR : ∀ t : ι → ℂˣ, GeneralLinearGroup.diagonal t ∈ unitarySubgroup (GL ι ℂ) →
      R * GeneralLinearGroup.diagonal (fun i ↦ ∏ j, t j ^ d i j) * R⁻¹ ∈
        unitarySubgroup (GL κ ℂ))
    {i j : κ} (hij : (R.valᴴ * R.val) i j ≠ 0) : d i = d j := by
  funext k
  -- Test on the diagonal matrix with entry `u = exp I` in place `k` and `1` elsewhere.
  let u : ℂˣ := Units.mk0 (Complex.exp Complex.I) (Complex.exp_ne_zero _)
  have hu : star (u : ℂ) * u = 1 := by
    simp [u, ← Complex.exp_conj, ← Complex.exp_add]
  let t : ι → ℂˣ := Pi.mulSingle k u
  have htu (i) : ∏ j, t j ^ d i j = u ^ d i k := by
    rw [Finset.prod_eq_single k (fun j _ hj ↦ by simp [t, hj]) (by simp)]
    simp [t]
  have htU : GeneralLinearGroup.diagonal t ∈ unitarySubgroup (GL ι ℂ) := by
    rw [TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup, coe_diagonal_apply]
    refine diagonal_mem_unitary.2 (Pi.mem_unitary_iff.2 fun j ↦ ?_)
    rcases eq_or_ne j k with rfl | hj
    · simpa [t] using (Units.isUnit u).mem_unitary_of_star_mul_self hu
    · simp [t, hj]
  have h := congrFun (congrFun ((Units.conj_mem_unitarySubgroup_iff R _).1 (hR t htU)) i) j
  simp only [coe_diagonal_apply, star_eq_conjTranspose, diagonal_conjTranspose, mul_diagonal,
    diagonal_mul, htu] at h
  have h1 : star ((u : ℂ) ^ d i k) * (u : ℂ) ^ d j k = 1 := by
    refine mul_right_cancel₀ hij ?_
    rw [one_mul, mul_right_comm]
    simpa only [Pi.star_apply, Units.val_zpow_eq_zpow_val] using h
  have h2 : star ((u : ℂ) ^ d i k) * (u : ℂ) ^ d i k = 1 := by
    rw [star_zpow₀, ← mul_zpow, hu, _root_.one_zpow]
  exact Complex.exp_I_zpow_injective
    (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h2) (h2.trans h1.symm))

end Matrix.GeneralLinearGroup
