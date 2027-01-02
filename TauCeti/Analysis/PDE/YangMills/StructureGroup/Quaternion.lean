/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.ComplexMatrix
public import TauCeti.Analysis.PDE.YangMills.StructureGroup.Examples
import TauCeti.Algebra.Quaternion.Basic

/-!
# The Lie algebra of `SU(2)` as the imaginary quaternions

The matrices of quaternions,

`Φ(a + b i + c j + d k) = !![a + b I, c + d I; -c + d I, a - b I]`
(`Quaternion.toComplexMatrix`),

carry the imaginary quaternions onto the Lie algebra `𝔰𝔲(2)` of skew-Hermitian traceless matrices.
This file packages `q ↦ Φ(Im q)` as a continuous real-linear map from `ℍ` to the Lie algebra of the
structure group `SU(2)` with the trace form `⟨X, Y⟩ = -Re tr (X Y)`
(`TauCeti.CompactMatrixStructureGroup.specialUnitary`). It turns the commutator of quaternions into
the Lie bracket and twice the Euclidean inner product of imaginary parts into the trace form.

Connections for `SU(2)` on `ℝ⁴` are naturally written with quaternions, such as the BPST
instanton `Φ(Im(x* dx)) / (1 + |x|²)`, with `x*` the quaternion conjugate; this map reads them as
potentials with values in the Lie algebra of the structure group.

## Main definitions

* `TauCeti.YangMills.su2OfQuaternion`: the map `q ↦ Φ(Im q)`.

## Main results

* `TauCeti.YangMills.coe_su2OfQuaternion`: its matrix is `Φ(Im q)`.
* `TauCeti.YangMills.toMatrixLieAlgebra_su2OfQuaternion_i`,
  `TauCeti.YangMills.toMatrixLieAlgebra_su2OfQuaternion_j`,
  `TauCeti.YangMills.toMatrixLieAlgebra_su2OfQuaternion_k`: `Φ(i)`, `Φ(j)` and `Φ(k)` are the basis
  elements `su2K`, `su2I` and `su2J`.
* `TauCeti.YangMills.su2OfQuaternion_eq_zero_iff`: its kernel is the real quaternions.
* `TauCeti.YangMills.su2OfQuaternion_surjective`: every element of `𝔰𝔲(2)` is `Φ(Im q)` for some
  quaternion `q`.
* `TauCeti.YangMills.lie_su2OfQuaternion`: `[Φ(Im p), Φ(Im q)] = Φ(Im (p q - q p))`.
* `TauCeti.YangMills.inner_su2OfQuaternion`: `⟨Φ(Im p), Φ(Im q)⟩ = 2 ⟪Im p, Im q⟫`, and
  `TauCeti.YangMills.norm_su2OfQuaternion_sq`: `|Φ(Im q)|² = 2 |Im q|²`.

## References

* D. S. Freed and K. K. Uhlenbeck, *Instantons and Four-Manifolds*, Chapter 3.
-/

public section

noncomputable section

namespace TauCeti.YangMills

open Quaternion CompactMatrixStructureGroup
open scoped RealInnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The matrix of an imaginary quaternion lies in the Lie algebra `𝔰𝔲(2)`. -/
private theorem toComplexMatrix_im_mem_matrixLieAlgebra (q : ℍ[ℝ]) :
    toComplexMatrix q.im ∈ (specialUnitary (Fin 2)).group.matrixLieAlgebra := by
  rw [specialUnitary_group, ClosedSubgroup.mem_matrixLieAlgebra_specialUnitary_iff]
  refine ⟨?_, ?_⟩
  · rw [← Matrix.star_eq_conjTranspose, ← map_star, ← map_neg]
    congr 1
    ext <;> simp
  · rw [trace_toComplexMatrix, Quaternion.re_im]
    simp

/-- The element `Φ(Im q)` of the Lie algebra `𝔰𝔲(2)` attached to a quaternion `q`, where `Φ` is the
matrix of a quaternion (`Quaternion.toComplexMatrix`). The real part of `q` is discarded.

The labels of the basis `su2I`, `su2J`, `su2K` of `𝔰𝔲(2)` are shifted cyclically from those of the
quaternion units: `Φ(i) = su2K`, `Φ(j) = su2I` and `Φ(k) = su2J`. -/
def su2OfQuaternion : ℍ[ℝ] →L[ℝ] (specialUnitary (Fin 2)).NormedLieAlgebra :=
  LinearMap.toContinuousLinearMap
    { toFun q := ⟨⟨toComplexMatrix q.im, toComplexMatrix_im_mem_matrixLieAlgebra q⟩⟩
      map_add' p q := NormedLieAlgebra.ext <| Subtype.ext <| by
        simp [map_add]
      map_smul' c q := NormedLieAlgebra.ext <| Subtype.ext <| by
        simp [map_smul] }

/-- The matrix of `su2OfQuaternion q` is `Φ(Im q)`. -/
@[simp]
theorem coe_su2OfQuaternion (q : ℍ[ℝ]) :
    (su2OfQuaternion q : Matrix (Fin 2) (Fin 2) ℂ) = toComplexMatrix q.im :=
  (rfl)

/-- The quaternion unit `i` goes to the basis element `su2K = !![I, 0; 0, -I]` of `𝔰𝔲(2)`. -/
theorem toMatrixLieAlgebra_su2OfQuaternion_i :
    (su2OfQuaternion ⟨0, 1, 0, 0⟩).toMatrixLieAlgebra = su2K :=
  Subtype.ext <| by
    rw [coe_su2OfQuaternion, coe_su2K, toComplexMatrix_apply]
    simp

/-- The quaternion unit `j` goes to the basis element `su2I = !![0, 1; -1, 0]` of `𝔰𝔲(2)`. -/
theorem toMatrixLieAlgebra_su2OfQuaternion_j :
    (su2OfQuaternion ⟨0, 0, 1, 0⟩).toMatrixLieAlgebra = su2I :=
  Subtype.ext <| by
    rw [coe_su2OfQuaternion, coe_su2I, toComplexMatrix_apply]
    simp

/-- The quaternion unit `k` goes to the basis element `su2J = !![0, I; I, 0]` of `𝔰𝔲(2)`. -/
theorem toMatrixLieAlgebra_su2OfQuaternion_k :
    (su2OfQuaternion ⟨0, 0, 0, 1⟩).toMatrixLieAlgebra = su2J :=
  Subtype.ext <| by
    rw [coe_su2OfQuaternion, coe_su2J, toComplexMatrix_apply]
    simp

/-- `su2OfQuaternion` is determined by the imaginary part. -/
@[simp]
theorem su2OfQuaternion_im (q : ℍ[ℝ]) : su2OfQuaternion q.im = su2OfQuaternion q :=
  NormedLieAlgebra.coe_injective _ <| by simp

/-- `su2OfQuaternion` vanishes on real quaternions. -/
@[simp]
theorem su2OfQuaternion_coe (r : ℝ) : su2OfQuaternion (r : ℍ[ℝ]) = 0 :=
  NormedLieAlgebra.coe_injective _ <| by simp

/-- The kernel of `su2OfQuaternion` is the real quaternions. -/
theorem su2OfQuaternion_eq_zero_iff {q : ℍ[ℝ]} : su2OfQuaternion q = 0 ↔ q.im = 0 := by
  refine ⟨fun h => toComplexMatrix_injective ?_, fun h => ?_⟩
  · rw [← coe_su2OfQuaternion, h, map_zero, NormedLieAlgebra.toMatrixLieAlgebra_zero,
      ZeroMemClass.coe_zero]
  · rw [← su2OfQuaternion_im, h, map_zero]

/-- **Every element of `𝔰𝔲(2)` is `Φ(Im q)` for some quaternion `q`.** By `su2OfQuaternion_im` and
`su2OfQuaternion_eq_zero_iff`, there is exactly one such `q` with real part `0`. -/
theorem su2OfQuaternion_surjective : Function.Surjective su2OfQuaternion := by
  rintro ⟨M, hM⟩
  obtain ⟨hskew, htr⟩ : M.conjTranspose = -M ∧ M.trace = 0 := by
    rwa [specialUnitary_group, ClosedSubgroup.mem_matrixLieAlgebra_specialUnitary_iff] at hM
  rw [Matrix.trace_fin_two] at htr
  have h₀₀ := congr_fun₂ hskew 0 0
  have h₀₁ := congr_fun₂ hskew 1 0
  rw [Matrix.conjTranspose_apply, Matrix.neg_apply] at h₀₀ h₀₁
  obtain ⟨q, hq⟩ := mem_range_toComplexMatrix_iff.mpr
    ⟨by rw [h₀₀]; exact eq_neg_of_add_eq_zero_right htr, by rw [h₀₁, neg_neg]⟩
  have hre : q.re = 0 := by
    have h := trace_toComplexMatrix q
    rw [hq, Matrix.trace_fin_two, htr] at h
    simpa using h.symm
  refine ⟨q, NormedLieAlgebra.coe_injective _ ?_⟩
  dsimp only
  rw [coe_su2OfQuaternion, ← hq]
  congr 1
  ext <;> simp [hre]

/-- **`su2OfQuaternion` turns commutators into brackets**:
`[Φ(Im p), Φ(Im q)] = Φ(Im (p q - q p))`. -/
theorem lie_su2OfQuaternion (p q : ℍ[ℝ]) :
    ⁅su2OfQuaternion p, su2OfQuaternion q⁆ = su2OfQuaternion (p * q - q * p) := by
  refine NormedLieAlgebra.coe_injective _ ?_
  dsimp only
  rw [coe_su2OfQuaternion (p * q - q * p), im_mul_sub_mul, map_sub, map_mul, map_mul,
    NormedLieAlgebra.toMatrixLieAlgebra_bracket, LieSubalgebra.coe_bracket,
    LieRing.of_associative_ring_bracket]
  simp only [coe_su2OfQuaternion]

/-- **`su2OfQuaternion` carries twice the Euclidean inner product of imaginary parts to the trace
form**: `⟨Φ(Im p), Φ(Im q)⟩ = -Re tr (Φ(Im p) Φ(Im q)) = 2 ⟪Im p, Im q⟫`. -/
theorem inner_su2OfQuaternion (p q : ℍ[ℝ]) :
    ⟪su2OfQuaternion p, su2OfQuaternion q⟫ = 2 * ⟪p.im, q.im⟫ := by
  rw [real_inner_eq_innerForm, specialUnitary_innerForm]
  -- `matrixTraceForm_apply` cannot be a rewrite: the arguments are elements of
  -- `(specialUnitary (Fin 2)).group.matrixLieAlgebra`, which is the Lie algebra of
  -- `ClosedSubgroup.specialUnitary (Fin 2) ℂ` only after unfolding `specialUnitary`
  -- (`specialUnitary_group`).
  refine (ClosedSubgroup.matrixTraceForm_apply _ _).trans ?_
  rw [coe_su2OfQuaternion, coe_su2OfQuaternion, ← map_mul, trace_toComplexMatrix, inner_def,
    star_im, mul_neg, re_neg]
  simp
  ring

/-- The squared norm of `Φ(Im q)` for the trace form is `2 |Im q|²`. -/
theorem norm_su2OfQuaternion_sq (q : ℍ[ℝ]) :
    ‖su2OfQuaternion q‖ ^ 2 = 2 * ‖q.im‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_su2OfQuaternion, real_inner_self_eq_norm_sq]

end TauCeti.YangMills
