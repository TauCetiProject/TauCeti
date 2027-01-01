/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.Unitary.Special
import Mathlib.Analysis.Quaternion
import TauCeti.Algebra.Quaternion.ComplexGL
import TauCeti.Geometry.Manifold.VectorBundle.Section.Nonvanishing.LinearCocycle
import TauCeti.RepresentationTheory.SU2.Adjoint

/-!
# `SU(2)`-valued cochains on a manifold of dimension at most three

Since `SU(2)` is the unit sphere of the four-dimensional space of quaternions, principal
`SU(2)`-bundles over a compact manifold of dimension at most `3` are all isomorphic. This file
proves a twisted form of this statement, for families `d i j` of functions on the double overlaps
of an open cover which satisfy the cocycle identity only up to a central factor: two such families
with the same central factors are related by a smooth `0`-cochain
(`TauCeti.exists_contMDiffOn_mul_eq_mul_of_center`). Families of this kind are the lifts to `SU(2)`
of the transition functions of principal `SO(3)`-bundles.

As for the smooth structure of `SU(2)`, matrices carry the `ℓ²` operator norm: the statements are
made with `open scoped Matrix.Norms.L2Operator` and the local instance
`Matrix.l2OpNormedAlgebraReal`.

## References

* N. Steenrod, *The Topology of Fibre Bundles*, Princeton University Press, 1951, §29
  (cross-sections of a bundle with highly connected fibre).
-/

public section

open Module Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {ι : Type*} {U : ι → Set M}

open Quaternion
open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal

local notation "SU2" => Matrix.specialUnitaryGroup (Fin 2) ℂ
/-- The model space of `SU(2)`. -/
local notation "I₂" => Matrix.specialUnitaryGroup.model (Fin 2) ℂ

/-- The unit quaternion of a special unitary matrix, as a homomorphism to the quaternions. -/
private noncomputable def quat : SU2 →* ℍ[ℝ] :=
  (Units.coeHom ℍ[ℝ]).comp specialUnitaryGroupToUnits

/-- The matrix of the unit quaternion of `g` is `g`. -/
private theorem toComplexMatrix_quat (g : SU2) :
    toComplexMatrix (quat g) = (g : Matrix (Fin 2) (Fin 2) ℂ) :=
  (congrArg toComplexMatrix (coe_specialUnitaryGroupToUnits g)).trans
    (coe_unitaryEquivSpecialUnitaryGroup_symm_apply g)

/-- The unit quaternion depends smoothly on the matrix. -/
private theorem contMDiff_quat : ContMDiff I₂ 𝓘(ℝ, ℍ[ℝ]) ∞ quat := by
  obtain ⟨L, hL⟩ := (toComplexMatrix.toLinearMap : ℍ[ℝ] →ₗ[ℝ] _).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 toComplexMatrix_injective)
  refine (L.toContinuousLinearMap.contMDiff.comp
    Matrix.specialUnitaryGroup.contMDiff_val).congr fun g ↦ ?_
  have := LinearMap.congr_fun hL (quat g)
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
  rw [← this]
  exact congrArg L (toComplexMatrix_quat g)

/-- Conjugation by a central element of `SU(2)`, which is a sign, is trivial on the
quaternions. -/
private theorem quat_mul_mul_inv_of_mem_center {z : SU2} (hz : z ∈ Subgroup.center SU2)
    (v : ℍ[ℝ]) : quat z * v * quat z⁻¹ = v := by
  have hz' : quat z = 1 ∨ quat z = -1 := by
    refine (SU2.mem_center_iff.1 hz).imp (fun h ↦ ?_) fun h ↦ ?_ <;>
      exact toComplexMatrix_injective (by rw [toComplexMatrix_quat, h]; simp)
  have hcomm : quat z * v = v * quat z := by rcases hz' with h | h <;> simp [h]
  rw [hcomm, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

/-- The radial projection of the nonzero quaternions to `SU(2)`. -/
private theorem exists_contMDiffOn_quat_eq :
    ∃ r : ℍ[ℝ] → SU2, ContMDiffOn 𝓘(ℝ, ℍ[ℝ]) I₂ ∞ r {0}ᶜ ∧ ∀ v ≠ 0, quat (r v) = ‖v‖⁻¹ • v := by
  have h (v : ℍ[ℝ]) : ∃ g : SU2, v ≠ 0 → quat g = ‖v‖⁻¹ • v := by
    by_cases hv : v = 0
    · exact ⟨1, fun h ↦ absurd hv h⟩
    have hv' : ‖v‖⁻¹ • v ≠ 0 := smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hv)) hv
    obtain ⟨g, hg⟩ := mem_range_specialUnitaryGroupToUnits_iff (q := Units.mk0 _ hv') |>.2
      (norm_smul_inv_norm (𝕜 := ℝ) hv)
    exact ⟨g, fun _ ↦ congrArg Units.val hg⟩
  choose r hr using h
  refine ⟨r, Matrix.specialUnitaryGroup.contMDiffOn_iff.2 ?_, hr⟩
  have hnorm : ContDiffOn ℝ ∞ (fun v : ℍ[ℝ] ↦ ‖v‖⁻¹ • v) {0}ᶜ :=
    ((contDiffOn_id.norm ℝ fun _ hv ↦ hv).inv fun _ hv ↦ norm_ne_zero_iff.2 hv).smul contDiffOn_id
  refine ((toComplexMatrix.toLinearMap.toContinuousLinearMap.contMDiff (n := ∞)).comp_contMDiffOn
    hnorm.contMDiffOn).congr fun v hv ↦ ?_
  rw [← toComplexMatrix_quat, hr v hv]
  rfl

/-- **Families of lifts in `SU(2)` with the same defect are cohomologous in low dimension.** Let `M`
be a compact manifold of dimension at most `3` with an open cover `U`, and let `d` and `d'` be
families of smooth functions `U i ∩ U j → SU(2)` which satisfy the cocycle identity up to the same
central factor on each triple overlap. Then there are smooth functions `s i : U i → SU(2)` with
`s j * d' i j = d i j * s i` on the overlaps.

The linear maps `v ↦ d i j * v * (d' i j)⁻¹` of the quaternions form a cocycle, since the common
central factor cancels, and `s` is the normalization of a nowhere vanishing section. -/
theorem exists_contMDiffOn_mul_eq_mul_of_center (hdim : finrank ℝ E ≤ 3)
    (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i) {d d' : ι → ι → M → SU2}
    (hd : ∀ i j, ContMDiffOn I I₂ ∞ (d i j) (U i ∩ U j))
    (hd' : ∀ i j, ContMDiffOn I I₂ ∞ (d' i j) (U i ∩ U j))
    (hdd' : ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, ∃ z ∈ Subgroup.center SU2,
      d j k x * d i j x = z * d i k x ∧ d' j k x * d' i j x = z * d' i k x) :
    ∃ s : ι → M → SU2, (∀ i, ContMDiffOn I I₂ ∞ (s i) (U i)) ∧
      ∀ i j, ∀ x ∈ U i ∩ U j, s j x * d' i j x = d i j x * s i x := by
  let A (i j : ι) (x : M) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
    ContinuousLinearMap.mul ℝ ℍ[ℝ] (quat (d i j x)) ∘L
      (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (quat (d' i j x)⁻¹)
  have hA (i j x v) : A i j x v = quat (d i j x) * v * quat (d' i j x)⁻¹ :=
    (mul_assoc _ _ _).symm
  have hself : ∀ i, ∀ x ∈ U i, ∀ v, A i i x v = v := by
    intro i x hx v
    obtain ⟨z, hz, h, h'⟩ := hdd' i i i x ⟨⟨hx, hx⟩, hx⟩
    rw [hA, mul_right_cancel h, mul_right_cancel h', quat_mul_mul_inv_of_mem_center hz]
  have hcomp : ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, ∀ v, A j k x (A i j x v) = A i k x v := by
    intro i j k x hx v
    obtain ⟨z, hz, h, h'⟩ := hdd' i j k x hx
    calc A j k x (A i j x v)
        = quat (d j k x * d i j x) * v * quat (d' j k x * d' i j x)⁻¹ := by
          simp only [hA, map_mul, mul_inv_rev, mul_assoc]
      _ = quat z * (quat (d i k x) * v * quat (d' i k x)⁻¹) * quat z⁻¹ := by
          rw [h, h']; simp only [map_mul, mul_inv_rev, mul_assoc]
      _ = A i k x v := by rw [quat_mul_mul_inv_of_mem_center hz, hA]
  have hsmooth : ∀ i j, ContMDiffOn I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ (A i j) (U i ∩ U j) := by
    intro i j
    have h₁ := (ContinuousLinearMap.mul ℝ ℍ[ℝ]).contMDiff (n := ∞) |>.comp_contMDiffOn
      (contMDiff_quat.comp_contMDiffOn (hd i j))
    have h₂ := (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.contMDiff (n := ∞) |>.comp_contMDiffOn
      (contMDiff_quat.comp_contMDiffOn (hd' i j).inv)
    exact h₁.clm_comp h₂
  obtain ⟨s, hs, hs₀, hsA⟩ := exists_contMDiffOn_forall_ne_zero_of_linearCocycle (I := I) (U := U)
    (A := A) (by rw [Quaternion.finrank_eq_four]; omega) hU hcov hself hcomp hsmooth
  obtain ⟨r, hr, hrq⟩ := exists_contMDiffOn_quat_eq
  refine ⟨fun i x ↦ r (s i x), fun i ↦ hr.comp (hs i) fun x hx ↦ hs₀ i x hx, fun i j x hx ↦ ?_⟩
  have hnorm (g : SU2) : ‖quat g‖ = 1 := norm_specialUnitaryGroupToUnits g
  apply Units.val_injective.comp specialUnitaryGroupToUnits_injective
  change quat _ = quat _
  have hn : ‖s j x‖ = ‖s i x‖ := by
    rw [hsA i j x hx, hA, norm_mul, norm_mul, hnorm, hnorm, one_mul, mul_one]
  rw [map_mul, map_mul, hrq _ (hs₀ j x hx.2), hrq _ (hs₀ i x hx.1), hn, hsA i j x hx, hA,
    smul_mul_assoc, mul_assoc (_ * _), ← map_mul quat (_⁻¹), inv_mul_cancel, map_one,
    mul_one, mul_smul_comm]

end TauCeti
