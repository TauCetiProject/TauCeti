/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.UnitaryGroup.Basic
public import TauCeti.Geometry.Lie.Subgroup.NormalQuotient
public import TauCeti.Geometry.Manifold.Instances.Unitary
import TauCeti.Analysis.Calculus.ContDiff.Matrix

/-!
# The determinant of `U(n)` and the quotient `U(n) ⧸ SU(n) ≅ U(1)`

The unitary group `U(n) = Matrix.unitaryGroup ι ℂ` carries the native Lie-group structure of the
unitary group of a star algebra (`TauCeti.Geometry.Manifold.Instances.Unitary`), the matrices
carrying the `ℓ²` operator norm, and the circle `U(1) = Circle` carries Mathlib's Lie-group
structure modelled on `𝓡 1`. This file shows that the determinant
`Matrix.UnitaryGroup.detCircle : U(n) → U(1)` is a smooth homomorphism
(`Matrix.UnitaryGroup.detCircleSmoothHom`) and that, for a nonempty index type, it identifies the
quotient Lie group of `U(n)` by its kernel, the special unitary group `SU(n)`
(`Matrix.UnitaryGroup.mem_ker_detCircle_iff`), with the circle:

`U(n) ⧸ SU(n) ≃ U(1)`,  `[g] ↦ det g`

(`Matrix.UnitaryGroup.quotientKerDetCircleDiffeomorph`). This is the first isomorphism theorem for
Lie groups (`Subgroup.quotientKerDiffeomorph`) applied to the determinant. Its hypotheses, that
the determinant and its Lie map are surjective, both follow from a smooth section: for an index
`i`, the diagonal matrices `diag(1, …, z, …, 1)` with `z` in position `i` form a smooth
homomorphism `U(1) → U(n)` (`Matrix.UnitaryGroup.diagonalCircleSmoothHom`) whose composite with the
determinant is the identity (`Matrix.UnitaryGroup.detCircle_diagonalCircle`), so the Lie map of the
determinant has a right inverse.

For `n = 2` this is the identification `U(2) ⧸ SU(2) ≅ U(1)` through the determinant behind
reduction in stages of the cotangent bundle `T*U(2)`: reducing by the normal subgroup `SU(2)` at
zero leaves the residual action of `U(2) ⧸ SU(2)`, which this diffeomorphism identifies with the
circle. The index type must be nonempty: `U(0)` is trivial, so its determinant is not surjective.

## Main definitions

* `Matrix.UnitaryGroup.detCircleSmoothHom`: the determinant `U(n) → U(1)` as a smooth homomorphism.
* `Matrix.UnitaryGroup.diagonalCircle`, `Matrix.UnitaryGroup.diagonalCircleSmoothHom`: the section
  `z ↦ diag(1, …, z, …, 1)` of the determinant.
* `Matrix.UnitaryGroup.quotientKerDetCircleDiffeomorph`: the diffeomorphism `U(n) ⧸ SU(n) ≃ U(1)`
  induced by the determinant.

## Main results

* `Matrix.UnitaryGroup.mem_ker_detCircle_iff`: the kernel of the determinant is `SU(n)`.
* `Matrix.UnitaryGroup.surjective_detCircle`,
  `Matrix.UnitaryGroup.surjective_lieMap_detCircleSmoothHom`: for nonempty `ι` the determinant and
  its Lie map are surjective.

## References

* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd ed., Springer GTM 222 (2015),
  Section 1.2 (the groups `U(n)` and `SU(n)`).
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2013, Chapter 21 (quotients of
  Lie groups by closed normal subgroups).
-/

public section

noncomputable section

open Function Manifold
open scoped ContDiff Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField finrank_real_complex_fact'

namespace Matrix.UnitaryGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The determinant as a smooth homomorphism -/

/-- The determinant `U(n) → U(1)` is smooth. -/
theorem contMDiff_detCircle :
    ContMDiff (Unitary.model (Matrix ι ι ℂ)) (𝓡 1) ∞ (detCircle : unitaryGroup ι ℂ → Circle) := by
  have hdet : ContDiff ℝ ∞ (fun A : Matrix ι ι ℂ ↦ A.det) :=
    ContDiff.matrix_det fun i j ↦ (entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff
  have hmem (U : unitaryGroup ι ℂ) : (U : Matrix ι ι ℂ).det ∈ Metric.sphere (0 : ℂ) 1 :=
    mem_sphere_zero_iff_norm.2 (CStarRing.norm_of_mem_unitary (det_of_mem_unitary U.property))
  exact ((hdet.contMDiff.comp Unitary.contMDiff_val).codRestrict_sphere hmem).congr fun U ↦
    Circle.ext (coe_detCircle U)

/-- **The determinant of `U(n)` as a smooth homomorphism** to the circle `U(1)`. -/
def detCircleSmoothHom :
    ContMDiffMonoidMorphism (Unitary.model (Matrix ι ι ℂ)) (𝓡 1) ∞ (unitaryGroup ι ℂ) Circle where
  toMonoidHom := detCircle
  contMDiff_toFun := contMDiff_detCircle

@[simp]
theorem coe_detCircleSmoothHom :
    ⇑(detCircleSmoothHom : ContMDiffMonoidMorphism (Unitary.model (Matrix ι ι ℂ)) (𝓡 1) ∞
      (unitaryGroup ι ℂ) Circle) = detCircle :=
  (rfl)

/-- **The kernel of the determinant is the special unitary group.** -/
theorem mem_ker_detCircle_iff {U : unitaryGroup ι ℂ} :
    U ∈ (detCircle : unitaryGroup ι ℂ →* Circle).ker ↔
      (U : Matrix ι ι ℂ) ∈ specialUnitaryGroup ι ℂ := by
  rw [MonoidHom.mem_ker, mem_specialUnitaryGroup_iff, ← Circle.coe_eq_one, coe_detCircle]
  exact (and_iff_right U.property).symm

/-- The kernel `SU(n)` of the determinant is closed in `U(n)`. -/
theorem isClosed_ker_detCircle :
    IsClosed ((detCircle : unitaryGroup ι ℂ →* Circle).ker : Set (unitaryGroup ι ℂ)) :=
  isClosed_singleton.preimage continuous_detCircle

/-! ### A smooth section of the determinant -/

/-- **A section of the determinant of `U(n)`**: the diagonal matrix `diag(1, …, z, …, 1)` with
`z ∈ U(1)` in position `i`. -/
def diagonalCircle (i : ι) : Circle →* unitaryGroup ι ℂ where
  toFun z := ⟨diagonal (Pi.mulSingle i (z : ℂ)), by
    rw [diagonal_mem_unitary, Pi.mem_unitary_iff]
    intro j
    rcases eq_or_ne j i with rfl | hj
    · rw [Pi.mulSingle_eq_same]
      exact z.coe_mem_unitary
    · rw [Pi.mulSingle_eq_of_ne hj]
      exact one_mem _⟩
  map_one' := Subtype.ext (by simp)
  map_mul' z w := Subtype.ext (by simp [Pi.mulSingle_mul])

@[simp]
theorem coe_diagonalCircle (i : ι) (z : Circle) :
    (diagonalCircle i z : Matrix ι ι ℂ) = diagonal (Pi.mulSingle i (z : ℂ)) :=
  (rfl)

/-- The determinant of `diag(1, …, z, …, 1)` is `z`. -/
@[simp]
theorem detCircle_diagonalCircle (i : ι) (z : Circle) : detCircle (diagonalCircle i z) = z := by
  refine Circle.ext ?_
  rw [coe_detCircle, coe_diagonalCircle, det_diagonal, Finset.prod_pi_mulSingle']
  simp

/-- The section `z ↦ diag(1, …, z, …, 1)` is smooth. -/
theorem contMDiff_diagonalCircle (i : ι) :
    ContMDiff (𝓡 1) (Unitary.model (Matrix ι ι ℂ)) ∞
      (diagonalCircle i : Circle → unitaryGroup ι ℂ) := by
  rw [Unitary.contMDiff_iff]
  -- The diagonal matrix is a constant plus a linear function of its `i`-th entry.
  have hL : (fun w : ℂ ↦ diagonal (Pi.mulSingle i w)) =
      fun w ↦ diagonal (Function.update 1 i 0) + w • diagonal (Pi.single i 1) := by
    funext w
    rw [← diagonal_smul, diagonal_add]
    congr 1
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [Pi.mulSingle_eq_of_ne hj, Function.update_of_ne hj, Pi.single_eq_of_ne hj]
  have h : ContDiff ℝ ∞ (fun w : ℂ ↦ diagonal (Pi.mulSingle i w)) := by
    rw [hL]
    exact contDiff_const.add (contDiff_id.smul contDiff_const)
  exact h.contMDiff.comp (contMDiff_coe_sphere.of_le le_top)

/-- The section `z ↦ diag(1, …, z, …, 1)` of the determinant, as a smooth homomorphism. -/
def diagonalCircleSmoothHom (i : ι) :
    ContMDiffMonoidMorphism (𝓡 1) (Unitary.model (Matrix ι ι ℂ)) ∞ Circle (unitaryGroup ι ℂ) where
  toMonoidHom := diagonalCircle i
  contMDiff_toFun := contMDiff_diagonalCircle i

@[simp]
theorem coe_diagonalCircleSmoothHom (i : ι) :
    ⇑(diagonalCircleSmoothHom i) = diagonalCircle i :=
  (rfl)

/-- The determinant composed with its section is the identity of `U(1)`. -/
theorem detCircleSmoothHom_comp_diagonalCircleSmoothHom (i : ι) :
    detCircleSmoothHom.comp (diagonalCircleSmoothHom i) = ContMDiffMonoidMorphism.id :=
  DFunLike.ext _ _ fun z ↦ by
    simp only [ContMDiffMonoidMorphism.coe_comp, ContMDiffMonoidMorphism.coe_id,
      Function.comp_apply, id, coe_diagonalCircleSmoothHom, coe_detCircleSmoothHom,
      detCircle_diagonalCircle]

/-- **The determinant of `U(n)` is surjective** onto `U(1)` for a nonempty index type. -/
theorem surjective_detCircle [Nonempty ι] :
    Surjective (detCircle : unitaryGroup ι ℂ → Circle) :=
  fun z ↦ ⟨diagonalCircle (Classical.arbitrary ι) z, detCircle_diagonalCircle _ z⟩

/-- **The Lie map of the determinant of `U(n)` is surjective** for a nonempty index type: the Lie
map of the section `z ↦ diag(1, …, z, …, 1)` is a right inverse. -/
theorem surjective_lieMap_detCircleSmoothHom [Nonempty ι] :
    Surjective (lieMap (detCircleSmoothHom :
      ContMDiffMonoidMorphism (Unitary.model (Matrix ι ι ℂ)) (𝓡 1) ∞ (unitaryGroup ι ℂ) Circle)) :=
  fun X ↦ ⟨lieMap (diagonalCircleSmoothHom (Classical.arbitrary ι)) X, by
    rw [← LieHom.comp_apply, ← lieMap_comp, detCircleSmoothHom_comp_diagonalCircleSmoothHom,
      lieMap_id, one_apply_eq_self]⟩

/-! ### The quotient `U(n) ⧸ SU(n)` -/

/-- **`U(n) ⧸ SU(n) ≅ U(1)` through the determinant.** For a nonempty index type, the determinant
induces a diffeomorphism from the quotient Lie group of `U(n)` by its kernel `SU(n)`
(`Matrix.UnitaryGroup.mem_ker_detCircle_iff`) onto the circle, sending the class of `g` to
`det g`. -/
def quotientKerDetCircleDiffeomorph [Nonempty ι] :
    letI := Subgroup.quotientChartedSpaceOfIsClosed (Unitary.model (Matrix ι ι ℂ))
      (isClosed_ker_detCircle (ι := ι))
    (unitaryGroup ι ℂ ⧸ (detCircle : unitaryGroup ι ℂ →* Circle).ker) ≃ₘ⟮
      𝓘(ℝ, Subgroup.QuotientModelSpace (Unitary.model (Matrix ι ι ℂ))
        (detCircle : unitaryGroup ι ℂ →* Circle).ker), 𝓡 1⟯ Circle :=
  Subgroup.quotientKerDiffeomorph (Unitary.model (Matrix ι ι ℂ)) isClosed_ker_detCircle
    detCircleSmoothHom rfl surjective_detCircle surjective_lieMap_detCircleSmoothHom

/-- The diffeomorphism `U(n) ⧸ SU(n) ≃ U(1)` sends the class of `g` to `det g`. -/
theorem quotientKerDetCircleDiffeomorph_mk [Nonempty ι] (g : unitaryGroup ι ℂ) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed (Unitary.model (Matrix ι ι ℂ))
      (isClosed_ker_detCircle (ι := ι))
    quotientKerDetCircleDiffeomorph (ι := ι)
        (g : unitaryGroup ι ℂ ⧸ (detCircle : unitaryGroup ι ℂ →* Circle).ker) =
      detCircle g :=
  Subgroup.quotientKerDiffeomorph_mk _ _ _ _ _ g

/-- The inverse of the diffeomorphism `U(n) ⧸ SU(n) ≃ U(1)` sends `det g` to the class of `g`. -/
theorem quotientKerDetCircleDiffeomorph_symm_apply [Nonempty ι] (g : unitaryGroup ι ℂ) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed (Unitary.model (Matrix ι ι ℂ))
      (isClosed_ker_detCircle (ι := ι))
    (quotientKerDetCircleDiffeomorph (ι := ι)).symm (detCircle g) =
      (g : unitaryGroup ι ℂ ⧸ (detCircle : unitaryGroup ι ℂ →* Circle).ker) :=
  Subgroup.quotientKerDiffeomorph_symm_apply _ _ _ _ _ g

end Matrix.UnitaryGroup
