/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.Modular.Verlinde
public import TauCeti.CategoryTheory.Monoidal.Braided.Modular.Balancing

/-!
# Categorical Gauss sums

The positive and negative Gauss sums are the sums of squared simple dimensions weighted by
forward and inverse twists. We use the unnormalized S-matrix and the inverse-twist T-matrix.

The pre-modular balancing identity
`S_ij = θ_i⁻¹ θ_j⁻¹ ∑ a, N_ij^a θ_a d_a` holds in any pivotal braided fusion category.
Sphericality gives the weighted S-matrix identity of EGNO Lemma 8.15.3. For an invertible
S-matrix this implies that the product of the Gauss sums is the global dimension, without a
square-root normalization.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  Proposition 8.13.8, Definition 8.15.1, Lemma 8.15.3 and Proposition 8.15.4
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace TauCeti

private local instance {C : Type u} [Category.{v} C] : EssentiallySmall.{max u v} C :=
  essentiallySmall_of_small_of_locallySmall C

section Definitions

variable (k : Type w) [Field k] [IsAlgClosed k]
variable (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [RigidCategory C] [PivotalCategory C] [BraidedCategory C] [HasKernels C] [Linear k C]
  [Simple (𝟙_ C)] [FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C)]
  [∀ i : SimpleClasses C, FiniteDimensional k (i.repr ⟶ i.repr)] [Fintype (SimpleClasses C)]

/-- The positive categorical Gauss sum, with forward twists and squared simple dimensions. -/
noncomputable def gaussSumPos : k :=
  ∑ i, thetaMatrix k C i i * simpleDim k C i ^ 2

/-- The positive Gauss sum is the sum of squared simple dimensions weighted by forward twists. -/
theorem gaussSumPos_def : gaussSumPos k C =
    ∑ i, thetaMatrix k C i i * simpleDim k C i ^ 2 :=
  by rw [gaussSumPos]

/-- The negative categorical Gauss sum, with inverse twists and squared simple dimensions. -/
noncomputable def gaussSumNeg : k :=
  ∑ i, tMatrix k C i i * simpleDim k C i ^ 2

/-- The negative Gauss sum is the sum of squared simple dimensions weighted by inverse twists. -/
theorem gaussSumNeg_def : gaussSumNeg k C =
    ∑ i, tMatrix k C i i * simpleDim k C i ^ 2 :=
  by rw [gaussSumNeg]

end Definitions

section Fusion

variable {k : Type w} [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RigidCategory C] [PivotalCategory C] [BraidedCategory C]
  [Linear k C] [MonoidalLinear k C] [Simple (𝟙_ C)]
  [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Fintype (SimpleClasses C)]

variable [IsFiniteSemisimpleCategory C]

variable [SphericalCategory C]

/-- EGNO Lemma 8.15.3: S sends the forward-twist dimension vector to the inverse-twist
 dimension vector multiplied by the positive Gauss sum. -/
theorem sum_thetaMatrix_mul_simpleDim_mul_sMatrix (j : SimpleClasses C) :
    ∑ i, thetaMatrix k C i i * simpleDim k C i * sMatrix k C i j =
      simpleDim k C j * tMatrix k C j j * gaussSumPos k C := by
  classical
  calc
    _ = tMatrix k C j j * ∑ i, ∑ a, (fusionCoeff k j i a : k) *
        simpleDim k C i * thetaMatrix k C a a * simpleDim k C a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sMatrix_comm i j, sMatrix_eq_tMatrix_mul_tMatrix_mul_sum_fusionCoeff]
      calc
        _ = tMatrix k C j j * (thetaMatrix k C i i * tMatrix k C i i) *
            simpleDim k C i * ∑ a, (fusionCoeff k j i a : k) *
              thetaMatrix k C a a * simpleDim k C a := by ring
        _ = _ := by
          rw [thetaMatrix_apply_self_mul_tMatrix_apply_self, mul_one,
            Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          ring
    _ = tMatrix k C j j * ∑ a, (∑ i, (fusionCoeff k j i a : k) * simpleDim k C i) *
        thetaMatrix k C a a * simpleDim k C a := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = tMatrix k C j j * ∑ a, (simpleDim k C j * simpleDim k C a) *
        thetaMatrix k C a a * simpleDim k C a := by
      simp_rw [sum_fusionCoeff_mul_simpleDim]
    _ = _ := by
      rw [gaussSumPos_def]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      ring

variable [DecidableEq (SimpleClasses C)]

/-- EGNO Proposition 8.15.4: the product of the Gauss sums of a modular category is its
 global dimension, with no square-root normalization. -/
theorem _root_.IsUnit.gaussSumPos_mul_gaussSumNeg (hS : IsUnit (sMatrix k C)) :
    gaussSumPos k C * gaussSumNeg k C =
      endAlgEquivOfSimple k (𝟙_ C) (End.of (globalDim C)) := by
  classical
  let v : SimpleClasses C → k := fun i ↦ thetaMatrix k C i i * simpleDim k C i
  have hv (j : SimpleClasses C) : Matrix.vecMul v (sMatrix k C) j =
      simpleDim k C j * tMatrix k C j j * gaussSumPos k C := by
    simpa only [Matrix.vecMul, dotProduct, v] using
      sum_thetaMatrix_mul_simpleDim_mul_sMatrix (k := k) (C := C) j
  calc
    _ = Matrix.vecMul v (sMatrix k C) ⬝ᵥ simpleDim k C := by
      rw [gaussSumNeg_def, Finset.mul_sum]
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hv]
      ring
    _ = v ⬝ᵥ Matrix.mulVec (sMatrix k C) (simpleDim k C) :=
      (Matrix.dotProduct_mulVec _ _ _).symm
    _ = v ⬝ᵥ Pi.single (SimpleClasses.classOf (𝟙_ C))
        (endAlgEquivOfSimple k (𝟙_ C) (End.of (globalDim C))) := by
      rw [hS.sMatrix_mulVec_simpleDim]
    _ = _ := by
      rw [dotProduct_single]
      dsimp only [v]
      rw [thetaMatrix_classOf_unit, simpleDim_classOf_unit, one_mul]
      ring

/-- The positive Gauss sum of a modular category is nonzero. -/
theorem _root_.IsUnit.gaussSumPos_ne_zero (hS : IsUnit (sMatrix k C)) :
    gaussSumPos k C ≠ 0 := by
  intro h
  apply hS.globalDim_ne_zero_of_sMatrix
  rw [← hS.gaussSumPos_mul_gaussSumNeg, h, zero_mul]

/-- The negative Gauss sum of a modular category is nonzero. -/
theorem _root_.IsUnit.gaussSumNeg_ne_zero (hS : IsUnit (sMatrix k C)) :
    gaussSumNeg k C ≠ 0 := by
  intro h
  apply hS.globalDim_ne_zero_of_sMatrix
  rw [← hS.gaussSumPos_mul_gaussSumNeg, h, mul_zero]

end Fusion

end TauCeti
