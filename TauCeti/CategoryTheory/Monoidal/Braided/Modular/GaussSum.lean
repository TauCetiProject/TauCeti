/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.Modular.Verlinde
import TauCeti.CategoryTheory.Monoidal.Pivotal.Biproduct

/-!
# Categorical Gauss sums

The positive and negative Gauss sums are the sums of squared simple dimensions weighted by
forward and inverse twists. We use the unnormalized S-matrix and the inverse-twist T-matrix.

The balancing identity comes from the categorical balancing axiom and additivity of the
pivotal trace, rather than from an additional matrix hypothesis. It gives the weighted S-matrix
identity of EGNO Lemma 8.15.3. For an invertible S-matrix this implies that the product of the
Gauss sums is the global dimension, without a square-root normalization.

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

/-- The negative categorical Gauss sum, with inverse twists and squared simple dimensions. -/
noncomputable def gaussSumNeg : k :=
  ∑ i, tMatrix k C i i * simpleDim k C i ^ 2

end Definitions

section Fusion

variable {k : Type w} [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RigidCategory C] [PivotalCategory C] [BraidedCategory C]
  [Linear k C] [MonoidalLinear k C] [Simple (𝟙_ C)]
  [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Fintype (SimpleClasses C)]

private noncomputable def twistTraceInvariant : SplitK0.AdditiveInvariant C k where
  obj X := endAlgEquivOfSimple k (𝟙_ C)
    (End.of (leftTrace ((balancedOfBraidedPivotal C).twist.hom.app X)))
  map_iso _ _ e := by
    let θ := (balancedOfBraidedPivotal C).twist.hom
    have h : θ.app _ ≫ e.hom = e.hom ≫ θ.app _ := (θ.naturality e.hom).symm
    rw [← leftTrace_conj e, h, e.inv_hom_id_assoc]
  map_biprod X Y := by
    let θ := (balancedOfBraidedPivotal C).twist.hom
    have hx : biprod.inl ≫ θ.app (X ⊞ Y) = θ.app X ≫ biprod.inl :=
      θ.naturality biprod.inl
    have hy : biprod.inr ≫ θ.app (X ⊞ Y) = θ.app Y ≫ biprod.inr :=
      θ.naturality biprod.inr
    have hx' : biprod.inl ≫ θ.app (X ⊞ Y) ≫ biprod.fst = θ.app X := by
      simpa using congrArg (fun f : X ⟶ X ⊞ Y ↦ f ≫ biprod.fst) hx
    have hy' : biprod.inr ≫ θ.app (X ⊞ Y) ≫ biprod.snd = θ.app Y := by
      simpa using congrArg (fun f : Y ⟶ X ⊞ Y ↦ f ≫ biprod.snd) hy
    rw [leftTrace_biprod, hx', hy', End.of_add, map_add]

variable [IsFiniteSemisimpleCategory C]

private theorem trace_twist_tensor (i j : SimpleClasses C) :
    endAlgEquivOfSimple k (𝟙_ C)
      (End.of (leftTrace ((balancedOfBraidedPivotal C).twist.hom.app (i.repr ⊗ j.repr)))) =
        ∑ a, (fusionCoeff k i j a : k) * thetaMatrix k C a a * simpleDim k C a := by
  let a := twistTraceInvariant (k := k) (C := C)
  have h := congrArg (SplitK0.lift a)
    (SplitK0.simpleBasis_mul_simpleBasis i j)
  simp only [SplitK0.simpleBasis_apply, SplitK0.of_mul_of, map_sum, map_zsmul,
    SplitK0.lift_of] at h
  simp only [zsmul_eq_mul, Int.cast_natCast] at h
  change a.obj (i.repr ⊗ j.repr) = _
  rw [h]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  change (simpleMultiplicities (i.repr ⊗ j.repr) l : k) *
      endAlgEquivOfSimple k (𝟙_ C)
        (End.of (leftTrace ((balancedOfBraidedPivotal C).twist.hom.app l.repr))) = _
  rw [leftTrace_eq_smul_leftDim (X := l.repr) k
    ((balancedOfBraidedPivotal C).twist.hom.app l.repr), End.of_smul, map_smul, smul_eq_mul,
    thetaMatrix_apply_eq (k := k) (C := C) l, simpleDim_def (k := k) (C := C) l,
    fusionCoeff_eq_simpleMultiplicities]
  ring

/-- Taking the trace of balancing gives the twist-weighted fusion formula for the S-matrix. -/
theorem thetaMatrix_mul_thetaMatrix_mul_sMatrix (i j : SimpleClasses C) :
    thetaMatrix k C i i * thetaMatrix k C j j * sMatrix k C i j =
      ∑ a, (fusionCoeff k i j a : k) * thetaMatrix k C a a * simpleDim k C a := by
  have hi := endAlgEquivOfSimple_smul_id (k := k) (X := i.repr)
    (End.of ((balancedOfBraidedPivotal C).twist.hom.app i.repr))
  have hj := endAlgEquivOfSimple_smul_id (k := k) (X := j.repr)
    (End.of ((balancedOfBraidedPivotal C).twist.hom.app j.repr))
  have h := congrArg (fun f : i.repr ⊗ j.repr ⟶ i.repr ⊗ j.repr ↦
    endAlgEquivOfSimple k (𝟙_ C) (End.of (leftTrace f)))
      ((balancedOfBraidedPivotal C).twist_tensor i.repr j.repr)
  change endAlgEquivOfSimple k i.repr
    (End.of ((balancedOfBraidedPivotal C).twist.hom.app i.repr)) • 𝟙 i.repr =
      (balancedOfBraidedPivotal C).twist.hom.app i.repr at hi
  change endAlgEquivOfSimple k j.repr
    (End.of ((balancedOfBraidedPivotal C).twist.hom.app j.repr)) • 𝟙 j.repr =
      (balancedOfBraidedPivotal C).twist.hom.app j.repr at hj
  rw [← hi, ← hj] at h
  simp only [Functor.id_obj, tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
    id_whiskerRight, whiskerLeft_id, Category.id_comp, smul_smul, leftTrace_smul,
    End.of_smul, map_smul, smul_eq_mul] at h
  rw [← thetaMatrix_apply_eq (k := k) (C := C) i,
    ← thetaMatrix_apply_eq (k := k) (C := C) j,
    ← sMatrix_apply (k := k) (C := C) i j,
    mul_comm (thetaMatrix k C j j) (thetaMatrix k C i i)] at h
  exact h.symm.trans (trace_twist_tensor i j)

/-- EGNO Proposition 8.13.8, with unnormalized S and inverse-twist T entries. -/
theorem sMatrix_balancing (i j : SimpleClasses C) :
    sMatrix k C i j = tMatrix k C i i * tMatrix k C j j *
      ∑ a, (fusionCoeff k i j a : k) * thetaMatrix k C a a * simpleDim k C a := by
  classical
  have hθ (a : SimpleClasses C) : thetaMatrix k C a a * tMatrix k C a a = 1 := by
    simpa only [thetaMatrix_eq_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply_eq,
      thetaMatrix_apply_eq, Matrix.one_apply_eq] using
        congrArg (fun M : Matrix (SimpleClasses C) (SimpleClasses C) k ↦ M a a)
          (thetaMatrix_mul_tMatrix (k := k) (C := C))
  rw [← thetaMatrix_mul_thetaMatrix_mul_sMatrix]
  calc
    _ = (thetaMatrix k C i i * tMatrix k C i i) *
        (thetaMatrix k C j j * tMatrix k C j j) * sMatrix k C i j := by
      simp only [hθ, one_mul]
    _ = _ := by ring

variable [SphericalCategory C]

/-- EGNO Lemma 8.15.3: S sends the forward-twist dimension vector to the inverse-twist
 dimension vector multiplied by the positive Gauss sum. -/
theorem sum_thetaMatrix_mul_simpleDim_mul_sMatrix (j : SimpleClasses C) :
    ∑ i, thetaMatrix k C i i * simpleDim k C i * sMatrix k C i j =
      simpleDim k C j * tMatrix k C j j * gaussSumPos k C := by
  classical
  have hθ (a : SimpleClasses C) : thetaMatrix k C a a * tMatrix k C a a = 1 := by
    simpa only [thetaMatrix_eq_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply_eq,
      thetaMatrix_apply_eq, Matrix.one_apply_eq] using
        congrArg (fun M : Matrix (SimpleClasses C) (SimpleClasses C) k ↦ M a a)
          (thetaMatrix_mul_tMatrix (k := k) (C := C))
  calc
    _ = tMatrix k C j j * ∑ i, ∑ a, (fusionCoeff k j i a : k) *
        simpleDim k C i * thetaMatrix k C a a * simpleDim k C a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sMatrix_comm i j, sMatrix_balancing]
      calc
        _ = tMatrix k C j j * (thetaMatrix k C i i * tMatrix k C i i) *
            simpleDim k C i * ∑ a, (fusionCoeff k j i a : k) *
              thetaMatrix k C a a * simpleDim k C a := by ring
        _ = _ := by
          rw [hθ, mul_one, Finset.mul_sum, Finset.mul_sum]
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
      unfold gaussSumPos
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
  calc
    _ = ∑ j, simpleDim k C j *
        ∑ i, thetaMatrix k C i i * simpleDim k C i * sMatrix k C i j := by
      unfold gaussSumNeg
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sum_thetaMatrix_mul_simpleDim_mul_sMatrix]
      ring
    _ = ∑ i, thetaMatrix k C i i * simpleDim k C i *
        ∑ j, sMatrix k C i j * simpleDim k C j := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    _ = ∑ i, thetaMatrix k C i i * simpleDim k C i *
        (Pi.single (SimpleClasses.classOf (𝟙_ C))
          (endAlgEquivOfSimple k (𝟙_ C) (End.of (globalDim C))) : SimpleClasses C → k) i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h := congrFun hS.sMatrix_mulVec_simpleDim i
      simpa only [Matrix.mulVec, dotProduct] using congrArg
        (thetaMatrix k C i i * simpleDim k C i * ·) h
    _ = _ := by
      rw [Finset.sum_eq_single (SimpleClasses.classOf (𝟙_ C))]
      · simp only [Pi.single_eq_same, thetaMatrix_classOf_unit, simpleDim_classOf_unit, one_mul]
      · intro b _ hb
        rw [Pi.single_eq_of_ne hb, mul_zero]
      · intro h
        exact (h (Finset.mem_univ _)).elim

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
