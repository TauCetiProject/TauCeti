/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.Modular.Verlinde
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Ribbon.OfSpherical

/-!
# Gauss sums and the modular relation `(S T)³ = τ⁻ S²`

Let `C` be a braided pivotal fusion category over an algebraically closed field `k`, with
S-matrix `S = TauCeti.sMatrix k C`, dimensions `d = TauCeti.simpleDim k C`, forward twists
`Θ = TauCeti.thetaMatrix k C`, inverse twists `T = TauCeti.tMatrix k C`, duality matrix
`E = TauCeti.dualMatrix k C` and global dimension `D`, read in `k`. The *Gauss sums* of `C` are

`τ⁺ = ∑ i, θ_i * d_i ^ 2` and `τ⁻ = ∑ i, θ_i⁻¹ * d_i ^ 2`

(`TauCeti.gaussSumPlus` and `TauCeti.gaussSumMinus`).

The twist of a tensor product is the tensor product of the twists followed by the double braiding.
Taking traces, and decomposing `Sᵢ ⊗ Sⱼ` into simple objects, gives the *balancing equation*

`θ_i * θ_j * S_ij = ∑ m, N_{ij}^m * θ_m * d_m`

(`TauCeti.thetaMatrix_apply_mul_thetaMatrix_apply_mul_sMatrix`), which needs neither
sphericality nor invertibility of `S`. In a spherical category, combining it with
`∑ i, N_{ji}^m * d_i = d_j * d_m` gives `S *ᵥ (Θ *ᵥ d) = τ⁺ • (T *ᵥ d)`. A spherical twist on a
semisimple category is ribbon, so `θ_{i*} = θ_i` and `Θ` commutes with `E`.

If `S` is invertible, then applying `S` once more and using `S ^ 2 = D • E` gives
`τ⁺ • (S *ᵥ (T *ᵥ d)) = D • (Θ *ᵥ d)`. Comparing the unit coordinates gives `τ⁺ * τ⁻ = D`, so both
Gauss sums are nonzero, and then `S *ᵥ (T *ᵥ d) = τ⁻ • (Θ *ᵥ d)`. Together with the
fusion-character identity and the balancing equation this gives `S * T * S = τ⁻ • (Θ * S * Θ)`,
hence the modular relation `(S * T) ^ 3 = τ⁻ • S ^ 2`
(Etingof–Gelaki–Nikshych–Ostrik, Proposition 8.15.4 and Theorem 8.16.1). No square root of `D`
and no characteristic assumption on `k` is used.

## Main declarations

* `TauCeti.gaussSumPlus`, `TauCeti.gaussSumMinus`: the Gauss sums `τ⁺` and `τ⁻`;
* `TauCeti.endAlgEquivOfSimple_leftTrace_twist`: the trace of the twist of a simple class is
  `θ_i * d_i`;
* `TauCeti.thetaMatrix_apply_mul_thetaMatrix_apply_mul_sMatrix`: the balancing equation;
* `TauCeti.thetaMatrix_dual`, `TauCeti.commute_thetaMatrix_dualMatrix`: in a spherical
  semisimple category, dual classes have equal twists;
* `TauCeti.sMatrix_mulVec_thetaMatrix_mulVec_simpleDim`: `S *ᵥ (Θ *ᵥ d) = τ⁺ • (T *ᵥ d)`;
* `IsUnit.gaussSumPlus_mul_gaussSumMinus`, `IsUnit.gaussSumPlus_ne_zero`,
  `IsUnit.gaussSumMinus_ne_zero`: for invertible `S`, `τ⁺ * τ⁻ = D` and both are nonzero;
* `IsUnit.sMatrix_mulVec_tMatrix_mulVec_simpleDim`: for invertible `S`,
  `S *ᵥ (T *ᵥ d) = τ⁻ • (Θ *ᵥ d)`;
* `IsUnit.sMatrix_mul_tMatrix_mul_sMatrix`, `IsUnit.sMatrix_mul_tMatrix_pow_three`: for invertible
  `S`, `S * T * S = τ⁻ • (Θ * S * Θ)` and `(S * T) ^ 3 = τ⁻ • S ^ 2`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §§8.13, 8.15 and
  8.16, especially Proposition 8.15.4 and Theorem 8.16.1
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory Matrix

universe w v u

namespace TauCeti

section Defs

variable (k : Type w) [Field k] [IsAlgClosed k]
variable (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RigidCategory C]
  [HasKernels C] [Linear k C] [PivotalCategory C] [BraidedCategory C]
  [∀ i : SimpleClasses C, FiniteDimensional k (i.repr ⟶ i.repr)] [Simple (𝟙_ C)]
  [FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C)] [Fintype (SimpleClasses C)]

/-- The Gauss sum `τ⁺ = ∑ i, θ_i * d_i ^ 2` of a braided pivotal category, where `θ_i` is the twist
of the simple class `i`. -/
noncomputable def gaussSumPlus : k :=
  ∑ i, thetaMatrix k C i i * simpleDim k C i ^ 2

/-- The Gauss sum `τ⁻ = ∑ i, θ_i⁻¹ * d_i ^ 2` of a braided pivotal category, where `θ_i⁻¹` is the
inverse twist of the simple class `i`. -/
noncomputable def gaussSumMinus : k :=
  ∑ i, tMatrix k C i i * simpleDim k C i ^ 2

variable {k C}

/-- The defining formula of `TauCeti.gaussSumPlus`. -/
theorem gaussSumPlus_def :
    gaussSumPlus k C = ∑ i, thetaMatrix k C i i * simpleDim k C i ^ 2 :=
  (rfl)

/-- The defining formula of `TauCeti.gaussSumMinus`. -/
theorem gaussSumMinus_def :
    gaussSumMinus k C = ∑ i, tMatrix k C i i * simpleDim k C i ^ 2 :=
  (rfl)

end Defs

section TwistTrace

variable {k : Type w} [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C] [HasKernels C] [Linear k C] [MonoidalLinear k C] [PivotalCategory C]
  [BraidedCategory C] [∀ i : SimpleClasses C, FiniteDimensional k (i.repr ⟶ i.repr)]
  [Simple (𝟙_ C)] [FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C)]

/-- The twist of a simple object is a scalar multiple of the identity, and its trace is that
scalar times the dimension: `Tr(θ_{Sᵢ}) = θ_i * d_i`. -/
theorem endAlgEquivOfSimple_leftTrace_twist (i : SimpleClasses C) :
    endAlgEquivOfSimple k (𝟙_ C)
        (End.of (leftTrace ((balancedOfBraidedPivotal C).twist.hom.app i.repr))) =
      thetaMatrix k C i i * simpleDim k C i := by
  simp only [Functor.id_obj, balancedOfBraidedPivotal_twist_hom_app_repr (k := k), leftTrace_smul,
    leftTrace_id, End.of_smul, map_smul, smul_eq_mul, simpleDim_def]

/-- The twist of `Sᵢ ⊗ Sⱼ` has trace `θ_i * θ_j * S_ij`. -/
private theorem endAlgEquivOfSimple_leftTrace_twist_tensor (i j : SimpleClasses C) :
    endAlgEquivOfSimple k (𝟙_ C)
        (End.of (leftTrace ((balancedOfBraidedPivotal C).twist.hom.app (i.repr ⊗ j.repr)))) =
      thetaMatrix k C i i * thetaMatrix k C j j * sMatrix k C i j := by
  let := balancedOfBraidedPivotal C
  have h : (BalancedCategory.twist.hom.app i.repr ⊗ₘ BalancedCategory.twist.hom.app j.repr) ≫
      (β_ i.repr j.repr).hom ≫ (β_ j.repr i.repr).hom =
        (thetaMatrix k C i i * thetaMatrix k C j j) •
          ((β_ i.repr j.repr).hom ≫ (β_ j.repr i.repr).hom) := by
    simp only [Functor.id_obj, balancedOfBraidedPivotal_twist_hom_app_repr (k := k),
      tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      id_whiskerRight, whiskerLeft_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      smul_smul, mul_comm]
  rw [BalancedCategory.twist_tensor, h, leftTrace_smul, End.of_smul, map_smul, smul_eq_mul,
    ← sMatrix_apply]

end TwistTrace

section Balancing

variable {k : Type w} [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C] [RigidCategory C] [PivotalCategory C] [Linear k C] [MonoidalLinear k C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)]
  [Fintype (SimpleClasses C)]

private local instance : EssentiallySmall.{max u v} C :=
  essentiallySmall_of_small_of_locallySmall C

variable (k C) in
/-- The trace of the twist, read in `k`, as a biproduct-additive invariant. -/
private noncomputable def twistTraceInvariant : SplitK0.AdditiveInvariant C k where
  obj X := endAlgEquivOfSimple k (𝟙_ C)
    (End.of (leftTrace ((balancedOfBraidedPivotal C).twist.hom.app X)))
  map_iso X Y e := by
    let := balancedOfBraidedPivotal C
    have h : e.inv ≫ BalancedCategory.twist.hom.app X ≫ e.hom =
        BalancedCategory.twist.hom.app Y := by
      rw [BalancedCategory.twist_hom_app_comp, e.inv_hom_id_assoc]
    rw [← h, leftTrace_conj]
  map_biprod X Y := by
    let := balancedOfBraidedPivotal C
    have h : (BalancedCategory.twist.hom.app (X ⊞ Y) : X ⊞ Y ⟶ X ⊞ Y) =
        biprod.map (BalancedCategory.twist.hom.app X) (BalancedCategory.twist.hom.app Y) := by
      apply biprod.hom_ext
      · exact (BalancedCategory.twist_hom_app_comp _).trans (biprod.map_fst _ _).symm
      · exact (BalancedCategory.twist_hom_app_comp _).trans (biprod.map_snd _ _).symm
    rw [h, leftTrace_biprod_map, End.of_add, map_add]

/-- **The balancing equation** (Etingof–Gelaki–Nikshych–Ostrik, §8.13): in a braided pivotal
fusion category over an algebraically closed field, `θ_i * θ_j * S_ij = ∑ m, N_{ij}^m * θ_m * d_m`.
-/
theorem thetaMatrix_apply_mul_thetaMatrix_apply_mul_sMatrix (i j : SimpleClasses C) :
    thetaMatrix k C i i * thetaMatrix k C j j * sMatrix k C i j =
      ∑ m, (fusionCoeff k i j m : k) * (thetaMatrix k C m m * simpleDim k C m) := by
  have h := congrArg (SplitK0.lift.{max u v} (twistTraceInvariant k C))
    (SplitK0.simpleBasis_mul_simpleBasis_eq_sum_fusionCoeff k i j)
  simp_rw [map_sum, map_zsmul, SplitK0.simpleBasis_apply, SplitK0.of_mul_of, SplitK0.lift_of,
    twistTraceInvariant, endAlgEquivOfSimple_leftTrace_twist,
    endAlgEquivOfSimple_leftTrace_twist_tensor, zsmul_eq_mul, Int.cast_natCast] at h
  exact h

end Balancing

section Spherical

variable {k : Type w} [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C] [RigidCategory C] [PivotalCategory C] [SphericalCategory C] [Linear k C]
  [MonoidalLinear k C] [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]

/-- In a spherical semisimple category the twist is ribbon, so dual simple classes have equal
twists: `θ_{i*} = θ_i`. -/
theorem thetaMatrix_dual (i : SimpleClasses C) :
    thetaMatrix k C i.dual i.dual = thetaMatrix k C i i := by
  let := balancedOfBraidedPivotal C
  have := ribbonCategory_of_sphericalCategory (C := C)
    fun S _ ↦ (bijective_algebraMap_end_of_simple k S).surjective
  rw [i.dualReprIso.thetaMatrix_eq_of_iso, RibbonCategory.twist_rightDual]
  simp only [Functor.id_obj, balancedOfBraidedPivotal_twist_hom_app_repr (k := k),
    rightAdjointMate_smul, rightAdjointMate_id, End.of_smul, map_smul, End.of_id, map_one,
    smul_eq_mul, mul_one]

/-- In a spherical semisimple category the forward twist matrix commutes with charge
conjugation. -/
theorem commute_thetaMatrix_dualMatrix [Fintype (SimpleClasses C)] :
    Commute (thetaMatrix k C) (dualMatrix k C) := by
  classical
  ext i j
  rw [thetaMatrix_eq_diagonal, diagonal_mul, mul_diagonal, ← thetaMatrix_apply_eq,
    ← thetaMatrix_apply_eq]
  by_cases h : i = j.dual
  · rw [h, thetaMatrix_dual, mul_comm]
  · rw [dualMatrix_apply_of_not_iso (h := fun e ↦ h ((SimpleClasses.eq_dual_iff j i).2 e)),
      mul_zero, zero_mul]

variable [Simple (𝟙_ C)] [Fintype (SimpleClasses C)]

/-- In a braided spherical fusion category, `S *ᵥ (Θ *ᵥ d) = τ⁺ • (T *ᵥ d)`: the vector of twisted
dimensions `θ_i * d_i` is carried by `S` to `τ⁺` times the vector `θ_j⁻¹ * d_j`. -/
theorem sMatrix_mulVec_thetaMatrix_mulVec_simpleDim :
    sMatrix k C *ᵥ (thetaMatrix k C *ᵥ simpleDim k C) =
      gaussSumPlus k C • (tMatrix k C *ᵥ simpleDim k C) := by
  ext j
  -- Multiplying the `j`-th entry by `θ_j` and using the balancing equation, the entry becomes
  -- `∑ m, (∑ i, N_{ji}^m * d_i) * θ_m * d_m = d_j * τ⁺`.
  have key : thetaMatrix k C j j * (sMatrix k C *ᵥ (thetaMatrix k C *ᵥ simpleDim k C)) j =
      simpleDim k C j * gaussSumPlus k C := by
    rw [funext (thetaMatrix_mulVec_apply (simpleDim k C))]
    calc _ = ∑ i, simpleDim k C i *
          (thetaMatrix k C j j * thetaMatrix k C i i * sMatrix k C j i) := by
          simp only [mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ m, (∑ i, (fusionCoeff k j i m : k) * simpleDim k C i) *
          (thetaMatrix k C m m * simpleDim k C m) := by
          simp only [thetaMatrix_apply_mul_thetaMatrix_apply_mul_sMatrix, Finset.mul_sum,
            Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      _ = _ := by
          simp only [sum_fusionCoeff_mul_simpleDim, gaussSumPlus_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [Pi.smul_apply, tMatrix_mulVec_apply, smul_eq_mul]
  calc (sMatrix k C *ᵥ (thetaMatrix k C *ᵥ simpleDim k C)) j
      = tMatrix k C j j * (thetaMatrix k C j j *
          (sMatrix k C *ᵥ (thetaMatrix k C *ᵥ simpleDim k C)) j) := by
        rw [← mul_assoc, tMatrix_apply_mul_thetaMatrix_apply, one_mul]
    _ = _ := by
        rw [key]
        ring

end Spherical

section Modular

variable {k : Type w} [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C] [RigidCategory C] [PivotalCategory C] [SphericalCategory C] [Linear k C]
  [MonoidalLinear k C] [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [Simple (𝟙_ C)] [Fintype (SimpleClasses C)] [DecidableEq (SimpleClasses C)]

/-- For invertible `S`, applying `S` twice to the twisted dimensions gives
`τ⁺ • (S *ᵥ (T *ᵥ d)) = D • (Θ *ᵥ d)`. -/
private theorem IsUnit.gaussSumPlus_smul_sMatrix_mulVec_tMatrix_mulVec_simpleDim
    (hS : IsUnit (sMatrix k C)) :
    gaussSumPlus k C • (sMatrix k C *ᵥ (tMatrix k C *ᵥ simpleDim k C)) =
      endAlgEquivOfSimple k (𝟙_ C) (End.of (globalDim C)) •
        (thetaMatrix k C *ᵥ simpleDim k C) := by
  have hE : dualMatrix k C *ᵥ (thetaMatrix k C *ᵥ simpleDim k C) =
      thetaMatrix k C *ᵥ simpleDim k C := by
    ext i
    rw [dualMatrix_mulVec_apply, thetaMatrix_mulVec_apply, thetaMatrix_mulVec_apply,
      thetaMatrix_dual, simpleDim_dual]
  rw [← mulVec_smul, ← sMatrix_mulVec_thetaMatrix_mulVec_simpleDim, mulVec_mulVec, ← sq,
    hS.sMatrix_sq, smul_mulVec, hE]

/-- **Product of the Gauss sums** (Etingof–Gelaki–Nikshych–Ostrik, Proposition 8.15.4): in a braided
spherical fusion category with invertible S-matrix, `τ⁺ * τ⁻ = D`, where `D` is the global
dimension. -/
theorem _root_.IsUnit.gaussSumPlus_mul_gaussSumMinus (hS : IsUnit (sMatrix k C)) :
    gaussSumPlus k C * gaussSumMinus k C = endAlgEquivOfSimple k (𝟙_ C) (End.of (globalDim C)) := by
  -- Compare the unit coordinates: `(S *ᵥ (T *ᵥ d))_𝟙 = ∑ i, d_i * θ_i⁻¹ * d_i = τ⁻`.
  have h := congrFun (IsUnit.gaussSumPlus_smul_sMatrix_mulVec_tMatrix_mulVec_simpleDim hS)
    (SimpleClasses.classOf (𝟙_ C))
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, thetaMatrix_mulVec_apply,
    thetaMatrix_classOf_unit, simpleDim_classOf_unit, mul_one, mul_one,
    funext (tMatrix_mulVec_apply (simpleDim k C))] at h
  rw [← h, gaussSumMinus_def]
  simp only [mulVec, dotProduct, sMatrix_classOf_unit]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring)

/-- In a braided spherical fusion category with invertible S-matrix, the Gauss sum `τ⁺` is
nonzero. -/
theorem _root_.IsUnit.gaussSumPlus_ne_zero (hS : IsUnit (sMatrix k C)) : gaussSumPlus k C ≠ 0 :=
  left_ne_zero_of_mul (hS.gaussSumPlus_mul_gaussSumMinus ▸ hS.globalDim_ne_zero_of_sMatrix)

/-- In a braided spherical fusion category with invertible S-matrix, the Gauss sum `τ⁻` is
nonzero. -/
theorem _root_.IsUnit.gaussSumMinus_ne_zero (hS : IsUnit (sMatrix k C)) : gaussSumMinus k C ≠ 0 :=
  right_ne_zero_of_mul (hS.gaussSumPlus_mul_gaussSumMinus ▸ hS.globalDim_ne_zero_of_sMatrix)

/-- In a braided spherical fusion category with invertible S-matrix,
`S *ᵥ (T *ᵥ d) = τ⁻ • (Θ *ᵥ d)`. -/
theorem _root_.IsUnit.sMatrix_mulVec_tMatrix_mulVec_simpleDim (hS : IsUnit (sMatrix k C)) :
    sMatrix k C *ᵥ (tMatrix k C *ᵥ simpleDim k C) =
      gaussSumMinus k C • (thetaMatrix k C *ᵥ simpleDim k C) := by
  have h := IsUnit.gaussSumPlus_smul_sMatrix_mulVec_tMatrix_mulVec_simpleDim hS
  rw [← hS.gaussSumPlus_mul_gaussSumMinus, mul_smul] at h
  exact smul_right_injective _ hS.gaussSumPlus_ne_zero h

/-- In a braided spherical fusion category with invertible S-matrix,
`S * T * S = τ⁻ • (Θ * S * Θ)`. -/
theorem _root_.IsUnit.sMatrix_mul_tMatrix_mul_sMatrix (hS : IsUnit (sMatrix k C)) :
    sMatrix k C * tMatrix k C * sMatrix k C =
      gaussSumMinus k C • (thetaMatrix k C * sMatrix k C * thetaMatrix k C) := by
  ext i j
  have hST (a b : SimpleClasses C) :
      (sMatrix k C * tMatrix k C) a b = sMatrix k C a b * tMatrix k C b b := by
    rw [tMatrix_eq_diagonal, mul_diagonal, diagonal_apply_eq]
  have hΘSΘ : (thetaMatrix k C * sMatrix k C * thetaMatrix k C) i j =
      thetaMatrix k C i i * sMatrix k C i j * thetaMatrix k C j j := by
    rw [thetaMatrix_eq_diagonal, mul_diagonal, diagonal_mul, diagonal_apply_eq, diagonal_apply_eq]
  -- By the fusion-character identity `S_il * S_jl = d_l * ∑ m, N_{ij}^m * S_ml`, the entry is
  -- `∑ m, N_{ij}^m * (S *ᵥ (T *ᵥ d))_m`, and the balancing equation finishes.
  calc (sMatrix k C * tMatrix k C * sMatrix k C) i j
      = ∑ l, tMatrix k C l l * simpleDim k C l *
          ∑ m, (fusionCoeff k i j m : k) * sMatrix k C m l := by
        simp only [Matrix.mul_apply, hST]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have h := sMatrix_mul_sMatrix_eq_simpleDim_mul_sum_fusionCoeff (k := k) i j l
        rw [sMatrix_comm l j]
        linear_combination tMatrix k C l l * h
    _ = ∑ m, (fusionCoeff k i j m : k) * (sMatrix k C *ᵥ (tMatrix k C *ᵥ simpleDim k C)) m := by
        rw [funext (tMatrix_mulVec_apply (simpleDim k C))]
        simp only [mulVec, dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    _ = gaussSumMinus k C *
          ∑ m, (fusionCoeff k i j m : k) * (thetaMatrix k C m m * simpleDim k C m) := by
        rw [hS.sMatrix_mulVec_tMatrix_mulVec_simpleDim, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Pi.smul_apply, smul_eq_mul, thetaMatrix_mulVec_apply]
        ring
    _ = _ := by
        rw [← thetaMatrix_apply_mul_thetaMatrix_apply_mul_sMatrix, Matrix.smul_apply, smul_eq_mul,
          hΘSΘ]
        ring

/-- **The modular relation** (Etingof–Gelaki–Nikshych–Ostrik, Theorem 8.16.1): in a braided
spherical fusion category with invertible S-matrix, `(S * T) ^ 3 = τ⁻ • S ^ 2`, where `T` is the
diagonal matrix of inverse twists. -/
theorem _root_.IsUnit.sMatrix_mul_tMatrix_pow_three (hS : IsUnit (sMatrix k C)) :
    (sMatrix k C * tMatrix k C) ^ 3 = gaussSumMinus k C • sMatrix k C ^ 2 := by
  have hΘ := (commute_thetaMatrix_dualMatrix (k := k) (C := C)).eq
  calc (sMatrix k C * tMatrix k C) ^ 3
      = sMatrix k C * tMatrix k C * sMatrix k C * tMatrix k C * sMatrix k C * tMatrix k C := by
        simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]
    _ = gaussSumMinus k C • (thetaMatrix k C * sMatrix k C ^ 2 * tMatrix k C) := by
        rw [hS.sMatrix_mul_tMatrix_mul_sMatrix, sq]
        simp only [Matrix.smul_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (thetaMatrix k C) (tMatrix k C), thetaMatrix_mul_tMatrix,
          Matrix.one_mul]
    _ = gaussSumMinus k C • sMatrix k C ^ 2 := by
        rw [hS.sMatrix_sq, Matrix.mul_smul, Matrix.smul_mul, hΘ, Matrix.mul_assoc,
          thetaMatrix_mul_tMatrix, Matrix.mul_one]

end Modular

end TauCeti
