/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Ideal.Defs

/-!
# Tensoring a module with an ideal and scalar-unit equivalences

For a commutative semiring `R`, an ideal `I` of `R`, an `R`-algebra `S`, and an `S`-module `M`,
the multiplication map `idealMul : M ⊗[R] I →ₗ[S] M` sends `m ⊗ₜ x` to `(x : R) • m`, and for any
`t ∈ I`, the section `idealSection : M →ₗ[S] M ⊗[R] I` sends `m` to `m ⊗ₜ ⟨t, ht⟩`. When `S` is
commutative, `idealSection` and `idealMul` compose in both orders to scalar multiplication by
`algebraMap R S t`.

Hence `idealMul` is an `S`-linear equivalence whenever `algebraMap R S t` is a unit
(`idealMulEquivOfIsUnit`), and more generally its base change `AlgebraTensorModule.lTensor K N`
along any `S`-algebra `K` in which `algebraMap R K t` is a unit is a `K`-linear equivalence
`N ⊗[S] (M ⊗[R] I) ≃ₗ[K] N ⊗[S] M` (`lTensorIdealMulEquivOfIsUnit`).

## References

* [ShortProof]: `grh-lean`,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207>, file
  `grh/src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean` (declaration
  `New.Variety.exists_comp_eq_tau_smul_id`); Apache 2.0, Copyright 2026 Anthropic, PBC. Generalized
  from `A_inf`, `wittOfMaxIdeal`, `tau`, and `S` to an arbitrary ideal `I` of a commutative
  semiring `R`, an element `t ∈ I`, an `S`-module `M`, and base change to an `S`-algebra `K` in
  which `t` becomes a unit.
-/

public section

open scoped TensorProduct

namespace TensorProduct.AlgebraTensorModule

section IdealSection

variable (R S M : Type*) [CommSemiring R] [Semiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M]

/-- The `S`-linear multiplication map `M ⊗[R] I →ₗ[S] M` sending `m ⊗ₜ x` to `(x : R) • m`. -/
def idealMul (I : Ideal R) : M ⊗[R] I →ₗ[S] M :=
  (AlgebraTensorModule.rid R S M).toLinearMap.comp (AlgebraTensorModule.lTensor S M I.subtype)

@[simp]
theorem idealMul_tmul (I : Ideal R) (m : M) (x : I) :
    idealMul R S M I (m ⊗ₜ[R] x) = (x : R) • m := by
  simp [idealMul]

/-- For `t ∈ I`, the `S`-linear map `M →ₗ[S] M ⊗[R] I` sending `m` to `m ⊗ₜ ⟨t, ht⟩`. -/
def idealSection {I : Ideal R} {t : R} (ht : t ∈ I) : M →ₗ[S] M ⊗[R] I :=
  (AlgebraTensorModule.mk R S M I).flip ⟨t, ht⟩

@[simp]
theorem idealSection_apply {I : Ideal R} {t : R} (ht : t ∈ I) (m : M) :
    idealSection R S M ht m = m ⊗ₜ[R] (⟨t, ht⟩ : I) := by
  simp [idealSection]

end IdealSection

section IdealSectionComm

variable (R S M : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M]

/-- Composing `idealMul` followed by `idealSection` equals scalar multiplication by
`algebraMap R S t`. -/
theorem idealSection_comp_idealMul {I : Ideal R} {t : R} (ht : t ∈ I) :
    idealSection R S M ht ∘ₗ idealMul R S M I = algebraMap R S t • LinearMap.id := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro m x
  have hcomm : (x : R) • (⟨t, ht⟩ : I) = t • x := Subtype.ext (mul_comm (x : R) t)
  simp [← tmul_smul, hcomm, Algebra.smul_def]

/-- Composing `idealSection` followed by `idealMul` equals scalar multiplication by
`algebraMap R S t`. -/
theorem idealMul_comp_idealSection {I : Ideal R} {t : R} (ht : t ∈ I) :
    idealMul R S M I ∘ₗ idealSection R S M ht = algebraMap R S t • LinearMap.id := by
  ext m
  simp [algebraMap_smul]

/-- If `t ∈ I` maps to a unit in `S`, then `idealMul` is an `S`-linear equivalence
`M ⊗[R] I ≃ₗ[S] M`. -/
noncomputable def idealMulEquivOfIsUnit {I : Ideal R} {t : R} (ht : t ∈ I)
    (hu : IsUnit (algebraMap R S t)) : M ⊗[R] I ≃ₗ[S] M :=
  LinearEquiv.ofLinearMap (idealMul R S M I)
    ((hu.unit⁻¹ : Sˣ) • idealSection R S M ht)
    (by
      rw [LinearMap.comp_smul, idealMul_comp_idealSection, ← smul_assoc,
        Units.smul_def, smul_eq_mul, IsUnit.val_inv_mul, one_smul])
    (by
      rw [LinearMap.smul_comp, idealSection_comp_idealMul, ← smul_assoc,
        Units.smul_def, smul_eq_mul, IsUnit.val_inv_mul, one_smul])

@[simp]
theorem idealMulEquivOfIsUnit_toLinearMap {I : Ideal R} {t : R} (ht : t ∈ I)
    (hu : IsUnit (algebraMap R S t)) :
    (idealMulEquivOfIsUnit R S M ht hu).toLinearMap = idealMul R S M I := by
  simp [idealMulEquivOfIsUnit]

@[simp]
theorem idealMulEquivOfIsUnit_apply {I : Ideal R} {t : R} (ht : t ∈ I)
    (hu : IsUnit (algebraMap R S t)) (y : M ⊗[R] I) :
    idealMulEquivOfIsUnit R S M ht hu y = idealMul R S M I y := by
  simp [idealMulEquivOfIsUnit]

@[simp]
theorem idealMulEquivOfIsUnit_symm_apply {I : Ideal R} {t : R} (ht : t ∈ I)
    (hu : IsUnit (algebraMap R S t)) (m : M) :
    (idealMulEquivOfIsUnit R S M ht hu).symm m = (hu.unit⁻¹ : Sˣ) • idealSection R S M ht m := by
  simp [idealMulEquivOfIsUnit]

/-- If `t ∈ I` maps to a unit in `S`, then `idealMul : M ⊗[R] I →ₗ[S] M` is bijective. -/
theorem bijective_idealMul_of_isUnit {I : Ideal R} {t : R} (ht : t ∈ I)
    (hu : IsUnit (algebraMap R S t)) : Function.Bijective (idealMul R S M I) :=
  (idealMulEquivOfIsUnit R S M ht hu).bijective

end IdealSectionComm

section BaseChange

variable (R S K M N : Type*) [CommSemiring R] [CommSemiring S] [CommSemiring K]
  [Algebra R S] [Algebra R K] [Algebra S K] [IsScalarTower R S K]
  [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M]
  [AddCommMonoid N] [Module S N] [Module K N] [IsScalarTower S K N]

/-- After tensoring on the left with a `K`-module `N` over `S`, composing `idealMul` followed by
`idealSection` equals scalar multiplication by `algebraMap R K t`. -/
theorem lTensor_idealSection_comp_lTensor_idealMul {I : Ideal R} {t : R} (ht : t ∈ I) :
    AlgebraTensorModule.lTensor K N (idealSection R S M ht) ∘ₗ
        AlgebraTensorModule.lTensor K N (idealMul R S M I) =
      algebraMap R K t • LinearMap.id := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro n y
  have hcomp := LinearMap.congr_fun (idealSection_comp_idealMul R S M ht) y
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hcomp ⊢
  rw [AlgebraTensorModule.lTensor_tmul, AlgebraTensorModule.lTensor_tmul, hcomp, tmul_smul,
    ← algebraMap_smul K (algebraMap R S t), ← IsScalarTower.algebraMap_apply R S K t]

/-- After tensoring on the left with a `K`-module `N` over `S`, composing `idealSection` followed
by `idealMul` equals scalar multiplication by `algebraMap R K t`. -/
theorem lTensor_idealMul_comp_lTensor_idealSection {I : Ideal R} {t : R} (ht : t ∈ I) :
    AlgebraTensorModule.lTensor K N (idealMul R S M I) ∘ₗ
        AlgebraTensorModule.lTensor K N (idealSection R S M ht) =
      algebraMap R K t • LinearMap.id := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro n m
  have hcomp := LinearMap.congr_fun (idealMul_comp_idealSection R S M ht) m
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hcomp ⊢
  rw [AlgebraTensorModule.lTensor_tmul, AlgebraTensorModule.lTensor_tmul, hcomp, tmul_smul,
    ← algebraMap_smul K (algebraMap R S t), ← IsScalarTower.algebraMap_apply R S K t]

/-- If `t ∈ I` maps to a unit in `K`, then tensoring `idealMul : M ⊗[R] I →ₗ[S] M` on the left
with any `K`-module `N` over `S` yields a `K`-linear equivalence
`N ⊗[S] (M ⊗[R] I) ≃ₗ[K] N ⊗[S] M`. -/
noncomputable def lTensorIdealMulEquivOfIsUnit {I : Ideal R} {t : R} (ht : t ∈ I)
    (hu : IsUnit (algebraMap R K t)) : N ⊗[S] (M ⊗[R] I) ≃ₗ[K] N ⊗[S] M :=
  LinearEquiv.ofLinearMap (AlgebraTensorModule.lTensor K N (idealMul R S M I))
    ((hu.unit⁻¹ : Kˣ) • AlgebraTensorModule.lTensor K N (idealSection R S M ht))
    (by
      rw [LinearMap.comp_smul, lTensor_idealMul_comp_lTensor_idealSection, ← smul_assoc,
        Units.smul_def, smul_eq_mul, IsUnit.val_inv_mul, one_smul])
    (by
      rw [LinearMap.smul_comp, lTensor_idealSection_comp_lTensor_idealMul, ← smul_assoc,
        Units.smul_def, smul_eq_mul, IsUnit.val_inv_mul, one_smul])

@[simp]
theorem lTensorIdealMulEquivOfIsUnit_toLinearMap {I : Ideal R} {t : R} (ht : t ∈ I)
    (hu : IsUnit (algebraMap R K t)) :
    (lTensorIdealMulEquivOfIsUnit R S K M N ht hu).toLinearMap =
      AlgebraTensorModule.lTensor K N (idealMul R S M I) := by
  simp [lTensorIdealMulEquivOfIsUnit]

@[simp]
theorem lTensorIdealMulEquivOfIsUnit_apply {I : Ideal R} {t : R} (ht : t ∈ I)
    (hu : IsUnit (algebraMap R K t)) (x : N ⊗[S] (M ⊗[R] I)) :
    lTensorIdealMulEquivOfIsUnit R S K M N ht hu x =
      AlgebraTensorModule.lTensor K N (idealMul R S M I) x := by
  simp [lTensorIdealMulEquivOfIsUnit]

@[simp]
theorem lTensorIdealMulEquivOfIsUnit_symm_apply {I : Ideal R} {t : R} (ht : t ∈ I)
    (hu : IsUnit (algebraMap R K t)) (x : N ⊗[S] M) :
    (lTensorIdealMulEquivOfIsUnit R S K M N ht hu).symm x =
      (hu.unit⁻¹ : Kˣ) • AlgebraTensorModule.lTensor K N (idealSection R S M ht) x := by
  simp [lTensorIdealMulEquivOfIsUnit]

/-- If `t ∈ I` maps to a unit in `K`, then `lTensor K N (idealMul R S M I)` is bijective. -/
theorem bijective_lTensor_idealMul_of_isUnit {I : Ideal R} {t : R} (ht : t ∈ I)
    (hu : IsUnit (algebraMap R K t)) :
    Function.Bijective (AlgebraTensorModule.lTensor K N (idealMul R S M I)) :=
  (lTensorIdealMulEquivOfIsUnit R S K M N ht hu).bijective

end BaseChange

end TensorProduct.AlgebraTensorModule
