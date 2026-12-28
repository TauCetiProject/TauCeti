/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Ideal.Defs
public import TauCeti.LinearAlgebra.TensorProduct.Tower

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

Its proofs go through the general `lTensorEquivOfCompEqSmul` in
`TauCeti.LinearAlgebra.TensorProduct.Tower`.

For the base change in the other factor, `rTensor_comp_rTensor_eq_smul_id` says that maps composing
to a scalar still do so after `- ⊗[R] P`, and `rTensor_comp_lTensor_comm` that maps on the two
factors commute.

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

section RTensor

variable {R S M N : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M]
  [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N]

/-- An `S`-linear map on the left factor of a tensor product over `R` commutes with an `R`-linear
map on the right factor, as `S`-linear maps. -/
theorem rTensor_comp_lTensor_comm {P Q : Type*} [AddCommMonoid P] [Module R P] [AddCommMonoid Q]
    [Module R Q] (f : M →ₗ[S] N) (g : P →ₗ[R] Q) :
    rTensor R Q f ∘ₗ lTensor S M g = lTensor S N g ∘ₗ rTensor R P f :=
  AlgebraTensorModule.ext fun _ _ ↦ by simp

/-- If `g ∘ₗ f = s • id`, then the same holds after tensoring on the right with an
`R`-module `P`. -/
theorem rTensor_comp_rTensor_eq_smul_id (P : Type*) [AddCommMonoid P] [Module R P]
    {f : M →ₗ[S] N} {g : N →ₗ[S] M} {s : S} (h : g ∘ₗ f = s • LinearMap.id) :
    rTensor R P g ∘ₗ rTensor R P f = s • LinearMap.id := by
  refine AlgebraTensorModule.ext fun x y ↦ ?_
  simpa [smul_tmul'] using congrArg (· ⊗ₜ[R] y) (LinearMap.congr_fun h x)

end RTensor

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
  rw [lTensor_comp_lTensor_eq_smul_id K N (idealSection_comp_idealMul R S M ht),
    ← IsScalarTower.algebraMap_apply R S K t]

/-- After tensoring on the left with a `K`-module `N` over `S`, composing `idealSection` followed
by `idealMul` equals scalar multiplication by `algebraMap R K t`. -/
theorem lTensor_idealMul_comp_lTensor_idealSection {I : Ideal R} {t : R} (ht : t ∈ I) :
    AlgebraTensorModule.lTensor K N (idealMul R S M I) ∘ₗ
        AlgebraTensorModule.lTensor K N (idealSection R S M ht) =
      algebraMap R K t • LinearMap.id := by
  rw [lTensor_comp_lTensor_eq_smul_id K N (idealMul_comp_idealSection R S M ht),
    ← IsScalarTower.algebraMap_apply R S K t]

/-- If `t ∈ I` maps to a unit in `K`, then tensoring `idealMul : M ⊗[R] I →ₗ[S] M` on the left
with any `K`-module `N` over `S` yields a `K`-linear equivalence
`N ⊗[S] (M ⊗[R] I) ≃ₗ[K] N ⊗[S] M`. -/
noncomputable def lTensorIdealMulEquivOfIsUnit {I : Ideal R} {t : R} (ht : t ∈ I)
    (hu : IsUnit (algebraMap R K t)) : N ⊗[S] (M ⊗[R] I) ≃ₗ[K] N ⊗[S] M :=
  lTensorEquivOfCompEqSmul K N (idealMul R S M I) (idealSection R S M ht)
    (idealSection_comp_idealMul R S M ht) (idealMul_comp_idealSection R S M ht)
    (by rwa [← IsScalarTower.algebraMap_apply R S K t])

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
      (hu.unit⁻¹ : Kˣ) • AlgebraTensorModule.lTensor K N (idealSection R S M ht) x :=
  lTensorEquivOfCompEqSmul_symm_apply_of_val_eq K N _ _ _ _ _ hu.unit
    (by rw [IsUnit.unit_spec, IsScalarTower.algebraMap_apply R S K t]) x

/-- If `t ∈ I` maps to a unit in `K`, then `lTensor K N (idealMul R S M I)` is bijective. -/
theorem bijective_lTensor_idealMul_of_isUnit {I : Ideal R} {t : R} (ht : t ∈ I)
    (hu : IsUnit (algebraMap R K t)) :
    Function.Bijective (AlgebraTensorModule.lTensor K N (idealMul R S M I)) := by
  rw [show ⇑(AlgebraTensorModule.lTensor K N (idealMul R S M I)) =
      ⇑(lTensorIdealMulEquivOfIsUnit R S K M N ht hu) from
    funext fun x ↦ (lTensorIdealMulEquivOfIsUnit_apply R S K M N ht hu x).symm]
  exact (lTensorIdealMulEquivOfIsUnit R S K M N ht hu).bijective

end BaseChange

end TensorProduct.AlgebraTensorModule
