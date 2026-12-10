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

This base change is an instance of a general fact: if `S`-linear maps `f : P →ₗ[S] Q` and
`g : Q →ₗ[S] P` compose to `s • id` in both orders, their base changes compose to
`algebraMap S K s • id` (`lTensor_comp_eq_smul_id`), so `lTensor K N f` is a `K`-linear
equivalence `N ⊗[S] P ≃ₗ[K] N ⊗[S] Q` once `algebraMap S K s` is a unit
(`lTensorEquivOfCompEqSmul`).

## References

* [ShortProof]: `grh-lean`,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207>, file
  `grh/src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean` (declaration
  `New.Variety.exists_comp_eq_tau_smul_id`); Apache 2.0, Copyright 2026 Anthropic, PBC. Generalized
  from `A_inf`, `wittOfMaxIdeal`, `tau`, and `S` to an arbitrary ideal `I` of a commutative
  semiring `R`, an element `t ∈ I`, an `S`-module `M`, and base change to an `S`-algebra `K` in
  which `t` becomes a unit.
* The `ScalarIsogeny` section is adapted from
  https://github.com/TauCetiProject/TauCeti/pull/53252 (weiwensangsang), after `grh-lean`'s
  `New.Variety.nonempty_completion_wittOfMaxIdeal_iso` in the same file (Apache 2.0, Copyright
  2026 Anthropic, PBC).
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

section ScalarIsogeny

variable {S : Type*} (K : Type*) [CommSemiring S] [CommSemiring K] [Algebra S K]
  {P Q : Type*} [AddCommMonoid P] [Module S P] [AddCommMonoid Q] [Module S Q]
  (N : Type*) [AddCommMonoid N] [Module S N] [Module K N] [IsScalarTower S K N] {s : S}

/-- If `g ∘ₗ f = s • id`, then after tensoring on the left with a `K`-module `N` over `S` the
base changes compose to scalar multiplication by `algebraMap S K s`. -/
theorem lTensor_comp_eq_smul_id {f : P →ₗ[S] Q} {g : Q →ₗ[S] P}
    (hgf : g ∘ₗ f = s • LinearMap.id) :
    lTensor K N g ∘ₗ lTensor K N f = algebraMap S K s • LinearMap.id := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro n p
  have hcomp := LinearMap.congr_fun hgf p
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hcomp ⊢
  rw [lTensor_tmul, lTensor_tmul, hcomp, tmul_smul, ← algebraMap_smul K s]

/-- If `S`-linear maps `f` and `g` compose to `s • id` in both orders and `algebraMap S K s` is a
unit, then tensoring on the left with a `K`-module `N` over `S` turns `f` into a `K`-linear
equivalence `N ⊗[S] P ≃ₗ[K] N ⊗[S] Q`, with inverse `(algebraMap S K s)⁻¹ • lTensor K N g`. -/
noncomputable def lTensorEquivOfCompEqSmul (f : P →ₗ[S] Q) (g : Q →ₗ[S] P)
    (hgf : g ∘ₗ f = s • LinearMap.id) (hfg : f ∘ₗ g = s • LinearMap.id)
    (hu : IsUnit (algebraMap S K s)) : N ⊗[S] P ≃ₗ[K] N ⊗[S] Q :=
  LinearEquiv.ofLinearMap (lTensor K N f) ((hu.unit⁻¹ : Kˣ) • lTensor K N g)
    (by rw [LinearMap.comp_smul, lTensor_comp_eq_smul_id K N hfg, ← smul_assoc, hu.inv_smul,
      one_smul])
    (by rw [LinearMap.smul_comp, lTensor_comp_eq_smul_id K N hgf, ← smul_assoc, hu.inv_smul,
      one_smul])

@[simp]
theorem lTensorEquivOfCompEqSmul_toLinearMap (f : P →ₗ[S] Q) (g : Q →ₗ[S] P)
    (hgf : g ∘ₗ f = s • LinearMap.id) (hfg : f ∘ₗ g = s • LinearMap.id)
    (hu : IsUnit (algebraMap S K s)) :
    (lTensorEquivOfCompEqSmul K N f g hgf hfg hu).toLinearMap = lTensor K N f :=
  (rfl)

@[simp]
theorem lTensorEquivOfCompEqSmul_apply (f : P →ₗ[S] Q) (g : Q →ₗ[S] P)
    (hgf : g ∘ₗ f = s • LinearMap.id) (hfg : f ∘ₗ g = s • LinearMap.id)
    (hu : IsUnit (algebraMap S K s)) (x : N ⊗[S] P) :
    lTensorEquivOfCompEqSmul K N f g hgf hfg hu x = lTensor K N f x :=
  (rfl)

@[simp]
theorem lTensorEquivOfCompEqSmul_symm_apply (f : P →ₗ[S] Q) (g : Q →ₗ[S] P)
    (hgf : g ∘ₗ f = s • LinearMap.id) (hfg : f ∘ₗ g = s • LinearMap.id)
    (hu : IsUnit (algebraMap S K s)) (x : N ⊗[S] Q) :
    (lTensorEquivOfCompEqSmul K N f g hgf hfg hu).symm x =
      (hu.unit⁻¹ : Kˣ) • lTensor K N g x :=
  (rfl)

end ScalarIsogeny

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
  rw [lTensor_comp_eq_smul_id K N (idealSection_comp_idealMul R S M ht),
    ← IsScalarTower.algebraMap_apply R S K t]

/-- After tensoring on the left with a `K`-module `N` over `S`, composing `idealSection` followed
by `idealMul` equals scalar multiplication by `algebraMap R K t`. -/
theorem lTensor_idealMul_comp_lTensor_idealSection {I : Ideal R} {t : R} (ht : t ∈ I) :
    AlgebraTensorModule.lTensor K N (idealMul R S M I) ∘ₗ
        AlgebraTensorModule.lTensor K N (idealSection R S M ht) =
      algebraMap R K t • LinearMap.id := by
  rw [lTensor_comp_eq_smul_id K N (idealMul_comp_idealSection R S M ht),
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
      (hu.unit⁻¹ : Kˣ) • AlgebraTensorModule.lTensor K N (idealSection R S M ht) x := by
  rw [lTensorIdealMulEquivOfIsUnit, lTensorEquivOfCompEqSmul_symm_apply]
  -- The two units differ only in the proof that `algebraMap R K t` is a unit.
  congr 1
  exact congrArg Inv.inv (Units.ext (by simp [IsScalarTower.algebraMap_apply R S K t]))

/-- If `t ∈ I` maps to a unit in `K`, then `lTensor K N (idealMul R S M I)` is bijective. -/
theorem bijective_lTensor_idealMul_of_isUnit {I : Ideal R} {t : R} (ht : t ∈ I)
    (hu : IsUnit (algebraMap R K t)) :
    Function.Bijective (AlgebraTensorModule.lTensor K N (idealMul R S M I)) :=
  (lTensorIdealMulEquivOfIsUnit R S K M N ht hu).bijective

end BaseChange

end TensorProduct.AlgebraTensorModule
