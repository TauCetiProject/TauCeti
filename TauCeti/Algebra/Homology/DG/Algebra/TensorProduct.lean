/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Basic
public import TauCeti.Algebra.Homology.DG.Ungraded
public import TauCeti.RingTheory.GradedAlgebra.TensorProduct

import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Ring.NegOnePow

/-!
# Tensor products of differential graded algebras

The tensor product of two differential graded algebras `(A, d_A)` and `(B, d_B)` is Mathlib's
Koszul-signed graded tensor product `𝒜 ᵍ⊗[R] ℬ`, graded by total degree, with the differential

`d (a ᵍ⊗ₜ b) = d_A a ᵍ⊗ₜ b + (-1) ^ |a| • (a ᵍ⊗ₜ d_B b)`.

The sign is the one forced by the Koszul rule `(f ⊗ g) (x ⊗ y) = (-1) ^ (|g| |x|) f x ⊗ g y` for
tensor products of homogeneous maps: the differential is `d_A ⊗ 1` plus `1 ⊗ d_B`, and since `d_B`
has degree one the second summand carries the twist `a ↦ (-1) ^ |a| a` on the left factor.

## Main definitions

* `TauCeti.dgTensorDifferential`: the differential of the tensor product.
* `TauCeti.dgTensorIncludeLeft` and `TauCeti.dgTensorIncludeRight`: the inclusions of the two
  factors, as morphisms of differential graded algebras.
* `TauCeti.dgTensorLift`: the morphism of differential graded algebras out of the tensor product
  induced by two morphisms whose images satisfy the Koszul commutation rule.
* `TauCeti.dgTensorMap`: the tensor product `f ⊗ g` of two morphisms of differential graded
  algebras.

## Main results

* `TauCeti.isDGAlgebra_gradedTensorGrading`: the graded tensor product of two differential graded
  algebras is a differential graded algebra for the total-degree grading.
* `TauCeti.dgTensorDifferential_tmul_of_mem`: the sign rule on pure tensors with a homogeneous
  left factor.
* `TauCeti.dgTensorDifferential_comm`: Mathlib's Koszul symmetry
  `GradedTensorProduct.comm` commutes with the tensor differential.
* `TauCeti.dgTensorAlgHom_ext`: morphisms of differential graded algebras out of the tensor product
  are determined by their restrictions to the two factors.
* `TauCeti.isDGAlgebra_ungradedTensorDifferential`: in characteristic two the Koszul sign is `1`,
  and the ordinary tensor product `A ⊗[R] B`, graded by total degree, with the differential
  `d_A ⊗ 1 + 1 ⊗ d_B`, is a differential graded algebra.

Only the left factor of a pure tensor has to be homogeneous for the sign rule, and only the left
factor of a product has to be homogeneous for the Leibniz rule, exactly as in the one-factor
Leibniz axiom `TauCeti.IsDGAlgebra.leibniz`.

## References

* B. Keller, *Introduction to A-infinity algebras and modules*, Section 3.1.
* N. Bourbaki, *Algebra I*, Chapter III, §4.7, example (2).
-/

public section

open scoped DirectSum TensorProduct

namespace TauCeti

universe uR uA uB uC

variable {R : Type uR} {A : Type uA} {B : Type uB}
  [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]

variable (𝒜 : ℤ → Submodule R A) (ℬ : ℤ → Submodule R B) [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

/-- The differential of the tensor product of two differential graded algebras: the sum of
`d_A ⊗ 1` and of `d_B` preceded, on the left factor, by the Koszul twist `a ↦ (-1) ^ |a| a`. -/
noncomputable def dgTensorDifferential (dA : A →ₗ[R] A) (dB : B →ₗ[R] B) :
    (𝒜 ᵍ⊗[R] ℬ) →ₗ[R] (𝒜 ᵍ⊗[R] ℬ) :=
  (GradedTensorProduct.of R 𝒜 ℬ).toLinearMap ∘ₗ
    (TensorProduct.map dA LinearMap.id +
      TensorProduct.map ((InternalGrading.ofDecomposition 𝒜).koszulTwist 1) dB) ∘ₗ
    (GradedTensorProduct.of R 𝒜 ℬ).symm.toLinearMap

variable {𝒜 ℬ} {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}

/-- The differential of a tensor product, evaluated on a pure tensor. -/
@[simp]
theorem dgTensorDifferential_tmul (a : A) (b : B) :
    dgTensorDifferential 𝒜 ℬ dA dB (a ᵍ⊗ₜ[R] b) =
      dA a ᵍ⊗ₜ[R] b + (InternalGrading.ofDecomposition 𝒜).koszulTwist 1 a ᵍ⊗ₜ[R] dB b := by
  simp [dgTensorDifferential, GradedTensorProduct.tmul]

/-- Through the identification `GradedTensorProduct.of` of `𝒜 ᵍ⊗[R] ℬ` with the ungraded tensor
product, the differential of the tensor product is `d_A ⊗ 1 + τ ⊗ d_B`, where `τ` is the Koszul
twist `a ↦ (-1) ^ |a| a`. -/
theorem dgTensorDifferential_of (v : A ⊗[R] B) :
    dgTensorDifferential 𝒜 ℬ dA dB (GradedTensorProduct.of R 𝒜 ℬ v) =
      GradedTensorProduct.of R 𝒜 ℬ ((dA.rTensor B +
        TensorProduct.map ((InternalGrading.ofDecomposition 𝒜).koszulTwist 1) dB) v) := by
  simp [dgTensorDifferential, LinearMap.rTensor]

/-- The sign rule for the differential of a tensor product on a pure tensor with homogeneous left
factor: `d (a ᵍ⊗ₜ b) = d_A a ᵍ⊗ₜ b + (-1) ^ |a| • (a ᵍ⊗ₜ d_B b)`. -/
theorem dgTensorDifferential_tmul_of_mem {p : ℤ} {a : A} (ha : a ∈ 𝒜 p) (b : B) :
    dgTensorDifferential 𝒜 ℬ dA dB (a ᵍ⊗ₜ[R] b) =
      dA a ᵍ⊗ₜ[R] b + p.negOnePow • (a ᵍ⊗ₜ[R] dB b : 𝒜 ᵍ⊗[R] ℬ) := by
  rw [dgTensorDifferential_tmul,
    (InternalGrading.ofDecomposition 𝒜).koszulTwist_apply_of_mem
      (by simpa only [InternalGrading.ofDecomposition_piece] using ha) 1]
  congr 1
  rw [gradedTensor_smul_tmul, negOnePow_smul_eq_negOnePowCast_smul (R := R),
    negOnePowCast_eq_intCast, one_mul]

/-- When `d_B` annihilates `1`, the differential of `a ᵍ⊗ₜ 1` is `d_A a ᵍ⊗ₜ 1`. -/
theorem dgTensorDifferential_tmul_one (hB : dB 1 = 0) (a : A) :
    dgTensorDifferential 𝒜 ℬ dA dB (a ᵍ⊗ₜ[R] (1 : B)) = dA a ᵍ⊗ₜ[R] (1 : B) := by
  rw [dgTensorDifferential_tmul, hB, gradedTensor_tmul_zero, add_zero]

/-- When `d_A` annihilates `1`, the differential of `1 ᵍ⊗ₜ b` is `1 ᵍ⊗ₜ d_B b`. -/
theorem dgTensorDifferential_one_tmul (hA : dA 1 = 0) (b : B) :
    dgTensorDifferential 𝒜 ℬ dA dB ((1 : A) ᵍ⊗ₜ[R] b) = (1 : A) ᵍ⊗ₜ[R] dB b := by
  rw [dgTensorDifferential_tmul_of_mem (SetLike.one_mem_graded 𝒜), hA, gradedTensor_zero_tmul,
    zero_add, Int.negOnePow_zero, one_smul]

/-- The Koszul symmetry of the graded tensor product commutes with its differential whenever
the two factor maps have degree one. -/
theorem dgTensorDifferential_comm (hA : ∀ {i a}, a ∈ 𝒜 i → dA a ∈ 𝒜 (i + 1))
    (hB : ∀ {j b}, b ∈ ℬ j → dB b ∈ ℬ (j + 1))
    (x : 𝒜 ᵍ⊗[R] ℬ) :
    dgTensorDifferential ℬ 𝒜 dB dA (GradedTensorProduct.comm 𝒜 ℬ x) =
      GradedTensorProduct.comm 𝒜 ℬ (dgTensorDifferential 𝒜 ℬ dA dB x) := by
  have key : dgTensorDifferential ℬ 𝒜 dB dA ∘ₗ
        (GradedTensorProduct.comm 𝒜 ℬ).toLinearMap =
      (GradedTensorProduct.comm 𝒜 ℬ).toLinearMap ∘ₗ dgTensorDifferential 𝒜 ℬ dA dB := by
    refine gradedTensor_linearMap_ext 𝒜 ℬ fun i j a ha b hb ↦ ?_
    have hda : dA a ∈ 𝒜 (i + 1) := hA ha
    have hdb : dB b ∈ ℬ (j + 1) := hB hb
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]
    rw [GradedTensorProduct.comm_coe_tmul_coe 𝒜 ℬ ⟨a, ha⟩ ⟨b, hb⟩,
      map_zsmul_unit, dgTensorDifferential_tmul_of_mem hb,
      dgTensorDifferential_tmul_of_mem ha, map_add, map_zsmul_unit,
      GradedTensorProduct.comm_coe_tmul_coe 𝒜 ℬ ⟨dA a, hda⟩ ⟨b, hb⟩,
      GradedTensorProduct.comm_coe_tmul_coe 𝒜 ℬ ⟨a, ha⟩ ⟨dB b, hdb⟩]
    have hs : i.negOnePow * ((j + 1) * i).negOnePow = (j * i).negOnePow := by
      rw [add_mul, one_mul, Int.negOnePow_add]
      rw [mul_left_comm i.negOnePow (j * i).negOnePow i.negOnePow,
        Int.units_mul_self, mul_one]
    simp only [← Int.negOnePow_def, smul_add, smul_smul, hs,
      mul_add, mul_one, Int.negOnePow_add]
    exact add_comm _ _
  exact LinearMap.congr_fun key x

/-- The sign rule for the differential of a tensor product, with the sign written as a scalar of
the ground ring. -/
private theorem dgTensorDifferential_tmul_of_mem' {p : ℤ} {a : A} (ha : a ∈ 𝒜 p) (b : B) :
    dgTensorDifferential 𝒜 ℬ dA dB (a ᵍ⊗ₜ[R] b) =
      dA a ᵍ⊗ₜ[R] b + (((p.negOnePow : ℤ) : R)) • (a ᵍ⊗ₜ[R] dB b : 𝒜 ᵍ⊗[R] ℬ) := by
  rw [dgTensorDifferential_tmul_of_mem ha,
    negOnePow_smul_eq_negOnePowCast_smul (R := R), negOnePowCast_eq_intCast]

/-- The Leibniz rule of the tensor product, on two pure tensors of homogeneous elements. -/
private theorem dgTensorDifferential_leibniz_tmul (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB)
    {p q p' : ℤ} {a a' : A} {b : B}
    (ha : a ∈ 𝒜 p) (hb : b ∈ ℬ q) (ha' : a' ∈ 𝒜 p') (b' : B) :
    dgTensorDifferential 𝒜 ℬ dA dB ((a ᵍ⊗ₜ[R] b) * (a' ᵍ⊗ₜ[R] b') : 𝒜 ᵍ⊗[R] ℬ) =
      dgTensorDifferential 𝒜 ℬ dA dB (a ᵍ⊗ₜ[R] b) * (a' ᵍ⊗ₜ[R] b') +
        (((p + q).negOnePow : ℤ) : R) •
          ((a ᵍ⊗ₜ[R] b) * dgTensorDifferential 𝒜 ℬ dA dB (a' ᵍ⊗ₜ[R] b')) := by
  rw [GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 ℬ a ⟨b, hb⟩ ⟨a', ha'⟩ b',
    ← Int.negOnePow_def, negOnePow_smul_eq_negOnePowCast_smul (R := R),
    negOnePowCast_eq_intCast, map_smul,
    dgTensorDifferential_tmul_of_mem' (SetLike.mul_mem_graded ha ha'),
    hA.leibniz ha a', hB.leibniz hb b']
  rw [dgTensorDifferential_tmul_of_mem' ha, dgTensorDifferential_tmul_of_mem' ha']
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  rw [GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 ℬ (dA a) ⟨b, hb⟩ ⟨a', ha'⟩ b',
    GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 ℬ a ⟨dB b, hB.map_mem hb⟩ ⟨a', ha'⟩ b',
    GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 ℬ a ⟨b, hb⟩ ⟨dA a', hA.map_mem ha'⟩ b',
    GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 ℬ a ⟨b, hb⟩ ⟨a', ha'⟩ (dB b')]
  simp only [← Int.negOnePow_def, negOnePow_smul_eq_negOnePowCast_smul (R := R),
    negOnePowCast_eq_intCast, gradedTensor_add_tmul, gradedTensor_tmul_add,
    gradedTensor_smul_tmul, gradedTensor_tmul_smul, smul_add, smul_smul]
  have hq : ((q.negOnePow : ℤ) : R) * ((q.negOnePow : ℤ) : R) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add, Int.negOnePow_even _ ⟨q, rfl⟩]
    norm_num
  have h_left_degree : (q + 1) * p' = q * p' + p' := by ring
  have h_right_degree : q * (p' + 1) = q * p' + q := by ring
  simp only [h_left_degree, h_right_degree, Int.negOnePow_add, Units.val_mul, Int.cast_mul]
  match_scalars
  · ring
  · linear_combination (-(((q * p').negOnePow : ℤ) : R) * ((p.negOnePow : ℤ) : R)) * hq
  · ring
  · ring

/-- The Leibniz rule of the tensor product, for a homogeneous pure tensor on the left and an
arbitrary element on the right. -/
private theorem dgTensorDifferential_leibniz_tmul_left (hA : IsDGAlgebra 𝒜 dA)
    (hB : IsDGAlgebra ℬ dB) {p q : ℤ} {a : A} {b : B} (ha : a ∈ 𝒜 p) (hb : b ∈ ℬ q)
    (y : 𝒜 ᵍ⊗[R] ℬ) :
    dgTensorDifferential 𝒜 ℬ dA dB ((a ᵍ⊗ₜ[R] b) * y) =
      dgTensorDifferential 𝒜 ℬ dA dB (a ᵍ⊗ₜ[R] b) * y +
        (((p + q).negOnePow : ℤ) : R) •
          ((a ᵍ⊗ₜ[R] b) * dgTensorDifferential 𝒜 ℬ dA dB y) := by
  have key : (dgTensorDifferential 𝒜 ℬ dA dB ∘ₗ
        GradedTensorProduct.mulHom 𝒜 ℬ (a ᵍ⊗ₜ[R] b) : (𝒜 ᵍ⊗[R] ℬ) →ₗ[R] (𝒜 ᵍ⊗[R] ℬ)) =
      GradedTensorProduct.mulHom 𝒜 ℬ (dgTensorDifferential 𝒜 ℬ dA dB (a ᵍ⊗ₜ[R] b)) +
        (((p + q).negOnePow : ℤ) : R) •
          (GradedTensorProduct.mulHom 𝒜 ℬ (a ᵍ⊗ₜ[R] b) ∘ₗ
            dgTensorDifferential 𝒜 ℬ dA dB) := by
    refine gradedTensor_linearMap_ext 𝒜 ℬ fun p' q' a' ha' b' _ ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      ← GradedTensorProduct.mul_def]
    exact dgTensorDifferential_leibniz_tmul hA hB ha hb ha' b'
  simpa only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    ← GradedTensorProduct.mul_def] using LinearMap.congr_fun key y

/-- The tensor product of two differential graded algebras is a differential graded algebra: the
total-degree grading of `𝒜 ᵍ⊗[R] ℬ` and the differential
`d (a ᵍ⊗ₜ b) = d_A a ᵍ⊗ₜ b + (-1) ^ |a| • (a ᵍ⊗ₜ d_B b)` satisfy the degree, square-zero, and
graded Leibniz axioms. -/
theorem isDGAlgebra_gradedTensorGrading (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB) :
    IsDGAlgebra (gradedTensorGrading 𝒜 ℬ) (dgTensorDifferential 𝒜 ℬ dA dB) where
  map_mem {n x} hx := by
    refine gradedTensorGrading_le 𝒜 ℬ (C := Submodule.comap (dgTensorDifferential 𝒜 ℬ dA dB)
      (gradedTensorGrading 𝒜 ℬ (n + 1))) (fun p a ha b hb ↦ ?_) hx
    rw [Submodule.mem_comap, dgTensorDifferential_tmul_of_mem' ha]
    refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_)
    · have h_degree : p + 1 + (n - p) = n + 1 := by ring
      simpa only [h_degree] using tmul_mem_gradedTensorGrading 𝒜 ℬ (hA.map_mem ha) hb
    · have h_degree : p + (n - p + 1) = n + 1 := by ring
      simpa only [h_degree] using tmul_mem_gradedTensorGrading 𝒜 ℬ ha (hB.map_mem hb)
  sq_zero x := by
    have key : (dgTensorDifferential 𝒜 ℬ dA dB ∘ₗ dgTensorDifferential 𝒜 ℬ dA dB :
        (𝒜 ᵍ⊗[R] ℬ) →ₗ[R] (𝒜 ᵍ⊗[R] ℬ)) = 0 := by
      refine gradedTensor_linearMap_ext 𝒜 ℬ fun p q a ha b _ ↦ ?_
      rw [LinearMap.comp_apply, dgTensorDifferential_tmul_of_mem' ha, map_add, map_smul,
        dgTensorDifferential_tmul_of_mem' (hA.map_mem ha),
        dgTensorDifferential_tmul_of_mem' ha, hA.sq_zero, hB.sq_zero, Int.negOnePow_succ]
      simp only [gradedTensor_zero_tmul, gradedTensor_tmul_zero, Units.val_neg, Int.cast_neg,
        LinearMap.zero_apply, smul_zero, neg_smul]
      module
    exact LinearMap.congr_fun key x
  leibniz {m x} hx y := by
    have key : x ∈ LinearMap.ker
        (dgTensorDifferential 𝒜 ℬ dA dB ∘ₗ (GradedTensorProduct.mulHom 𝒜 ℬ).flip y -
          (((GradedTensorProduct.mulHom 𝒜 ℬ).flip y ∘ₗ dgTensorDifferential 𝒜 ℬ dA dB) +
            (((m.negOnePow : ℤ) : R)) • ((GradedTensorProduct.mulHom 𝒜 ℬ).flip
              (dgTensorDifferential 𝒜 ℬ dA dB y)))) := by
      refine gradedTensorGrading_le 𝒜 ℬ (fun p a ha b hb ↦ ?_) hx
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.add_apply, LinearMap.smul_apply, LinearMap.flip_apply,
        ← GradedTensorProduct.mul_def, sub_eq_zero]
      have h_degree : p + (m - p) = m := by ring
      simpa only [h_degree] using dgTensorDifferential_leibniz_tmul_left hA hB ha hb y
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.flip_apply,
      ← GradedTensorProduct.mul_def, sub_eq_zero] at key
    rw [key, negOnePow_smul_eq_negOnePowCast_smul (R := R), negOnePowCast_eq_intCast]

/-- The inclusion `a ↦ a ᵍ⊗ₜ 1` of the left factor, as a morphism of differential graded
algebras. -/
noncomputable def dgTensorIncludeLeft (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB) :
    DGAlgHom hA (isDGAlgebra_gradedTensorGrading hA hB) where
  toGradedAlgHom := gradedTensorIncludeLeft 𝒜 ℬ
  map_d' a := by
    simp only [gradedTensorIncludeLeft_apply]
    exact dgTensorDifferential_tmul_one hB.map_one_eq_zero a

@[simp]
theorem dgTensorIncludeLeft_apply (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB) (a : A) :
    dgTensorIncludeLeft hA hB a = a ᵍ⊗ₜ[R] (1 : B) := by
  -- The `DGAlgHom` coercion is definitionally its stored `GradedAlgHom`; `change` exposes that
  -- projection so the graded inclusion's public application lemma applies.
  change gradedTensorIncludeLeft 𝒜 ℬ a = _
  exact gradedTensorIncludeLeft_apply 𝒜 ℬ a

/-- The inclusion `b ↦ 1 ᵍ⊗ₜ b` of the right factor, as a morphism of differential graded
algebras. -/
noncomputable def dgTensorIncludeRight (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB) :
    DGAlgHom hB (isDGAlgebra_gradedTensorGrading hA hB) where
  toGradedAlgHom := gradedTensorIncludeRight 𝒜 ℬ
  map_d' b := by
    simp only [gradedTensorIncludeRight_apply]
    exact dgTensorDifferential_one_tmul hA.map_one_eq_zero b

@[simp]
theorem dgTensorIncludeRight_apply (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB) (b : B) :
    dgTensorIncludeRight hA hB b = (1 : A) ᵍ⊗ₜ[R] b := by
  -- The `DGAlgHom` coercion is definitionally its stored `GradedAlgHom`; `change` exposes that
  -- projection so the graded inclusion's public application lemma applies.
  change gradedTensorIncludeRight 𝒜 ℬ b = _
  exact gradedTensorIncludeRight_apply 𝒜 ℬ b

section Lift

variable {C : Type uC} [Ring C] [Algebra R C] {𝒞 : ℤ → Submodule R C} [GradedAlgebra 𝒞]
  {dC : C →ₗ[R] C} {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB} {hC : IsDGAlgebra 𝒞 dC}

/-- The morphism of differential graded algebras out of a tensor product induced by two morphisms
of differential graded algebras whose images satisfy the Koszul commutation rule. -/
noncomputable def dgTensorLift (f : DGAlgHom hA hC) (g : DGAlgHom hB hC)
    (h : ∀ ⦃i j⦄ (a : 𝒜 i) (b : ℬ j),
      f a * g b = (-1 : ℤˣ) ^ (j * i) • (g b * f a)) :
    DGAlgHom (isDGAlgebra_gradedTensorGrading hA hB) hC where
  toGradedAlgHom := gradedTensorLift 𝒜 ℬ 𝒞 f.toGradedAlgHom g.toGradedAlgHom h
  map_d' x := by
    have key : (dC ∘ₗ (gradedTensorLift 𝒜 ℬ 𝒞 f.toGradedAlgHom g.toGradedAlgHom
          h).toAlgHom.toLinearMap : (𝒜 ᵍ⊗[R] ℬ) →ₗ[R] C) =
        (gradedTensorLift 𝒜 ℬ 𝒞 f.toGradedAlgHom g.toGradedAlgHom h).toAlgHom.toLinearMap ∘ₗ
          dgTensorDifferential 𝒜 ℬ dA dB := by
      refine gradedTensor_linearMap_ext 𝒜 ℬ fun p q a ha b _ ↦ ?_
      have hfa : (f a : C) ∈ 𝒞 p := f.toGradedAlgHom.map_mem ha
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, GradedAlgHom.coe_toAlgHom,
        DGAlgHom.coe_toGradedAlgHom, gradedTensorLift_tmul,
        dgTensorDifferential_tmul_of_mem' ha, map_add, map_smul]
      rw [hC.leibniz hfa (g b), f.map_d, g.map_d,
        negOnePow_smul_eq_negOnePowCast_smul (R := R), negOnePowCast_eq_intCast]
    exact LinearMap.congr_fun key x

/-- The lift of two morphisms of differential graded algebras sends a pure tensor to the product of
their values. -/
@[simp]
theorem dgTensorLift_tmul (f : DGAlgHom hA hC) (g : DGAlgHom hB hC)
    (h : ∀ ⦃i j⦄ (a : 𝒜 i) (b : ℬ j),
      f a * g b = (-1 : ℤˣ) ^ (j * i) • (g b * f a)) (a : A) (b : B) :
    dgTensorLift f g h (a ᵍ⊗ₜ[R] b) = f a * g b :=
  gradedTensorLift_tmul 𝒜 ℬ 𝒞 f.toGradedAlgHom g.toGradedAlgHom h a b

/-- Two morphisms of differential graded algebras out of a tensor product agree if their
compositions with the left and right factor inclusions agree. -/
@[ext]
theorem dgTensorAlgHom_ext ⦃f g : DGAlgHom (isDGAlgebra_gradedTensorGrading hA hB) hC⦄
    (ha : f.comp (dgTensorIncludeLeft hA hB) = g.comp (dgTensorIncludeLeft hA hB))
    (hb : f.comp (dgTensorIncludeRight hA hB) = g.comp (dgTensorIncludeRight hA hB)) :
    f = g := by
  refine DGAlgHom.toGradedAlgHom_injective (gradedTensorAlgHom_ext 𝒜 ℬ 𝒞
    (GradedAlgHom.ext fun x ↦ ?_) (GradedAlgHom.ext fun x ↦ ?_))
  · simpa only [GradedAlgHom.comp_apply, DGAlgHom.coe_toGradedAlgHom, DGAlgHom.comp_apply,
      gradedTensorIncludeLeft_apply, dgTensorIncludeLeft_apply] using DFunLike.congr_fun ha x
  · simpa only [GradedAlgHom.comp_apply, DGAlgHom.coe_toGradedAlgHom, DGAlgHom.comp_apply,
      gradedTensorIncludeRight_apply, dgTensorIncludeRight_apply] using DFunLike.congr_fun hb x

end Lift


section Map

variable {A' : Type*} {B' : Type*} [Ring A'] [Ring B'] [Algebra R A'] [Algebra R B']
  {𝒜' : ℤ → Submodule R A'} {ℬ' : ℤ → Submodule R B'} [GradedAlgebra 𝒜'] [GradedAlgebra ℬ']
  {dA' : A' →ₗ[R] A'} {dB' : B' →ₗ[R] B'} {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
  {hA' : IsDGAlgebra 𝒜' dA'} {hB' : IsDGAlgebra ℬ' dB'}

/-- The tensor product `f ⊗ g : A ⊗ B → A' ⊗ B'` of two morphisms of differential graded algebras,
sending `a ᵍ⊗ₜ b` to `f a ᵍ⊗ₜ g b`. -/
noncomputable def dgTensorMap (f : DGAlgHom hA hA') (g : DGAlgHom hB hB') :
    DGAlgHom (isDGAlgebra_gradedTensorGrading hA hB) (isDGAlgebra_gradedTensorGrading hA' hB') :=
  dgTensorLift ((dgTensorIncludeLeft hA' hB').comp f) ((dgTensorIncludeRight hA' hB').comp g)
    fun i j a b ↦ by
      have hfa : f a ∈ 𝒜' i := f.toGradedAlgHom.map_mem a.property
      have hgb : g b ∈ ℬ' j := g.toGradedAlgHom.map_mem b.property
      simp only [DGAlgHom.comp_apply, dgTensorIncludeLeft_apply, dgTensorIncludeRight_apply]
      rw [gradedTensor_tmul_one_mul_one_tmul_comm hfa hgb, mul_comm i j]

/-- The tensor product of two morphisms sends `a ᵍ⊗ₜ b` to `f a ᵍ⊗ₜ g b`. -/
@[simp]
theorem dgTensorMap_tmul (f : DGAlgHom hA hA') (g : DGAlgHom hB hB') (a : A) (b : B) :
    dgTensorMap f g (a ᵍ⊗ₜ[R] b) = f a ᵍ⊗ₜ[R] g b := by
  simp [dgTensorMap, GradedTensorProduct.tmul_one_mul_one_tmul]

/-- The tensor product of two identities is the identity. -/
@[simp]
theorem dgTensorMap_id :
    dgTensorMap (DGAlgHom.id hA) (DGAlgHom.id hB) =
      DGAlgHom.id (isDGAlgebra_gradedTensorGrading hA hB) :=
  dgTensorAlgHom_ext (hA := hA) (hB := hB) (DGAlgHom.ext fun _ ↦ by simp)
    (DGAlgHom.ext fun _ ↦ by simp)

/-- The tensor product of morphisms is compatible with composition. -/
theorem dgTensorMap_comp {A'' B'' : Type*} [Ring A''] [Ring B''] [Algebra R A''] [Algebra R B'']
    {𝒜'' : ℤ → Submodule R A''} {ℬ'' : ℤ → Submodule R B''} [GradedAlgebra 𝒜'']
    [GradedAlgebra ℬ''] {dA'' : A'' →ₗ[R] A''} {dB'' : B'' →ₗ[R] B''}
    {hA'' : IsDGAlgebra 𝒜'' dA''} {hB'' : IsDGAlgebra ℬ'' dB''}
    (f' : DGAlgHom hA' hA'') (g' : DGAlgHom hB' hB'') (f : DGAlgHom hA hA')
    (g : DGAlgHom hB hB') :
    dgTensorMap (f'.comp f) (g'.comp g) = (dgTensorMap f' g').comp (dgTensorMap f g) :=
  dgTensorAlgHom_ext (hA := hA) (hB := hB) (DGAlgHom.ext fun _ ↦ by simp)
    (DGAlgHom.ext fun _ ↦ by simp)

end Map

section CharTwo

/-- **The unsigned tensor product of differential graded algebras in characteristic two.** Over a
ring of characteristic two the Koszul signs disappear: the ordinary tensor product `A ⊗[R] B`, with
its unsigned multiplication and the total-degree grading (`TauCeti.tensorProductGradedAlgebra`),
is a differential graded algebra for the differential `d_A ⊗ 1 + 1 ⊗ d_B`
(`TauCeti.ungradedTensorDifferential`). -/
theorem isDGAlgebra_ungradedTensorDifferential [CharP R 2] (hA : IsDGAlgebra 𝒜 dA)
    (hB : IsDGAlgebra ℬ dB) :
    letI := tensorProductGradedAlgebra 𝒜 ℬ
    IsDGAlgebra ((InternalGrading.ofDecomposition 𝒜).tensorProduct
      (InternalGrading.ofDecomposition ℬ)).piece (ungradedTensorDifferential dA dB) := by
  let _ := tensorProductGradedAlgebra 𝒜 ℬ
  have hu := hA.toIsNonUnitalDGAlgebra.isUngradedDGAlgebra.tensorProduct
    hB.toIsNonUnitalDGAlgebra.isUngradedDGAlgebra
  refine ⟨fun {n x} hx ↦ ?_, hu.map_map, fun {p a} _ b ↦ ?_⟩
  · refine InternalGrading.tensorProduct_piece_le _ _ (C := Submodule.comap
      (ungradedTensorDifferential dA dB) (((InternalGrading.ofDecomposition 𝒜).tensorProduct
        (InternalGrading.ofDecomposition ℬ)).piece (n + 1))) (fun p a ha b hb ↦ ?_) hx
    rw [InternalGrading.ofDecomposition_piece] at ha hb
    rw [Submodule.mem_comap, ungradedTensorDifferential_tmul]
    refine add_mem ?_ ?_
    · simpa only [show p + 1 + (n - p) = n + 1 by ring] using
        InternalGrading.tmul_mem_tensorProduct_ofDecomposition 𝒜 ℬ (hA.map_mem ha) hb
    · simpa only [show p + (n - p + 1) = n + 1 by ring] using
        InternalGrading.tmul_mem_tensorProduct_ofDecomposition 𝒜 ℬ ha (hB.map_mem hb)
  · rw [hu.map_mul, negOnePow_smul_eq_self_of_neg_one_eq_one (R := R) (CharTwo.neg_eq 1)]

end CharTwo

end TauCeti
