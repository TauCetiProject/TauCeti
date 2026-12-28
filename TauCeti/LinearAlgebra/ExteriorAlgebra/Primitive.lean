/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Product
import TauCeti.LinearAlgebra.ExteriorAlgebra.IotaInv

/-!
# Primitive coproduct on the exterior algebra

The diagonal of a module induces an algebra map to the graded tensor square of its
exterior algebra. The product of two maps on the generators, extended by projection
to degree one, takes a wedge to the alternating tensor of their values.
-/

public section

open TensorProduct

namespace ExteriorAlgebra

universe u v w z

variable (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]

/-- The diagonal on generators followed by the graded tensor decomposition. -/
noncomputable def primitiveComul :
    ExteriorAlgebra R M →ₐ[R] ((fun i : ℕ ↦ ⋀[R]^i M) ᵍ⊗[R] (fun i : ℕ ↦ ⋀[R]^i M)) :=
  (prodEquivTensorForward R M M).comp
    (map ((LinearMap.id : M →ₗ[R] M).prod LinearMap.id))

variable {M}

/-- The degree-one generators are primitive. -/
@[simp]
lemma primitiveComul_ι (x : M) :
    primitiveComul R M (ι R x) = ι R x ᵍ⊗ₜ[R] 1 + 1 ᵍ⊗ₜ[R] ι R x := by
  simp only [primitiveComul, AlgHom.comp_apply, map_apply_ι, prodEquivTensorForward_ι_apply,
    LinearMap.prod_apply, Function.prod_apply, LinearMap.id_apply]

/-- The bidegree (1, 1) part is alternating because the two generators have odd degree. -/
lemma primitiveComul_ι_mul_ι (x y : M) :
    primitiveComul R M (ι R x * ι R y) =
      (ι R x * ι R y) ᵍ⊗ₜ[R] 1 + ι R x ᵍ⊗ₜ[R] ι R y -
        ι R y ᵍ⊗ₜ[R] ι R x + 1 ᵍ⊗ₜ[R] (ι R x * ι R y) := by
  let a : ⋀[R]^1 M := ⟨ι R x, by simp⟩
  let b : ⋀[R]^1 M := ⟨ι R y, by simp⟩
  rw [map_mul, primitiveComul_ι, primitiveComul_ι, add_mul, mul_add, mul_add]
  rw [GradedTensorProduct.tmul_one_mul_coe_tmul (fun i : ℕ ↦ ⋀[R]^i M) (fun i : ℕ ↦ ⋀[R]^i M) _ b,
    GradedTensorProduct.tmul_one_mul_one_tmul,
    GradedTensorProduct.tmul_coe_mul_coe_tmul (fun i : ℕ ↦ ⋀[R]^i M) (fun i : ℕ ↦ ⋀[R]^i M) _ a b,
    GradedTensorProduct.tmul_coe_mul_one_tmul (fun i : ℕ ↦ ⋀[R]^i M) (fun i : ℕ ↦ ⋀[R]^i M) _ a]
  simp [a, b, Units.neg_smul, sub_eq_add_neg, add_assoc]

variable {R} {N : Type w} [AddCommGroup N] [Module R N]
  {P : Type z} [AddCommGroup P] [Module R P]

/-- Apply the two maps to the degree-one components of the primitive coproduct. -/
noncomputable def primitiveProduct (f : M →ₗ[R] N) (g : M →ₗ[R] P) :
    ExteriorAlgebra R M →ₗ[R] N ⊗[R] P :=
  (TensorProduct.map (f.comp ιInv) (g.comp ιInv)).comp
    ((GradedTensorProduct.of R _ _).symm.toLinearMap.comp (primitiveComul R M).toLinearMap)

/-- The product applies the two degree-one maps to the primitive coproduct. -/
lemma primitiveProduct_apply (f : M →ₗ[R] N) (g : M →ₗ[R] P) (x : ExteriorAlgebra R M) :
    primitiveProduct f g x = TensorProduct.map (f.comp ιInv) (g.comp ιInv)
      ((GradedTensorProduct.of R _ _).symm (primitiveComul R M x)) := by
  simp only [primitiveProduct, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    AlgHom.toLinearMap_apply]

/-- The product vanishes on scalars. -/
@[simp]
lemma primitiveProduct_algebraMap (f : M →ₗ[R] N) (g : M →ₗ[R] P) (r : R) :
    primitiveProduct f g (algebraMap R (ExteriorAlgebra R M) r) = 0 := by
  rw [primitiveProduct_apply, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
    map_smul, GradedTensorProduct.of_symm_one, map_smul, Algebra.TensorProduct.one_def,
    TensorProduct.map_tmul]
  simp only [LinearMap.comp_apply, ιInv_one, map_zero, zero_tmul, smul_zero]

/-- The product vanishes on the unit. -/
@[simp]
lemma primitiveProduct_one (f : M →ₗ[R] N) (g : M →ₗ[R] P) :
    primitiveProduct f g 1 = 0 := by
  simpa only [map_one] using primitiveProduct_algebraMap f g 1

/-- The product vanishes on each generator. -/
@[simp]
lemma primitiveProduct_ι (f : M →ₗ[R] N) (g : M →ₗ[R] P) (x : M) :
    primitiveProduct f g (ι R x) = 0 := by
  simp only [primitiveProduct_apply, primitiveComul_ι, GradedTensorProduct.tmul,
    map_add, GradedTensorProduct.of_symm_of, TensorProduct.map_tmul, LinearMap.comp_apply,
    ιInv_one, map_zero, zero_tmul, tmul_zero, zero_add]

/-- The product of the two degree-one maps evaluates to the alternating tensor. -/
@[simp]
lemma primitiveProduct_ι_mul_ι (f : M →ₗ[R] N) (g : M →ₗ[R] P) (x y : M) :
    primitiveProduct f g (ι R x * ι R y) = f x ⊗ₜ[R] g y - f y ⊗ₜ[R] g x := by
  simp only [primitiveProduct, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    primitiveComul_ι_mul_ι, GradedTensorProduct.tmul, map_add, map_sub,
    LinearEquiv.coe_toLinearMap, GradedTensorProduct.of_symm_of, TensorProduct.map_tmul,
    ιInv_one, ι_leftInverse x, ι_leftInverse y, map_zero, zero_tmul, tmul_zero, zero_add, add_zero]

end ExteriorAlgebra
