/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Product
public import TauCeti.LinearAlgebra.TensorProduct.Separation
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Primitive coproduct on the exterior algebra

The diagonal of a module induces an algebra map to the graded tensor square of its
exterior algebra. The product of two maps on the generators, extended by projection
to degree one, takes a wedge to the alternating tensor of their values. For two
coordinate maps with a common nonzero value over a field this tensor is nonzero.
This computes the exterior algebra part of the check in EnhancedDerivedSheaves
E2:towers.1.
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
  let 𝒜 := fun i : ℕ ↦ ⋀[R]^i M
  let _ : GradedAlgebra 𝒜 := ExteriorAlgebra.gradedAlgebra _ _
  rw [map_mul, primitiveComul_ι, primitiveComul_ι, add_mul, mul_add, mul_add]
  rw [GradedTensorProduct.tmul_one_mul_coe_tmul 𝒜 𝒜 _ b,
    GradedTensorProduct.tmul_one_mul_one_tmul,
    GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 𝒜 _ a b,
    GradedTensorProduct.tmul_coe_mul_one_tmul 𝒜 𝒜 _ a]
  simp [a, b, Units.neg_smul, sub_eq_add_neg, add_assoc]
  -- The local grading and the exterior grading are definitionally equal.
  rfl

/-- The degree-one projection vanishes on the unit. -/
@[simp]
lemma ιInv_one : ιInv (1 : ExteriorAlgebra R M) = (0 : M) := by
  let _ : Module Rᵐᵒᵖ M := Module.compHom _ ((RingHom.id R).fromOpposite mul_comm)
  have : IsCentralScalar R M := ⟨fun _ _ ↦ rfl⟩
  simp [ιInv]

variable {R} {N : Type w} [AddCommGroup N] [Module R N]
  {P : Type z} [AddCommGroup P] [Module R P]

/-- Apply the two maps to the degree-one components of the primitive coproduct. -/
noncomputable def primitiveProduct (f : M →ₗ[R] N) (g : M →ₗ[R] P) :
    ExteriorAlgebra R M →ₗ[R] N ⊗[R] P :=
  (TensorProduct.map (f.comp ιInv) (g.comp ιInv)).comp
    ((GradedTensorProduct.of R _ _).symm.toLinearMap.comp (primitiveComul R M).toLinearMap)

/-- The product of the two degree-one maps evaluates to the alternating tensor. -/
@[simp]
lemma primitiveProduct_ι_mul_ι (f : M →ₗ[R] N) (g : M →ₗ[R] P) (x y : M) :
    primitiveProduct f g (ι R x * ι R y) = f x ⊗ₜ[R] g y - f y ⊗ₜ[R] g x := by
  simp only [primitiveProduct, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    primitiveComul_ι_mul_ι, GradedTensorProduct.tmul, map_add, map_sub,
    LinearEquiv.coe_toLinearMap, GradedTensorProduct.of_symm_of, TensorProduct.map_tmul,
    ιInv_one, ι_leftInverse x, ι_leftInverse y, map_zero, zero_tmul, tmul_zero, zero_add, add_zero]

/-- For the ordered generators (1, 0) and (0, 1), the two coordinate maps
with value v have product v ⊗ v, which is nonzero over a field. -/
theorem primitiveProduct_ι_mul_ι_ne_zero {K : Type u} [Field K]
    {V : Type v} [AddCommGroup V] [Module K V] {v : V} (hv : v ≠ 0) :
    let l := LinearMap.toSpanSingleton K V v
    let p := primitiveProduct (l.comp (LinearMap.fst K K K)) (l.comp (LinearMap.snd K K K))
      (ι K (1, 0) * ι K (0, 1))
    p = v ⊗ₜ[K] v ∧ p ≠ 0 := by
  simp only [primitiveProduct_ι_mul_ι, LinearMap.comp_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, LinearMap.toSpanSingleton_apply_one, map_zero, zero_tmul, sub_zero]
  exact ⟨True.intro, TauCeti.tmul_ne_zero hv hv⟩

end ExteriorAlgebra
