/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.Product
public import TauCeti.Analysis.CStarAlgebra.Multiplier.Nondegenerate
import TauCeti.Algebra.Algebra.Unitization
import TauCeti.Analysis.CStarAlgebra.MinTensor.Projection
import TauCeti.Analysis.CStarAlgebra.Multiplier.Idealizer

/-!
# The factors of a minimal tensor product as multipliers

Let `A` and `B` be C⋆-algebras, unital or not. If `B` has no unit then `A ⊗min B` has no elements
`a ⊗ 1`, but it has multipliers `a ⊗ 1`, and similarly `1 ⊗ b`:

* `TauCeti.MinTensorProduct.includeLeftMultiplier : A →⋆ₙₐ[ℂ] 𝓜(ℂ, A ⊗min B)`, with
  `(a ⊗ 1) (a' ⊗ b) = a a' ⊗ b`;
* `TauCeti.MinTensorProduct.includeRightMultiplier : B →⋆ₙₐ[ℂ] 𝓜(ℂ, A ⊗min B)`, with
  `(1 ⊗ b) (a ⊗ b') = a ⊗ b b'`.

They commute, with `(a ⊗ 1) (1 ⊗ b) = a ⊗ b`
(`TauCeti.MinTensorProduct.includeLeftMultiplier_mul_includeRightMultiplier`). Both are
nondegenerate, so they extend to the multiplier algebras `𝓜(ℂ, A)` and `𝓜(ℂ, B)` by
`NonUnitalStarAlgHom.extendToMultiplier`. For `B` the compact operators on a Hilbert space `H`, this
makes `B(H)` act on `A ⊗min K(H)`.

The multipliers come from the unitizations: `A ⊗min B` is an ideal of `A⁺ ⊗min B`, which contains
`1 ⊗ b`, and of `A ⊗min B⁺`, which contains `a ⊗ 1`.

## References

* B. Blackadar, *Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*, II.7.3 and
  II.9.2.
-/

public section

noncomputable section

open TensorProduct
open scoped MultiplierAlgebra CStarAlgebra

namespace TauCeti.MinTensorProduct

open CStarTensorProduct

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

variable (A B) in
/-- The star homomorphism `a ↦ a ⊗ 1` from the first factor of `A ⊗min B` to the multiplier
algebra of `A ⊗min B`. -/
def includeLeftMultiplier : A →⋆ₙₐ[ℂ] 𝓜(ℂ, MinTensorProduct A B) :=
  ((map (.id ℂ A) (Unitization.inrNonUnitalStarAlgHom ℂ B)).idealToMultiplier
    (map_injective_right Unitization.inr_injective)
    (mul_map_mem_range (fun x a ↦ ⟨x * a, by simp⟩)
      fun y b ↦ ⟨_, (Unitization.mul_inr y b).symm⟩)).comp
      (tmulProjection (.one (Unitization ℂ B)))

/-- `(a ⊗ 1) (a' ⊗ b) = a a' ⊗ b`. -/
@[simp]
theorem includeLeftMultiplier_fst_of_tmul (a a' : A) (b : B) :
    (includeLeftMultiplier A B a).fst (of (minCStarTensorNorm A B) (a' ⊗ₜ b)) =
      of (minCStarTensorNorm A B) ((a * a') ⊗ₜ b) := by
  refine map_injective_right (ψ := Unitization.inrNonUnitalStarAlgHom ℂ B)
    Unitization.inr_injective ?_
  simp [includeLeftMultiplier, ← map_mul]

/-- `(a' ⊗ b) (a ⊗ 1) = a' a ⊗ b`. -/
@[simp]
theorem includeLeftMultiplier_snd_of_tmul (a a' : A) (b : B) :
    (includeLeftMultiplier A B a).snd (of (minCStarTensorNorm A B) (a' ⊗ₜ b)) =
      of (minCStarTensorNorm A B) ((a' * a) ⊗ₜ b) := by
  refine map_injective_right (ψ := Unitization.inrNonUnitalStarAlgHom ℂ B)
    Unitization.inr_injective ?_
  simp [includeLeftMultiplier, ← map_mul]

variable (A B) in
/-- The star homomorphism `b ↦ 1 ⊗ b` from the second factor of `A ⊗min B` to the multiplier
algebra of `A ⊗min B`. -/
def includeRightMultiplier : B →⋆ₙₐ[ℂ] 𝓜(ℂ, MinTensorProduct A B) :=
  ((map (Unitization.inrNonUnitalStarAlgHom ℂ A) (.id ℂ B)).idealToMultiplier
    (map_injective_left Unitization.inr_injective)
    (mul_map_mem_range (fun x a ↦ ⟨_, (Unitization.mul_inr x a).symm⟩)
      fun y b ↦ ⟨y * b, by simp⟩)).comp
      (projectionTmul (.one (Unitization ℂ A)))

/-- `(1 ⊗ b) (a ⊗ b') = a ⊗ b b'`. -/
@[simp]
theorem includeRightMultiplier_fst_of_tmul (b : B) (a : A) (b' : B) :
    (includeRightMultiplier A B b).fst (of (minCStarTensorNorm A B) (a ⊗ₜ b')) =
      of (minCStarTensorNorm A B) (a ⊗ₜ (b * b')) := by
  refine map_injective_left (φ := Unitization.inrNonUnitalStarAlgHom ℂ A)
    Unitization.inr_injective ?_
  simp [includeRightMultiplier, ← map_mul]

/-- `(a ⊗ b') (1 ⊗ b) = a ⊗ b' b`. -/
@[simp]
theorem includeRightMultiplier_snd_of_tmul (b : B) (a : A) (b' : B) :
    (includeRightMultiplier A B b).snd (of (minCStarTensorNorm A B) (a ⊗ₜ b')) =
      of (minCStarTensorNorm A B) (a ⊗ₜ (b' * b)) := by
  refine map_injective_left (φ := Unitization.inrNonUnitalStarAlgHom ℂ A)
    Unitization.inr_injective ?_
  simp [includeRightMultiplier, ← map_mul]

/-- `(a ⊗ 1) (1 ⊗ b) = a ⊗ b`. -/
@[simp]
theorem includeLeftMultiplier_mul_includeRightMultiplier (a : A) (b : B) :
    includeLeftMultiplier A B a * includeRightMultiplier A B b =
      (of (minCStarTensorNorm A B) (a ⊗ₜ b) : 𝓜(ℂ, MinTensorProduct A B)) :=
  DoubleCentralizer.ext_fst <| DFunLike.congr_fun <| continuousLinearMap_ext fun a' b' ↦ by
    simp [← map_mul]

/-- `(1 ⊗ b) (a ⊗ 1) = a ⊗ b`. -/
@[simp]
theorem includeRightMultiplier_mul_includeLeftMultiplier (a : A) (b : B) :
    includeRightMultiplier A B b * includeLeftMultiplier A B a =
      (of (minCStarTensorNorm A B) (a ⊗ₜ b) : 𝓜(ℂ, MinTensorProduct A B)) := by
  refine star_injective ?_
  rw [star_mul, ← map_star, ← map_star, includeLeftMultiplier_mul_includeRightMultiplier,
    ← DoubleCentralizer.coe_star, ← map_star, star_tmul]

variable (A B) in
/-- `a ↦ a ⊗ 1` is nondegenerate, so it extends to the multiplier algebra of `A`. -/
theorem isMultiplierNondegenerate_includeLeftMultiplier :
    (includeLeftMultiplier A B).IsMultiplierNondegenerate := by
  refine NonUnitalStarAlgHom.isMultiplierNondegenerate_iff_dense.mpr fun u ↦ ?_
  refine apply_mem_of_forall_tmul_mem minCStarTensorNorm_tmul_le
    (.id ℂ (MinTensorProduct A B)) (Submodule.isClosed_topologicalClosure _)
    (NonUnitalStarAlgHom.isMultiplierNondegenerate_iff_dense.mp
      (NonUnitalStarAlgHom.isMultiplierNondegenerate_coeHom (A := A)))
    (t := .univ) (by simp) (fun a ha b _ ↦ ?_) u
  obtain ⟨a, a', rfl⟩ := Set.mem_iUnion.mp ha
  exact subset_closure <| Submodule.subset_span <| Set.mem_iUnion.mpr
    ⟨a, of _ (a' ⊗ₜ b), by simp⟩

variable (A B) in
/-- `b ↦ 1 ⊗ b` is nondegenerate, so it extends to the multiplier algebra of `B`. -/
theorem isMultiplierNondegenerate_includeRightMultiplier :
    (includeRightMultiplier A B).IsMultiplierNondegenerate := by
  refine NonUnitalStarAlgHom.isMultiplierNondegenerate_iff_dense.mpr fun u ↦ ?_
  refine apply_mem_of_forall_tmul_mem minCStarTensorNorm_tmul_le
    (.id ℂ (MinTensorProduct A B)) (Submodule.isClosed_topologicalClosure _)
    (s := .univ) (by simp)
    (NonUnitalStarAlgHom.isMultiplierNondegenerate_iff_dense.mp
      (NonUnitalStarAlgHom.isMultiplierNondegenerate_coeHom (A := B))) (fun a _ b hb ↦ ?_) u
  obtain ⟨b, b', rfl⟩ := Set.mem_iUnion.mp hb
  exact subset_closure <| Submodule.subset_span <| Set.mem_iUnion.mpr
    ⟨b, of _ (a ⊗ₜ b'), by simp⟩

end TauCeti.MinTensorProduct
