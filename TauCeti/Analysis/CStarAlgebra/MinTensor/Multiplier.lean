/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.Product
public import TauCeti.Analysis.CStarAlgebra.Multiplier.Nondegenerate
import TauCeti.Analysis.CStarAlgebra.MinTensor.Projection
import TauCeti.Analysis.CStarAlgebra.Multiplier.Idealizer
import TauCeti.Analysis.CStarAlgebra.Quotient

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

/-- If the ranges of `φ` and `ψ` absorb multiplication on the left, so does that of `φ ⊗ ψ`. -/
theorem mul_map_mem_range {A' B' : Type*} [NonUnitalCStarAlgebra A'] [NonUnitalCStarAlgebra B']
    {φ : A →⋆ₙₐ[ℂ] A'} {ψ : B →⋆ₙₐ[ℂ] B'} (hφ : ∀ x a, x * φ a ∈ Set.range φ)
    (hψ : ∀ y b, y * ψ b ∈ Set.range ψ) (x : MinTensorProduct A' B') (u : MinTensorProduct A B) :
    x * map φ ψ u ∈ Set.range (map φ ψ) := by
  let R := (map φ ψ).range.toNonUnitalSubalgebra.toSubmodule
  refine apply_mem_of_forall_tmul_mem minCStarTensorNorm_tmul_le (R := R)
    (.mul ℂ _ x ∘L ⟨map φ ψ, map_continuous _⟩) (map φ ψ).isClosed_setRange (s := .univ)
    (t := .univ) (by simp) (by simp) (fun a _ b _ ↦ ?_) u
  refine apply_mem_of_forall_tmul_mem minCStarTensorNorm_tmul_le (R := R)
    ((ContinuousLinearMap.mul ℂ _).flip (map φ ψ (of _ (a ⊗ₜ b)))) (map φ ψ).isClosed_setRange
    (s := .univ) (t := .univ) (by simp) (by simp) (fun a' _ b' _ ↦ ?_) x
  obtain ⟨c, hc⟩ := hφ a' a
  obtain ⟨d, hd⟩ := hψ b' b
  exact ⟨of _ (c ⊗ₜ d), (map_of_tmul φ ψ c d).trans (by simp [← map_mul, hc, hd])⟩

/-- `A` absorbs multiplication by its unitization. -/
private theorem mul_inr_mem_range (x : Unitization ℂ A) (a : A) :
    x * Unitization.inrNonUnitalStarAlgHom ℂ A a ∈
      Set.range (Unitization.inrNonUnitalStarAlgHom ℂ A) :=
  ⟨(x * a).snd, by ext <;> simp⟩

variable (A B) in
/-- The star homomorphism `a ↦ a ⊗ 1` from the first factor of `A ⊗min B` to the multiplier
algebra of `A ⊗min B`. -/
def includeLeftMultiplier : A →⋆ₙₐ[ℂ] 𝓜(ℂ, MinTensorProduct A B) :=
  ((map (.id ℂ A) (Unitization.inrNonUnitalStarAlgHom ℂ B)).idealToMultiplier
    (map_injective_right Unitization.inr_injective)
    (mul_map_mem_range (fun x a ↦ ⟨x * a, rfl⟩) mul_inr_mem_range)).comp
      (tmulProjection (.one (Unitization ℂ B)))

/-- `(a ⊗ 1) (a' ⊗ b) = a a' ⊗ b`. -/
@[simp]
theorem includeLeftMultiplier_fst_of_tmul (a a' : A) (b : B) :
    (includeLeftMultiplier A B a).fst (of (minCStarTensorNorm A B) (a' ⊗ₜ b)) =
      of (minCStarTensorNorm A B) ((a * a') ⊗ₜ b) := by
  refine map_injective_right (ψ := Unitization.inrNonUnitalStarAlgHom ℂ B)
    Unitization.inr_injective ?_
  rw [includeLeftMultiplier, NonUnitalStarAlgHom.comp_apply,
    NonUnitalStarAlgHom.map_idealToMultiplier_fst, tmulProjection_apply, map_of_tmul, map_of_tmul,
    ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  simp

/-- `(a' ⊗ b) (a ⊗ 1) = a' a ⊗ b`. -/
@[simp]
theorem includeLeftMultiplier_snd_of_tmul (a a' : A) (b : B) :
    (includeLeftMultiplier A B a).snd (of (minCStarTensorNorm A B) (a' ⊗ₜ b)) =
      of (minCStarTensorNorm A B) ((a' * a) ⊗ₜ b) := by
  refine map_injective_right (ψ := Unitization.inrNonUnitalStarAlgHom ℂ B)
    Unitization.inr_injective ?_
  rw [includeLeftMultiplier, NonUnitalStarAlgHom.comp_apply,
    NonUnitalStarAlgHom.map_idealToMultiplier_snd, tmulProjection_apply, map_of_tmul, map_of_tmul,
    ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  simp

variable (A B) in
/-- The star homomorphism `b ↦ 1 ⊗ b` from the second factor of `A ⊗min B` to the multiplier
algebra of `A ⊗min B`. -/
def includeRightMultiplier : B →⋆ₙₐ[ℂ] 𝓜(ℂ, MinTensorProduct A B) :=
  ((map (Unitization.inrNonUnitalStarAlgHom ℂ A) (.id ℂ B)).idealToMultiplier
    (map_injective_left Unitization.inr_injective)
    (mul_map_mem_range mul_inr_mem_range fun y b ↦ ⟨y * b, rfl⟩)).comp
      (projectionTmul (.one (Unitization ℂ A)))

/-- `(1 ⊗ b) (a ⊗ b') = a ⊗ b b'`. -/
@[simp]
theorem includeRightMultiplier_fst_of_tmul (b : B) (a : A) (b' : B) :
    (includeRightMultiplier A B b).fst (of (minCStarTensorNorm A B) (a ⊗ₜ b')) =
      of (minCStarTensorNorm A B) (a ⊗ₜ (b * b')) := by
  refine map_injective_left (φ := Unitization.inrNonUnitalStarAlgHom ℂ A)
    Unitization.inr_injective ?_
  rw [includeRightMultiplier, NonUnitalStarAlgHom.comp_apply,
    NonUnitalStarAlgHom.map_idealToMultiplier_fst, projectionTmul_apply, map_of_tmul, map_of_tmul,
    ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  simp

/-- `(a ⊗ b') (1 ⊗ b) = a ⊗ b' b`. -/
@[simp]
theorem includeRightMultiplier_snd_of_tmul (b : B) (a : A) (b' : B) :
    (includeRightMultiplier A B b).snd (of (minCStarTensorNorm A B) (a ⊗ₜ b')) =
      of (minCStarTensorNorm A B) (a ⊗ₜ (b' * b)) := by
  refine map_injective_left (φ := Unitization.inrNonUnitalStarAlgHom ℂ A)
    Unitization.inr_injective ?_
  rw [includeRightMultiplier, NonUnitalStarAlgHom.comp_apply,
    NonUnitalStarAlgHom.map_idealToMultiplier_snd, projectionTmul_apply, map_of_tmul, map_of_tmul,
    ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  simp

/-- `(a ⊗ 1) (1 ⊗ b) = a ⊗ b`. -/
theorem includeLeftMultiplier_mul_includeRightMultiplier (a : A) (b : B) :
    includeLeftMultiplier A B a * includeRightMultiplier A B b =
      (of (minCStarTensorNorm A B) (a ⊗ₜ b) : 𝓜(ℂ, MinTensorProduct A B)) :=
  DoubleCentralizer.ext_fst <| DFunLike.congr_fun <| continuousLinearMap_ext fun a' b' ↦ by
    simp [← map_mul]

/-- `(1 ⊗ b) (a ⊗ 1) = a ⊗ b`. -/
theorem includeRightMultiplier_mul_includeLeftMultiplier (a : A) (b : B) :
    includeRightMultiplier A B b * includeLeftMultiplier A B a =
      (of (minCStarTensorNorm A B) (a ⊗ₜ b) : 𝓜(ℂ, MinTensorProduct A B)) := by
  refine star_injective ?_
  rw [star_mul, ← map_star, ← map_star, includeLeftMultiplier_mul_includeRightMultiplier,
    ← DoubleCentralizer.coe_star, ← map_star, star_tmul]

/-- The products `b b'` span a dense subspace of a C⋆-algebra. -/
private theorem dense_span_mul (B : Type*) [NonUnitalCStarAlgebra B] :
    Dense (Submodule.span ℂ (⋃ b : B, Set.range (b * ·)) : Set B) := by
  have h (b : B) : Set.range (b * ·) = Set.range (DoubleCentralizer.coeHom (𝕜 := ℂ) b).fst :=
    congrArg Set.range (funext fun b' ↦ by simp)
  simp_rw [h]
  exact NonUnitalStarAlgHom.isMultiplierNondegenerate_iff_dense.mp
    NonUnitalStarAlgHom.isMultiplierNondegenerate_coeHom

variable (A B) in
/-- `a ↦ a ⊗ 1` is nondegenerate, so it extends to the multiplier algebra of `A`. -/
theorem isMultiplierNondegenerate_includeLeftMultiplier :
    (includeLeftMultiplier A B).IsMultiplierNondegenerate := by
  refine NonUnitalStarAlgHom.isMultiplierNondegenerate_iff_dense.mpr fun u ↦ ?_
  refine apply_mem_of_forall_tmul_mem minCStarTensorNorm_tmul_le
    (.id ℂ (MinTensorProduct A B)) (Submodule.isClosed_topologicalClosure _) (dense_span_mul A)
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
    (s := .univ) (by simp) (dense_span_mul B) (fun a _ b hb ↦ ?_) u
  obtain ⟨b, b', rfl⟩ := Set.mem_iUnion.mp hb
  exact subset_closure <| Submodule.subset_span <| Set.mem_iUnion.mpr
    ⟨b, of _ (a ⊗ₜ b'), by simp⟩

end TauCeti.MinTensorProduct
