/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.Span.Image2

/-!
# Linear maps on tensor products, tested on generators

Let `φ : M ⊗[S] N → P` be a linear map. Its values lie in every subset of `P` closed under addition
that contains the values at the pure tensors. If `M`, `N` and `P` are also modules over a semiring
`R`, compatibly with the action of `S` (`LinearMap.CompatibleSMul`), then `φ` is surjective if and
only if the values `φ (a ⊗ₜ b)`, for `a` and `b` in sets that generate `M` and `N` over `R`,
generate `P` over `R`.

Let `A` be an `R`-algebra and `v ∈ M`. The scalar extension to `A` of the line `R v` is the line of
`1 ⊗ v`. So an `A`-linear map `A ⊗ M → A ⊗ N` carries it into the scalar extension of `R w` if and
only if it maps `1 ⊗ v` to some `c ⊗ w`.

## Main results

* `TensorProduct.apply_mem_of_forall_tmul`: the values of an additive map on `M ⊗[S] N` lie in every
  subset closed under addition that contains the values at the pure tensors.
* `LinearMap.surjective_iff_span_image2_tmul_eq_top`: surjectivity tested on generators over `R`.
* `Submodule.map_baseChange_span_singleton_le_iff`: linear maps between the scalar extensions of two
  lines.
-/

public section

open scoped TensorProduct

variable {S M N P : Type*} [CommSemiring S] [AddCommMonoid M] [AddCommMonoid N] [Module S M]
  [Module S N]

/-- An additive map on a tensor product takes its values in every subset closed under addition, for
example a submodule, that contains its values at the pure tensors. -/
theorem TensorProduct.apply_mem_of_forall_tmul [Add P] {F T : Type*} [FunLike F (M ⊗[S] N) P]
    [AddHomClass F (M ⊗[S] N) P] [SetLike T P] [AddMemClass T P] (φ : F) {Q : T}
    (h : ∀ m n, φ (m ⊗ₜ n) ∈ Q) (w : M ⊗[S] N) : φ w ∈ Q := by
  induction w with
  | tmul m n => exact h m n
  | add a b ha hb => exact (map_add φ a b).symm ▸ add_mem ha hb

/-- **Surjectivity on generators.** Let the semiring `R` act on `M`, `N` and `P` so that
`S`-linear maps `M → P` and `N → P` are `R`-linear, for example by scalar towers, and let `A` and
`B` generate the `R`-modules `M` and `N`. A linear map `φ : M ⊗[S] N → P` is surjective if and only
if the values `φ (a ⊗ₜ b)` with `a ∈ A` and `b ∈ B` generate the `R`-module `P`. -/
theorem LinearMap.surjective_iff_span_image2_tmul_eq_top [AddCommMonoid P] [Module S P]
    (R : Type*) [Semiring R] [Module R M] [Module R N] [Module R P]
    [LinearMap.CompatibleSMul M P R S] [LinearMap.CompatibleSMul N P R S]
    (φ : M ⊗[S] N →ₗ[S] P) {A : Set M} {B : Set N}
    (hA : Submodule.span R A = ⊤) (hB : Submodule.span R B = ⊤) :
    Function.Surjective φ ↔
      Submodule.span R (Set.image2 (fun a b ↦ φ (a ⊗ₜ b)) A B) = ⊤ := by
  have hl (r : R) (a : M) (b : N) : φ ((r • a) ⊗ₜ b) = r • φ (a ⊗ₜ b) :=
    ((TensorProduct.curry φ).flip b).map_smul_of_tower r a
  refine ⟨fun h ↦ Submodule.eq_top_iff'.mpr fun p ↦ ?_, fun h p ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := h p
    refine TensorProduct.apply_mem_of_forall_tmul φ (fun a b ↦ ?_) w
    exact Submodule.apply_mem_span_image2_of_mem_span (f := fun a b ↦ φ (a ⊗ₜ b)) (by simp)
      (fun a a' b ↦ by rw [TensorProduct.add_tmul, map_add])
      (fun r a _ b ↦ hl r a b ▸ Submodule.smul_mem _ r (Submodule.subset_span ⟨b, rfl⟩))
      (fun a _ b ↦ Submodule.apply_mem_span_image_of_mem_span
        ((TensorProduct.curry φ a).restrictScalars R) (hB ▸ trivial)) (hA ▸ trivial) b
  · have hp : p ∈ Submodule.span R (Set.image2 (fun a b ↦ φ (a ⊗ₜ b)) A B) := h ▸ trivial
    induction hp using Submodule.closure_induction with
    | zero => exact ⟨0, map_zero φ⟩
    | add x y _ _ hx hy => exact add_mem (S := Submodule S P) (s := range φ) hx hy
    | smul_mem r x hx =>
      obtain ⟨a, -, b, -, rfl⟩ := hx
      exact ⟨(r • a) ⊗ₜ b, hl r a b⟩

/-- An `A`-linear map `f : A ⊗ M → A ⊗ N` carries the scalar extension of the line of `v` into the
scalar extension of the line of `w` if and only if `f (1 ⊗ v) = c ⊗ w` for some `c` in `A`. -/
theorem Submodule.map_baseChange_span_singleton_le_iff {R A M N : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    {f : A ⊗[R] M →ₗ[A] A ⊗[R] N} {v : M} {w : N} :
    ((R ∙ v).baseChange A).map f ≤ (R ∙ w).baseChange A ↔ ∃ c : A, f (1 ⊗ₜ v) = c ⊗ₜ w := by
  simp [baseChange_span, map_span, mem_span_singleton, TensorProduct.smul_tmul', eq_comm]
