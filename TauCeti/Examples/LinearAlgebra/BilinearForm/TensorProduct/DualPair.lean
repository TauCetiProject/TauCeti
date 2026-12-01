/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.BaseChange
public import TauCeti.LinearAlgebra.BilinearForm.TensorProduct.DualPair
public import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Degenerate cases of the orthogonal–symplectic dual pair

Two checks on the tensor action `(g, h) ↦ g ⊗ h` of the isometry groups of `b` on `V` and `ω`
on `W` on `V ⊗ W` (`LinearMap.BilinForm.orthogonalSymplecticEmbedding`).

* `V = K` with `b(x, y) = x y`: the canonical isomorphism `K ⊗ W ≃ W` is an isometry from
  `b ⊗ ω` to `ω`, and it carries the action of `(1, h)` to `h`, so the symplectic factor acts by
  its defining representation.
* `V = 0`: `V ⊗ W` is zero, so the isometry group of `b ⊗ ω` is trivial; for `W ≠ 0` over a
  field of characteristic different from two, `(1, -1)` and `(1, 1)` are different elements with
  the same image, so the map is not injective.
-/

public section

open TensorProduct
open LinearMap (BilinForm)
open LinearMap.BilinForm

namespace TauCeti.DualPairExamples

section CommSemiring

variable {K W : Type*} [CommSemiring K] [AddCommMonoid W] [Module K W] (ω : BilinForm K W)

/-- For `V = K` with `b(x, y) = x y`, the canonical isomorphism `K ⊗ W ≃ W` is an isometry from
`b ⊗ ω` to `ω`. -/
theorem tmul_mul_apply_eq_apply_lid (x y : K ⊗[K] W) :
    (BilinForm.tmul (LinearMap.mul K K) ω) x y =
      ω (TensorProduct.lid K W x) (TensorProduct.lid K W y) :=
  ω.baseChange_self_apply x y

/-- For `V = K` with `b(x, y) = x y`, the symplectic factor acts on `K ⊗ W ≃ W` by its defining
representation: under `K ⊗ W ≃ W` the action of `(1, h)` is `h`. -/
theorem lid_orthogonalSymplecticEmbedding_one (h : ω.isometryGroup) (x : K ⊗[K] W) :
    TensorProduct.lid K W
        ((orthogonalSymplecticEmbedding (LinearMap.mul K K) ω (1, h) : K ⊗[K] W ≃ₗ[K] K ⊗[K] W)
          x) =
      (h : W ≃ₗ[K] W) (TensorProduct.lid K W x) := by
  simp only [coe_orthogonalSymplecticEmbedding, OneMemClass.coe_one, LinearEquiv.one_eq_refl]
  rw [← LinearEquiv.lTensor, ← LinearEquiv.coe_coe (LinearEquiv.lTensor K _),
    LinearEquiv.coe_lTensor]
  exact LinearMap.lid_lTensor_apply (h : W ≃ₗ[K] W).toLinearMap x

variable {V : Type*} [AddCommMonoid V] [Module K V] [Subsingleton V] (b : BilinForm K V)

/-- For `V = 0` the space `V ⊗ W` is zero, so the isometry group of `b ⊗ ω` is trivial. -/
theorem subsingleton_isometryGroup_tmul_of_subsingleton : Subsingleton (b.tmul ω).isometryGroup :=
  inferInstance

end CommSemiring

section Field

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [Subsingleton V]
  [AddCommGroup W] [Module K W] (b : BilinForm K V) (ω : BilinForm K W)

/-- For `V = 0`, `W ≠ 0` and `(2 : K) ≠ 0`, the tensor action is not injective: `(1, -1)` and
`(1, 1)` both act trivially on the zero space `V ⊗ W`. -/
theorem not_injective_orthogonalSymplecticEmbedding_of_subsingleton [Nontrivial W]
    (h2 : (2 : K) ≠ 0) : ¬ Function.Injective (orthogonalSymplecticEmbedding b ω) := by
  intro hinj
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have h := congrArg (fun p : b.isometryGroup × ω.isometryGroup ↦ (p.2 : W ≃ₗ[K] W) w)
    (hinj (Subsingleton.elim (orthogonalSymplecticEmbedding b ω
      (1, ⟨LinearEquiv.neg K, ω.neg_mem_isometryGroup⟩)) (orthogonalSymplecticEmbedding b ω 1)))
  have h' : -w = w := by simpa using h
  have h2w : (2 : K) • w = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h']
    exact neg_add_cancel w
  exact hw ((smul_eq_zero.mp h2w).resolve_left h2)

end Field

end TauCeti.DualPairExamples
