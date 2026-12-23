/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Tensors that are units of a duality

A tensor `θ : M ⊗[R] N` contracts functionals on `N` to vectors of `M`, by `φ ↦ (id ⊗ φ) θ`
(`LinearMap.tensorComponent`). For a projective module `N` this contraction is bijective exactly
when `θ` is the coevaluation of a duality between `M` and `N`: there is an evaluation
`e : N ⊗[R] M → R` for which `(θ, e)` satisfies the two triangle identities. The evaluation then
pairs `n` with the contraction of `θ` against `φ` to `φ n`, and it is determined by `θ`.

## Main results

* `TensorProduct.apply_tmul_tensorComponent`: the evaluation inverts the contraction.
* `TensorProduct.evaluation_unique`: a tensor has at most one evaluation.
* `TensorProduct.bijective_tensorComponent_iff_exists_evaluation`: the criterion.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205, AMS, 2015, Section 2.10, for the triangle identities.
-/

public section

open scoped TensorProduct

namespace TensorProduct

open LinearMap

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

/-- The composite `m ↦ θ ⊗ m ↦ (id ⊗ e)(θ ⊗ m)` of the first triangle identity contracts `θ`
against the functional `n ↦ e (n ⊗ m)`. -/
theorem rid_lTensor_assoc_tmul (e : N ⊗[R] M →ₗ[R] R) (θ : M ⊗[R] N) (m : M) :
    TensorProduct.rid R M (e.lTensor M (TensorProduct.assoc R M N M (θ ⊗ₜ[R] m))) =
      tensorComponent (e ∘ₗ (TensorProduct.mk R N M).flip m) θ := by
  induction θ using TensorProduct.inductionOn with
  | tmul x n => simp
  | add θ θ' h h' => simp only [add_tmul, map_add, h, h']

/-- A functional applied to the composite `n ↦ n ⊗ θ ↦ (e ⊗ id)(n ⊗ θ)` of the second triangle
identity pairs `n` with the contraction of `θ` against the functional. -/
theorem apply_lid_rTensor_assoc_symm_tmul (e : N ⊗[R] M →ₗ[R] R) (θ : M ⊗[R] N) (n : N)
    (φ : Module.Dual R N) :
    φ (TensorProduct.lid R N (e.rTensor N ((TensorProduct.assoc R N M N).symm (n ⊗ₜ[R] θ)))) =
      e (n ⊗ₜ[R] tensorComponent φ θ) := by
  induction θ using TensorProduct.inductionOn with
  | tmul m n' => simp [mul_comm]
  | add θ θ' h h' => simp only [tmul_add, map_add, h, h']

/-- If `e` satisfies the second triangle identity with `θ`, it pairs `n` with the contraction of
`θ` against `φ` to `φ n`. -/
theorem apply_tmul_tensorComponent {e : N ⊗[R] M →ₗ[R] R} {θ : M ⊗[R] N}
    (he : ∀ n : N, TensorProduct.lid R N
      (e.rTensor N ((TensorProduct.assoc R N M N).symm (n ⊗ₜ[R] θ))) = n)
    (n : N) (φ : Module.Dual R N) : e (n ⊗ₜ[R] tensorComponent φ θ) = φ n := by
  rw [← apply_lid_rTensor_assoc_symm_tmul, he]

/-- The evaluation of a duality is determined by the coevaluation `θ`. The first triangle
identity for `e` and the second one for `e'` suffice. -/
theorem evaluation_unique {e e' : N ⊗[R] M →ₗ[R] R} {θ : M ⊗[R] N}
    (he : ∀ m : M, TensorProduct.rid R M
      (e.lTensor M (TensorProduct.assoc R M N M (θ ⊗ₜ[R] m))) = m)
    (he' : ∀ n : N, TensorProduct.lid R N
      (e'.rTensor N ((TensorProduct.assoc R N M N).symm (n ⊗ₜ[R] θ))) = n) : e' = e := by
  refine TensorProduct.ext' fun n m ↦ ?_
  conv_lhs => rw [← he m, rid_lTensor_assoc_tmul, apply_tmul_tensorComponent he']
  simp

/-- **A tensor contracts isomorphically exactly when it is the unit of a duality.** For a
projective module `N` and `θ : M ⊗ N`, the contraction `φ ↦ (id ⊗ φ) θ` from the dual of `N` to
`M` is bijective if and only if there is an evaluation `e : N ⊗ M → R` that satisfies the two
triangle identities with `θ`. -/
theorem bijective_tensorComponent_iff_exists_evaluation [Module.Projective R N]
    (θ : M ⊗[R] N) :
    Function.Bijective (fun φ : Module.Dual R N ↦ tensorComponent φ θ) ↔
      ∃ e : N ⊗[R] M →ₗ[R] R,
        (∀ m : M, TensorProduct.rid R M
          (e.lTensor M (TensorProduct.assoc R M N M (θ ⊗ₜ[R] m))) = m) ∧
        ∀ n : N, TensorProduct.lid R N
          (e.rTensor N ((TensorProduct.assoc R N M N).symm (n ⊗ₜ[R] θ))) = n := by
  constructor
  · intro h
    let T : Module.Dual R N ≃ₗ[R] M := .ofBijective (tensorComponent.flip θ) h
    have hT (φ : Module.Dual R N) : T φ = tensorComponent φ θ := rfl
    -- The evaluation is the inverse of the contraction, uncurried.
    let e : N ⊗[R] M →ₗ[R] R := TensorProduct.lift T.symm.toLinearMap.flip
    have he (m : M) : e ∘ₗ (TensorProduct.mk R N M).flip m = T.symm m := by
      ext n
      simp [e]
    refine ⟨e, fun m ↦ ?_, fun n ↦ ?_⟩
    · rw [rid_lTensor_assoc_tmul, he, ← hT, T.apply_symm_apply]
    · refine Module.eval_apply_injective R (LinearMap.ext fun φ ↦ ?_)
      rw [Module.Dual.eval_apply, Module.Dual.eval_apply, apply_lid_rTensor_assoc_symm_tmul,
        ← hT]
      simp [e]
  · rintro ⟨e, h₁, h₂⟩
    refine ⟨fun φ ψ h ↦ LinearMap.ext fun n ↦ ?_,
      fun m ↦ ⟨e ∘ₗ (TensorProduct.mk R N M).flip m, ?_⟩⟩
    · rw [← apply_tmul_tensorComponent h₂ n φ, ← apply_tmul_tensorComponent h₂ n ψ]
      exact congrArg (fun m ↦ e (n ⊗ₜ[R] m)) h
    · exact (rid_lTensor_assoc_tmul e θ m).symm.trans (h₁ m)

end TensorProduct
