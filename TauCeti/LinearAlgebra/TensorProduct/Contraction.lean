/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.Algebra.Module.Projective.Complement

/-!
# Contracting tensors with linear functionals

A linear functional on `W` contracts `V ⊗ W` to `V`. Applied to a relation `∑ₙ pₙ ⊗ wₙ = 0`, it
isolates one coefficient when it vanishes on all but one of the `wₙ`.

Conversely, contractions recover a tensor. If `W` is projective and `N` is a finitely generated
submodule of `W`, then finitely many functionals and vectors of `W` reconstruct every tensor in the
image of `M ⊗ N`, for every module `M`. If `W` itself is finitely generated, a dual family of `W`
has this property for all tensors (`LinearMap.sum_tensorComponent_tmul`).

## Main results

* `TensorProduct.smul_eq_zero_of_sum_tmul_eq_zero`: if `∑ₙ pₙ ⊗ wₙ = 0` and `φ(wₙ) = 0` for `n ≠ m`,
  then `φ(wₘ) pₘ = 0`.
* `Submodule.FG.exists_forall_sum_tensorComponent_tmul_eq`: the reconstruction of the tensors
  supported on a finitely generated submodule of a projective module.
* `LinearMap.tensorComponent_mul_eq_sum`: contracting a product in an algebra tensor product against
  a functional which splits on products as a finite sum.
-/

public section

open scoped TensorProduct

universe w

namespace TensorProduct

variable {R V W ι : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V] [AddCommMonoid W]
  [Module R W]

/-- If `∑ₙ pₙ ⊗ wₙ = 0`, and a linear functional `φ` vanishes on every `wₙ` with `n ≠ m`, then
`φ(wₘ) pₘ = 0`. -/
theorem smul_eq_zero_of_sum_tmul_eq_zero {s : Finset ι} {p : ι → V} {w : ι → W}
    (h : ∑ n ∈ s, p n ⊗ₜ[R] w n = 0) (φ : W →ₗ[R] R) {m : ι} (hm : m ∈ s)
    (hφ : ∀ n ∈ s, n ≠ m → φ (w n) = 0) : φ (w m) • p m = 0 := by
  have h0 := congrArg ((TensorProduct.rid R V).toLinearMap ∘ₗ φ.lTensor V) h
  simp only [map_sum, map_zero, LinearMap.comp_apply, LinearMap.lTensor_tmul,
    LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul] at h0
  rwa [Finset.sum_eq_single_of_mem m hm fun n hn hne ↦ by rw [hφ n hn hne, zero_smul]] at h0

end TensorProduct

/-- Let `N` be a finitely generated submodule of a projective module `W`. There are finitely many
vectors `vⱼ` of `W` and functionals `cⱼ` on `W` that reconstruct every tensor in the image of
`M ⊗[R] N` in `M ⊗[R] W` from its contractions with the `cⱼ`, for every module `M`. -/
theorem Submodule.FG.exists_forall_sum_tensorComponent_tmul_eq {R W : Type*} [CommSemiring R]
    [AddCommMonoid W] [Module R W] [Module.Projective R W] {N : Submodule R W} (hN : N.FG) :
    ∃ (n : ℕ) (v : Fin n → W) (c : Fin n → Module.Dual R W),
      ∀ {M : Type w} [AddCommMonoid M] [Module R M] {z : M ⊗[R] W},
        z ∈ LinearMap.range (N.subtype.lTensor M) →
          ∑ j, LinearMap.tensorComponent (c j) z ⊗ₜ[R] v j = z := by
  have := Module.Finite.iff_fg.2 hN
  obtain ⟨n, c, v, h⟩ := N.subtype.exists_comp_comp_eq_self_of_projective
  refine ⟨n, fun j ↦ v (Pi.single j 1), fun j ↦ .proj j ∘ₗ c, ?_⟩
  rintro M _ _ z ⟨t, ht⟩
  have hz : v.lTensor M (c.lTensor M z) = z := by
    rw [← ht, ← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply, h]
  -- Reconstruct the image of `z` in `M ⊗[R] Rⁿ` from its coordinates, and apply `v`.
  have := congrArg (v.lTensor M) (LinearMap.sum_tensorComponent_tmul (fun j ↦ Pi.single j 1)
    (fun j ↦ .proj j) (fun x ↦ (pi_eq_sum_univ' x).symm) (c.lTensor M z))
  simpa only [map_sum, LinearMap.lTensor_tmul, LinearMap.tensorComponent_lTensor, hz] using this

/-- Contracting the coefficient of a product in an algebra tensor product `A ⊗ C` against a
functional which splits on products as `θ (a * b) = ∑ i ∈ s, φ i a * ψ i b` splits the contraction
accordingly. -/
theorem LinearMap.tensorComponent_mul_eq_sum {R A C ι : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [Semiring C] [Algebra R C] {θ : C →ₗ[R] R} {s : Finset ι} {φ ψ : ι → C →ₗ[R] R}
    (hθ : ∀ a b, θ (a * b) = ∑ i ∈ s, φ i a * ψ i b) (x y : A ⊗[R] C) :
    tensorComponent θ (x * y) = ∑ i ∈ s, tensorComponent (φ i) x * tensorComponent (ψ i) y := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx', Finset.sum_add_distrib]
  | tmul a c =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy', Finset.sum_add_distrib]
    | tmul b c' => simp [hθ, Finset.sum_smul, smul_smul, mul_comm]
