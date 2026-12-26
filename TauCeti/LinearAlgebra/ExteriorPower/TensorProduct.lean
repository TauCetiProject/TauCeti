/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.Multilinear.TensorProduct

/-!
# Tensor products with exterior powers

The exterior products `v₀ ∧ ⋯ ∧ vₙ₋₁` span `⋀ⁿ L` (`exteriorPower.mem_span_ιMulti`), and scalars
move across a tensor product, so every element of `M ⊗ ⋀ⁿ L` is a finite sum of pure tensors
`x ⊗ v₀ ∧ ⋯ ∧ vₙ₋₁`. This file records the corresponding induction principle, the analogue of
`TensorProduct.inductionOn` for this generating set.

Exterior powers of a tensor product have a similar generating set: linear maps out of `⋀ⁿ(M ⊗ N)`
are determined by their values on the products `(m₀ ⊗ v₀) ∧ ⋯ ∧ (mₙ₋₁ ⊗ vₙ₋₁)`.

## Main results

* `TensorProduct.inductionOn_tmul_ιMulti`: induction on `M ⊗ ⋀ⁿ L` through the pure tensors
  `x ⊗ v₀ ∧ ⋯ ∧ vₙ₋₁`.
* `exteriorPower.linearMap_ext_tmul`: extensionality for linear maps out of `⋀ⁿ(M ⊗ N)`.
-/

public section

namespace TensorProduct

/-- **Induction on `M ⊗ ⋀ⁿ L` through the pure tensors `x ⊗ v₀ ∧ ⋯ ∧ vₙ₋₁`**: a property of
elements of `M ⊗ ⋀ⁿ L` that holds for these and is closed under addition holds for every
element. -/
@[elab_as_elim]
theorem inductionOn_tmul_ιMulti {R M L : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    [AddCommGroup L] [Module R L] {n : ℕ} {motive : M ⊗[R] ⋀[R]^n L → Prop}
    (z : M ⊗[R] ⋀[R]^n L)
    (tmul : ∀ (x : M) (v : Fin n → L), motive (x ⊗ₜ exteriorPower.ιMulti R n v))
    (add : ∀ a b, motive a → motive b → motive (a + b)) : motive z := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => exact add a b ha hb
  | tmul x y =>
    induction exteriorPower.mem_span_ιMulti y using Submodule.span_induction generalizing x with
    | zero => simpa using tmul 0 0
    | add y y' _ _ hy hy' => rw [tmul_add]; exact add _ _ (hy x) (hy' x)
    | smul r y _ hy => rw [← smul_tmul]; exact hy (r • x)
    | mem y hy =>
      obtain ⟨v, rfl⟩ := hy
      exact tmul x v

end TensorProduct

namespace exteriorPower

open TensorProduct

/-- Two linear maps out of `⋀ⁿ(M ⊗ N)` are equal if they agree on the exterior products of pure
tensors. -/
theorem linearMap_ext_tmul {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P] {n : ℕ}
    {f g : ⋀[R]^n (M ⊗[R] N) →ₗ[R] P}
    (h : ∀ (m : Fin n → M) (v : Fin n → N),
      f (ιMulti R n fun i ↦ m i ⊗ₜ v i) = g (ιMulti R n fun i ↦ m i ⊗ₜ v i)) : f = g := by
  refine LinearMap.ext_on_range (ιMulti_span R n _) fun w ↦ ?_
  simpa using MultilinearMap.map_apply_eq_map_apply_of_tmul (f := (ιMulti R n).toMultilinearMap)
    (g := (ιMulti R n).toMultilinearMap) f g (by simpa using h) w

end exteriorPower
