/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.Alternating.Uncurry.Fin
import TauCeti.LinearAlgebra.Multilinear.TensorProduct

/-!
# Tensor products with exterior powers

The exterior products `v₀ ∧ ⋯ ∧ vₙ₋₁` span `⋀ⁿ L` (`exteriorPower.mem_span_ιMulti`), and scalars
move across a tensor product, so every element of `M ⊗ ⋀ⁿ L` is a finite sum of pure tensors
`x ⊗ v₀ ∧ ⋯ ∧ vₙ₋₁`. This file records the corresponding induction principle, the analogue of
`TensorProduct.inductionOn` for this generating set, and extensionality for semilinear maps out of a
tensor product of two exterior powers.

Exterior powers of a tensor product have a similar generating set: linear maps out of `⋀ⁿ(M ⊗ N)`
are determined by their values on the products `(m₀ ⊗ v₀) ∧ ⋯ ∧ (mₙ₋₁ ⊗ vₙ₋₁)`.

## Main results

* `TensorProduct.inductionOn_tmul_ιMulti`: induction on `M ⊗ ⋀ⁿ L` through the pure tensors
  `x ⊗ v₀ ∧ ⋯ ∧ vₙ₋₁`.
* `TauCeti.exteriorPower.linearMap_ext_tmul_ιMulti`: maps out of `⋀ⁱ A ⊗ ⋀ʲ B` that are semilinear
  over a fixed ring homomorphism are determined by their values on tensors of pure wedges.
* `exteriorPower.linearMap_ext_tmul`: extensionality for linear maps out of `⋀ⁿ(M ⊗ N)`.
* `exteriorPower.sum_neg_one_pow_smul_sum_removeNth_tmul_eq_zero_of_symmetric`: removing two
  factors of a wedge in all possible ways, with signs, and recording a symmetric bilinear map of
  them in `N` gives zero in `⋀ⁿM ⊗ N`.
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

namespace TauCeti.exteriorPower

open scoped TensorProduct

/-- Two maps `⋀ⁱ A ⊗ ⋀ʲ B → C`, semilinear over the same ring homomorphism `σ`, are equal if they
agree on tensors of pure wedges. -/
theorem linearMap_ext_tmul_ιMulti {R S A B C : Type*} [CommRing R] [Semiring S] {σ : R →+* S}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommMonoid C] [Module S C]
    {i j : ℕ} {g₁ g₂ : ⋀[R]^i A ⊗[R] ⋀[R]^j B →ₛₗ[σ] C}
    (h : ∀ v w, g₁ (_root_.exteriorPower.ιMulti R i v ⊗ₜ _root_.exteriorPower.ιMulti R j w) =
      g₂ (_root_.exteriorPower.ιMulti R i v ⊗ₜ _root_.exteriorPower.ιMulti R j w)) :
    g₁ = g₂ := by
  refine LinearMap.ext_on (s := Set.image2 (fun a b ↦ a ⊗ₜ[R] b)
    (Set.range (_root_.exteriorPower.ιMulti R i))
    (Set.range (_root_.exteriorPower.ιMulti R j))) ?_ ?_
  · rw [← TensorProduct.map₂_mk_top_top_eq_top, ← _root_.exteriorPower.ιMulti_span R i A,
      ← _root_.exteriorPower.ιMulti_span R j B, Submodule.map₂_span_span]
    simp only [TensorProduct.mk_apply]
  · rintro _ ⟨_, ⟨v, rfl⟩, _, ⟨w, rfl⟩, rfl⟩
    exact h v w

end TauCeti.exteriorPower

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

/-- Removing two factors of a wedge in all possible ways, with signs, and recording the value of a
symmetric bilinear map `β` at them in a second tensor factor gives zero, since the two orders of
removal cancel. This gives `d ∘ d = 0` for complexes such as the Eagon–Northcott complex. -/
theorem sum_neg_one_pow_smul_sum_removeNth_tmul_eq_zero_of_symmetric {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommMonoid N] [Module R N] {n : ℕ} {β : M →ₗ[R] M →ₗ[R] N}
    (hβ : ∀ x y, β x y = β y x) (v : Fin (n + 2) → M) :
    ∑ i : Fin (n + 2), (-1 : R) ^ (i : ℕ) • ∑ j : Fin (n + 1), (-1 : R) ^ (j : ℕ) •
      (ιMulti R n (j.removeNth (i.removeNth v)) ⊗ₜ[R] β (v i) (i.removeNth v j)) = 0 := by
  -- Instance search does not find this group structure, since `⋀[R]^n M` is a submodule.
  let : AddCommGroup (⋀[R]^n M ⊗[R] N) := TensorProduct.addCommGroup
  simpa using AlternatingMap.sum_neg_one_pow_smul_sum_removeNth_eq_zero_of_symmetric
    (N := ⋀[R]^n M ⊗[R] N) (f := β.compr₂ (alternatingMapLinearEquiv.symm.toLinearMap ∘ₗ
      (TensorProduct.mk R (⋀[R]^n M) N).flip)) (fun x y ↦ by simp [hβ x y]) v

end exteriorPower
