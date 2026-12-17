/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.Algebra.BigOperators.NatAntidiagonal

/-!
# Coalgebra laws on a family with antidiagonal coproduct

Let `a : ℕ → A` be a family in an `R`-algebra, and let `Δ : A → A ⊗ A` and `ε : A → R` be algebra
homomorphisms with `Δ(a n) = ∑_{i + j = n} a i ⊗ a j` and `ε(a n) = δ_{n0}`. This file checks the
laws of a cocommutative coalgebra on every `a n`: coassociativity, the two counit laws and
cocommutativity. When the `a n` generate `A` as an algebra, as the complete homogeneous or
elementary symmetric functions do, these pointwise identities are what a bialgebra built with
`Bialgebra.ofAlgHom` needs, after the extensionality principle of `A`.

## Main results

* `TauCeti.Bialgebra.coassoc_apply_of_comul_eq_sum_antidiagonal`: coassociativity on `a n`.
* `TauCeti.Bialgebra.rTensor_counit_comul_apply_of_eq_sum_antidiagonal` and
  `TauCeti.Bialgebra.lTensor_counit_comul_apply_of_eq_sum_antidiagonal`: the two counit laws on
  `a n`.
* `TauCeti.Bialgebra.comm_comul_apply_of_eq_sum_antidiagonal`: cocommutativity on `a n`.
-/

public section

open Finset TensorProduct

namespace TauCeti.Bialgebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  {Δ : A →ₐ[R] A ⊗[R] A} {ε : A →ₐ[R] R} {a : ℕ → A}

/-- **Coassociativity on a family with antidiagonal coproduct**: if
`Δ(a n) = ∑_{i + j = n} a i ⊗ a j` for all `n`, then `(Δ ⊗ id) ∘ Δ` and `(id ⊗ Δ) ∘ Δ` agree on
every `a n`, up to the associator. -/
theorem coassoc_apply_of_comul_eq_sum_antidiagonal
    (hΔ : ∀ n, Δ (a n) = ∑ p ∈ antidiagonal n, a p.1 ⊗ₜ[R] a p.2) (n : ℕ) :
    Algebra.TensorProduct.assoc R R R A A A (Algebra.TensorProduct.map Δ (.id R A) (Δ (a n))) =
      Algebra.TensorProduct.map (.id R A) Δ (Δ (a n)) := by
  simp only [hΔ, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, sum_tmul, tmul_sum,
    Algebra.TensorProduct.assoc_tmul]
  exact Finset.Nat.sum_antidiagonal_sum_antidiagonal_fst _ fun i j k =>
    a i ⊗ₜ[R] (a j ⊗ₜ[R] a k)

/-- **The left counit law on a family with antidiagonal coproduct**: if
`Δ(a n) = ∑_{i + j = n} a i ⊗ a j` and `ε(a n) = δ_{n0}` for all `n`, then `(ε ⊗ id) ∘ Δ` sends
`a n` to `1 ⊗ a n`. -/
theorem rTensor_counit_comul_apply_of_eq_sum_antidiagonal
    (hΔ : ∀ n, Δ (a n) = ∑ p ∈ antidiagonal n, a p.1 ⊗ₜ[R] a p.2)
    (hε : ∀ n, ε (a n) = if n = 0 then 1 else 0) (n : ℕ) :
    Algebra.TensorProduct.map ε (.id R A) (Δ (a n)) = 1 ⊗ₜ[R] a n := by
  rw [hΔ, map_sum, Finset.sum_eq_single_of_mem (0, n) (by simp) fun p hp hne => ?_]
  · simp [hε]
  · have hp1 : p.1 ≠ 0 := fun h => hne (Prod.ext h (by simpa [h] using (mem_antidiagonal.mp hp)))
    simp [hε, hp1]

/-- **The right counit law on a family with antidiagonal coproduct**: if
`Δ(a n) = ∑_{i + j = n} a i ⊗ a j` and `ε(a n) = δ_{n0}` for all `n`, then `(id ⊗ ε) ∘ Δ` sends
`a n` to `a n ⊗ 1`. -/
theorem lTensor_counit_comul_apply_of_eq_sum_antidiagonal
    (hΔ : ∀ n, Δ (a n) = ∑ p ∈ antidiagonal n, a p.1 ⊗ₜ[R] a p.2)
    (hε : ∀ n, ε (a n) = if n = 0 then 1 else 0) (n : ℕ) :
    Algebra.TensorProduct.map (.id R A) ε (Δ (a n)) = a n ⊗ₜ[R] 1 := by
  rw [hΔ, map_sum, Finset.sum_eq_single_of_mem (n, 0) (by simp) fun p hp hne => ?_]
  · simp [hε]
  · have hp2 : p.2 ≠ 0 := fun h => hne (Prod.ext (by simpa [h] using (mem_antidiagonal.mp hp)) h)
    simp [hε, hp2]

/-- **Cocommutativity on a family with antidiagonal coproduct**: if
`Δ(a n) = ∑_{i + j = n} a i ⊗ a j` for all `n`, then swapping the tensor factors fixes `Δ(a n)`. -/
theorem comm_comul_apply_of_eq_sum_antidiagonal
    (hΔ : ∀ n, Δ (a n) = ∑ p ∈ antidiagonal n, a p.1 ⊗ₜ[R] a p.2) (n : ℕ) :
    Algebra.TensorProduct.comm R A A (Δ (a n)) = Δ (a n) := by
  simp only [hΔ, map_sum, Algebra.TensorProduct.comm_tmul]
  exact Finset.Nat.sum_antidiagonal_swap.symm.trans (by simp)

end TauCeti.Bialgebra
