/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Module.TensorProduct
public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Binomial
import TauCeti.QuantumGroups.QuantumInteger.Laurent.Vandermonde

/-!
# Toral binomials on tensor products of weight vectors

The toral binomial `[K; c choose r]` acts on a vector of weight `p` by the signed Gaussian binomial
`[p + c choose r]`. On the tensor product of two weight vectors it acts through its coproduct, and
by the signed quantum Vandermonde identity its value there is the one at the sum of the weights.
This file proves this for elements of any bialgebra that have the coproduct of the toral binomials.
It applies to the integral forms of quantized enveloping algebras, where the toral binomials are not
polynomials in the `K_y`, and to their Hopf subalgebras.

## Main results

* `TauCeti.BialgebraModule.smul_tmul_eq_signedLaurentQuantumBinomial_smul`: the action on the tensor
  product of two weight vectors.

## References

* G. Lusztig, *Introduction to quantum groups*, Birkhäuser (1993), Chapters 3 and 31.
-/

public section

open Finset LaurentPolynomial
open scoped TensorProduct

namespace TauCeti.BialgebraModule

variable {k H M N : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
  [AddCommMonoid M] [Module k M] [Module H M] [IsScalarTower k H M]
  [AddCommMonoid N] [Module k N] [Module H N] [IsScalarTower k H N]

/-- Let `x n` and `b c r` be elements of a bialgebra such that `b c r` has the coproduct of the
toral binomial `[K; c choose r]`, with `x n` in the place of `Kⁿ`. If they act on `m` and on `n` by
their values at the integers `p` and `q`, then `b c r` acts on `m ⊗ n` by its value
`[p + q + c choose r]` at `p + q`. The Laurent polynomials are specialized along any ring
homomorphism `φ`. -/
theorem smul_tmul_eq_signedLaurentQuantumBinomial_smul (φ : ℤ[T;T⁻¹] →+* k) {x : ℤ → H}
    {b : ℤ → ℕ → H} {c : ℤ} {r : ℕ}
    (hb : Coalgebra.comul (R := k) (b c r) = ∑ a ∈ range (r + 1), φ (T (c * (r - a : ℕ))) •
      ((b c a * x (r - a : ℕ)) ⊗ₜ[k] (x (-a) * b 0 (r - a))))
    {p q : ℤ} {m : M} {n : N} (hxm : ∀ j, x j • m = φ (T (p * j)) • m)
    (hbm : ∀ a, b c a • m = φ (signedLaurentQuantumBinomial (p + c) a) • m)
    (hxn : ∀ j, x j • n = φ (T (q * j)) • n)
    (hbn : ∀ a, b 0 a • n = φ (signedLaurentQuantumBinomial q a) • n) :
    b c r • tmul k H m n = φ (signedLaurentQuantumBinomial (p + q + c) r) • tmul k H m n := by
  rw [smul_tmul_of_comul_eq_sum hb, add_right_comm, signedLaurentQuantumBinomial_add_eq_sum_range,
    map_sum, sum_smul]
  refine sum_congr rfl fun a _ => ?_
  have hT : (T ((p + c) * (r - a : ℕ) - q * a) : ℤ[T;T⁻¹]) =
      T (c * (r - a : ℕ)) * T (p * (r - a : ℕ)) * T (q * -a) := by
    rw [← T_add, ← T_add]
    congr 1
    ring
  rw [mul_smul, mul_smul, hxm, hbn, smul_comm (b c a), hbm, smul_comm (x _), hxn, hT]
  simp only [map_mul, ← smul_tmul', tmul_smul, smul_smul]
  congr 1
  ring

end TauCeti.BialgebraModule
