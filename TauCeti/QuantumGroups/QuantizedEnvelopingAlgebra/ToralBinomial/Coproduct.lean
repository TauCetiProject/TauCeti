/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.ToralBinomial

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The coproduct of toral binomials

For a parameter `u` in a field `K` with `u^s ≠ u^(-s)` for `1 ≤ s ≤ m`, this file proves the
coproduct formula

`Δ([K_y; c choose m]_u) =
  ∑_{a+b=m} u^(cb) [K_y; c choose a]_u K_y^b ⊗ K_y^(-a) [K_y; 0 choose b]_u`

in `QuantizedEnvelopingAlgebra D q ⊗[K] QuantizedEnvelopingAlgebra D q`. It is the
`q`-Vandermonde identity `TauCeti.laurentEval_mul_toralBinomialPolynomial` of
`ToralBinomial/Polynomial.lean`, transported to `U_q ⊗[K] U_q` through `K[T;T⁻¹] ⊗[K] K[T;T⁻¹]`.
When some `u^s = u^(-s)` with `1 ≤ s ≤ m`, the binomial is zero and the formula need not hold.

For the generators of Lusztig's integral form, the full-lattice binomials (`u = q = v`) and the
simple-coroot binomials (`u = vᵢ`, `y = dᵢhᵢ`, `c = 0`), the coefficients `u^(cb)` are powers of
`v` and both tensor factors of each summand are again generators times toral elements, which is
how `IntegralForm/Coproduct.lean` uses the formula.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.comulAlgHom_toralBinomial`: the coproduct of
  `[K_y; c choose m]_u`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113, §§2.3, 3.1.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Math. 110, Birkhäuser, 1993, §1.3.
-/

public section

open Finset LaurentPolynomial
open scoped TensorProduct

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

section Coproduct

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K]
  (D : CartanDatum ι X Y) (q : K)
  (hserre : ∀ i j, i ≠ j → quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0)

/-- **Coproduct of toral binomials**: when `u^s ≠ u^(-s)` for `1 ≤ s ≤ m`,
`Δ([K_y; c choose m]_u) = ∑_{a=0}^m u^(c(m-a)) • ([K_y; c choose a]_u K_y^(m-a) ⊗
K_y^(-a) [K_y; 0 choose m-a]_u)`. -/
theorem comulAlgHom_toralBinomial {u : K} {m : ℕ}
    (hm : ∀ s < m, u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)) ≠ 0) (y : Y) (c : ℤ) :
    comulAlgHom D q hserre (toralBinomial D q u y c m) =
      ∑ a ∈ range (m + 1), u ^ (c * (m - a : ℕ)) •
        ((toralBinomial D q u y c a * k D q ((m - a) • y)) ⊗ₜ[K]
          (k D q (-(a • y)) * toralBinomial D q u y 0 (m - a))) := by
  -- Evaluate in `K[T;T⁻¹] ⊗[K] K[T;T⁻¹]` at `T ⊗ T = (T ⊗ 1)(1 ⊗ T)`, then map `T` to `K_y`.
  let x : (K[T;T⁻¹] ⊗[K] K[T;T⁻¹])ˣ := laurentEvalEquiv.symm Algebra.TensorProduct.includeLeft
  let x' : (K[T;T⁻¹] ⊗[K] K[T;T⁻¹])ˣ := laurentEvalEquiv.symm Algebra.TensorProduct.includeRight
  let φ := Algebra.TensorProduct.map (laurentEval (R := K) (kUnitsHom D q (.ofAdd y)))
    (laurentEval (R := K) (kUnitsHom D q (.ofAdd y)))
  have hx (p : K[T;T⁻¹]) : laurentEval x p = p ⊗ₜ 1 := by
    rw [laurentEval_laurentEvalEquiv_symm, Algebra.TensorProduct.includeLeft_apply]
  have hx' (p : K[T;T⁻¹]) : laurentEval x' p = 1 ⊗ₜ p := by
    rw [laurentEval_laurentEvalEquiv_symm, Algebra.TensorProduct.includeRight_apply]
  have h₁ : φ x = k D q y ⊗ₜ 1 := by
    rw [laurentEvalEquiv_symm_apply, Algebra.TensorProduct.includeLeft_apply]
    simp [φ]
  have h₂ : φ ↑x'⁻¹ = 1 ⊗ₜ k D q (-y) := by
    rw [laurentEvalEquiv_symm_apply_inv, Algebra.TensorProduct.includeRight_apply]
    simp [φ]
  have hΔ : (comulAlgHom D q hserre).comp (laurentEval (R := K) (kUnitsHom D q (.ofAdd y))) =
      φ.comp (laurentEval (x * x')) := by
    rw [comp_laurentEval, comp_laurentEval]
    congr 1
    ext
    simp [φ, x, x']
  rw [toralBinomial_def, ← AlgHom.comp_apply, hΔ, AlgHom.comp_apply,
    laurentEval_mul_toralBinomialPolynomial hm, map_sum,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun a _ => ?_
  simp only [map_smul, map_mul, map_pow, hx, hx', h₁, h₂]
  rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
  simp [Algebra.TensorProduct.tmul_pow, toralBinomial_def]

end Coproduct

end QuantizedEnvelopingAlgebra

end TauCeti
