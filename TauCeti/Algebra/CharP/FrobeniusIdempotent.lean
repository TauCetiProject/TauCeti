/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Frobenius twist of group-algebra operators and central idempotents

Let `k` be a commutative ring of prime characteristic `p` (`[CharP k p]`) and let `G` be a finite
group acting `k`-linearly on a `k`-module `M` via `ρ : G → Module.End k M`. For any weight
function `a : G → k`, define the averaged operator `P(a) := ∑ γ : G, a γ • ρ γ : Module.End k M`.

Under Frobenius base change `frobBaseChange : M → k' ⊗[k] M`, `m ↦ 1 ⊗ₜ m` (where `k'` is a
`k`-algebra via `frobenius k p`, or any ring homomorphism `φ : k →+* k'` with `φ = frobenius k p`),
applying `P(a)` before Frobenius pullback equals applying the Frobenius-twisted operator
`P(fun γ ↦ (a γ) ^ p)` after Frobenius pullback:

`1 ⊗ₜ (∑ γ, a γ • ρ γ m) = ∑ γ, (a γ) ^ p • (1 ⊗ₜ ρ γ m)`.

In particular, for a finite-dimensional matrix representation `χ : G → Matrix n n k` with
central idempotent coefficient `a γ = (Fintype.card n / Fintype.card G) * (χ γ⁻¹).trace`,
`(a γ) ^ p` equals the corresponding coefficient for the Frobenius-twisted representation
`χ^{(p)} γ := (χ γ).map (frobenius k p)` ([Kat72, (3.3.1)]).

## Main results

* `TensorProduct.one_tmul_sum_smul`: base-change semilinearity of finite weighted sums
  of operators `1 ⊗ₜ (∑ γ, a γ • ρ γ m) = ∑ γ, algebraMap k k' (a γ) • (1 ⊗ₜ ρ γ m)`.
* `Matrix.trace_map_frobenius`: `(A.map (frobenius k p)).trace = A.trace ^ p` in characteristic `p`.
* `Matrix.centralIdempotentCoeff_frobenius`: in characteristic `p`, raising the central idempotent
  coefficient `(d * (|G| : k)⁻¹) * (χ γ⁻¹).trace` to the `p`-th power yields the coefficient for
  the Frobenius-twisted matrix representation `χ^{(p)}` ([Kat72, (3.3.1)]).

## References

* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), (3.3.1).
-/

public section

open TensorProduct

namespace Matrix

variable {k n : Type*} [CommSemiring k] [Fintype n]

/-- In prime characteristic `p`, the trace of the entrywise Frobenius twist `A.map (frobenius k p)`
equals `(A.trace) ^ p`. -/
theorem trace_map_frobenius (p : ℕ) [Fact p.Prime] [CharP k p] (A : Matrix n n k) :
    (A.map (frobenius k p)).trace = A.trace ^ p := by
  simp only [Matrix.trace, Matrix.diag, Matrix.map_apply]
  rw [← map_sum]
  rfl

/-- In a commutative ring `k` of prime characteristic `p`, raising a central idempotent coefficient
`((d : k) * c) * A.trace` (where `c` is fixed by `frobenius k p`, e.g., `(|G| : k)⁻¹` in a field)
to the `p`-th power replaces `A` by its Frobenius twist `A.map (frobenius k p)`
([Kat72, (3.3.1)]). -/
theorem centralIdempotentCoeff_frobenius (p : ℕ) [Fact p.Prime] [CharP k p]
    (d : ℕ) {c : k} (hc : c ^ p = c) (A : Matrix n n k) :
    (((d : k) * c) * A.trace) ^ p = ((d : k) * c) * (A.map (frobenius k p)).trace := by
  rw [mul_pow, mul_pow, show (d : k) ^ p = frobenius k p d from rfl, map_natCast, hc,
    trace_map_frobenius]

end Matrix

namespace TensorProduct

variable {k k' M G : Type*} [CommSemiring k] [CommSemiring k'] [Algebra k k']
  [AddCommMonoid M] [Module k M] [Fintype G]

/-- Pushing a weighted sum `∑ γ, a γ • ρ γ m` forward along `m ↦ 1 ⊗ₜ m` into `k' ⊗[k] M`
maps each scalar weight `a γ` by `algebraMap k k'`. When `algebraMap k k'` is the Frobenius
endomorphism `frobenius k p`, this gives `1 ⊗ₜ (∑ γ, a γ • ρ γ m) = ∑ γ, (a γ) ^ p • (1 ⊗ₜ ρ γ m)`
([Kat72, (3.3.1)]). -/
theorem one_tmul_sum_smul (a : G → k) (ρ : G → M → M) (m : M) :
    (1 : k') ⊗ₜ[k] (∑ γ : G, a γ • ρ γ m) =
      ∑ γ : G, algebraMap k k' (a γ) • ((1 : k') ⊗ₜ[k] ρ γ m) := by
  rw [tmul_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [← smul_tmul, smul_tmul', Algebra.smul_def, mul_one, smul_eq_mul, mul_one]

end TensorProduct
