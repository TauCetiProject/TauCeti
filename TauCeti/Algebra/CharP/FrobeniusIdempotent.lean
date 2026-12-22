/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Frobenius twist of central idempotent coefficients

Let `k` be a commutative semiring of prime characteristic `p` (`[Fact p.Prime] [CharP k p]`).
For a finite-dimensional matrix representation `χ : G → Matrix n n k` with central idempotent
coefficient `a γ = ((d : k) * c) * (χ γ⁻¹).trace` (where `c` is fixed by `frobenius k p`, e.g.,
`(|G| : k)⁻¹` in a field), raising `a γ` to the `p`-th power replaces `χ γ⁻¹` by its entrywise
Frobenius twist `(χ γ⁻¹).map (frobenius k p)` ([Kat72, (3.3.1)]).

## Main results

* `Matrix.centralIdempotentCoeff_frobenius`: in prime characteristic `p`, raising the central
  idempotent coefficient `((d : k) * c) * A.trace` (with `c ^ p = c`) to the `p`-th power yields
  `((d : k) * c) * (A.map (frobenius k p)).trace` ([Kat72, (3.3.1)]).

## References

* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), (3.3.1).
-/

public section

namespace Matrix

variable {k n : Type*} [CommSemiring k] [Fintype n]

/-- In a commutative semiring `k` of prime characteristic `p`, raising a central idempotent
coefficient `((d : k) * c) * A.trace` (where `c` is fixed by `frobenius k p`, e.g., `(|G| : k)⁻¹`
in a field) to the `p`-th power replaces `A` by its Frobenius twist `A.map (frobenius k p)`
([Kat72, (3.3.1)]). -/
theorem centralIdempotentCoeff_frobenius (p : ℕ) [Fact p.Prime] [CharP k p]
    (d : ℕ) {c : k} (hc : c ^ p = c) (A : Matrix n n k) :
    (((d : k) * c) * A.trace) ^ p = ((d : k) * c) * (A.map (frobenius k p)).trace := by
  rw [mul_pow, mul_pow, show (d : k) ^ p = frobenius k p d from rfl, map_natCast, hc,
    show A.trace ^ p = frobenius k p A.trace from rfl,
    (AddMonoidHom.map_trace (frobenius k p) A).symm]

end Matrix
