/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Zonal.Polynomial
public import TauCeti.RingTheory.Polynomial.Jacobi.Gegenbauer
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Gegenbauer

/-!
# The zonal polynomial as a Gegenbauer polynomial

For `n ≠ 1`, the zonal polynomial `ω_{n,l}` of `SO(n)` (`TauCeti.zonalPolynomial`) and the
Gegenbauer polynomial `C_l^{(λ)}` with `λ = (n - 2)/2` satisfy

`C_l^{((n-2)/2)} = ((n - 2)_l / l!) ω_{n,l}`,

where `(n - 2)_l / l! = C_l^{(λ)}(1)` (Vilenkin–Klimyk, *Representation of Lie Groups and Special
Functions*, Vol. 2, §9.3.2 (2)–(4), p. 47). For `n ≥ 3` this factor is positive, so `ω_{n,l}` is
the Gegenbauer polynomial normalized by its value at `1`: `ω_{n,l} = C_l^{(λ)} / C_l^{(λ)}(1)`. At
`n = 2` there is no such normalization for `l ≥ 1`: both sides of the identity are `0`, since
`C_l^{(0)} = 0`, and for `l = 0` both are `1`. The identity also holds at `n = 0`, where `λ = -1`;
it fails at `n = 1`.

It is the hypergeometric form of the Gegenbauer polynomial
(`Polynomial.gegenbauer_eq_C_mul_ordinaryHypergeometricPolynomial_comp`, DLMF 18.5.9) at
`λ = (n - 2)/2`, where `₂F₁(-l, l + 2λ; λ + 1/2; (1 - t)/2)` is the defining series of `ω_{n,l}`
(`TauCeti.zonalPolynomial_eq_comp`).

## Main results

* `TauCeti.gegenbauer_eq_zonalPolynomial`: `C_l^{((n-2)/2)} = ((n - 2)_l / l!) ω_{n,l}` for
  `n ≠ 1`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer, 1993, §9.3.2.
* NIST Digital Library of Mathematical Functions, equation 18.5.9, <https://dlmf.nist.gov/18.5>.
-/

public section

open Polynomial

open scoped Nat

namespace TauCeti

/-- The **Gegenbauer form of the zonal polynomial**: for `n ≠ 1` and `λ = (n - 2)/2`,
`C_l^{(λ)} = ((n - 2)_l / l!) ω_{n,l}`, where `(n - 2)_l / l! = C_l^{(λ)}(1)`. For `n ≥ 3` this
factor is positive; at `n = 2` it vanishes for `l ≥ 1`, as does `C_l^{(0)}`. -/
theorem gegenbauer_eq_zonalPolynomial {n : ℕ} (hn : n ≠ 1) (l : ℕ) :
    gegenbauer (((n : ℝ) - 2) / 2) l =
      C ((ascPochhammer ℝ l).eval ((n : ℝ) - 2) / l !) * zonalPolynomial n l := by
  -- `(n - 1)/2` is never a nonpositive integer for `n ≠ 1`
  have h : (ascPochhammer ℝ l).eval (((n : ℝ) - 2) / 2 + 1 / 2) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨k, -, hk⟩
    have : n + 2 * k = 1 := by exact_mod_cast (show (n : ℝ) + 2 * k = 1 by linarith)
    omega
  rw [Polynomial.gegenbauer_eq_C_mul_ordinaryHypergeometricPolynomial_comp _ _ h,
    zonalPolynomial_eq_comp, show 2 * (((n : ℝ) - 2) / 2) = n - 2 by ring,
    show (l : ℝ) + (n - 2) = l + n - 2 by ring,
    show ((n : ℝ) - 2) / 2 + 1 / 2 = (n - 1) / 2 by ring]

end TauCeti
