/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.NormalizedTrace
public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.NumberTheory.Cyclotomic.Tower

import TauCeti.NumberTheory.Cyclotomic.NormalizedTrace.Unramified

/-!
# Tate's bound for the normalized trace on `ℚ_p(μ_{p^∞})`

Let `T = Algebra.normalizedTrace ℚ_[p] (PadicAlgCl p)` be the normalized trace from the algebraic
closure of `ℚ_p` to `ℚ_p`: on a finite extension `L` of `ℚ_p` it is `[L : ℚ_p]⁻¹ Tr_{L/ℚ_p}`.
On the full cyclotomic extension `ℚ_p(μ_{p^∞}) = TauCeti.cyclotomicTower p ℚ_[p] (PadicAlgCl p)`
it is bounded: `‖T z‖ ≤ p ‖z‖`. This is the first case of Tate's normalized traces `R_n`, the
retraction `R_0` of the cyclotomic tower of `ℚ_p` onto its base. It is the analytic input of
Tate's theorem that `ℂ_p` has no nonzero invariants in a nonzero Tate twist.

The proof is elementary. The normalized trace of a root of unity of `p`-power order has norm at
most one: it is `1` for `ζ = 1`, `-(p - 1)⁻¹` in order `p`, and `0` in higher order, read off
from the cyclotomic polynomial, which is the minimal polynomial over `ℚ_p`. An element `z` of
`ℚ_p(μ_{p^{n+1}})` is a `ℚ_p`-combination `∑ aᵢ πⁱ` of the powers below `e = φ(p^{n+1})` of the
uniformizer `π = ζ - 1`. Since `‖π‖ ^ e = ‖p‖`, the nonzero terms have distinct norms, so each is
at most `‖z‖`, and `‖aᵢ‖ ≤ p ‖aᵢ πⁱ‖ ≤ p ‖z‖`. Expanding `πⁱ` binomially, `‖T πⁱ‖ ≤ 1`.

## Main results

* `PadicAlgCl.norm_normalizedTrace_le_one_of_pow_eq_one`: the normalized trace of a root of unity
  of `p`-power order has norm at most one.
* `PadicAlgCl.norm_normalizedTrace_le`: Tate's bound `‖T z‖ ≤ p ‖z‖` on `ℚ_p(μ_{p^∞})`.

## References

* J. Tate, *p-divisible groups*, Proceedings of a Conference on Local Fields (Driebergen, 1966),
  Springer, 1967, §3.1.
* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (2009), §14.1.
* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois representations*, §1.4 and §4.3.

The bound and its proof through the expansion in powers of `ζ - 1` are adapted from
`New.Period.exists_norm_normalizedTrace_le` in `src/Lib/PadicHodge/TateSen.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), which proves
the bound with an inexplicit constant.
-/

public section

open Polynomial Algebra IntermediateField

namespace PadicAlgCl

variable {p : ℕ} [hp : Fact p.Prime]

/-- The normalized trace to `ℚ_p` of a root of unity of `p`-power order has norm at most one: it
is `1` at `1`, `-(p - 1)⁻¹` on a root of order `p`, and `0` on a root of higher order. -/
theorem norm_normalizedTrace_le_one_of_pow_eq_one {ζ : PadicAlgCl p} {n : ℕ}
    (hζ : ζ ^ p ^ n = 1) : ‖normalizedTrace ℚ_[p] (PadicAlgCl p) ζ‖ ≤ 1 :=
  TauCeti.norm_normalizedTrace_le_one_of_pow_eq_one_of_isUniformizer p ℚ_[p] (PadicAlgCl p)
    (Padic.isUniformizer_p_normedFieldValuation p) hζ

/-- The normalized traces of the powers of `ζ - 1`, for a root of unity `ζ` of `p`-power order,
have norm at most one: by the binomial theorem, `(ζ - 1) ^ i` is an integral combination of powers
of `ζ`. -/
theorem norm_normalizedTrace_sub_one_pow_le_one {ζ : PadicAlgCl p} {n : ℕ} (hζ : ζ ^ p ^ n = 1)
    (i : ℕ) : ‖normalizedTrace ℚ_[p] (PadicAlgCl p) ((ζ - 1) ^ i)‖ ≤ 1 :=
  TauCeti.norm_normalizedTrace_sub_one_pow_le_one_of_isUniformizer p ℚ_[p] (PadicAlgCl p)
    (Padic.isUniformizer_p_normedFieldValuation p) hζ i

/-- **Tate's bound for the normalized trace.** On the full cyclotomic extension `ℚ_p(μ_{p^∞})`,
the normalized trace to `ℚ_p` satisfies `‖T z‖ ≤ p ‖z‖`. -/
theorem norm_normalizedTrace_le {z : PadicAlgCl p}
    (hz : z ∈ TauCeti.cyclotomicTower p ℚ_[p] (PadicAlgCl p)) :
    ‖normalizedTrace ℚ_[p] (PadicAlgCl p) z‖ ≤ p * ‖z‖ := by
  simpa only [Padic.norm_p, inv_inv] using
    TauCeti.norm_normalizedTrace_le_of_mem_cyclotomicTower_of_isUniformizer p ℚ_[p] (PadicAlgCl p)
      (Padic.isUniformizer_p_normedFieldValuation p) hz

end PadicAlgCl

namespace TauCeti

/-- Tate's normalized-trace bound, stated intrinsically on the algebraic cyclotomic tower. -/
theorem norm_normalizedTrace_cyclotomicTower_le (p : ℕ) [Fact p.Prime]
    (x : cyclotomicTower p ℚ_[p] (PadicAlgCl p)) :
    ‖Algebra.normalizedTrace ℚ_[p] (cyclotomicTower p ℚ_[p] (PadicAlgCl p)) x‖ ≤ p * ‖x‖ := by
  simpa only [Padic.norm_p, inv_inv] using
    norm_normalizedTrace_cyclotomicTower_le_of_isUniformizer p ℚ_[p] (PadicAlgCl p)
      (Padic.isUniformizer_p_normedFieldValuation p) x

end TauCeti
