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
import TauCeti.NumberTheory.LocalField.Padic

/-!
# Tate's bound for the normalized trace on `ℚ_p(μ_{p^∞})`

Let `T = Algebra.normalizedTrace ℚ_[p] (PadicAlgCl p)` be the normalized trace from the algebraic
closure of `ℚ_p` to `ℚ_p`: on a finite extension `L` of `ℚ_p` it is `[L : ℚ_p]⁻¹ Tr_{L/ℚ_p}`.
On the full cyclotomic extension `ℚ_p(μ_{p^∞}) = TauCeti.cyclotomicTower p ℚ_[p] (PadicAlgCl p)`
it is bounded: `‖T z‖ ≤ p ‖z‖`. This is the first case of Tate's normalized traces `R_n`, the
retraction `R_0` of the cyclotomic tower of `ℚ_p` onto its base. It is the analytic input of
Tate's theorem that `ℂ_p` has no nonzero invariants in a nonzero Tate twist.

These estimates specialize the uniformizer-base bounds of
`TauCeti.NumberTheory.Cyclotomic.NormalizedTrace.Unramified` at `K = ℚ_p`.

## Main results

* `PadicAlgCl.norm_normalizedTrace_le`: Tate's bound `‖T z‖ ≤ p ‖z‖` on `ℚ_p(μ_{p^∞})`.

## References

* J. Tate, *p-divisible groups*, Proceedings of a Conference on Local Fields (Driebergen, 1966),
  Springer, 1967, §3.1.
* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (2009), §14.1.
* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois representations*, §1.4 and §4.3.

-/

public section

open Polynomial Algebra IntermediateField

namespace PadicAlgCl

variable {p : ℕ} [hp : Fact p.Prime]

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
