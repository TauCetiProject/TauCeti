/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.LocalField.IwasawaLog.Etale
import TauCeti.RingTheory.NormTrace.Pi

/-!
# Examples of the norm–trace identity for the étale Iwasawa logarithm

For a finite extension `L` of `ℚ_[p]` of degree `d` and a nonzero `a ∈ ℚ_[p]`, both sides of
`log (N_{L/ℚ_[p]} a) = Tr_{L/ℚ_[p]} (log a)` equal `d · log a`; for an unramified quadratic
extension of `ℚ_[5]` and `a = 6` this is `log 36 = 2 log 6`.

For the split algebra `Fin 2 → ℚ_[p]` over `ℚ_[p]`, the norm of a unit `u` is `u 0 * u 1` and
the trace is the sum of the components, so the identity becomes
`log (u 0 * u 1) = log (u 0) + log (u 1)`.
-/

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]

example {L : Type*} [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L] {a : ℚ_[p]}
    (ha : a ≠ 0) :
    etaleIwasawaLog p ℚ_[p] (Algebra.norm ℚ_[p] (algebraMap ℚ_[p] L a)) =
        Module.finrank ℚ_[p] L * etaleIwasawaLog p ℚ_[p] a ∧
      Algebra.trace ℚ_[p] L (etaleIwasawaLog p L (algebraMap ℚ_[p] L a)) =
        Module.finrank ℚ_[p] L * etaleIwasawaLog p ℚ_[p] a := by
  refine ⟨?_, ?_⟩
  · rw [Algebra.norm_algebraMap, etaleIwasawaLog_eq_localIwasawaLog,
      etaleIwasawaLog_eq_localIwasawaLog,
      (isIwasawaLog_localIwasawaLog (hasIwasawaDecomposition_padic p)).map_pow ha]
  · rw [← map_etaleIwasawaLog p (algebraMap ℚ_[p] L), Algebra.trace_algebraMap, nsmul_eq_mul]

example (u : (Fin 2 → ℚ_[p])ˣ) :
    etaleIwasawaLog p ℚ_[p] ((u : Fin 2 → ℚ_[p]) 0 * (u : Fin 2 → ℚ_[p]) 1) =
      etaleIwasawaLog p ℚ_[p] ((u : Fin 2 → ℚ_[p]) 0) +
        etaleIwasawaLog p ℚ_[p] ((u : Fin 2 → ℚ_[p]) 1) := by
  have h := etaleIwasawaLog_norm_eq_trace (p := p) (A := ℚ_[p]) u
  simpa [Fin.prod_univ_two, Fin.sum_univ_two] using h

end TauCeti
