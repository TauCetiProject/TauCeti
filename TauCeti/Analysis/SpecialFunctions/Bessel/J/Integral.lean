/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic
import TauCeti.Analysis.SpecialFunctions.Struve.AngerWeber.Series

/-!
# Bessel's integral for `J_n`

At integer order the Anger function equals the Bessel function (`Complex.angerJ_intCast`).
Evenness of cosine turns its defining integral into Bessel's integral
`J_n(z) = π⁻¹ ∫₀^π cos(z sin θ − nθ) dθ` (`Complex.besselJ_int_eq_integral`, DLMF 10.9.2).

## References

* G. N. Watson, *A Treatise on the Theory of Bessel Functions*, 2nd ed., Cambridge University
  Press, 1944, §2.2.
* NIST *Digital Library of Mathematical Functions*, 10.9.2, <https://dlmf.nist.gov/10.9.E2>.

Adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
`DLMF/Bessel/BesselIntegral.lean` (`besselJ_int_eq_integral_cos`).
-/

public section

open scoped Real

namespace Complex

/-- **Bessel's integral** (DLMF 10.9.2): `J_n(z) = π⁻¹ ∫₀^π cos(z sin θ − nθ) dθ` for every integer
`n` and every complex `z`. -/
theorem besselJ_int_eq_integral (n : ℤ) (z : ℂ) :
    besselJ n z = (π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..π, cos (z * Real.sin θ - n * θ) := by
  rw [← angerJ_intCast n z, angerJ_def]
  refine congrArg ((π : ℂ)⁻¹ * ·) (intervalIntegral.integral_congr ?_)
  intro θ _
  dsimp only
  rw [← cos_neg, neg_sub]

end Complex
