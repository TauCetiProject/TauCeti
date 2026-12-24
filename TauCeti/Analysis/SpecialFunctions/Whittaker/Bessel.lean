/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Bessel
public import TauCeti.Analysis.SpecialFunctions.Whittaker.W
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Whittaker's function at zero first parameter and the modified Bessel function K

For every complex order `ν`, `Complex.whittakerW_zero_eq_besselK` gives
`W_{0,ν}(2z) = (2z/π)^{1/2} K_ν(z)` for `z ≠ 0` (DLMF 13.18.9).
The reverse identity `Complex.besselK_eq_whittakerW_zero` (DLMF 10.39.8) excludes the
negative real axis, where the principal square roots of `π/(2z)` and `2z/π` are not reciprocal.

Adapted from B. Braams, `lean-DLMF` (`whittakerW_besselK` in `DLMF/Confluent/Relations.lean`),
<https://github.com/bjbraams/lean-DLMF>.
-/

public section

open scoped Real

namespace Complex

/-- **Whittaker's function at `κ = 0` through `K_ν`** (DLMF 13.18.9). For every `ν` and every
`z ≠ 0`, `W_{0,ν}(2z) = (2z/π)^{1/2} K_ν(z)`, with the principal square root. -/
theorem whittakerW_zero_eq_besselK (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    whittakerW 0 ν (2 * z) = (2 * z / π) ^ (1 / 2 : ℂ) * besselK ν z := by
  have h2z : 2 * z ≠ 0 := mul_ne_zero two_ne_zero hz
  rw [whittakerW_def, show 1 / 2 + ν - 0 = ν + 1 / 2 by ring, add_comm 1 (2 * ν),
    kummerU_eq_besselK ν hz, TauCeti.div_ofReal_cpow Real.pi_pos.le,
    ← ofReal_sqrt_eq_cpow Real.pi_pos.le, cpow_add _ _ h2z, cpow_neg,
    show -(2 * z) / 2 = -z by ring, exp_neg]
  have hpow : (2 * z) ^ ν ≠ 0 := cpow_ne_zero_iff.2 (Or.inl h2z)
  field_simp [exp_ne_zero]

/-- **`K_ν` through Whittaker's function at `κ = 0`** (DLMF 10.39.8). For every `ν` and every `z`
off the negative real axis, `K_ν(z) = (π/(2z))^{1/2} W_{0,ν}(2z)`, with the principal square root;
at `z = 0` both sides are `0`. -/
theorem besselK_eq_whittakerW_zero (ν : ℂ) {z : ℂ} (hz : z.arg ≠ π) :
    besselK ν z = (π / (2 * z)) ^ (1 / 2 : ℂ) * whittakerW 0 ν (2 * z) := by
  rcases eq_or_ne z 0 with rfl | hz₀
  · simp
  have harg : (2 * z / π).arg ≠ π := by
    rw [show 2 * z / (π : ℂ) = ((2 / π : ℝ) : ℂ) * z by push_cast; ring,
      arg_ofReal_mul (by positivity)]
    exact hz
  have hne : (2 * z / π) ^ (1 / 2 : ℂ) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl
    (div_ne_zero (mul_ne_zero two_ne_zero hz₀) (ofReal_ne_zero.2 Real.pi_ne_zero)))
  rw [whittakerW_zero_eq_besselK ν hz₀, ← inv_div (2 * z) (π : ℂ), inv_cpow _ _ harg,
    inv_mul_cancel_left₀ hne]

end Complex
