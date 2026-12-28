/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Weil's formula along residue classes

Weil's formula for the lattice `θℤ ⊂ ℝ` unfolds an integral over `ℝ` into the integral over an
interval of length `θ` of the sum over the translates by `θℤ`
(`TauCeti.lintegral_eq_setLIntegral_Ico_tsum_add_zsmul`). This file proves the variant in which the
summed function depends on the residue class modulo `n` of the translate: the integral over an
interval of length `n θ` of `x ↦ ∑_r F r (x + r θ)`, where `F r` depends only on `r` modulo `n`, is
the sum over the `n` residue classes `u` of the integrals of `F u` over `ℝ`.

This is how the average over a period of a sum over quadratic polynomials with a fixed leading
coefficient is computed one residue class at a time.

## Main results

* `TauCeti.sum_lintegral_eq_setLIntegral_Ico_tsum_add_zsmul`: Weil's formula along residue classes.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- **Weil's formula along residue classes.** Let `F u`, for `u ∈ ℤ/n` with `n ≥ 1`, be measurable
functions `ℝ → [0, ∞]`, and let `θ > 0`. Then
`∑_u ∫_ℝ F u = ∫_t^(t + n θ) ∑_r F r (x + r θ) dx`, where `r` runs over all integers and `F r`
depends only on `r` modulo `n`. For `n = 1` this is Weil's formula
`TauCeti.lintegral_eq_setLIntegral_Ico_tsum_add_zsmul` for the lattice `θℤ`. -/
theorem sum_lintegral_eq_setLIntegral_Ico_tsum_add_zsmul {n : ℕ} [NeZero n] {θ : ℝ}
    (hθ : 0 < θ) (t : ℝ) {F : ZMod n → ℝ → ℝ≥0∞} (hF : ∀ u, Measurable (F u)) :
    ∑ u, ∫⁻ x, F u x = ∫⁻ x in Ico t (t + n * θ), ∑' r : ℤ, F r (x + r • θ) := by
  have hn : (0 : ℝ) < n * θ := mul_pos (Nat.cast_pos.2 (NeZero.pos n)) hθ
  -- split the integers `r` into the classes `k n + u` modulo `n`
  have hsplit (x : ℝ) : ∑' r : ℤ, F r (x + r • θ) =
      ∑ u : ZMod n, ∑' k : ℤ, F u (x + k • (n * θ) + u.val * θ) := by
    rw [tsum_int_eq_sum_zmod_tsum (M := n) fun _ ↦ CompleteLattice.summable]
    simp [add_mul, mul_assoc, add_assoc]
  simp_rw [hsplit]
  rw [lintegral_finsetSum _ fun u _ ↦ by fun_prop]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have h := lintegral_eq_setLIntegral_Ico_tsum_add_zsmul hn t
    ((hF u).comp (measurable_add_const (u.val * θ)))
  simpa [lintegral_add_right_eq_self] using h

end TauCeti
