/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Schur's test for a convolution kernel on a countable group

For Hölder conjugate exponents `p` and `q`, the bilinear form of the kernel `w (k - l)` on a
countable additive group is bounded on `ℓᵖ × ℓ^q` by the sum of `w`. The case `p = q = 2`, with the
norms written as sums of squares, is `TauCeti.tsum_tsum_mul_mul_le`.

## Main declarations

* `TauCeti.tsum_tsum_mul_mul_le_mul_eLpNorm_mul_eLpNorm`: the bound for all Hölder conjugate
  exponents, with the `ℓᵖ` and `ℓ^q` norms as `eLpNorm` for the counting measure.
-/

public section

namespace TauCeti

open MeasureTheory
open scoped ENNReal

/-- **Schur's test for a convolution kernel on a countable group**, for Hölder conjugate `p` and
`q`: on a countable additive group `G` with measurable singletons, for `w, y, z : G → ℝ≥0∞`,
`∑_{k, l} w(k - l) yₖ zₗ ≤ (∑ₘ w(m)) ‖y‖_p ‖z‖_q`, with the norms for the counting measure. -/
theorem tsum_tsum_mul_mul_le_mul_eLpNorm_mul_eLpNorm {G : Type*} [AddGroup G] [Countable G]
    [MeasurableSpace G] [MeasurableSingletonClass G] {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    (w y z : G → ℝ≥0∞) :
    ∑' k, ∑' l, w (k - l) * (y k * z l) ≤
      (∑' m, w m) * eLpNorm y p Measure.count * eLpNorm z q Measure.count := by
  have hrow (k : G) : ∫⁻ l, w (k - l) ∂Measure.count ≤ ∑' m, w m := by
    rw [lintegral_count]; exact ((Equiv.subLeft k).tsum_eq w).le
  have hcol (l : G) : ∫⁻ k, w (k - l) ∂Measure.count ≤ ∑' m, w m := by
    rw [lintegral_count]; exact ((Equiv.subRight l).tsum_eq w).le
  have h := AEMeasurable.lintegral_lintegral_mul_mul_le_mul_eLpNorm_mul_eLpNorm
    (μ := Measure.count) (ν := Measure.count)
    (k := fun k l : G ↦ w (k - l)) (measurable_of_countable _).aemeasurable
    (f := y) (g := z) (p := p) (q := q) (ae_of_all _ hrow) (ae_of_all _ hcol)
  simp only [lintegral_count] at h
  exact h.trans_eq' (tsum_congr fun k ↦ tsum_congr fun l ↦ by ring)

end TauCeti
