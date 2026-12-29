/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Complex
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p

/-!
# The complex Sobolev space `W^{1,2}(ℝ^ι; ℂ)` of the whole space

On the whole space `ℝ^ι`, with `ι` nonempty, a function of `W^{1,2}(ℝ^ι; ℂ)`
(`TauCeti.ComplexW12`) is determined by its weak gradient, since no nonzero constant is square
integrable.

## Main declarations

* `TauCeti.ComplexW12.eq_zero_of_gradient_eq_zero`: a complex Sobolev function on `ℝ^ι` with
  vanishing weak gradient is zero.
-/

public section

open MeasureTheory TopologicalSpace

namespace TauCeti.ComplexW12

variable {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]

/-- **A complex Sobolev function on the whole space with vanishing gradient is zero.** For `ι`
nonempty, if the weak gradient of `u ∈ W^{1,2}(ℝ^ι; ℂ)` vanishes, then `u = 0`. -/
theorem eq_zero_of_gradient_eq_zero [Nonempty ι] {u : ComplexW12 μ ⊤} (hu : gradient u = 0) :
    u = 0 := by
  have h : ‖W1p.gradient u.ofLp.re‖ ^ 2 + ‖W1p.gradient u.ofLp.im‖ ^ 2 = 0 := by
    rw [← norm_gradient_sq, hu, norm_zero, zero_pow two_ne_zero]
  rw [add_eq_zero_iff_of_nonneg_left (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff,
    norm_eq_zero, norm_eq_zero] at h
  rw [← norm_eq_zero, ← sq_eq_zero_iff, WithLp.complexification_norm_sq_eq,
    W1p.eq_zero_of_gradient_eq_zero ENNReal.ofNat_ne_top h.1,
    W1p.eq_zero_of_gradient_eq_zero ENNReal.ofNat_ne_top h.2]
  simp

end TauCeti.ComplexW12
