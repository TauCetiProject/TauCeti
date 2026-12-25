/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Norm
public import TauCeti.Algebra.Ring.QPochhammer.Basic

/-!
# Finite q-Pochhammer products with real parameters in the complex numbers

The finite product `(a; q)_n` with real parameters has the same value in `ℝ` and in `ℂ`. So its
norm in `ℂ` is the absolute value of the real product.

## Main results

* `Complex.ofReal_qPochhammer`: the finite product commutes with the coercion from `ℝ` to `ℂ`.
* `Complex.norm_qPochhammer_ofReal`: the norm of the finite product with real parameters.
* `Complex.norm_qPochhammer_neg_ofReal`: for real `x, q ≥ 0`,
  `‖(-x; q)_n‖ = ∏ i < n, (1 + x q ^ i)`.
-/

public section

open Finset TauCeti

namespace Complex

/-- The finite q-Pochhammer product commutes with the coercion from `ℝ` to `ℂ`. -/
@[simp, norm_cast]
theorem ofReal_qPochhammer (a q : ℝ) (n : ℕ) :
    ((qPochhammer a q n : ℝ) : ℂ) = qPochhammer (a : ℂ) (q : ℂ) n :=
  map_qPochhammer ofRealHom a q n

/-- The norm of a finite q-Pochhammer product with real parameters is its absolute value. -/
theorem norm_qPochhammer_ofReal (a q : ℝ) (n : ℕ) :
    ‖qPochhammer (a : ℂ) (q : ℂ) n‖ = |qPochhammer a q n| := by
  rw [← ofReal_qPochhammer, norm_real, Real.norm_eq_abs]

/-- For real `x ≥ 0` and `q ≥ 0`, the norm of `(-x; q)_n` in `ℂ` is
`∏ i < n, (1 + x * q ^ i)`. -/
theorem norm_qPochhammer_neg_ofReal {x q : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q) (n : ℕ) :
    ‖qPochhammer (-(x : ℂ)) (q : ℂ) n‖ = ∏ i ∈ range n, (1 + x * q ^ i) := by
  rw [← ofReal_neg, norm_qPochhammer_ofReal, qPochhammer_def]
  simp only [neg_mul, sub_neg_eq_add]
  exact abs_of_nonneg (prod_nonneg fun i _ ↦ by positivity)

end Complex
