/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Real powers of Vandermonde determinants

For real nodes `x` and a real exponent `β`, the real power `|det V(x)| ^ β` of the absolute
Vandermonde determinant is the product `∏_{i<j} |xᵢ - xⱼ| ^ β` of the powered absolute gaps
(`TauCeti.abs_det_vandermonde_rpow_eq_prod`). This is the pair interaction of the beta gas and of
the beta ensembles.
-/

public section

namespace TauCeti

/-- The real power of the absolute Vandermonde determinant of real nodes is the product of the
powered absolute gaps over the pairs `i < j`; `TauCeti.abs_det_vandermonde_pow_eq_prod` is the
natural-power form over any linearly ordered commutative ring. -/
theorem abs_det_vandermonde_rpow_eq_prod {n : ℕ} (x : Fin n → ℝ) (β : ℝ) :
    |(Matrix.vandermonde x).det| ^ β = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ β := by
  rw [Matrix.det_vandermonde, Finset.abs_prod, ← Real.finsetProd_rpow _ _ fun _ _ ↦ abs_nonneg _]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.abs_prod, ← Real.finsetProd_rpow _ _ fun _ _ ↦ abs_nonneg _]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [abs_sub_comm]

end TauCeti
