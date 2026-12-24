/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.LinearAlgebra.Vandermonde

/-!
# Real powers of Vandermonde determinants

For real nodes `x` and a real exponent `β`, the real power `|det V(x)| ^ β` of the absolute
Vandermonde determinant is the product `∏_{i<j} |xᵢ - xⱼ| ^ β` of the powered absolute gaps
(`TauCeti.abs_det_vandermonde_rpow_eq_prod`). This is the pair interaction of the beta gas and of
the beta ensembles.

An affine change `x ↦ c x + d` of all the nodes multiplies it by `|c| ^ (β n (n - 1) / 2)`
(`TauCeti.abs_det_vandermonde_const_mul_add_rpow`).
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

/-- An affine change `x ↦ c x + d` of the `n` nodes multiplies the real power of the absolute
Vandermonde determinant with exponent `β` by `|c| ^ (β n (n - 1) / 2)`. -/
theorem abs_det_vandermonde_const_mul_add_rpow {n : ℕ} (c d : ℝ) (x : Fin n → ℝ) (β : ℝ) :
    |(Matrix.vandermonde fun i ↦ c * x i + d).det| ^ β =
      |c| ^ (β * (n * (n - 1) / 2)) * |(Matrix.vandermonde x).det| ^ β := by
  have h : (Matrix.vandermonde fun i ↦ c * x i + d).det =
      c ^ n.choose 2 * (Matrix.vandermonde x).det := by
    simp only [det_vandermonde_eq_prod_finStrictUpper, add_sub_add_right_eq_sub, ← mul_sub,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_finStrictUpper]
  rw [h, abs_mul, abs_pow, Real.mul_rpow (pow_nonneg (abs_nonneg c) _) (abs_nonneg _),
    ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg c), Nat.cast_choose_two, mul_comm β]

end TauCeti
