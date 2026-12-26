/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Split polynomials outside the hull of their roots

Over an ordered commutative ring, a split polynomial `f` is, up to its leading coefficient, the
product of the factors `t - z` over its roots `z`. To the right of all roots every factor is
nonnegative and increasing in `t`, so `|f(t)|` is monotone there. To the left of all roots,
`f(t) f'(t) = lc² ∑_z (t - z) ∏_{z' ≠ z} (t - z')²` is a sum of nonpositive terms (this is the
logarithmic derivative `f'/f = ∑ 1/(t - z)` cleared of denominators).

## Main results

* `Polynomial.Splits.monotoneOn_abs_eval`: if every root of a split `f` is at most `x`, then
  `t ↦ |f(t)|` is monotone on `[x, ∞)`.
* `Polynomial.Splits.eval_mul_eval_derivative_nonpos`: if every root of a split `f` is at least
  `t`, then `f(t) f'(t) ≤ 0`.

Both statements are used in B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
file `DLMF/OrthogonalPolynomials/MonotoneWeights.lean`, for products of real linear factors; the
first proof is adapted from there, while the second replaces its argument through the derivative
of a monotone function by the identity above.
-/

public section

namespace Polynomial

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {f : R[X]}

/-- If every root of a split polynomial `f` is at most `x`, then `t ↦ |f(t)|` is monotone on
`[x, ∞)`. -/
theorem Splits.monotoneOn_abs_eval (hf : f.Splits) {x : R} (hx : ∀ z ∈ f.roots, z ≤ x) :
    MonotoneOn (fun t => |f.eval t|) (Set.Ici x) := by
  intro u hu v hv huv
  have hprod {t : R} (ht : x ≤ t) : 0 ≤ (f.roots.map (t - ·)).prod :=
    Multiset.prod_nonneg fun c hc => by
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hc
      exact sub_nonneg.2 ((hx z hz).trans ht)
  simp only [hf.eval_eq_prod_roots, abs_mul, abs_of_nonneg (hprod hu),
    abs_of_nonneg (hprod hv)]
  refine mul_le_mul_of_nonneg_left (Multiset.prod_map_le_prod_map₀ _ _ (fun z hz => ?_)
    fun z _ => sub_le_sub_right huv z) (abs_nonneg _)
  exact sub_nonneg.2 ((hx z hz).trans hu)

/-- If every root of a split polynomial `f` is at least `t`, then `f(t) f'(t) ≤ 0`. -/
theorem Splits.eval_mul_eval_derivative_nonpos (hf : f.Splits) {t : R}
    (ht : ∀ z ∈ f.roots, t ≤ z) : f.eval t * f.derivative.eval t ≤ 0 := by
  classical
  -- `f(t) f'(t) = lc² ∑_z (t - z) ∏_{z' ≠ z} (t - z')²`, a sum of nonpositive terms
  rw [hf.eval_derivative, hf.eval_eq_prod_roots, mul_mul_mul_comm, ← Multiset.sum_map_mul_left]
  refine mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _)
    ((Multiset.sum_le_card_nsmul _ 0 fun c hc => ?_).trans_eq (nsmul_zero _))
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hc
  rw [← Multiset.prod_map_erase hz, mul_assoc]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (ht z hz)) (mul_self_nonneg _)

end Polynomial
