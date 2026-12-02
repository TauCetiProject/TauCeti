/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Data.Fintype.Sigma
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ScalarTranslates

/-!
# Scalar-coset contributions to second moments

In a product of general linear groups over residue fields, a scalar translate of a
reduced Bessel subgroup element is determined by that element and by the scalar at
each place. Counting scalar tuples bounds the total second-moment contribution of
these cosets without requiring that the cosets be disjoint or that every tuple be
realized by a global scalar.

This estimate corresponds to `New.Filling.sum_secondMoment_inScalarCoset_le` in
`grh/src/New/Spanning/Unfolding/MomentBounds.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`.
-/

public section

open Matrix

namespace TauCeti

/-- Suppose the residue-field cardinalities in block `i` are at most `p i`. Then the sum of
weights bounded pointwise by `C ≥ 0` on scalar translates of `t` is at most the product of
the block bounds `p i ^ Fintype.card (W i)` times `t.card * C`.

For two level primes with `f` places each, taking `C = 2 * D` gives
`2 * (p 0 * p 1)^f * (t.card * D)`. In the Bessel application, `t.card * D` is the identity
second moment and `t` enumerates the reduced Bessel subgroup. -/
theorem sum_le_of_forall_exists_scalar_smul {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    {W : ι → Type*} [∀ i, Fintype (W i)]
    {F : (Σ i, W i) → Type*} [∀ w, Semiring (F w)] [∀ w, Fintype (F w)]
    {s t : Finset (∀ w, GL n (F w))} {p : ι → ℕ} (hF : ∀ w, Fintype.card (F w) ≤ p w.1)
    (h : ∀ g ∈ s, ∃ u : ∀ w, F w, ∃ a ∈ t,
      ∀ w, (↑(g w) : Matrix n n (F w)) = u w • (↑(a w) : Matrix n n (F w)))
    {β : (∀ w, GL n (F w)) → ℝ} {C : ℝ} (hC : 0 ≤ C) (hβ : ∀ g ∈ s, β g ≤ C) :
    ∑ g ∈ s, β g ≤ (((∏ i, p i ^ Fintype.card (W i)) * t.card : ℕ) : ℝ) * C := by
  classical
  have hprod : ∏ w, Fintype.card (F w) ≤ ∏ i, p i ^ Fintype.card (W i) := calc
    ∏ w, Fintype.card (F w) ≤ ∏ w : Σ i, W i, p w.1 :=
      Finset.prod_le_prod fun w _ ↦ hF w
    _ = ∏ i, p i ^ Fintype.card (W i) := by simp [Fintype.prod_sigma]
  have hcard := (card_le_prod_card_mul_card_of_forall_exists_scalar_smul h).trans
    (Nat.mul_le_mul_right t.card hprod)
  calc
    ∑ g ∈ s, β g ≤ (s.card : ℝ) * C := by
      simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul s β C hβ
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hC

end TauCeti
