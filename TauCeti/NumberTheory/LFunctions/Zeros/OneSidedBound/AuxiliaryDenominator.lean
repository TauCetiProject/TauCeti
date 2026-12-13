/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.RatioProducts

/-!
# The denominator budget for auxiliary theta-lift forms

The scalar clearing the denominators of the auxiliary forms has a modulus given by a product
of ratios of absolute values of Hecke L-values, times a power of the twist modulus.
The Gram pairing uses the square of this modulus. The inverse square costs twice the height
of the inverse product, with no contribution from the twist modulus at a prime coprime to it.
The separation of the two large cutoffs absorbs this cost once per added basis vector.

The turn-ratio budget is the one in `New.Data.HasSmallRatios.heightLe_inv_rpow_mul_prod_turnRatio`
and the auxiliary scalar is from `New.Data.exists_span_isAuxiliaryForm_eq_top`, both in
`grh/src/New/Determinant/Twist/LongForms.lean` of lsernau/grh-lean at `72fead1`.
-/

public section

namespace TauCeti.OneSidedBound

/-- At chain length `m` and row step `5 * r`, the cost `2 * m² * (5 * r) * x₁` of the
inverse squared auxiliary modulus is absorbed by `b`. -/
theorem auxiliaryDenominatorCost_le {x x₁ b m r : ℕ} (hx₁ : 2 ≤ x₁) (hxx₁ : x ≤ x₁)
    (hb : x₁ ^ 14 ≤ b) (hm : m ^ 2 ≤ 4 * x) (hr : r ≤ 3 * x ^ 5) :
    2 * m ^ 2 * (5 * r) * x₁ ≤ b := by
  calc
    2 * m ^ 2 * (5 * r) * x₁ ≤ 2 * (4 * x₁) * (5 * (3 * x₁ ^ 5)) * x₁ := by
      gcongr
      · exact hm.trans (by gcongr)
      · exact hr.trans (by gcongr)
    _ = 120 * x₁ ^ 7 := by ring
    _ ≤ x₁ ^ 7 * x₁ ^ 7 := by
      gcongr
      exact (by decide : 120 ≤ 2 ^ 7).trans (Nat.pow_le_pow_left hx₁ 7)
    _ ≤ b := by rw [← pow_add]; exact hb

open PrimePadicIso

/-- Bound the height of the inverse squared modulus of the scalar used to clear denominators
of auxiliary theta-lift forms. There are at most `m²` ratio products (for example, on a subset
of an `m × m` transfer grid), with at most `5 * r` factors per product. The twist-modulus factor
incurs no height cost at embeddings whose prime is coprime to the modulus. -/
theorem heightLe_auxiliary_inv_norm_sq {α κ : Type*} {x x₁ b m r : ℕ}
    {N : PrimePadicIso → ℕ} {γ : PrimePadicIso → ℂ} (e : ℚ)
    {A : Finset α} (B : α → Finset κ) (F : α → κ → PrimePadicIso → ℝ)
    (hN : ∀ ι : PrimePadicIso, ι.prime.Coprime (N ι))
    (hA : A.card ≤ m ^ 2) (hcard : ∀ a ∈ A, (B a).card ≤ 5 * r)
    (hF : ∀ a ∈ A, ∀ i ∈ B a, HeightLe (fun ι ↦ (F a i ι : ℂ)⁻¹) x₁)
    (hγ : ∀ ι, ‖γ ι‖ ^ 2 = ((N ι : ℝ) ^ (e : ℝ) * ∏ a ∈ A, ∏ i ∈ B a, F a i ι) ^ 2)
    (hx₁ : 2 ≤ x₁) (hxx₁ : x ≤ x₁) (hb : x₁ ^ 14 ≤ b)
    (hm : m ^ 2 ≤ 4 * x) (hr : r ≤ 3 * x ^ 5) :
    HeightLe (fun ι ↦ (((‖γ ι‖ ^ 2)⁻¹ : ℝ) : ℂ)) b := by
  classical
  have h := heightLe_inv_rpow_mul_prod (f := fun a i ι ↦ (F a i ι : ℂ))
    (c := (x₁ : ℝ)) (by positivity) hcard hF hN e
  have hcost : 2 * ((m : ℝ) ^ 2 * (5 * r) * x₁) ≤ b := by
    exact_mod_cast (by simpa only [mul_assoc] using
      auxiliaryDenominatorCost_le hx₁ hxx₁ hb hm hr : 2 * (m ^ 2 * (5 * r) * x₁) ≤ b)
  refine (h.pow 2).mono ?_ (fun ι ↦ ?_)
  · calc
      _ ≤ 2 * ((m : ℝ) ^ 2 * (5 * r) * x₁) := by
        push_cast
        gcongr
        exact_mod_cast hA
      _ ≤ b := hcost
  · have heq : (((‖γ ι‖ ^ 2)⁻¹ : ℝ) : ℂ) =
        ((((N ι : ℝ) ^ (e : ℝ) : ℝ) * (∏ a ∈ A, ∏ i ∈ B a, (F a i ι : ℂ)))⁻¹) ^ 2 := by
      simp only [hγ ι, ← inv_pow, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_mul,
        Complex.ofReal_prod]
    rw [heq, Pi.pow_apply]

end TauCeti.OneSidedBound
