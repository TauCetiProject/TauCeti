/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.Direction.Matrices
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationRing

/-!
# Norm budgets for changes of theta directions

Over the valuation ring of an algebraically closed field, the roots used to impose the
Frobenius congruences can be chosen in the ring itself. For a real-valued multiplicative
valuation the resulting determinants have a product bounded below by the valuation of the
modulus to the power of the total deduction. This is the factor needed when transporting
an estimate for a jet back through the change of directions.

The deduction and the scaling of its weights are those of `New.exists_newDirection_dvd`
and `New.norm_rpow_sum_cost_eq_prod_congruenceModulus` in
`New/Derivatives/Divisibility/NullFrames.lean` of [grh-lean](https://github.com/lsernau/grh-lean)
at `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section

open Finset Matrix
open scoped NNReal

namespace Valuation

open TauCeti (DirectionPairExempt directionDeductionCost
  exists_direction_matrices_with_dvd_frobenius_pairings)

/-- For finitely many exponents `e` and a modulus `π ∣ p` in the valuation ring of an
algebraically closed field, choose simultaneous integral changes of directions with the
nonexempt Frobenius pairings divisible by `π`. The valuation of the weighted determinant
product is bounded below by `v(π)` raised to the total deduction. No root data or
separately chosen congruence moduli are needed. -/
theorem exists_direction_matrices_with_frobenius_norm_budget
    {K ι n τ : Type*} [Field K] [IsAlgClosed K] [Fintype ι] [Fintype n] [Fintype τ]
    {height : ι → ℕ} (v : Valuation K ℝ≥0) {p : ℕ} (hp : p.Prime)
    {π : v.valuationSubring} (hπ : π ∣ (p : v.valuationSubring))
    (s : Finset ℕ) (partner : ℕ → τ → τ) (mark : τ → Bool)
    (a : τ → Option ι → ℕ)
    (Y : ∀ (_ : τ) (h : Option ι),
      (Fin (h.elim 1 height) → v.valuationSubring) →ₗ[v.valuationSubring]
        (n → v.valuationSubring)) :
    ∃ g : ∀ (_ : τ) (h : Option ι),
      Matrix (Fin (h.elim 1 height)) (Fin (h.elim 1 height)) v.valuationSubring,
      (∀ e ∈ s, ∀ t h j, ¬DirectionPairExempt (mark t) (mark (partner e t)) h j →
        ∀ k k', π ∣ (fun u ↦ (Y t h (g t h k) u) ^ (p ^ e)) ⬝ᵥ
          Y (partner e t) j (g (partner e t) j k')) ∧
      (v (π : K) : ℝ) ^ (∑ e ∈ s, ∑ t,
        (directionDeductionCost height (a t) (a (partner e t)) (p ^ e)
          (mark t) (mark (partner e t)) : ℝ) / (p ^ e : ℕ)) ≤
        (v ((∏ t, ∏ h, (g t h).det ^ a t h : v.valuationSubring) : K) : ℝ) := by
  -- Roots of monic polynomials over the valuation ring stay in that ring.
  let : IsIntegrallyClosed v.valuationSubring :=
    (ValuationRing.integers v.valuationSubring K).isIntegrallyClosed
  let : TauCeti.IsAbsolutelyIntegrallyClosed v.valuationSubring :=
    TauCeti.IsAbsolutelyIntegrallyClosed.of_isIntegrallyClosed_of_isAlgClosed K
  have hpow (e : ℕ) : 0 < p ^ e := pow_pos hp.pos _
  choose d hd using fun e ↦ TauCeti.IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq π (hpow e)
  obtain ⟨g, hg, hdet⟩ := exists_direction_matrices_with_dvd_frobenius_pairings hp hπ s id
    partner mark a Y d (fun e _ ↦ by simpa only [id_eq, hd e] using Associated.refl π)
    (fun e _ t j ↦ by
      obtain ⟨x, hx⟩ := TauCeti.IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq
        (Y (partner e t) none 1 j) (hpow e)
      exact ⟨x, by simp [hx]⟩)
  refine ⟨g, hg, ?_⟩
  obtain ⟨u, hu⟩ := hdet
  -- A root of the modulus divides its exponent in the determinant budget by `p^e`.
  have hnorm (e : ℕ) : (v (d e : K) : ℝ) = (v (π : K) : ℝ) ^ ((p ^ e : ℕ) : ℝ)⁻¹ := by
    rw [← hd e, Subring.coe_pow, map_pow, NNReal.coe_pow,
      Real.pow_rpow_inv_natCast (NNReal.coe_nonneg _) (hpow e).ne']
  calc
    _ = (v (v.valuationSubring.subtype (∏ e ∈ s, ∏ t, d e ^ directionDeductionCost height
        (a t) (a (partner e t)) (p ^ e) (mark t) (mark (partner e t)))) : ℝ) := by
      simp only [map_prod, map_pow, NNReal.coe_prod, NNReal.coe_pow,
        ValuationSubring.subtype_apply, hnorm]
      have hnonneg : 0 ≤ (v (π : K) : ℝ) := NNReal.coe_nonneg _
      rw [Real.rpow_sum_of_nonneg hnonneg (fun e _ ↦ sum_nonneg fun t _ ↦ by positivity)]
      refine prod_congr rfl fun e _ ↦ ?_
      rw [Real.rpow_sum_of_nonneg hnonneg (fun t _ ↦ by positivity)]
      refine prod_congr rfl fun t _ ↦ ?_
      rw [← Real.rpow_mul_natCast hnonneg, mul_comm, ← div_eq_mul_inv]
    _ ≤ _ := by
      simp only [id_eq] at hu
      rw [hu, map_mul, map_mul, NNReal.coe_mul, ValuationSubring.subtype_apply]
      exact mul_le_of_le_one_right (NNReal.coe_nonneg _)
        (NNReal.coe_le_one.mpr ((Valuation.valuationSubring.integers v).map_le_one u))

end Valuation
