/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.FamilyOverPairs.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.NumberTheory.Padics.Basic
import TauCeti.NumberTheory.Padics.PadicInt.Basic

/-!
# Rescaling a coefficient bound by the vacuum, the loss products and the factorials

The last step of the sharpness of the valuation bound for theta derivatives (§5.6 (e) of the
roadmap ShortGRH/DivisibilityOfThetaDerivatives). There, at every prime `p` some coefficient `x`
of the jet series of an indicator datum has
`p ^ (-(S_p + 2 ∑_τ v_p(B_τ) - ∑_τ v_p(l_τ!))) ‖ι_p(M ^ (12 f) c₀)‖ ≤ ‖ι_p x‖`, with `c₀ ≠ 0` a
value of the integral vacuum and `B_τ` the loss products; dividing by
`t = M ^ (12 f) c₀ ∏_τ B_τ ^ 2` and multiplying by `∏_τ l_τ!` gives
`p ^ (-S_p) ≤ ‖ι_p(x / t ∏_τ l_τ!)‖`, with one `t` for all primes.

* `TauCeti.OneSidedBound.norm_natCast_prod_eq_rpow_neg_sum`: in a normed `ℚ_p`-algebra with
  `‖1‖ = 1`, a product of nonzero natural numbers has norm `p ^ (-∑ v_p)`.
* `TauCeti.OneSidedBound.rpow_neg_le_norm_div_mul_prod`: the rescaling at one prime, for any
  `ι : ℂ →+* K`.
* `TauCeti.OneSidedBound.exists_rpow_neg_le_norm_div_mul_prod_factorial`: one `t ≠ 0` for all
  primes, from the bound at every `ι : PrimePadicIso` and a bound for the conjugates of `t`.

Adapted from `rpow_neg_eq_inv_mul_rpow`, `rpow_neg_le_norm_div_mul_prod`,
`New.norm_natCast_prod_eq_rpow_neg_sum` and the last step of
`New.Data.exists_rpow_neg_localPrimeSumTotal_le_norm_coeff` in
`src/New/Derivatives/Sharpness/BoundAttained.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the embedding is a fixed `ιₚ : ℂ → ℂ_[p]`
and the coefficients are those of indicator data; here `ι` is any ring homomorphism to a normed
`ℚ_p`-algebra, and the coefficients any set of complex numbers.
-/

@[expose] public section

open Finset Real

namespace TauCeti.OneSidedBound

section Rescale

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
  [NormOneClass K]

variable (p) in
/-- The norm of a product of nonzero natural numbers in a normed `ℚ_p`-algebra with `‖1‖ = 1` is
`p ^ (-∑ v_p)`. -/
theorem norm_natCast_prod_eq_rpow_neg_sum {ι : Type*} [Fintype ι] {L : ι → ℕ}
    (hL : ∀ i, L i ≠ 0) :
    ‖((∏ i, L i : ℕ) : K)‖ = (p : ℝ) ^ (-∑ i, (padicValNat p (L i) : ℝ)) := by
  have hp : (0 : ℝ) < p := mod_cast (Fact.out : p.Prime).pos
  rw [Nat.cast_prod, norm_prod, ← Finset.sum_neg_distrib, Real.rpow_sum_of_pos hp]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [TauCeti.norm_natCast_eq_norm_padic (p := p), Padic.norm_natCast_eq_rpow (hL i)]

/-- For `p > 0`, `v ≠ 0` and real `S`, `a`, `b`:
`p ^ (-S) = (v * (p ^ (-a)) ^ 2)⁻¹ * p ^ (-b) * (p ^ (-(S + 2 * a - b)) * v)`. -/
theorem rpow_neg_eq_inv_mul_rpow {p v S a b : ℝ} (hp : 0 < p) (hv : v ≠ 0) :
    p ^ (-S) = (v * (p ^ (-a)) ^ 2)⁻¹ * p ^ (-b) * (p ^ (-(S + 2 * a - b)) * v) := by
  rw [mul_inv, ← rpow_natCast, ← rpow_mul hp.le, ← rpow_neg hp.le]
  have h_cancel : v⁻¹ * v = 1 := inv_mul_cancel₀ hv
  calc p ^ (-S)
      = (p ^ (-(-a * (2 : ℕ))) * p ^ (-b) * p ^ (-(S + 2 * a - b))) * (v⁻¹ * v) := by
        rw [h_cancel, mul_one, ← rpow_add hp, ← rpow_add hp]
        congr 1
        push_cast
        ring
    _ = _ := by ring

variable (p) in
/-- **Rescaling at one prime.** Let `ι : ℂ →+* K` with `K` a normed `ℚ_p`-algebra, `m₀ ≠ 0`,
`c₀ ≠ 0`, and `L`, `F` families of nonzero natural numbers. If
`p ^ (-(S + 2 ∑ v_p(L i) - ∑ v_p(F i))) ‖ι(m₀ ^ k c₀)‖ ≤ ‖ι x‖`, then
`p ^ (-S) ≤ ‖ι(x / ((m₀ ^ k ∏ L i ^ 2) c₀) ∏ F i)‖`. -/
theorem rpow_neg_le_norm_div_mul_prod (ι : ℂ →+* K) {ιdx : Type*} [Fintype ιdx] {S : ℝ}
    {m₀ k : ℕ} (hm₀ : m₀ ≠ 0) {c₀ x : ℂ} (hc₀ : c₀ ≠ 0) {L F : ιdx → ℕ}
    (hL : ∀ i, L i ≠ 0) (hF : ∀ i, F i ≠ 0)
    (h_coeff : (p : ℝ) ^ (-(S + 2 * ∑ i, (padicValNat p (L i) : ℝ) -
        ∑ i, (padicValNat p (F i) : ℝ))) * ‖ι ((m₀ : ℂ) ^ k * c₀)‖ ≤ ‖ι x‖) :
    (p : ℝ) ^ (-S) ≤ ‖ι (x / ((m₀ ^ k * ∏ i, L i ^ 2 : ℕ) * c₀) * (∏ i, F i : ℕ))‖ := by
  set valLoss : ℝ := ∑ i, (padicValNat p (L i) : ℝ)
  set valFactorial : ℝ := ∑ i, (padicValNat p (F i) : ℝ)
  set scaledVac : ℂ := (m₀ : ℂ) ^ k * c₀ with h_scaledVac
  have hp_pos : (0 : ℝ) < p := mod_cast (Fact.out : p.Prime).pos
  have h_normVac : 0 < ‖ι scaledVac‖ := by
    have h_ne : scaledVac ≠ 0 := mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hm₀)) hc₀
    exact norm_pos_iff.2 ((map_ne_zero ι).2 h_ne)
  have h_factor :
      ((m₀ ^ k * ∏ i, L i ^ 2 : ℕ) : ℂ) * c₀ = scaledVac * (∏ i, L i : ℕ) ^ 2 := by
    push_cast [h_scaledVac, Finset.prod_pow]
    ring
  have h_normLoss : ‖ι (∏ i, L i : ℕ)‖ = p ^ (-valLoss) := by
    rw [map_natCast]; exact norm_natCast_prod_eq_rpow_neg_sum p hL
  have h_normFactorial : ‖ι (∏ i, F i : ℕ)‖ = p ^ (-valFactorial) := by
    rw [map_natCast]; exact norm_natCast_prod_eq_rpow_neg_sum p hF
  calc (p : ℝ) ^ (-S)
      = (‖ι scaledVac‖ * (p ^ (-valLoss)) ^ 2)⁻¹ * p ^ (-valFactorial) *
          (p ^ (-(S + 2 * valLoss - valFactorial)) * ‖ι scaledVac‖) :=
        rpow_neg_eq_inv_mul_rpow hp_pos h_normVac.ne'
    _ ≤ (‖ι scaledVac‖ * (p ^ (-valLoss)) ^ 2)⁻¹ * p ^ (-valFactorial) * ‖ι x‖ := by
        gcongr
    _ = _ := by
        rw [← h_normLoss, ← h_normFactorial, h_factor]
        simp only [map_mul, map_div₀, map_pow, norm_mul, norm_div, norm_pow]
        ring

end Rescale

section Sharpness

variable {Φ : Type*} [Fintype Φ]

/-- **One rescaling for all primes.** Let `m₀ ≠ 0`, `c₀ ≠ 0`, `B τ ≠ 0`, and
`t = (m₀ ^ k ∏_τ B τ ^ 2) c₀`. If the conjugates of `t` are at most `exp β` and at every
`ι : PrimePadicIso`, with prime `p`, some `x ∈ A` has
`p ^ (-(S p + 2 ∑_τ v_p(B τ) - ∑_τ v_p(l τ !))) ‖ι(m₀ ^ k c₀)‖ ≤ ‖ι x‖`, then `t ≠ 0`, its
conjugates are at most `exp β`, and at every `ι` some `x ∈ A` has
`p ^ (-S p) ≤ ‖ι(x / t ∏_τ l τ !)‖`. -/
theorem exists_rpow_neg_le_norm_div_mul_prod_factorial (A : Set ℂ) (S : ℕ → ℝ) (l B : Φ → ℕ)
    (hB : ∀ τ, B τ ≠ 0) {m₀ k : ℕ} (hm₀ : m₀ ≠ 0) {c₀ : ℂ} (hc₀ : c₀ ≠ 0) {β : ℝ}
    (hsize : ∀ σ : ℂ ≃+* ℂ, ‖σ (((m₀ ^ k * ∏ τ, B τ ^ 2 : ℕ) : ℂ) * c₀)‖ ≤ Real.exp β)
    (hred : ∀ ι : PrimePadicIso, ∃ x ∈ A,
      (ι.prime : ℝ) ^ (-(S ι.prime + 2 * ∑ τ, (padicValNat ι.prime (B τ) : ℝ) -
        ∑ τ, (padicValNat ι.prime (l τ).factorial : ℝ))) * ‖ι.iso ((m₀ : ℂ) ^ k * c₀)‖ ≤
      ‖ι.iso x‖) :
    ∃ t : ℂ, t ≠ 0 ∧ (∀ σ : ℂ ≃+* ℂ, ‖σ t‖ ≤ Real.exp β) ∧ ∀ ι : PrimePadicIso, ∃ x ∈ A,
      (ι.prime : ℝ) ^ (-S ι.prime) ≤ ‖ι.iso (x / t * (∏ τ, (l τ).factorial : ℕ))‖ := by
  refine ⟨_, mul_ne_zero (Nat.cast_ne_zero.2 (mul_ne_zero (pow_ne_zero _ hm₀)
    (Finset.prod_ne_zero_iff.2 fun τ _ ↦ pow_ne_zero 2 (hB τ)))) hc₀, hsize, fun ι ↦ ?_⟩
  obtain ⟨x, hx, h⟩ := hred ι
  exact ⟨x, hx, rpow_neg_le_norm_div_mul_prod ι.prime (ι.iso : ℂ →+* PadicAlgCl ι.prime) hm₀
    hc₀ hB (fun τ ↦ Nat.factorial_ne_zero _) h⟩

end Sharpness

end TauCeti.OneSidedBound
