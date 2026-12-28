/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.FamilyOverPairs.Basic
import TauCeti.NumberTheory.Padics.Basic

/-!
# Rescaling a coefficient bound by the vacuum, the loss products and the factorials

The last step of the sharpness of the valuation bound for theta derivatives. In this application,
at every prime `p` some coefficient `x`
of the jet series of an indicator datum has
`p ^ (-(S_p + 2 ∑_τ v_p(B_τ) - ∑_τ v_p(l_τ!))) ‖ι_p(M ^ (12 f) c₀)‖ ≤ ‖ι_p x‖`, with `c₀ ≠ 0` a
value of the integral vacuum and `B_τ` the loss products; dividing by
`t = M ^ (12 f) c₀ ∏_τ B_τ ^ 2` and multiplying by `∏_τ l_τ!` gives
`p ^ (-S_p) ≤ ‖ι_p(x / t ∏_τ l_τ!)‖`, with one `t` for all primes.

* `TauCeti.OneSidedBound.rpow_neg_le_norm_div_mul_prod`: the rescaling at one prime, for any
  `ι : ℂ →+* K`; natural numbers act on `K` through `ℚ_p`, so their norms factor out
  (`TauCeti.norm_natCast_mul`, `TauCeti.norm_natCast_prod_eq_rpow_neg_sum`).
* `TauCeti.OneSidedBound.exists_rpow_neg_le_norm_div_mul_prod_factorial`: one `t ≠ 0` for all
  primes, from the bound at every `ι : PrimePadicIso` and a bound for the conjugates of `t`.

Adapted from `rpow_neg_le_norm_div_mul_prod` and the last step of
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

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedRing K] [NormedAlgebra ℚ_[p] K] [Nontrivial K]

variable (p) in
/-- **Rescaling at one prime.** Let `ι : ℂ →+* K` with `K` a nontrivial normed `ℚ_p`-algebra,
`m₀ ≠ 0`, `c₀ ≠ 0`, and `L`, `F` families of nonzero natural numbers. If
`p ^ (-(S + 2 ∑ v_p(L i) - ∑ v_p(F i))) ‖ι(m₀ ^ k c₀)‖ ≤ ‖ι x‖`, then
`p ^ (-S) ≤ ‖ι(x / ((m₀ ^ k ∏ L i ^ 2) c₀) ∏ F i)‖`. -/
theorem rpow_neg_le_norm_div_mul_prod (ι : ℂ →+* K) {ιdx : Type*} [Fintype ιdx] {S : ℝ}
    {m₀ k : ℕ} (hm₀ : m₀ ≠ 0) {c₀ x : ℂ} (hc₀ : c₀ ≠ 0) {L F : ιdx → ℕ}
    (hL : ∀ i, L i ≠ 0) (hF : ∀ i, F i ≠ 0)
    (h_coeff : (p : ℝ) ^ (-(S + 2 * ∑ i, (padicValNat p (L i) : ℝ) -
        ∑ i, (padicValNat p (F i) : ℝ))) * ‖ι ((m₀ : ℂ) ^ k * c₀)‖ ≤ ‖ι x‖) :
    (p : ℝ) ^ (-S) ≤ ‖ι (x / ((m₀ ^ k * ∏ i, L i ^ 2 : ℕ) * c₀) * (∏ i, F i : ℕ))‖ := by
  set vL : ℝ := ∑ i, (padicValNat p (L i) : ℝ)
  set vF : ℝ := ∑ i, (padicValNat p (F i) : ℝ)
  set D : ℂ := ((m₀ ^ k * ∏ i, L i ^ 2 : ℕ) : ℂ) * c₀ with hDdef
  set a : ℝ := ‖((m₀ ^ k : ℕ) : ℚ_[p])‖
  have hp : (0 : ℝ) < p := natCast_p_pos
  have hD : D ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 (mul_ne_zero (pow_ne_zero _ hm₀)
    (Finset.prod_ne_zero_iff.2 fun i _ ↦ pow_ne_zero _ (hL i)))) hc₀
  have hD0 : 0 < ‖ι D‖ := norm_pos_iff.2 ((map_ne_zero ι).2 hD)
  have hιy : ι (x / D * (∏ i, F i : ℕ)) * ι D = (∏ i, F i : ℕ) * ι x := by
    rw [← map_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hD, map_mul, map_natCast,
      Nat.cast_comm]
  have hιD : ‖ι D‖ = a * (p ^ (-vL)) ^ 2 * ‖ι c₀‖ := by
    rw [hDdef, map_mul, map_natCast, norm_natCast_mul (p := p), Finset.prod_pow]
    simp only [a, vL, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow,
      norm_natCast_prod_eq_rpow_neg_sum (p := p) (K := ℚ_[p]) hL]
  have hιM : ‖ι ((m₀ : ℂ) ^ k * c₀)‖ = a * ‖ι c₀‖ := by
    rw [map_mul, ← Nat.cast_pow, map_natCast, norm_natCast_mul (p := p)]
  have he : (p : ℝ) ^ (-S) * (p ^ (-vL)) ^ 2 = p ^ (-vF) * p ^ (-(S + 2 * vL - vF)) := by
    rw [← Real.rpow_mul_natCast hp.le, ← rpow_add hp, ← rpow_add hp]
    congr 1
    push_cast
    ring
  refine le_of_mul_le_mul_right ?_ hD0
  calc (p : ℝ) ^ (-S) * ‖ι D‖
      = p ^ (-vF) * (p ^ (-(S + 2 * vL - vF)) * ‖ι ((m₀ : ℂ) ^ k * c₀)‖) := by
        rw [hιD, hιM, show (p : ℝ) ^ (-S) * (a * (p ^ (-vL)) ^ 2 * ‖ι c₀‖) =
          (p ^ (-S) * (p ^ (-vL)) ^ 2) * (a * ‖ι c₀‖) by ring, he]
        ring
    _ ≤ p ^ (-vF) * ‖ι x‖ := mul_le_mul_of_nonneg_left h_coeff (by positivity)
    _ = ‖((∏ i, F i : ℕ) : K) * ι x‖ := by
        rw [norm_natCast_mul (p := p), norm_natCast_prod_eq_rpow_neg_sum (p := p) (K := ℚ_[p]) hF]
    _ = ‖ι (x / D * (∏ i, F i : ℕ)) * ι D‖ := by rw [hιy]
    _ ≤ ‖ι (x / D * (∏ i, F i : ℕ))‖ * ‖ι D‖ := norm_mul_le _ _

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
