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
  `ι : ℂ →+* K`; natural numbers act on `K` through `ℚ_p`, so their norms factor out
  (`TauCeti.OneSidedBound.norm_natCast_mul`).
* `TauCeti.OneSidedBound.exists_rpow_neg_le_norm_div_mul_prod_factorial`: one `t ≠ 0` for all
  primes, from the bound at every `ι : PrimePadicIso` and a bound for the conjugates of `t`.

Adapted from `rpow_neg_le_norm_div_mul_prod`,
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

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedRing K] [NormedAlgebra ℚ_[p] K]
  [NormOneClass K]

variable (p) in
/-- The norm of a product of nonzero natural numbers in a normed `ℚ_p`-algebra with `‖1‖ = 1` is
`p ^ (-∑ v_p)`. -/
theorem norm_natCast_prod_eq_rpow_neg_sum {ι : Type*} [Fintype ι] {L : ι → ℕ}
    (hL : ∀ i, L i ≠ 0) :
    ‖((∏ i, L i : ℕ) : K)‖ = (p : ℝ) ^ (-∑ i, (padicValNat p (L i) : ℝ)) := by
  have hp : (0 : ℝ) < p := mod_cast (Fact.out : p.Prime).pos
  rw [TauCeti.norm_natCast_eq_norm_padic (p := p), Nat.cast_prod, norm_prod,
    ← Finset.sum_neg_distrib, Real.rpow_sum_of_pos hp]
  exact Finset.prod_congr rfl fun i _ ↦ Padic.norm_natCast_eq_rpow (hL i)

omit [NormOneClass K] in
variable (p) in
/-- Multiplying by a natural number `n` multiplies norms by the `p`-adic norm of `n`. -/
theorem norm_natCast_mul (n : ℕ) (z : K) : ‖(n : K) * z‖ = ‖(n : ℚ_[p])‖ * ‖z‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] K), ← Algebra.smul_def, norm_smul]

variable (p) in
/-- **Rescaling at one prime.** Let `ι : ℂ →+* K` with `K` a normed `ℚ_p`-algebra with
`‖1‖ = 1`, `m₀ ≠ 0`, `c₀ ≠ 0`, and `L`, `F` families of nonzero natural numbers. If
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
  have hp : (0 : ℝ) < p := mod_cast (Fact.out : p.Prime).pos
  have hD : D ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 (mul_ne_zero (pow_ne_zero _ hm₀)
    (Finset.prod_ne_zero_iff.2 fun i _ ↦ pow_ne_zero _ (hL i)))) hc₀
  have : Nontrivial K := NormOneClass.nontrivial
  have hD0 : 0 < ‖ι D‖ := norm_pos_iff.2 ((map_ne_zero ι).2 hD)
  have hιy : ι (x / D * (∏ i, F i : ℕ)) * ι D = (∏ i, F i : ℕ) * ι x := by
    rw [← map_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hD, map_mul, map_natCast,
      Nat.cast_comm]
  have hιD : ‖ι D‖ = a * (p ^ (-vL)) ^ 2 * ‖ι c₀‖ := by
    rw [hDdef, map_mul, map_natCast, norm_natCast_mul p, Nat.cast_mul, norm_mul, Finset.prod_pow,
      Nat.cast_pow (∏ i, L i) 2, norm_pow, norm_natCast_prod_eq_rpow_neg_sum p hL]
  have hιM : ‖ι ((m₀ : ℂ) ^ k * c₀)‖ = a * ‖ι c₀‖ := by
    rw [map_mul, ← Nat.cast_pow, map_natCast, norm_natCast_mul p]
  have he : (p : ℝ) ^ (-S) * (p ^ (-vL)) ^ 2 = p ^ (-vF) * p ^ (-(S + 2 * vL - vF)) := by
    rw [← rpow_natCast, ← rpow_mul hp.le, ← rpow_add hp, ← rpow_add hp]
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
        rw [norm_natCast_mul p, norm_natCast_prod_eq_rpow_neg_sum p hF]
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
