/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Exchange.RatioProduct
public import TauCeti.NumberTheory.ModularForms.ThetaLift.CriticalPair.SmallRatios

import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TwistModulus

/-!
# Height of the inverse ratio of `Γ_j` along a family of twists

Let `D` be admissible data with `m = 2 ^ D.e` lifts and `r = 3 ^ D.e'`, let `1 ≤ j ≤ m`, and let
`Γ_j(ϑ)` be the product of the L-values of the three exchange pairs of `j`
(`TauCeti.OneSidedBound.AdmissibleData.exchangeLValueProd`). By
`TauCeti.OneSidedBound.AdmissibleData.exists_exchangeLValueProd_eq_mul_prod_ratio_sq`, for every
weight-zero tame character `ϑ` whose modulus `T` is disjoint from the auxiliary places of `D`,
`Γ_j(ϑ) / Γ_j(1)` is a power of `∏_{v ∈ T} N(v)` times the square of a product of `k / 2` ratios
of main pairs for `j` (where `k = r + 1 - m`) and `5 m` ratios of ramified pairs.

For a family `θ` of `m`-fold twists with small ratios of height at most `c`
(`TauCeti.CriticalPair.HasSmallRatios`) such that every main pair `p` for `j` has inverse ratio
`ι ↦ ratio(p, θ_ι ^ j, 1)⁻¹` of height at most `B`, the inverse exchange-value ratio
`ι ↦ (Γ_j(θ_ι ^ j) / Γ_j(1))⁻¹` therefore has height at most `10 m c + k B`
(`TauCeti.OneSidedBound.AdmissibleData.heightLe_inv_exchangeLValueProd_div`). With `c = D.x₁`
and `B = 6 β_tot - h_dir` this supplies the exchange-value height input to the cost of one lift.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.heightLe_inv_exchangeLValueProd_div`: the height bound
  `10 m c + k B` for `ι ↦ (Γ_j(θ_ι ^ j) / Γ_j(1))⁻¹`.

## Provenance

Adapted from `New.Data.heightLe_inv_heckeValueProd_div` in
`src/New/OneLift/HeckeValues/TwistedValueHeights.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`,
Apache 2.0; it descends from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
There the theorem is stated for a regular family of twists with `c = D.x₁` and
`B = 6 denominatorBudget - directionAmount`; here the ramified-pair bound `c` and main-pair bound
`B` are arbitrary real parameters and the uniformizers `ϖ` are explicit.
-/

public noncomputable section

open Finset IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "s" => 22 * D.e

local notation "E" => P.hostField (22 * D.e)

local notation "Twists" => MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) (2 ^ D.e)

/-- **Height of the inverse ratio of `Γ_j`.** Let `1 ≤ j ≤ m = 2 ^ D.e`, let `ϖ` be uniformizers
of the finite completions of `E`, and let `θ` be a family of `m`-fold twists with small ratios of
height at most `c` such that every main pair `p` for `j` has inverse ratio
`ι ↦ ratio(p, θ_ι ^ j, 1)⁻¹` of height at most `B`. Then the family
`ι ↦ (Γ_j(θ_ι ^ j) / Γ_j(1))⁻¹` has height at most `10 m c + k B`, where `k = 3 ^ D.e' + 1 - m`. -/
theorem heightLe_inv_exchangeLValueProd_div (W : WeilData (P.hostCMType s))
    {ϖ : ∀ v : HeightOneSpectrum (𝓞 E), (v.adicCompletion E)ˣ}
    (hϖ : ∀ v, Valued.v (ϖ v : v.adicCompletion E) = WithZero.exp (-1))
    {j : ℕ} (hj₁ : 1 ≤ j) (hj : j ≤ 2 ^ D.e) {c B : ℝ} {θ : PrimePadicIso → Twists}
    (hsmall : CriticalPair.HasSmallRatios (P.hostCMType s) D.auxiliaryPrimePlaces
      (5 * 3 ^ D.e') (4 * D.b) ϖ c θ)
    (hmain : ∀ p : CriticalPair (P.hostCMType s) D.auxiliaryPrimePlaces (5 * 3 ^ D.e') (4 * D.b),
      D.IsMainPair p j →
      PrimePadicIso.HeightLe
        (fun ι ↦ (((p.ratio ϖ ((θ ι).toTameCharacter ^ j) 1)⁻¹ : ℝ) : ℂ)) B) :
    PrimePadicIso.HeightLe
      (fun ι ↦ (((D.exchangeLValueProd W ϖ hj ((θ ι).toTameCharacter ^ j) /
        D.exchangeLValueProd W ϖ hj
          (1 : NormOneTameCharacter (maximalRealSubfield E) E ∅))⁻¹ : ℝ) : ℂ))
      (10 * (2 ^ D.e : ℕ) * c + (3 ^ D.e' + 1 - 2 ^ D.e : ℕ) * B) := by
  obtain ⟨e, A, Bset, p, q, σ, hA, hB, h_main, h_ram, h_eq⟩ :=
    D.exists_exchangeLValueProd_eq_mul_prod_ratio_sq W hϖ hj₁ hj
  have h_height_main : PrimePadicIso.HeightLe
      (∏ a ∈ A, fun ι ↦ ((((p a).ratio ϖ ((θ ι).toTameCharacter ^ j) 1)⁻¹ : ℝ) : ℂ))
      (∑ _a ∈ A, B) :=
    PrimePadicIso.HeightLe.prod fun a ha ↦ hmain (p a) (h_main a ha)
  have h_height_ram : PrimePadicIso.HeightLe
      (∏ b ∈ Bset, fun ι ↦ ((((q b).ratio ϖ ((θ ι).toTameCharacter ^ j) (σ b))⁻¹ : ℝ) : ℂ))
      (∑ _b ∈ Bset, c) :=
    PrimePadicIso.HeightLe.prod fun b _ ↦ hsmall.heightLe hj₁ hj (q b) (h_ram b) (σ b)
  have h_coprime (ι : PrimePadicIso) : ι.prime.Coprime (θ ι).modulusNorm :=
    ((MFoldTwist.allowedAt_iff_coprime _ _).1 (hsmall.allowedAt ι)).symm
  refine ((h_height_main.mul h_height_ram).pow 2).of_ne_zero_exists_eq_zpow_mul
    (fun ι ↦ (θ ι).modulusNorm) (le_of_eq ?_) h_coprime fun ι _ ↦ ⟨-(e : ℤ), ?_⟩
  · have hA' : (2 : ℝ) * #A = ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) := by exact_mod_cast hA
    have hB' : (#Bset : ℝ) = 5 * (2 ^ D.e : ℕ) := by exact_mod_cast hB
    simp only [sum_const, nsmul_eq_mul, Nat.cast_ofNat]
    linear_combination B * hA' + 2 * c * hB'
  · have h_one : D.exchangeLValueProd W ϖ hj
        (1 : NormOneTameCharacter (maximalRealSubfield E) E ∅) ≠ 0 :=
      (D.exchangeLValueProd_pos W hϖ hj _).ne'
    have h_factor := h_eq (θ ι).modulus ((θ ι).toTameCharacter ^ j)
      (D.disjoint_auxiliaryPrimePlaces_modulus (θ ι))
    have h_norm : (∏ v ∈ (θ ι).modulus, (v.asIdeal.absNorm : ℝ)) = ((θ ι).modulusNorm : ℝ) := by
      rw [MFoldTwist.modulusNorm_def, Nat.cast_prod]
    rw [h_factor, mul_div_cancel_right₀ _ h_one, h_norm, mul_inv, ← zpow_natCast, ← zpow_neg,
      ← inv_pow, mul_inv, ← prod_inv_distrib, ← prod_inv_distrib]
    simp only [Pi.pow_apply, Pi.mul_apply, Finset.prod_apply, Complex.ofReal_mul,
      Complex.ofReal_zpow, Complex.ofReal_natCast, Complex.ofReal_pow, Complex.ofReal_prod]

end TauCeti.OneSidedBound.AdmissibleData
