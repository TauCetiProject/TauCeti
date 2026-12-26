/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.QuotientTurnRatios
public import TauCeti.NumberTheory.ModularForms.ThetaLift.CriticalPair.SmallRatios

/-!
# Heights of the inverse quotient and turn ratio products

Let `D` be admissible data, with `m = 2 ^ D.e` lifts and `t = 5 * 3 ^ D.e'`, and let `θ` be a
family of `m`-fold twists with small ratios of height at most `c ≥ 0`. For an integer `e`, the
families
`ι ↦ (Nm Q(θ_ι)^{e/2} ∏_{1 ≤ i < j ≤ m} R^quo_{ij}(θ_ι))⁻¹` and
`ι ↦ (Nm Q(θ_ι)^{e/2} ∏_{0 ≤ i, j < m} R^turn_{ij}(θ_ι))⁻¹`
have height at most `m² t c`. Both are cases of
`TauCeti.CriticalPair.HasSmallRatios.heightLe_inv_rpow_mul_prod`, since the quotient and turn
ratios are ramified ratios and there are at most `m²` factors.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.heightLe_inv_rpow_mul_prod_quotientRatio`: the height
  bound for the product of the quotient ratios.
* `TauCeti.OneSidedBound.AdmissibleData.heightLe_inv_rpow_mul_prod_turnRatio`: the height bound
  for the product of the turn ratios.

## Provenance

Adapted from `New.Data.HasSmallRatios.heightLe_inv_rpow_mul_prod_quotientRatio` and
`New.Data.HasSmallRatios.heightLe_inv_rpow_mul_prod_turnRatio` in
`src/New/Determinant/Chain/NormOfChain.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from the formal proof `[ShortProof]`, grh-lean, https://github.com/lsernau/grh-lean,
Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open NumberField IsDedekindDomain TauCeti.GlobalNumberFields

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "Twists" => MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) (2 ^ D.e)

variable (W : WeilData (P.hostCMType (22 * D.e)))
  (ϖ : ∀ v : HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))),
    (v.adicCompletion (P.hostField (22 * D.e)))ˣ)

/-- **Heights of the inverse quotient ratio product.** For a family `θ` of `m`-fold twists with
small ratios of height at most `c ≥ 0`, `m = 2 ^ D.e`, and an integer `e`, the family
`ι ↦ (Nm Q(θ_ι)^{e/2} ∏_{1 ≤ i < j ≤ m} R^quo_{ij}(θ_ι))⁻¹` has height at most `m² t c`, where
`t = 5 * 3 ^ D.e'`. -/
theorem heightLe_inv_rpow_mul_prod_quotientRatio {c : ℝ} {θ : PrimePadicIso → Twists}
    (h : CriticalPair.HasSmallRatios (P.hostCMType (22 * D.e)) D.auxiliaryPrimePlaces
      (5 * 3 ^ D.e') (4 * D.b) ϖ c θ) (hc : 0 ≤ c) (e : ℤ) :
    PrimePadicIso.HeightLe
      (fun ι ↦ ((((θ ι).modulusNorm : ℝ) ^ ((e : ℝ) / 2) : ℝ) *
        ∏ p ∈ (Finset.Icc 1 (2 ^ D.e) ×ˢ Finset.Icc 1 (2 ^ D.e)).filter (fun p ↦ p.1 < p.2),
          ((if hp : p.1 < p.2 ∧ p.2 ≤ 2 ^ D.e then D.quotientRatio W ϖ hp.1 hp.2 (θ ι)
            else 1 : ℝ) : ℂ))⁻¹)
      ((2 ^ D.e) ^ 2 * (5 * 3 ^ D.e') * c) := by
  set A := (Finset.Icc 1 (2 ^ D.e) ×ˢ Finset.Icc 1 (2 ^ D.e)).filter (fun p : ℕ × ℕ ↦ p.1 < p.2)
  let F (p : ℕ × ℕ) : Twists → ℝ :=
    if hp : p.1 < p.2 ∧ p.2 ≤ 2 ^ D.e then D.quotientRatio W ϖ hp.1 hp.2 else fun _ ↦ 1
  have hF : ∀ p ∈ A, CriticalPair.IsRamifiedRatio (P.hostCMType (22 * D.e))
      D.auxiliaryPrimePlaces (5 * 3 ^ D.e') (4 * D.b) ϖ (F p) := by
    intro p hp
    simp only [A, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    have hp' : p.1 < p.2 ∧ p.2 ≤ 2 ^ D.e := ⟨hp.2, hp.1.2.2⟩
    simpa only [F, hp', and_self, dite_true] using
      D.isRamifiedRatio_quotientRatio W ϖ hp'.1 hp'.2
  have hA : A.card ≤ (2 ^ D.e) ^ 2 := by
    refine (Finset.card_filter_le _ _).trans ?_
    simp [Finset.card_product, sq]
  refine (h.heightLe_inv_rpow_mul_prod hc hF ((e : ℚ) / 2)).mono ?_ fun ι ↦ le_of_eq ?_
  · push_cast
    gcongr
    exact_mod_cast hA
  · congr 4
    · push_cast
      rfl
    · refine Finset.prod_congr rfl fun p _ ↦ ?_
      simp only [F]
      split_ifs <;> rfl

/-- **Heights of the inverse turn ratio product.** For a family `θ` of `m`-fold twists with small
ratios of height at most `c ≥ 0`, `m = 2 ^ D.e`, and an integer `e`, the family
`ι ↦ (Nm Q(θ_ι)^{e/2} ∏_{0 ≤ i, j < m} R^turn_{ij}(θ_ι))⁻¹` has height at most `m² t c`, where
`t = 5 * 3 ^ D.e'`. -/
theorem heightLe_inv_rpow_mul_prod_turnRatio {c : ℝ} {θ : PrimePadicIso → Twists}
    (h : CriticalPair.HasSmallRatios (P.hostCMType (22 * D.e)) D.auxiliaryPrimePlaces
      (5 * 3 ^ D.e') (4 * D.b) ϖ c θ) (hc : 0 ≤ c) (e : ℤ) :
    PrimePadicIso.HeightLe
      (fun ι ↦ ((((θ ι).modulusNorm : ℝ) ^ ((e : ℝ) / 2) : ℝ) *
        ∏ p : Fin (2 ^ D.e) × Fin (2 ^ D.e),
          (D.turnRatio W ϖ p.1.isLt p.2.isLt (θ ι) : ℂ))⁻¹)
      ((2 ^ D.e) ^ 2 * (5 * 3 ^ D.e') * c) := by
  have hF : ∀ p ∈ (Finset.univ : Finset (Fin (2 ^ D.e) × Fin (2 ^ D.e))),
      CriticalPair.IsRamifiedRatio (P.hostCMType (22 * D.e)) D.auxiliaryPrimePlaces
        (5 * 3 ^ D.e') (4 * D.b) ϖ (D.turnRatio W ϖ p.1.isLt p.2.isLt) :=
    fun p _ ↦ D.isRamifiedRatio_turnRatio W ϖ p.1.isLt p.2.isLt
  refine (h.heightLe_inv_rpow_mul_prod hc hF ((e : ℚ) / 2)).mono (le_of_eq ?_)
    fun ι ↦ le_of_eq ?_
  · simp [Finset.card_univ, sq]
  · push_cast
    rfl

end TauCeti.OneSidedBound.AdmissibleData
