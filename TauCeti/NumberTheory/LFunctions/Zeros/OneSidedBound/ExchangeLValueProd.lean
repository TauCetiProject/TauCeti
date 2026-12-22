/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ExchangePairs
public import TauCeti.NumberTheory.ModularForms.ThetaLift.CriticalPair.Ratio

/-!
# The product `Γ_j` of the L-values of the three exchanges

Let `D` be admissible data, `υ₁` the restriction to the norm-one ideles of the splitting
character of Weil data `W` of the host field `E`, `ϖ` a family of uniformizers of the completions
of `E`, and `j ≤ m`. The three exchange pairs of `j` (`AdmissibleData.mainExchangePair`,
`AdmissibleData.signExchangePair`) are `p_* = (ν_*, z_*)` and `p_± = (ν_±, z_±)`, with tame
support the auxiliary places `𝒞` of `D`. For a weight-zero tame character `ϑ` of modulus `T`,

`Γ_j(ϑ) = L_*(𝒞 ∪ T, (ν_* ϑ)⁻¹, z_*) · L_*(𝒞 ∪ T, (ν₊ ϑ)⁻¹, z₊) · L_*(𝒞 ∪ T, (ν₋ ϑ⁻¹)⁻¹, z₋)`,

with `L_*` the product of partial L-values
`TauCeti.GlobalNumberFields.HeckeCharacter.normOnePartialLValueProd`. It is not divided by its
value at the trivial twist.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.exchangeLValueProd`: `Γ_j(ϑ)`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.exchangeLValueProd_one`: at the trivial character of
  modulus `∅`, `Γ_j(1) = L_*(𝒞, ν_*, z_*) · L_*(𝒞, ν₊, z₊) · L_*(𝒞, ν₋, z₋)`.
* `TauCeti.OneSidedBound.AdmissibleData.exchangeLValueProd_eq_mul`: if `T` is disjoint from `𝒞`,
  `Γ_j(ϑ) = Γ_j(1) · (∏_{v ∈ T} N(v))^{z_*² + z₊² + z₋²} · (Λ_* Λ₊ Λ₋)²`, with `Λ_*`, `Λ₊` the
  ratio products of `p_*`, `p₊` at `ϑ` and `Λ₋` that of `p₋` at `ϑ⁻¹`.
* `TauCeti.OneSidedBound.AdmissibleData.exchangeLValueProd_pos`: `Γ_j(ϑ) > 0`.

## References

Adapts `New.Data.heckeValueProd` in `src/New/OneLift/ComparisonOperator/ThreeExchanges.lean`, and
the first step of `New.Data.heckeValueProd_eq_mul_prod_ratio_sq` in
`src/New/OneLift/HeckeValues/TwistedValueHeights.lean`, of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`,
Apache 2.0; it descends from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
There the twist is a twist of the data and the value is a complex number; here `ϑ` is any
weight-zero tame character, the uniformizers are a parameter, and the value is real.
-/

public noncomputable section

open NumberField IsDedekindDomain TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "s" => 22 * D.e

local notation "E" => P.hostField (22 * D.e)

variable (W : WeilData (P.hostCMType (22 * D.e)))
  (ϖ : ∀ v : HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))),
    (v.adicCompletion (P.hostField (22 * D.e)))ˣ)
  {T : Finset (HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))))}

/-- The product `Γ_j(ϑ)` of the L-values of the three exchange pairs of `j ≤ m`, twisted by a
weight-zero tame character `ϑ` of modulus `T`:
`L_*(𝒞 ∪ T, (ν_* ϑ)⁻¹, z_*) · L_*(𝒞 ∪ T, (ν₊ ϑ)⁻¹, z₊) · L_*(𝒞 ∪ T, (ν₋ ϑ⁻¹)⁻¹, z₋)`, with `𝒞` the
auxiliary places of `D` and `ϖ` the uniformizers of the partial L-values. -/
def exchangeLValueProd {j : ℕ} (hj : j ≤ 2 ^ D.e)
    (ϑ : NormOneTameCharacter (maximalRealSubfield E) E T) : ℝ :=
  normOnePartialLValueProd
      ((D.mainExchangePair W hj).automorphicCharacter * ϑ.automorphicCharacter)⁻¹ ϖ
      (↑D.auxiliaryPrimePlaces ∪ ↑T) D.mainPairPoint *
    normOnePartialLValueProd
      ((D.signExchangePair W true j).automorphicCharacter * ϑ.automorphicCharacter)⁻¹ ϖ
      (↑D.auxiliaryPrimePlaces ∪ ↑T) (D.signPoint true) *
    normOnePartialLValueProd
      ((D.signExchangePair W false j).automorphicCharacter * ϑ.automorphicCharacter⁻¹)⁻¹ ϖ
      (↑D.auxiliaryPrimePlaces ∪ ↑T) (D.signPoint false)

/-- The defining formula of `exchangeLValueProd`. -/
theorem exchangeLValueProd_def {j : ℕ} (hj : j ≤ 2 ^ D.e)
    (ϑ : NormOneTameCharacter (maximalRealSubfield E) E T) :
    D.exchangeLValueProd W ϖ hj ϑ =
      normOnePartialLValueProd
          ((D.mainExchangePair W hj).automorphicCharacter * ϑ.automorphicCharacter)⁻¹ ϖ
          (↑D.auxiliaryPrimePlaces ∪ ↑T) D.mainPairPoint *
        normOnePartialLValueProd
          ((D.signExchangePair W true j).automorphicCharacter * ϑ.automorphicCharacter)⁻¹ ϖ
          (↑D.auxiliaryPrimePlaces ∪ ↑T) (D.signPoint true) *
        normOnePartialLValueProd
          ((D.signExchangePair W false j).automorphicCharacter * ϑ.automorphicCharacter⁻¹)⁻¹ ϖ
          (↑D.auxiliaryPrimePlaces ∪ ↑T) (D.signPoint false) :=
  (rfl)

variable {ϖ}
  (hϖ : ∀ v, Valued.v (ϖ v : v.adicCompletion (P.hostField (22 * D.e))) = WithZero.exp (-1))
include hϖ

/-- At the trivial character of modulus `∅`,
`Γ_j(1) = L_*(𝒞, ν_*, z_*) · L_*(𝒞, ν₊, z₊) · L_*(𝒞, ν₋, z₋)`. -/
theorem exchangeLValueProd_one {j : ℕ} (hj : j ≤ 2 ^ D.e) :
    D.exchangeLValueProd W ϖ hj (1 : NormOneTameCharacter (maximalRealSubfield E) E ∅) =
      normOnePartialLValueProd (D.mainExchangePair W hj).automorphicCharacter ϖ
          D.auxiliaryPrimePlaces D.mainPairPoint *
        normOnePartialLValueProd (D.signExchangePair W true j).automorphicCharacter ϖ
          D.auxiliaryPrimePlaces (D.signPoint true) *
        normOnePartialLValueProd (D.signExchangePair W false j).automorphicCharacter ϖ
          D.auxiliaryPrimePlaces (D.signPoint false) := by
  have h (p : CriticalPair (P.hostCMType s) D.auxiliaryPrimePlaces (5 * 3 ^ D.e') (4 * D.b)) :
      normOnePartialLValueProd p.automorphicCharacter⁻¹ ϖ D.auxiliaryPrimePlaces p.point =
        normOnePartialLValueProd p.automorphicCharacter ϖ D.auxiliaryPrimePlaces p.point :=
    normOnePartialLValueProd_inv p.coe_automorphicCharacter_apply_of_toFiniteIdele_eq_one
      p.weightToDefault_negWeight_ne_zero hϖ D.auxiliaryPrimePlaces.finite_toSet _
  simpa [exchangeLValueProd_def] using
    congr($(h (D.mainExchangePair W hj)) * $(h (D.signExchangePair W true j)) *
      $(h (D.signExchangePair W false j)))

/-- **`Γ_j` of a twist.** For uniformizers `ϖ` and a weight-zero tame character `ϑ` whose modulus
`T` is disjoint from the auxiliary places of `D`,
`Γ_j(ϑ) = Γ_j(1) · (∏_{v ∈ T} N(v))^{z_*² + z₊² + z₋²} · (Λ_* Λ₊ Λ₋)²`, with `Λ_* = Λ(ν_*, z_*; ϑ)`,
`Λ₊ = Λ(ν₊, z₊; ϑ)` and `Λ₋ = Λ(ν₋, z₋; ϑ⁻¹)` the ratio products of the three pairs. -/
theorem exchangeLValueProd_eq_mul {j : ℕ} (hj : j ≤ 2 ^ D.e)
    (ϑ : NormOneTameCharacter (maximalRealSubfield E) E T)
    (hT : Disjoint D.auxiliaryPrimePlaces T) :
    D.exchangeLValueProd W ϖ hj ϑ =
      D.exchangeLValueProd W ϖ hj (1 : NormOneTameCharacter (maximalRealSubfield E) E ∅) *
        (∏ v ∈ T, (v.asIdeal.absNorm : ℝ)) ^
          (D.mainPairPoint ^ 2 + D.signPoint true ^ 2 + D.signPoint false ^ 2) *
        ((D.mainExchangePair W hj).ratioProd ϖ ϑ * (D.signExchangePair W true j).ratioProd ϖ ϑ *
          normOnePartialLRatioProd (D.signExchangePair W false j).automorphicCharacter ϖ
            D.auxiliaryPrimePlaces ϑ.automorphicCharacter⁻¹ T (D.signPoint false)) ^ 2 := by
  rw [D.exchangeLValueProd_one W hϖ hj, exchangeLValueProd_def,
    ← signExchangePair_point D W true j, ← signExchangePair_point D W false j,
    ← mainExchangePair_point D W hj,
    CriticalPair.normOnePartialLValueProd_union_mul_inv hϖ _ ϑ hT,
    CriticalPair.normOnePartialLValueProd_union_mul_inv hϖ _ ϑ hT,
    normOnePartialLValueProd_union_mul_inv
      (D.signExchangePair W false j).coe_automorphicCharacter_apply_of_toFiniteIdele_eq_one
      (D.signExchangePair W false j).weightToDefault_negWeight_ne_zero hϖ
      D.auxiliaryPrimePlaces.finite_toSet _ T.finite_toSet (Finset.disjoint_coe.2 hT),
    finprod_mem_coe_finset, pow_add, pow_add]
  ring

/-- For uniformizers `ϖ`, `Γ_j(ϑ) > 0`. -/
theorem exchangeLValueProd_pos {j : ℕ} (hj : j ≤ 2 ^ D.e)
    (ϑ : NormOneTameCharacter (maximalRealSubfield E) E T) :
    0 < D.exchangeLValueProd W ϖ hj ϑ := by
  have hS : (↑D.auxiliaryPrimePlaces ∪ ↑T : Set (HeightOneSpectrum (𝓞 E))).Finite :=
    D.auxiliaryPrimePlaces.finite_toSet.union T.finite_toSet
  have h (p : CriticalPair (P.hostCMType s) D.auxiliaryPrimePlaces (5 * 3 ^ D.e') (4 * D.b))
      (ξ : normOneAutomorphicCharacters E)
      (hξ : ∀ y : normOneIdeles (maximalRealSubfield E) E,
        IdeleGroup.toFiniteIdele (𝓞 E) E y.val = 1 → (ξ.val y : ℂ) = 1) (z : ℕ) :
      0 < normOnePartialLValueProd (p.automorphicCharacter * ξ)⁻¹ ϖ
        (↑D.auxiliaryPrimePlaces ∪ ↑T) z := by
    have he (y : normOneIdeles (maximalRealSubfield E) E)
        (hy : IdeleGroup.toFiniteIdele (𝓞 E) E y.val = 1) :
        ((p.automorphicCharacter * ξ).val y : ℂ) =
          ∏ w, InfinitePlace.Completion.extensionEmbedding w
          (w.ideleInfiniteCoord y.val : w.Completion) ^
            (P.hostCMType s).weightToDefault (fun w ↦ -(p.negWeight w : ℤ)) w := by
      rw [Subgroup.coe_mul, mul_apply, Units.val_mul,
        p.coe_automorphicCharacter_apply_of_toFiniteIdele_eq_one y hy, hξ y hy, mul_one]
    rw [normOnePartialLValueProd_inv he p.weightToDefault_negWeight_ne_zero hϖ hS]
    exact normOnePartialLValueProd_pos he p.weightToDefault_negWeight_ne_zero hϖ hS z
  have hϑ (y : normOneIdeles (maximalRealSubfield E) E)
      (hy : IdeleGroup.toFiniteIdele (𝓞 E) E y.val = 1) :
      (ϑ.automorphicCharacter.val y : ℂ) = 1 := by
    rw [NormOneTameCharacter.coe_automorphicCharacter_apply,
      NormOneTameCharacter.apply_eq_one_of_toFiniteIdele_eq_one ϑ y hy, Circle.coe_one]
  rw [exchangeLValueProd_def]
  refine mul_pos (mul_pos (h _ _ hϑ _) (h _ _ hϑ _)) (h _ _ (fun y hy ↦ ?_) _)
  rw [Subgroup.coe_inv, inv_apply, Units.val_inv_eq_inv_val, hϑ y hy, inv_one]

end TauCeti.OneSidedBound.AdmissibleData
