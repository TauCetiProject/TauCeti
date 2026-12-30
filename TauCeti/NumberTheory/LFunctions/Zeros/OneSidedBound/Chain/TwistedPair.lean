/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TwistModulus
public import TauCeti.NumberTheory.ModularForms.ThetaLift.CriticalPair.Ratio

/-!
# Critical pairs at the twist modulus

At positive auxiliary depth, a twist with nontrivial residue characters gives a tame
presentation of a ramified pair and its inverse. The Euler products omit the auxiliary places.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.exists_isTameFor_twistModulus_mul_and_inv_of_residue_ne_one`
  and `exists_isTameFor_twistModulus_mul_and_inv`: the two tame presentations.
* `TauCeti.OneSidedBound.AdmissibleData.normOnePartialLValueProd_twistModulus_mul_zpow_eq`:
  the product identity for both signs.

## References

* `New.Data.CriticalPair.isTameFor_mul_and_lValueProd_eq` in `New/Determinant/Chain/Moduli.lean`,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207>.
-/

public noncomputable section
open IsDedekindDomain HeightOneSpectrum NumberField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)
local notation "Q" => (D.auxiliaryPrimePlaces : Set (HeightOneSpectrum (𝓞 E)))
variable [IsCMField (P.hostField (22 * D.e))] {m c t B : ℕ}
  {p : CriticalPair (P.hostCMType (22 * D.e)) D.auxiliaryPrimePlaces t B}

/-- At positive auxiliary depth, the twist of a ramified pair by a character with nontrivial
residue characters is tame, and its inverse has the opposite weight and inverse residue data. -/
theorem exists_isTameFor_twistModulus_mul_and_inv_of_residue_ne_one
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (hp : p.IsRamified)
    (hξ : ∀ v, ξ.toTameCharacter.residueCharacter v ≠ 1) (hc : c ≠ 0) :
    ∃ χ : (𝓞 E ⧸ D.twistModulus ξ c)ˣ →* Circle,
      (P.hostCMType (22 * D.e)).IsTameFor (D.twistModulus ξ c)
        (p.character * ξ.toTameCharacter.toContinuousMonoidHom)
        (fun w ↦ -(p.negWeight w : ℤ)) χ ∧
      (P.hostCMType (22 * D.e)).IsTameFor (D.twistModulus ξ c)
        (p.character * ξ.toTameCharacter.toContinuousMonoidHom)⁻¹
        (fun w ↦ (p.negWeight w : ℤ)) χ⁻¹ := by
  classical
  obtain ⟨χ, hχ⟩ := hp.exists_isTameFor_mul
    (ξ.toTameCharacter.hasWeightTamePart (P.hostCMType (22 * D.e))) hξ
    (D.disjoint_auxiliaryPrimePlaces_modulus ξ)
    (fun w ↦ (D.twistModulus_le_asIdeal_iff ξ hc w).symm) (D.twistModulus_ne_top ξ hc)
  rw [add_zero] at hχ
  exact ⟨χ, hχ, by simpa only [Pi.neg_def, neg_neg] using hχ.inv⟩

/-- At positive auxiliary depth, a ramified pair twisted by an `m`-fold twist with `1 ≤ m`
and the inverse of that character have tame presentations with inverse residue characters. -/
theorem exists_isTameFor_twistModulus_mul_and_inv
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (hp : p.IsRamified) (hm : 1 ≤ m) (hc : c ≠ 0) :
    ∃ χ : (𝓞 E ⧸ D.twistModulus ξ c)ˣ →* Circle,
      (P.hostCMType (22 * D.e)).IsTameFor (D.twistModulus ξ c)
        (p.character * ξ.toTameCharacter.toContinuousMonoidHom)
        (fun w ↦ -(p.negWeight w : ℤ)) χ ∧
      (P.hostCMType (22 * D.e)).IsTameFor (D.twistModulus ξ c)
        (p.character * ξ.toTameCharacter.toContinuousMonoidHom)⁻¹
        (fun w ↦ (p.negWeight w : ℤ)) χ⁻¹ :=
  D.exists_isTameFor_twistModulus_mul_and_inv_of_residue_ne_one ξ hp (fun v ↦ by
    simpa only [pow_one] using (NormOneTameCharacter.isMFoldTwist_iff.mp ξ.isMFoldTwist).2 v 1
      (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩)) hc

/-- At positive auxiliary depth, and for uniformizers normalized off the auxiliary places and
their conjugates, the product for the twisted character or its inverse is the untwisted
product times the twist norm to the square of the critical point and the squared ratio. -/
theorem normOnePartialLValueProd_twistModulus_mul_zpow_eq
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (ε : ℤˣ)
    (ϖ : ∀ v : HeightOneSpectrum (𝓞 E), (v.adicCompletion E)ˣ)
    (hϖ : ∀ v ∉ Q ∪ conjPlace ⁻¹' Q,
      Valued.v (ϖ v : v.adicCompletion E) = WithZero.exp (-1)) (hc : c ≠ 0) :
    normOnePartialLValueProd
        ((p.automorphicCharacter * ξ.toTameCharacter.automorphicCharacter) ^ (ε : ℤ)) ϖ
        (Modulus.ofIdeal (D.twistModulus ξ c) (D.twistModulus_ne_bot ξ c)).support p.point =
      normOnePartialLValueProd p.automorphicCharacter ϖ D.auxiliaryPrimePlaces p.point *
        (ξ.modulusNorm : ℝ) ^ p.point ^ 2 * p.ratioProd ϖ ξ.toTameCharacter ^ 2 := by
  classical
  rw [D.support_ofIdeal_twistModulus ξ hc, Finset.coe_union, ξ.modulusNorm_def, Nat.cast_prod]
  choose u hu using fun v : HeightOneSpectrum (𝓞 E) ↦ exists_unit_valued_eq_exp E v (-1)
  let ψ (v : HeightOneSpectrum (𝓞 E)) := if v ∈ Q ∪ conjPlace ⁻¹' Q then u v else ϖ v
  have hψ (v) : Valued.v (ψ v : v.adicCompletion E) = WithZero.exp (-1) := by
    by_cases hv : v ∈ Q ∪ conjPlace ⁻¹' Q
    · simpa only [ψ, ite_eq_left hv] using hu v
    · simpa only [ψ, ite_eq_right hv] using hϖ v hv
  have hL (ν : normOneAutomorphicCharacters E) (S : Set (HeightOneSpectrum (𝓞 E)))
      (hQS : Q ⊆ S) (z : ℝ) : normOnePartialLValue ν ϖ S z = normOnePartialLValue ν ψ S z :=
    normOnePartialLValue_congr_uniformizers ν ϖ S (fun v hv ↦ by
      have hvQ : v ∉ Q ∪ conjPlace ⁻¹' Q :=
        fun hvQ ↦ hv (Set.union_subset_union hQS (Set.preimage_mono hQS) hvQ)
      simp only [ψ, ite_eq_right hvQ]) z
  have hprod := CriticalPair.normOnePartialLValueProd_union_mul hψ p ξ.toTameCharacter
    (D.disjoint_auxiliaryPrimePlaces_modulus ξ)
  suffices h : normOnePartialLValueProd
      (p.automorphicCharacter * ξ.toTameCharacter.automorphicCharacter) ϖ
      (↑D.auxiliaryPrimePlaces ∪ ↑ξ.modulus) p.point = _ by
    obtain rfl | rfl := Int.units_eq_one_or ε
    · simpa only [Units.val_one, zpow_one] using h
    · simpa only [Units.val_neg, Units.val_one, zpow_neg_one, normOnePartialLValueProd_inv] using h
  simp only [normOnePartialLValueProd_def, CriticalPair.ratioProd_def,
    normOnePartialLRatioProd_def] at hprod ⊢
  simp_rw [hL _ Q subset_rfl, hL _ _ Set.subset_union_left]
  exact hprod

end TauCeti.OneSidedBound.AdmissibleData
