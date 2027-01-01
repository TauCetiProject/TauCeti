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

For a nonzero exponent `c` of the auxiliary level ideal, twisting a ramified pair by an
`m`-fold twist with `1 ≤ m` gives tame presentations of the twisted character and its inverse.
The twisted partial L-value product (for either sign) omits the auxiliary and twist places.
It equals the untwisted product off the auxiliary places times the twist norm raised to the
square of the critical point and the square of the ratio product.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.exists_isTameFor_twistModulus_mul_and_inv`:
  the tame presentations of the twisted character and its inverse.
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

/-- For `c ≠ 0`, a ramified pair twisted by an `m`-fold twist with `1 ≤ m` and the inverse of
that character have tame presentations with opposite weights and inverse residue characters. -/
theorem exists_isTameFor_twistModulus_mul_and_inv
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (hp : p.IsRamified) (hm : 1 ≤ m) (hc : c ≠ 0) :
    ∃ χ : (𝓞 E ⧸ D.twistModulus ξ c)ˣ →* Circle,
      (P.hostCMType (22 * D.e)).IsTameFor (D.twistModulus ξ c)
        (p.character * ξ.toTameCharacter.toContinuousMonoidHom)
        (fun w ↦ -(p.negWeight w : ℤ)) χ ∧
      (P.hostCMType (22 * D.e)).IsTameFor (D.twistModulus ξ c)
        (p.character * ξ.toTameCharacter.toContinuousMonoidHom)⁻¹
        (fun w ↦ (p.negWeight w : ℤ)) χ⁻¹ := by
  classical
  obtain ⟨χ, hχ⟩ := hp.exists_isTameFor_mul_twist hm ξ (D.disjoint_auxiliaryPrimePlaces_modulus ξ)
    (fun w ↦ (D.twistModulus_le_asIdeal_iff ξ hc w).symm) (D.twistModulus_ne_top ξ hc)
  exact ⟨χ, hχ, by simpa only [Pi.neg_def, neg_neg] using hχ.inv⟩

/-- For `c ≠ 0`, the product of partial L-values for the twisted character or its inverse,
with the auxiliary and twist places omitted, equals the untwisted product off the auxiliary
places times the twist norm raised to the square of the critical point and the square of the
ratio product. The uniformizers need only be normalized off the auxiliary places and their
conjugates. -/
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
  have hdisj := D.disjoint_auxiliaryPrimePlaces_modulus ξ
  obtain rfl | rfl := Int.units_eq_one_or ε
  · simpa only [Units.val_one, zpow_one] using
      CriticalPair.normOnePartialLValueProd_union_mul hϖ p ξ.toTameCharacter hdisj
  · simpa only [Units.val_neg, Units.val_one, zpow_neg_one] using
      CriticalPair.normOnePartialLValueProd_union_mul_inv hϖ p ξ.toTameCharacter hdisj

end TauCeti.OneSidedBound.AdmissibleData
