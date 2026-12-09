/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.MulChar.Circle
public import TauCeti.NumberTheory.NumberField.Ideal.ResidueCharacter.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Residue characters on the integers of adic completions

`IsDedekindDomain.HeightOneSpectrum.mulCharEquivResidueFieldUnitsHom` identifies the complex
characters of a residue field `𝓞 K ⧸ v` with the circle-valued characters of the units of the
residue field of the completion at `v`, through the canonical
`HeightOneSpectrum.residueFieldEquivAdicCompletionIntegers` and
`MulChar.mulEquivToCircleValuedHom`.

`Ideal.exists_residueCharacterFamily_on_adicCompletionIntegers` gives circle-valued characters
of the completed residue unit groups with prescribed order, support and triviality on roots of
unity. It transports `Ideal.exists_residueCharacterFamily` by this equivalence.

## References

* The local order and triviality conditions follow the choice `New.Data.chiMLocal` in
  `New/Derivatives/Field/ChosenPlaces.lean` of [lsernau/grh-lean](https://github.com/lsernau/grh-lean)
  (Apache 2.0, Copyright 2026 Anthropic, PBC) at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section

open IsDedekindDomain NumberField
open scoped NumberField

namespace IsDedekindDomain.HeightOneSpectrum

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

/-- The complex characters of the residue field `𝓞 K ⧸ v` are the circle-valued characters of the
units of the residue field of the completion at `v`. -/
noncomputable def mulCharEquivResidueFieldUnitsHom :
    MulChar (𝓞 K ⧸ v.asIdeal) ℂ ≃*
      ((IsLocalRing.ResidueField (v.adicCompletionIntegers K))ˣ →* Circle) :=
  (MulChar.mulEquivToCircleValuedHom isMulTorsion_of_finite).trans
    (MulEquiv.monoidHomCongrLeft (N := Circle)
      (Units.mapEquiv (v.residueFieldEquivAdicCompletionIntegers (K := K)).toMulEquiv))

/-- The transported character takes the value of `χ` at the corresponding residue class. -/
@[simp]
theorem coe_mulCharEquivResidueFieldUnitsHom_apply (χ : MulChar (𝓞 K ⧸ v.asIdeal) ℂ)
    (u : (IsLocalRing.ResidueField (v.adicCompletionIntegers K))ˣ) :
    (v.mulCharEquivResidueFieldUnitsHom χ u : ℂ) =
      χ ((Units.mapEquiv
        (v.residueFieldEquivAdicCompletionIntegers (K := K)).toMulEquiv).symm u) := by
  simp only [mulCharEquivResidueFieldUnitsHom, MulEquiv.trans_apply,
    MulEquiv.monoidHomCongrLeft_apply, MonoidHom.comp_apply, MonoidHom.coe_ofClass,
    MulChar.coe_mulEquivToCircleValuedHom_apply]
  rfl

end IsDedekindDomain.HeightOneSpectrum

namespace Ideal

/-- Suppose `I` contains the rational integer `M` and `r * m` divides `p - 1` for every
prime divisor `p` of `M`. The completed residue groups then admit circle-valued characters
of order `m` at the primes containing `I`, trivial elsewhere, and trivial on every
`r`-torsion unit. -/
theorem exists_residueCharacterFamily_on_adicCompletionIntegers
    {K : Type*} [Field K] [NumberField K]
    (I : Ideal (𝓞 K)) {M r m : ℕ} (hM : (M : 𝓞 K) ∈ I)
    (h : ∀ p : ℕ, p.Prime → p ∣ M → r * m ∣ p - 1) :
    ∃ ω : (v : HeightOneSpectrum (𝓞 K)) →
        (IsLocalRing.ResidueField (v.adicCompletionIntegers K))ˣ →* Circle,
      (∀ v, I ≤ v.asIdeal → orderOf (ω v) = m) ∧
      (∀ v, ¬ I ≤ v.asIdeal → ω v = 1) ∧
      ∀ v (u : (IsLocalRing.ResidueField (v.adicCompletionIntegers K))ˣ),
        u ^ r = 1 → ω v u = 1 := by
  obtain ⟨χ, horder, hsupport, htor⟩ := I.exists_residueCharacterFamily hM h
  refine ⟨fun v ↦ v.mulCharEquivResidueFieldUnitsHom (χ v), ?_, ?_, ?_⟩
  · exact fun v hv ↦ (MulEquiv.orderOf_eq _ (χ v)).trans (horder v hv)
  · intro v hv
    simp only [hsupport v hv, map_one]
  · intro v u hu
    let e : (𝓞 K ⧸ v.asIdeal)ˣ ≃* (IsLocalRing.ResidueField (v.adicCompletionIntegers K))ˣ :=
      Units.mapEquiv (v.residueFieldEquivAdicCompletionIntegers (K := K)).toMulEquiv
    have hu' : e.symm u ^ r = 1 := by rw [← map_pow, hu, map_one]
    apply Circle.coe_eq_one.mp
    rw [HeightOneSpectrum.coe_mulCharEquivResidueFieldUnitsHom_apply]
    exact htor v _ hu'

end Ideal
