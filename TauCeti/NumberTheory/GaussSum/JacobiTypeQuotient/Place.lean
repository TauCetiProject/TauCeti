/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import Mathlib.RingTheory.Valuation.Basic
public import TauCeti.Algebra.AddCircle.FloorDiff
public import TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Basic
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.Algebra.AddCircle
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.NumberTheory.Cyclotomic.Aut
import TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Cyclotomic
import TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Valuation
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.NumberTheory.MulChar.Cyclic
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Over
import TauCeti.NumberTheory.NumberField.Cyclotomic.Character.Basic
import TauCeti.RingTheory.RootsOfUnity.Coprime
import TauCeti.RingTheory.RootsOfUnity.PrimeOrder
import TauCeti.RingTheory.Valuation.Basic

/-!
# The order of Jacobi-type quotients at a valuation

Let `p` be a prime, `ψ` a nontrivial additive character of `𝔽_p` with values in a field `L` with
enough `(p - 1)`-th roots of unity and, for a natural number `c`,
`J_c(χ, ψ) = j_c(χ, ψ) / j_c(χ⁻¹, ψ)` with `j_c(χ, ψ) = g(χ, ψ) ^ c / g(χ ^ c, ψ)` the Jacobi-type
quotient of Gauss sums of `TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Basic`.

At any valuation `v` of `L`, some identification `S` of the characters of `𝔽_p` with values in `L`
with the `(p - 1)`-torsion of `ℚ/ℤ` gives `v (J_c(χ, ψ)) = v(p) ^ m_c(S χ)`, with
`m_c(x) = ⌊c ⟨x⟩⌋ - ⌊c ⟨-x⟩⌋` (`AddCircle.floorDiff`). When `v p < 1`, this is Stickelberger's
theorem: then `L` has characteristic zero, the field `F = ℚ(ζ_{p (p - 1)})` embeds into `L`, and the
restriction of `v` to `F` is equivalent to the adic valuation of a prime `w` above `p`
(`ValuationSubring.LiesOver.isEquiv`), where
`TauCeti.exists_addCircle_hom_valuation_jacobiTypeQuotient` computes the orders. When `v p = 1`,
both sides are `1` by `Valuation.map_jacobiTypeQuotient_eq_one`.

## Main results

* `Valuation.exists_addEquiv_map_jacobiTypeQuotient_eq`: some `S` gives
  `v (J_c(χ, ψ)) = v(p) ^ m_c(S χ)` for every `c` and every `χ`.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., §6.2 (Stickelberger's theorem).
* The order of `J_c` at a place above `p` is part of `New.OddPart.exists_isJacobiFamily` in
  `src/Lib/Cyclotomic/Stickelberger.lean` of grh-lean (https://github.com/lsernau/grh-lean, commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open MulChar TauCeti

namespace Valuation

variable {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀)
  {p : ℕ} [Fact p.Prime]

/-- The case `v p < 1` of `Valuation.exists_addEquiv_map_jacobiTypeQuotient_eq`, where
Stickelberger's theorem computes the orders; here `S` is only a homomorphism to `ℚ/ℤ`. -/
private theorem exists_addCircle_hom_map_jacobiTypeQuotient_eq_of_lt_one [CharZero L]
    [HasEnoughRootsOfUnity L (p - 1)] (hv : v (p : L) < 1) {ψ : AddChar (ZMod p) L} (hψ : ψ ≠ 1) :
    ∃ S : Additive (MulChar (ZMod p) L) →+ AddCircle (1 : ℚ), Function.Injective S ∧
      ∀ (c : ℕ) (χ : MulChar (ZMod p) L), v (jacobiTypeQuotient c χ ψ) =
        v (p : L) ^ AddCircle.floorDiff c (S (Additive.ofMul χ)) := by
  have hp := (Fact.out : p.Prime)
  have hp2 := hp.two_le
  have : NeZero (p - 1) := ⟨by omega⟩
  have hpk : ¬ p ∣ p - 1 := fun h ↦ absurd (Nat.le_of_dvd (by omega) h) (by omega)
  -- The field `F = ℚ(ζ_{p (p - 1)})` embeds into `L`, which contains the `p`-th root of unity `ψ 1`
  -- and a primitive `(p - 1)`-th root of unity. The characters with values in `L` come from
  -- characters with values in `F`.
  let F := CyclotomicField (p * (p - 1)) ℚ
  have : IsCyclotomicExtension {p * (p - 1)} ℚ F := CyclotomicField.isCyclotomicExtension _ _
  have hψ1 : IsPrimitiveRoot (ψ 1) p :=
    .of_pow_eq_one_of_ne_one (ψ.pow_char_eq_one p 1) ((AddChar.zmod_char_ne_one_iff p ψ).1 hψ)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L (p - 1)
  obtain ⟨τ, -⟩ := ((IsCyclotomicExtension.zeta_spec (p * (p - 1)) ℚ F).existsUnique_algHom_apply_eq
    (R := ℚ) (Polynomial.cyclotomic.irreducible_rat (NeZero.pos _))
    (hψ1.mul_of_coprime hζ (hp.coprime_iff_not_dvd.mpr hpk))).exists
  let σ : F →+* L := τ.toRingHom
  let e : MulChar (ZMod p) F ≃* MulChar (ZMod p) L :=
    MulEquiv.ofBijective _ <| σ.bijective_ringHomCompHom_of_isCyclotomicExtension <|
      (Monoid.exponent_dvd_of_forall_pow_eq_one (ZMod.units_pow_card_sub_one_eq_one p)).trans
        (dvd_mul_left (p - 1) p)
  obtain ⟨ψ₀, hψ₀, rfl⟩ :=
    σ.exists_ne_one_compAddChar_eq_of_isCyclotomicExtension (dvd_mul_right p (p - 1)) hψ
  -- The restriction of `v` to `F` is equivalent to the adic valuation of a prime `w` of `𝓞 F`.
  let := σ.toAlgebra
  have hvA := v.isEquiv_valuation_valuationSubring
  obtain ⟨w, hw⟩ := v.valuationSubring.exists_liesOver (K := F)
    ⟨p, Nat.cast_ne_zero.mpr hp.ne_zero, by rwa [map_natCast, ← hvA.lt_one_iff_lt_one]⟩
  have hvw : (v.comap σ).IsEquiv (w.valuation F) := (hvA.comap σ).trans hw.isEquiv
  obtain ⟨S₀, hS₀, hval⟩ :=
    exists_addCircle_hom_valuation_jacobiTypeQuotient (k := p - 1) dvd_rfl hpk w hψ₀
  refine ⟨S₀.comp (MulEquiv.toAdditive e.symm).toAddMonoidHom,
    hS₀.comp (MulEquiv.toAdditive e.symm).injective, fun c χ ↦ ?_⟩
  obtain ⟨χ₀, rfl⟩ := e.surjective χ
  have hS₀e : S₀.comp (MulEquiv.toAdditive e.symm).toAddMonoidHom (Additive.ofMul (e χ₀)) =
      S₀ (Additive.ofMul χ₀) := by simp
  rw [hS₀e]
  -- Transfer `hval` along the equivalence of `v.comap σ` with the valuation of `w`.
  have h : v.comap σ (jacobiTypeQuotient c χ₀ ψ₀) =
      v.comap σ ((p : F) ^ AddCircle.floorDiff c (S₀ (Additive.ofMul χ₀))) :=
    hvw.eq_iff.mpr (by rw [hval, map_zpow₀])
  simpa [e, map_jacobiTypeQuotient] using h

/-- **The order of `J_c` at a valuation.** Let `L` be a field with enough `(p - 1)`-th roots
of unity, `ψ` a nontrivial additive character of `𝔽_p` with values in `L`, and `v` a valuation of
`L`. Some isomorphism `S` from the characters of `𝔽_p` with values in `L` to the `(p - 1)`-torsion
of `ℚ/ℤ` gives, for every `c` and every `χ`, `v (J_c(χ, ψ)) = v(p) ^ m_c(S χ)` with
`m_c = AddCircle.floorDiff c`. This is Stickelberger's theorem when `v p < 1`; when `v p = 1`, as
always in positive characteristic, both sides are `1`. -/
theorem exists_addEquiv_map_jacobiTypeQuotient_eq [HasEnoughRootsOfUnity L (p - 1)]
    {ψ : AddChar (ZMod p) L} (hψ : ψ ≠ 1) :
    ∃ S : Additive (MulChar (ZMod p) L) ≃+
        AddSubgroup.torsionBy (AddCircle (1 : ℚ)) ((p - 1 : ℕ) : ℤ),
      ∀ (c : ℕ) (χ : MulChar (ZMod p) L), v (jacobiTypeQuotient c χ ψ) =
        v (p : L) ^ AddCircle.floorDiff c (S (Additive.ofMul χ) : AddCircle (1 : ℚ)) := by
  have hp := (Fact.out : p.Prime)
  have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
  have hunits : Nat.card (ZMod p)ˣ = p - 1 := by rw [Nat.card_eq_fintype_card, ZMod.card_units]
  have : HasEnoughRootsOfUnity L (Monoid.exponent (ZMod p)ˣ) := by
    rwa [IsCyclic.exponent_eq_card, hunits]
  have hcard : Nat.card (MulChar (ZMod p) L) = Nat.card (ZMod p)ˣ :=
    MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity _ _
  obtain ⟨S₀, hS₀, hval⟩ : ∃ S₀ : Additive (MulChar (ZMod p) L) →+ AddCircle (1 : ℚ),
      Function.Injective S₀ ∧ ∀ (c : ℕ) (χ : MulChar (ZMod p) L), v (jacobiTypeQuotient c χ ψ) =
        v (p : L) ^ AddCircle.floorDiff c (S₀ (Additive.ofMul χ)) := by
    rcases (v.map_natCast_le_one p).lt_or_eq with hv | hv
    · have : CharZero L := v.charZero_of_map_natCast_lt_one hv
        (AddChar.IsPrimitive.of_ne_one hψ).natCast_ne_zero
      exact v.exists_addCircle_hom_map_jacobiTypeQuotient_eq_of_lt_one hv hψ
    · -- If `v p = 1`, both sides are `1` for any injective `S₀`.
      obtain ⟨ω, hω⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := MulChar (ZMod p) L)
      obtain ⟨S₀, hS₀, -⟩ := MulChar.exists_addCircle_hom_pow_eq (hω.trans hcard)
      refine ⟨S₀, hS₀, fun c χ ↦ ?_⟩
      rw [v.map_jacobiTypeQuotient_eq_one (by rwa [ZMod.ringChar_zmod_n]) _ _
        (AddChar.IsPrimitive.of_ne_one hψ), hv, one_zpow]
  -- There are `p - 1` characters, so `S₀` identifies them with the torsion.
  obtain ⟨S, hS⟩ := AddCircle.exists_addEquiv_torsionBy_coe_eq (1 : ℚ) (Nat.cast_ne_zero.mpr hp1)
    ((Nat.card_congr Additive.toMul).trans (hcard.trans hunits)) hS₀
  exact ⟨S, fun c χ ↦ by rw [hS, hval]⟩

end Valuation
