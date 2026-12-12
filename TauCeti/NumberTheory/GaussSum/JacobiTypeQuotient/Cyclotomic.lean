/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import TauCeti.Algebra.AddCircle.FloorDiff
public import TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Basic
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Order
import TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Stickelberger
import TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Valuation
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.NumberTheory.MulChar.Basic
import TauCeti.NumberTheory.MulChar.Cyclic
import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification
import TauCeti.NumberTheory.NumberField.Cyclotomic.Teichmuller
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.RingTheory.RootsOfUnity.PrimeOrder

/-!
# Jacobi-type quotients in the cyclotomic field `ℚ(ζ_{p k})`

Let `p` be a prime, `K = ℚ(ζ_{p k})` with `p - 1 ∣ k` and `p ∤ k`, and `ψ` a nontrivial additive
character of `𝔽_p` with values in `K`. For a natural number `c` let
`J_c(χ, ψ) = j_c(χ, ψ) / j_c(χ⁻¹, ψ)` with `j_c(χ, ψ) = g(χ, ψ) ^ c / g(χ ^ c, ψ)` be the
Jacobi-type quotient of Gauss sums of `TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Basic`.

At a prime `v` of `𝓞 K` above `p`, the Teichmüller character of `v`
(`IsDedekindDomain.HeightOneSpectrum.exists_mulChar_mk_eq_of_isCyclotomicExtension`) generates the
characters of `𝔽_p` with values in `K`, and `ψ 1 - 1` is a uniformizer at `v`. So Stickelberger's
theorem (`TauCeti.valuation_jacobiTypeQuotient_inv_pow_eq_zpow`) gives the order of every
`J_c(χ, ψ)` at `v` as `m_c(S χ)` times the order of `p`, where `S` is an injective homomorphism from
the characters to `ℚ/ℤ` and `m_c(x) = ⌊c ⟨x⟩⌋ - ⌊c ⟨-x⟩⌋` (`AddCircle.floorDiff`). Away from `p`
every `J_c(χ, ψ)` is a unit, as is `p`.

## Main results

* `TauCeti.exists_addCircle_hom_valuation_jacobiTypeQuotient`: at a prime `v` of `ℚ(ζ_{p k})`,
  some injective homomorphism `S` from the characters to `ℚ/ℤ` gives the valuation of every
  `J_c(χ, ψ)` at `v` as that of `p` to the power `m_c(S χ)`.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., §6.2 (Stickelberger's theorem).
* The order of `J_c` at the primes of `ℚ(ζ_{p k})` is part of `New.OddPart.exists_isJacobiFamily`
  in `src/Lib/Cyclotomic/Stickelberger.lean` of grh-lean (https://github.com/lsernau/grh-lean,
  commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open AddChar IsDedekindDomain MulChar NumberField

namespace TauCeti

variable {p k : ℕ} [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
  [IsCyclotomicExtension {p * k} ℚ K]

/-- The case of `TauCeti.exists_addCircle_hom_valuation_jacobiTypeQuotient` for a prime `v` above
`p`, where Stickelberger's theorem computes the orders. -/
private theorem exists_addCircle_hom_valuation_jacobiTypeQuotient_of_mem (hk : p - 1 ∣ k)
    (hpk : ¬ p ∣ k) (v : HeightOneSpectrum (𝓞 K)) (hv : (p : 𝓞 K) ∈ v.asIdeal)
    {ψ : AddChar (ZMod p) K} (hψ : ψ ≠ 1) :
    ∃ S : Additive (MulChar (ZMod p) K) →+ AddCircle (1 : ℚ), Function.Injective S ∧
      ∀ (c : ℕ) (χ : MulChar (ZMod p) K), v.valuation K (jacobiTypeQuotient c χ ψ) =
        v.valuation K (p : K) ^ AddCircle.floorDiff c (S (Additive.ofMul χ)) := by
  classical
  have : NeZero (p - 1) := ⟨by have := (Fact.out : p.Prime).two_le; omega⟩
  have : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    (TauCeti.NumberField.liesOver_span_natCast_iff v.isPrime.ne_top).mpr hv
  -- The Teichmüller character `ω` of `v`, and `ψ = (x ↦ ζ ^ x)` with `ζ - 1` a uniformizer at `v`.
  obtain ⟨f, ω, hω⟩ := v.exists_mulChar_mk_eq_of_isCyclotomicExtension hk
    (fun h ↦ hpk (h ▸ dvd_zero p)) hv
  have hψ1 : IsPrimitiveRoot (ψ 1) p :=
    IsPrimitiveRoot.of_pow_eq_one_of_ne_one (ψ.pow_char_eq_one p 1)
      ((AddChar.zmod_char_ne_one_iff p ψ).1 hψ)
  let ζ₁ : 𝓞 K := ⟨ψ 1, hψ1.isIntegral (Fact.out : p.Prime).pos⟩
  have hζ₁ : algebraMap (𝓞 K) K ζ₁ = ψ 1 := RingOfIntegers.map_mk _ _
  obtain ⟨ζ, hζ1, hσζ, hψζ⟩ :=
    exists_compAddChar_zmodChar_eq RingOfIntegers.coe_injective (ζ := ζ₁) (by rwa [hζ₁]) ψ
  have hval := IsCyclotomicExtension.Rat.intValuation_sub_one_eq_exp_neg_one hpk v
    (IsPrimitiveRoot.of_map_of_injective (f := algebraMap (𝓞 K) K) (hσζ ▸ hψ1)
      RingOfIntegers.coe_injective)
  -- The inverse Teichmüller character, read in `K`, generates the characters with values in `K`.
  set ω' := ω⁻¹.ringHomComp (algebraMap (𝓞 K) K)
  have ho : orderOf ω' = p - 1 := by
    rw [MulChar.orderOf_ringHomComp RingOfIntegers.coe_injective, orderOf_inv,
      MulChar.orderOf_eq_card_sub_one_of_map_apply_eq (fun u ↦ hω u), ZMod.card]
  have htop : Subgroup.zpowers ω' = ⊤ :=
    ω'.zpowers_eq_top_of_orderOf_eq_card (by
      rw [ho, Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card])
  have hg := (Subgroup.eq_top_iff' _).1 htop
  have hcard : Nat.card (Additive (MulChar (ZMod p) K)) = p - 1 :=
    (orderOf_eq_card_of_zpowers_eq_top htop).symm.trans ho
  let e : ZMod (p - 1) ≃+ Additive (MulChar (ZMod p) K) :=
    zmodAddEquivOfGenerator (g := Additive.ofMul ω') hg hcard
  refine ⟨(ZMod.toRatAddCircle (p - 1)).comp e.symm.toAddMonoidHom,
    (ZMod.toRatAddCircle_injective _).comp e.symm.injective, fun c χ ↦ ?_⟩
  -- Write `χ = ω' ^ a` and apply Stickelberger's theorem to `ω⁻¹ ^ a`.
  set a := e.symm (Additive.ofMul χ)
  have hχ : (ω⁻¹ ^ a.val).ringHomComp (algebraMap (𝓞 K) K) = χ := by
    have he : e ((a.val : ℕ) : ZMod (p - 1)) = Additive.ofMul (ω' ^ a.val) := by
      simpa only [e, Int.cast_natCast, natCast_zsmul, ofMul_pow] using
        zmodAddEquivOfGenerator_apply_intCast (g := Additive.ofMul ω') hg hcard (a.val : ℤ)
    rw [ZMod.natCast_zmod_val, AddEquiv.apply_symm_apply] at he
    rw [← MulChar.ringHomComp_pow]
    exact (congrArg Additive.toMul he).symm
  rw [← hχ, ← hψζ, valuation_jacobiTypeQuotient_inv_pow_eq_zpow hω
    (fun x ↦ AddChar.zmodChar_apply _ x) hval, jacobiTypeQuotientOrder_eq_floorDiff, hχ]
  simp [a, ZMod.toRatAddCircle_apply]

/-- **The orders of `J_c` at the primes of `ℚ(ζ_{p k})`.** Let `K = ℚ(ζ_{p k})` with `p - 1 ∣ k`
and `p ∤ k`, `ψ` a nontrivial additive character of `𝔽_p` with values in `K`, and `v` a prime of
`𝓞 K`. There is an injective homomorphism `S` from the characters of `𝔽_p` with values in `K` to
`ℚ/ℤ` such that for every `c` and every `χ`, `J_c(χ, ψ)` has valuation `v(p) ^ m_c(S χ)` at `v`,
with `m_c = AddCircle.floorDiff c`. Above `p` this is Stickelberger's theorem: the order of
`J_c(χ, ψ)` at `v`, normalised by `ord_v(p) = 1`, is `m_c(S χ)`. Away from `p` both sides are `1`.
-/
theorem exists_addCircle_hom_valuation_jacobiTypeQuotient (hk : p - 1 ∣ k) (hpk : ¬ p ∣ k)
    (v : HeightOneSpectrum (𝓞 K)) {ψ : AddChar (ZMod p) K} (hψ : ψ ≠ 1) :
    ∃ S : Additive (MulChar (ZMod p) K) →+ AddCircle (1 : ℚ), Function.Injective S ∧
      ∀ (c : ℕ) (χ : MulChar (ZMod p) K), v.valuation K (jacobiTypeQuotient c χ ψ) =
        v.valuation K (p : K) ^ AddCircle.floorDiff c (S (Additive.ofMul χ)) := by
  by_cases hv : (p : 𝓞 K) ∈ v.asIdeal
  · exact exists_addCircle_hom_valuation_jacobiTypeQuotient_of_mem hk hpk v hv hψ
  -- Away from `p`, both sides are `1`; take the `S` of a prime above `p`.
  obtain ⟨P, hP, hP0, hPp⟩ := NumberField.exists_prime_ne_zero_liesOver (K := K) p Fact.out
  obtain ⟨S, hS, -⟩ := exists_addCircle_hom_valuation_jacobiTypeQuotient_of_mem hk hpk
    ⟨P, hP, hP0⟩ ((TauCeti.NumberField.liesOver_span_natCast_iff hP.ne_top).mp hPp) hψ
  have h1 : v.valuation K (p : K) = 1 := by
    simpa only [map_natCast] using (v.valuation_eq_one_iff_notMem (K := K)).mpr hv
  refine ⟨S, hS, fun c χ ↦ ?_⟩
  rw [(v.valuation K).map_jacobiTypeQuotient_eq_one (by rwa [ZMod.ringChar_zmod_n]) _ _
    (AddChar.IsPrimitive.of_ne_one hψ), h1, one_zpow]

end TauCeti
