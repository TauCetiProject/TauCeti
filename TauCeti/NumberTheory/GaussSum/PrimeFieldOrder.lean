/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
public import TauCeti.Algebra.AddCircle
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.NumberTheory.GaussSum.Basic
import TauCeti.NumberTheory.GaussSum.Stickelberger
import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification
import TauCeti.NumberTheory.NumberField.Ideal.RootsOfUnity
import TauCeti.NumberTheory.MulChar.Cyclic
import TauCeti.RingTheory.RootsOfUnity.CyclotomicUnits
import TauCeti.RingTheory.RootsOfUnity.PrimeOrder

/-!
# The order character of prime-field Gauss sums

Over a prime field the digit sum in Stickelberger's formula is just the exponent of the
inverse Teichmüller character. After normalizing the additive valuation by `ord(p) = 1`,
these orders lie in `[0, 1)` and are additive modulo the integers. This gives one injective
order character on the whole group of multiplicative characters; a cyclic family can use its
restriction without any choice of generator for the family. A cyclotomic field of level `p k`
with `p - 1 ∣ k` and `p ∤ k` supplies the Teichmüller lift and the uniformizer. The normalized
orders are unchanged when the coefficients are extended to a more ramified prime.

This is the prime-field order calculation in Washington, *Introduction to Cyclotomic Fields*,
§6.2, and the order map of `New.OddPart.stickelberger` in `Lib/Cyclotomic/Stickelberger.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
-/

public section

namespace IsDedekindDomain.HeightOneSpectrum

/-- The order of a prime-field Gauss sum, normalized by the order of `p`, is the representative
in `[0, 1)` of an injective homomorphism from multiplicative characters to `ℚ/ℤ`.
Here `ω` lifts the prime field through reduction at `v`, and `ψ(1) - 1` is a uniformizer at `v`.
In particular none of the Gauss sums is zero at this prime, and the normalizing denominator is
nonzero. -/
theorem exists_addCircle_hom_intValuation_gaussSum {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    [IsDedekindDomain R] (v : HeightOneSpectrum R) {f : ZMod p →+* R ⧸ v.asIdeal}
    {ω : MulChar (ZMod p) R} (hω : ∀ x, Ideal.Quotient.mk v.asIdeal (ω x) = f x)
    (ψ : AddChar (ZMod p) R) (hψ : v.intValuation (ψ 1 - 1) = WithZero.exp (-1)) :
    WithZero.log (v.intValuation (p : R)) ≠ 0 ∧
      ∃ S : Additive (MulChar (ZMod p) R) →+ AddCircle (1 : ℚ),
        Function.Injective S ∧ ∀ χ : MulChar (ZMod p) R,
          v.intValuation (gaussSum χ ψ) ≠ 0 ∧
          (AddCircle.equivIco 1 0 (S (Additive.ofMul χ))).val =
            ((WithZero.log (v.intValuation (gaussSum χ ψ)) : ℤ) : ℚ) /
              ((WithZero.log (v.intValuation (p : R)) : ℤ) : ℚ) := by
  have := v.isMaximal
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have : NeZero (p - 1) := ⟨by omega⟩
  have hvp : v.intValuation (p : R) = WithZero.exp (-((p - 1 : ℕ) : ℤ)) :=
    Valuation.map_natCast_eq_exp_of_pow_eq_one _ (ψ.pow_char_eq_one p 1) hψ
  have hn : (0 : ℚ) < (p - 1 : ℕ) := by exact_mod_cast (show 0 < p - 1 by omega)
  have ho : orderOf ω⁻¹ = p - 1 := by
    rw [orderOf_inv, MulChar.orderOf_eq_card_sub_one_of_map_apply_eq (fun u ↦ hω u), ZMod.card]
  -- The inverse lift generates the character group; its exponent gives the residue class.
  have htop : Subgroup.zpowers ω⁻¹ = ⊤ :=
    ω⁻¹.zpowers_eq_top_of_orderOf_eq_card (by
      rw [ho, Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card])
  have hg := (Subgroup.eq_top_iff' _).1 htop
  have hcard : Nat.card (Additive (MulChar (ZMod p) R)) = p - 1 :=
    (orderOf_eq_card_of_zpowers_eq_top htop).symm.trans ho
  let e : ZMod (p - 1) ≃+ Additive (MulChar (ZMod p) R) :=
    zmodAddEquivOfGenerator (g := Additive.ofMul ω⁻¹) hg hcard
  refine ⟨by simp [hvp, Nat.sub_ne_zero_of_lt hp],
    (ZMod.toRatAddCircle (p - 1)).comp e.symm.toAddMonoidHom,
    (ZMod.toRatAddCircle_injective _).comp e.symm.injective, ?_⟩
  intro χ
  let a := e.symm (Additive.ofMul χ)
  have ha : a.val < p - 1 := a.val_lt
  have hχ : ω⁻¹ ^ a.val = χ := by
    have he : e ((a.val : ℕ) : ZMod (p - 1)) = Additive.ofMul (ω⁻¹ ^ a.val) := by
      simpa only [e, Int.cast_natCast, natCast_zsmul, ofMul_pow] using
        zmodAddEquivOfGenerator_apply_intCast (g := Additive.ofMul ω⁻¹) hg hcard (a.val : ℤ)
    rw [ZMod.natCast_zmod_val, AddEquiv.apply_symm_apply] at he
    exact (congrArg Additive.toMul he).symm
  have hsum : (Nat.digits p a.val).sum = a.val := by
    rcases eq_or_ne a.val 0 with h | h
    · simp [h]
    · simp [Nat.digits_of_lt p _ h (by omega : a.val < p)]
  have hv : v.intValuation (gaussSum χ ψ) = WithZero.exp (-(a.val : ℤ)) := by
    rw [← hχ, TauCeti.intValuation_gaussSum_inv_pow (p := p) (f := f) (ω := ω) hω
      (fun x ↦ by simpa only [nsmul_one, ZMod.natCast_zmod_val, Algebra.trace_self_apply]
        using ψ.map_nsmul_eq_pow x.val 1) hψ
      (by rw [ZMod.card]; exact ha), hsum]
  have ha' : ((a.val : ℕ) : ℚ) < (p - 1 : ℕ) := Nat.cast_lt.mpr ha
  have hI : ((a.val : ℚ) / (p - 1 : ℕ)) ∈ Set.Ico (0 : ℚ) (0 + 1) :=
    ⟨div_nonneg (Nat.cast_nonneg _) hn.le, by simpa only [zero_add] using (div_lt_one hn).2 ha'⟩
  refine ⟨by simp [hv], ?_⟩
  rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, ZMod.toRatAddCircle_apply,
    AddCircle.equivIco_coe_eq hI, hv, hvp]
  simp

/-- The prime-field Gauss-sum order character also works at a prime lying over `v`. The additive
character is extended along the coefficient map. Every multiplicative character upstairs
descends uniquely, and the normalization by the order of `p` cancels the ramification index. No
uniformizer condition at the upper prime is required. -/
theorem exists_addCircle_hom_intValuation_gaussSum_of_liesOver {p : ℕ} [Fact p.Prime]
    {R B : Type*} [CommRing R] [IsDedekindDomain R] [CommRing B] [IsDedekindDomain B]
    [Algebra R B] [Module.IsTorsionFree R B] (v : HeightOneSpectrum R) (w : HeightOneSpectrum B)
    [w.asIdeal.LiesOver v.asIdeal] {f : ZMod p →+* R ⧸ v.asIdeal}
    {ω : MulChar (ZMod p) R} (hω : ∀ x, Ideal.Quotient.mk v.asIdeal (ω x) = f x)
    (ψ : AddChar (ZMod p) R) (hψ : v.intValuation (ψ 1 - 1) = WithZero.exp (-1)) :
    let ψB := (algebraMap R B).toMonoidHom.compAddChar ψ
    WithZero.log (w.intValuation (p : B)) ≠ 0 ∧
      ∃ S : Additive (MulChar (ZMod p) B) →+ AddCircle (1 : ℚ),
        Function.Injective S ∧ ∀ χ : MulChar (ZMod p) B,
          w.intValuation (gaussSum χ ψB) ≠ 0 ∧
          (AddCircle.equivIco 1 0 (S (Additive.ofMul χ))).val =
            ((WithZero.log (w.intValuation (gaussSum χ ψB)) : ℤ) : ℚ) /
              ((WithZero.log (w.intValuation (p : B)) : ℤ) : ℚ) := by
  intro ψB
  have := v.isMaximal
  obtain ⟨hp, S, hS, hval⟩ := v.exists_addCircle_hom_intValuation_gaussSum hω ψ hψ
  let F := MulChar.ringHomCompHom (R := ZMod p) (algebraMap R B)
  have hinj := MulChar.injective_ringHomComp (R := ZMod p) (FaithfulSMul.algebraMap_injective R B)
  have hωB : orderOf (F ω) = Nat.card (ZMod p)ˣ := by
    rw [orderOf_injective F hinj,
      MulChar.orderOf_eq_card_sub_one_of_map_apply_eq (fun u ↦ hω u),
      Nat.card_eq_fintype_card, Fintype.card_units]
  have hsurj : Function.Surjective F := by
    intro χ
    have hχ := (Subgroup.eq_top_iff' _).1 ((F ω).zpowers_eq_top_of_orderOf_eq_card hωB) χ
    obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp hχ
    exact ⟨ω ^ a, (map_zpow F ω a).trans ha⟩
  let e := (MulEquiv.ofBijective F ⟨hinj, hsurj⟩).toAdditive
  -- The ramification index multiplies both logarithms and cancels in their quotient.
  let r := w.asIdeal.ramificationIdx R
  have hr : r ≠ 0 := (Ideal.ramificationIdx_pos_of_isDedekindDomain' w.asIdeal v.ne_bot).ne'
  have hvw (x : R) : w.intValuation (algebraMap R B x) = v.intValuation x ^ r :=
    (v.intValuation_liesOver w x).symm
  have hpB : w.intValuation (p : B) = v.intValuation (p : R) ^ r := by
    simpa only [map_natCast] using hvw (p : R)
  refine ⟨by simp [hpB, WithZero.log_pow, hr, hp],
    S.comp e.symm.toAddMonoidHom, hS.comp e.symm.injective, ?_⟩
  intro χ
  obtain ⟨χ, rfl⟩ := hsurj χ
  obtain ⟨hg, hrepr⟩ := hval χ
  have hmap : gaussSum (F χ) ψB = algebraMap R B (gaussSum χ ψ) :=
    χ.gaussSum_ringHomComp ψ (algebraMap R B)
  have he : e (Additive.ofMul χ) = Additive.ofMul (F χ) := by
    simp only [e, MulEquiv.toAdditive_apply_apply]
    -- The forward function of `MulEquiv.ofBijective F` is definitionally `F`.
    rfl
  rw [hmap, hvw, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, ← he,
    AddEquiv.symm_apply_apply, hrepr, hpB]
  simp [WithZero.log_pow, hg, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hr :
    (r : ℚ) ≠ 0)]

open NumberField in
/-- **Teichmüller characters in a cyclotomic field.** Let `K = ℚ(ζ_{p k})` with `p - 1 ∣ k` and
`k ≠ 0`. At every prime `v` of `𝓞 K` above `p`, some character `ω` of `𝔽_p` with values in `𝓞 K`
lifts the reduction `𝔽_p → 𝓞 K / v`: `ω x ≡ x (mod v)` for every `x`. -/
theorem exists_mulChar_mk_eq_of_isCyclotomicExtension {p k : ℕ} [Fact p.Prime] {K : Type*}
    [Field K] [NumberField K] [IsCyclotomicExtension {p * k} ℚ K]
    (v : HeightOneSpectrum (𝓞 K)) (hk : p - 1 ∣ k) (hk₀ : k ≠ 0) (hv : (p : 𝓞 K) ∈ v.asIdeal) :
    ∃ (f : ZMod p →+* 𝓞 K ⧸ v.asIdeal) (ω : MulChar (ZMod p) (𝓞 K)),
      ∀ x, Ideal.Quotient.mk v.asIdeal (ω x) = f x := by
  have hp := (Fact.out : p.Prime)
  have : NeZero (p - 1) := ⟨by have := hp.two_le; omega⟩
  have : NeZero (p * k) := ⟨Nat.mul_ne_zero hp.ne_zero hk₀⟩
  have hζ := (IsCyclotomicExtension.zeta_spec (p * k) ℚ K).toInteger_isPrimitiveRoot
  have : HasEnoughRootsOfUnity (𝓞 K) (Fintype.card (ZMod p) - 1) := by
    rw [ZMod.card]
    exact ⟨⟨_, hζ.pow (NeZero.pos _) (Nat.div_mul_cancel (dvd_mul_of_dvd_right hk p)).symm⟩,
      rootsOfUnity.isCyclic _ _⟩
  have : CharP (𝓞 K ⧸ v.asIdeal) p := (CharP.charP_iff_prime_eq_zero hp).mpr <| by
    rw [← map_natCast (Ideal.Quotient.mk v.asIdeal), Ideal.Quotient.eq_zero_iff_mem]
    exact hv
  exact ⟨_, Ideal.exists_mulChar_mk_eq v.asIdeal (ZMod.castHom (dvd_refl p) (𝓞 K ⧸ v.asIdeal))⟩

open NumberField in
/-- At every prime above `p` in a `p k`-th cyclotomic field with `p - 1 ∣ k` and `p ∤ k`, the
normalized Gauss-sum order is an injective character with values in `ℚ/ℤ`. The cyclotomic
hypothesis supplies the Teichmüller lift and the uniformizer for any nontrivial additive
character. -/
theorem exists_addCircle_hom_intValuation_gaussSum_of_isCyclotomicExtension
    {p k : ℕ} [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {p * k} ℚ K] (hk : p - 1 ∣ k) (hpk : ¬ p ∣ k)
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    {ψ : AddChar (ZMod p) (𝓞 K)} (hψ : ψ ≠ 1) :
    WithZero.log (v.intValuation (p : 𝓞 K)) ≠ 0 ∧
      ∃ S : Additive (MulChar (ZMod p) (𝓞 K)) →+ AddCircle (1 : ℚ),
        Function.Injective S ∧ ∀ χ : MulChar (ZMod p) (𝓞 K),
          v.intValuation (gaussSum χ ψ) ≠ 0 ∧
          (AddCircle.equivIco 1 0 (S (Additive.ofMul χ))).val =
            ((WithZero.log (v.intValuation (gaussSum χ ψ)) : ℤ) : ℚ) /
              ((WithZero.log (v.intValuation (p : 𝓞 K)) : ℤ) : ℚ) := by
  obtain ⟨f, ω, hω⟩ := v.exists_mulChar_mk_eq_of_isCyclotomicExtension hk
    (fun h ↦ hpk (h ▸ dvd_zero p)) <| by
      simpa using (Ideal.mem_of_liesOver v.asIdeal (Ideal.span {(p : ℤ)}) (p : ℤ)).1
        (Ideal.mem_span_singleton_self _)
  have hζp : IsPrimitiveRoot (ψ 1) p :=
    IsPrimitiveRoot.of_pow_eq_one_of_ne_one (ψ.pow_char_eq_one p 1)
      ((AddChar.zmod_char_ne_one_iff p ψ).1 hψ)
  exact v.exists_addCircle_hom_intValuation_gaussSum hω ψ
    (IsCyclotomicExtension.Rat.intValuation_sub_one_eq_exp_neg_one hpk v hζp)

end IsDedekindDomain.HeightOneSpectrum
