/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import TauCeti.Algebra.AddCircle
public import TauCeti.Algebra.AddCircle.FloorDiff
public import TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Cyclotomic
public import TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Distribution
public import TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Valuation
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Over

import TauCeti.Data.ZMod.FinEquiv
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.NumberTheory.MulChar.Basic

/-!
# The Jacobi family of quotients of Gauss sums

Let `p` be a prime, `c` a natural number and `Ω` a field of characteristic zero with a primitive
`p (p - 1)`-th root of unity (for example an algebraic closure of `ℚ`), with a place `B` (a
valuation subring of `Ω`) above `p`. This file bundles the Jacobi-type
quotients `J_c(χ, ψ)` of Gauss sums over `𝔽_p` (`TauCeti.jacobiTypeQuotient`) into one family
`J : ℚ/ℤ → Ωˣ`, indexed by the `(p - 1)`-torsion of `ℚ/ℤ` through Stickelberger's theorem, and
records the properties used by the Kolyvagin derivative classes of the odd part of the
Selmer group.

## Main definitions

* `TauCeti.IsJacobiFamily p B c M J`: on the points `x` of `ℚ/ℤ` with `M • x = 0`, the family `J`
  satisfies the distribution relation up to roots of unity, is Galois equivariant, is a unit away
  from `p`, has absolute value `1` under every embedding into `ℂ`, has order
  `m_c(x) = AddCircle.floorDiff c x` at `B`, and is congruent to `1` along the `q`-torsion at the
  places above every prime `q ∣ p - 1`.

## Main results

* `TauCeti.exists_isJacobiFamily`: for every place `B` of `Ω` and every `c`, some `J` is a Jacobi
  family at every level `M ∣ p - 1`; the order clause has content when `B` lies above `p`. It is
  `J (S χ) = J_c(χ, ψ)` for a nontrivial additive character `ψ` and the injective homomorphism `S`
  from the characters of `𝔽_p` to `ℚ/ℤ` given by
  `TauCeti.exists_addCircle_hom_valuation_jacobiTypeQuotient` at the prime below `B` of the
  cyclotomic field `ℚ(ζ_{p (p - 1)})` in `Ω`.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., §6.2 (Stickelberger's theorem).
* B. Mazur, K. Rubin, *Kolyvagin systems*, Mem. Amer. Math. Soc. 168 (2004), for the use of such
  families in Euler and Kolyvagin systems.

## Provenance

The structure and the existence statement follow `New.OddPart.IsJacobiFamily` and
`New.OddPart.exists_isJacobiFamily` in `src/Lib/Cyclotomic/Stickelberger.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). **Adapted, not copied**: there `J` takes values in the
additive group of units of a fixed algebraic closure of `ℚ`, the places are the places of that
closure, the order is the rational order at `B`, the Galois action is through the cyclotomic
character modulo `M`, and the congruence is membership in the principal units. Here `Ω` is any
field of characteristic zero with a primitive `p (p - 1)`-th root of unity, `J` takes values in
`Ωˣ`, the places are valuation subrings of `Ω`, the order is stated as an equality of valuations
at `B`, the Galois action is that of any ring endomorphism of `Ω` on a primitive `M`-th root of
unity, and the congruence is `v (J (x + b) / J x - 1) < 1`. The proof assembles the corresponding
properties of `TauCeti.jacobiTypeQuotient` instead of rebuilding them from Gauss sums.
-/

public section

open AddChar IsDedekindDomain MulChar NumberField

namespace TauCeti

variable {Ω : Type*} [Field Ω]

/-- **A Jacobi family at level `M`.** Let `p` be a prime, `B` a place of `Ω` and `c, M` natural
numbers. A function `J : ℚ/ℤ → Ωˣ` is a Jacobi family at level `M` if on the points `x` with
`M • x = 0` it has the properties of the Jacobi-type quotients `J_c(χ, ψ)` of Gauss sums over
`𝔽_p`, with `x` the index of `χ`. -/
structure IsJacobiFamily (p : ℕ) (B : ValuationSubring Ω) (c M : ℕ) (J : AddCircle (1 : ℚ) → Ωˣ) :
    Prop where
  /-- The distribution relation up to a root of unity: for `r ∣ M` prime to `c`, the quotient
  `(∏_{b mod r} J (x + b / r)) / J (r x)` has finite order. -/
  isOfFinOrder_prod_div {x : AddCircle (1 : ℚ)} (hx : M • x = 0) (r : ℕ) [NeZero r] (hr : r ∣ M)
    (hc : c.Coprime r) :
    IsOfFinOrder ((∏ b : ZMod r, J (x + ZMod.toRatAddCircle r b)) / J (r • x))
  /-- The Galois action: if an endomorphism `σ` of `Ω` raises a primitive `M`-th root of unity to
  the power `a`, then `σ (J x) = J (a x)`. -/
  map_apply {x : AddCircle (1 : ℚ)} (hx : M • x = 0) (σ : Ω →+* Ω) {μ : Ω}
    (hμ : IsPrimitiveRoot μ M) {a : ℕ} (hσ : σ μ = μ ^ a) : σ (J x) = J (a • x)
  /-- `J x` is a unit at every place of `Ω` not above `p`. -/
  valuation_eq_one {x : AddCircle (1 : ℚ)} (hx : M • x = 0) (A : ValuationSubring Ω)
    (hA : A.valuation (p : Ω) = 1) : A.valuation (J x : Ω) = 1
  /-- `J x` has absolute value `1` under every embedding of `Ω` into `ℂ`. -/
  norm_map_eq_one {x : AddCircle (1 : ℚ)} (hx : M • x = 0) (τ : Ω →+* ℂ) : ‖τ (J x)‖ = 1
  /-- The order of `J x` at `B` is `m_c(x)` times that of `p`. -/
  valuation_eq_zpow {x : AddCircle (1 : ℚ)} (hx : M • x = 0) :
    B.valuation (J x : Ω) = B.valuation (p : Ω) ^ AddCircle.floorDiff c x
  /-- For a prime `q ∣ p - 1` and `q • b = 0`, the quotient `J (x + b) / J x` is `≡ 1` at every
  place above `q`. -/
  valuation_div_sub_one_lt_one {x : AddCircle (1 : ℚ)} (hx : M • x = 0) {q : ℕ} (hq : q.Prime)
    (hqp : q ∣ p - 1) {b : AddCircle (1 : ℚ)} (hb : q • b = 0) (A : ValuationSubring Ω)
    (hA : A.valuation (q : Ω) < 1) : A.valuation ((J (x + b) : Ω) / J x - 1) < 1

variable {p : ℕ} [hp : Fact p.Prime]

/-- An injective homomorphism `S` from the characters of `𝔽_p` to `ℚ/ℤ` reaches every point killed
by `p - 1`, if the values contain a primitive `(p - 1)`-th root of unity. -/
private theorem exists_apply_eq_of_nsmul_eq_zero {K : Type*} [Field K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (p - 1)) {S : Additive (MulChar (ZMod p) K) →+ AddCircle (1 : ℚ)}
    (hS : Function.Injective S) {x : AddCircle (1 : ℚ)} (hx : (p - 1) • x = 0) :
    ∃ χ : MulChar (ZMod p) K, S (Additive.ofMul χ) = x := by
  have : NeZero (p - 1) := ⟨by have := hp.out.two_le; omega⟩
  -- A character `χ₀` of order `p - 1` generates the `(p - 1)`-torsion through `S`.
  obtain ⟨χ₀, hχ₀⟩ := exists_mulChar_orderOf (ZMod p) (n := p - 1) (by rw [ZMod.card]) hζ
  set T := (ZMod.toRatAddCircle (p - 1)).range
  have h_le : AddSubgroup.zmultiples (S (Additive.ofMul χ₀)) ≤ T := by
    rw [AddSubgroup.zmultiples_le, AddMonoidHom.mem_range]
    refine ZMod.exists_toRatAddCircle_eq_of_nsmul_eq_zero _ ?_
    rw [← map_nsmul, ← ofMul_pow, ← hχ₀, pow_orderOf_eq_one, ofMul_one, map_zero]
  have h_card : Nat.card T ≤ Nat.card (AddSubgroup.zmultiples (S (Additive.ofMul χ₀))) := by
    rw [Nat.card_zmultiples, addOrderOf_injective S hS, addOrderOf_ofMul_eq_orderOf, hχ₀,
      ← Nat.card_congr (AddMonoidHom.ofInjective (ZMod.toRatAddCircle_injective _)).toEquiv,
      Nat.card_zmod]
  have hxT : x ∈ T := ZMod.exists_toRatAddCircle_eq_of_nsmul_eq_zero _ hx
  rw [← AddSubgroup.eq_of_le_of_card_ge h_le h_card] at hxT
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hxT
  exact ⟨χ₀ ^ k, by rw [ofMul_zpow, map_zsmul]⟩

section Construction

variable {K : Type*} [Field K] (ι : K →+* Ω) {ψ : AddChar (ZMod p) Ω} (hψ : ψ.IsPrimitive) (c : ℕ)
  (S : Additive (MulChar (ZMod p) K) →+ AddCircle (1 : ℚ))

/-- The family `J (S χ) = J_c(ι ∘ χ, ψ)`, extended by `1` off the image of `S`. -/
private noncomputable def jacobiFamily : AddCircle (1 : ℚ) → Ωˣ :=
  Function.extend S (fun χ ↦ Units.mk0 (jacobiTypeQuotient c (χ.toMul.ringHomComp ι) ψ)
    (jacobiTypeQuotient_ne_zero c _ hψ)) 1

variable {ι hψ c S}

private theorem val_jacobiFamily (hS : Function.Injective S) (χ : MulChar (ZMod p) K) :
    (jacobiFamily ι hψ c S (S (Additive.ofMul χ)) : Ω) =
      jacobiTypeQuotient c (χ.ringHomComp ι) ψ := by
  rw [jacobiFamily, hS.extend_apply, Units.val_mk0, toMul_ofMul]

/-- If the values contain a primitive `(p - 1)`-th root of unity, the points killed by `M ∣ p - 1`
are the `S χ` with `χ ^ M = 1`. -/
private theorem exists_apply_eq_and_pow_eq_one (hS : Function.Injective S) {ζ : K}
    (hζ : IsPrimitiveRoot ζ (p - 1)) {M : ℕ} (hM : M ∣ p - 1) {x : AddCircle (1 : ℚ)}
    (hx : M • x = 0) : ∃ χ : MulChar (ZMod p) K, S (Additive.ofMul χ) = x ∧ χ ^ M = 1 := by
  have hx' : (p - 1) • x = 0 := by
    obtain ⟨d, hd⟩ := hM
    rw [hd, mul_nsmul, hx, nsmul_zero]
  obtain ⟨χ, rfl⟩ := exists_apply_eq_of_nsmul_eq_zero hζ hS hx'
  refine ⟨χ, rfl, ?_⟩
  have h0 : M • Additive.ofMul χ = 0 := hS (by rw [map_nsmul, hx, map_zero])
  exact Additive.ofMul.injective (by rw [ofMul_pow, h0, ofMul_one])

/-- The distribution relation of `jacobiFamily`, along a character `η` with `S η = 1 / r`. -/
private theorem isOfFinOrder_prod_div_jacobiFamily [CharZero Ω] (hS : Function.Injective S)
    {ζ : K} (hζ : IsPrimitiveRoot ζ (p - 1)) {M : ℕ} (hM : M ∣ p - 1) {x : AddCircle (1 : ℚ)}
    (hx : M • x = 0) (r : ℕ) [NeZero r] (hr : r ∣ M) (hc : c.Coprime r) :
    IsOfFinOrder ((∏ b : ZMod r, jacobiFamily ι hψ c S (x + ZMod.toRatAddCircle r b)) /
      jacobiFamily ι hψ c S (r • x)) := by
  obtain ⟨χ, rfl, -⟩ := exists_apply_eq_and_pow_eq_one hS hζ hM hx
  obtain ⟨η, hη, -⟩ := exists_apply_eq_and_pow_eq_one hS hζ (dvd_trans hr hM)
    (x := ZMod.toRatAddCircle r 1) (by rw [← map_nsmul, nsmul_one, ZMod.natCast_self, map_zero])
  have hη_ord : orderOf (η.ringHomComp ι) = r := by
    rw [MulChar.orderOf_ringHomComp ι.injective, ← addOrderOf_ofMul_eq_orderOf,
      ← addOrderOf_injective S hS, hη,
      addOrderOf_injective _ (ZMod.toRatAddCircle_injective r), ZMod.addOrderOf_one]
  have h_add (b : ZMod r) : S (Additive.ofMul χ) + ZMod.toRatAddCircle r b =
      S (Additive.ofMul (χ * η ^ b.val)) := by
    rw [ofMul_mul, ofMul_pow, map_add, map_nsmul, hη, ← map_nsmul, nsmul_one,
      ZMod.natCast_zmod_val]
  have h_smul : r • S (Additive.ofMul χ) = S (Additive.ofMul (χ ^ r)) := by
    rw [ofMul_pow, map_nsmul]
  rw [← (Function.Injective.isOfFinOrder_iff (f := Units.coeHom Ω) Units.val_injective)]
  simp only [map_div, map_prod, Units.coeHom_apply, h_add, h_smul, val_jacobiFamily hS,
    MulChar.ringHomComp_mul]
  rw [ZMod.prod_val_eq_prod_range (fun b ↦
    jacobiTypeQuotient c (χ.ringHomComp ι * (η ^ b).ringHomComp ι) ψ)]
  simp only [← MulChar.ringHomComp_pow]
  exact isOfFinOrder_prod_jacobiTypeQuotient_div hψ.ne_one hc _ hη_ord

/-- `jacobiFamily` is a Jacobi family at every level `M ∣ p - 1`, if it has the right orders at
`B`. -/
private theorem isJacobiFamily_jacobiFamily [CharZero Ω] (hS : Function.Injective S) {ζ : K}
    (hζ : IsPrimitiveRoot ζ (p - 1)) {B : ValuationSubring Ω}
    (hB : ∀ χ : MulChar (ZMod p) K, B.valuation (jacobiTypeQuotient c (χ.ringHomComp ι) ψ) =
      B.valuation (p : Ω) ^ AddCircle.floorDiff c (S (Additive.ofMul χ)))
    {M : ℕ} [NeZero M] (hM : M ∣ p - 1) : IsJacobiFamily p B c M (jacobiFamily ι hψ c S) := by
  refine ⟨isOfFinOrder_prod_div_jacobiFamily hS hζ hM, ?_, ?_, ?_, ?_, ?_⟩
  · -- The Galois action, from that on the values of `χ`.
    intro x hx σ μ hμ a hσ
    obtain ⟨χ, rfl, hχ⟩ := exists_apply_eq_and_pow_eq_one hS hζ hM hx
    rw [val_jacobiFamily hS, ← map_nsmul, ← ofMul_pow, val_jacobiFamily hS,
      ← MulChar.ringHomComp_pow]
    exact map_jacobiTypeQuotient_of_apply_eq_pow
      (by rw [MulChar.ringHomComp_pow, hχ, MulChar.ringHomComp_one]) hμ hσ c ψ
  · -- Away from `p`, Gauss sums are units.
    intro x hx A hA
    obtain ⟨χ, rfl, -⟩ := exists_apply_eq_and_pow_eq_one hS hζ hM hx
    rw [val_jacobiFamily hS]
    exact A.valuation.map_jacobiTypeQuotient_eq_one (by rwa [ZMod.ringChar_zmod_n]) c _ hψ
  · -- Under `τ`, `J_c` has absolute value `1`, as it is nonzero.
    intro x hx τ
    obtain ⟨χ, rfl, -⟩ := exists_apply_eq_and_pow_eq_one hS hζ hM hx
    rw [val_jacobiFamily hS, map_jacobiTypeQuotient]
    refine norm_jacobiTypeQuotient_of_ne_zero ?_
    rw [← map_jacobiTypeQuotient]
    exact (map_ne_zero τ).2 (jacobiTypeQuotient_ne_zero c _ hψ)
  · intro x hx
    obtain ⟨χ, rfl, -⟩ := exists_apply_eq_and_pow_eq_one hS hζ hM hx
    rw [val_jacobiFamily hS, hB]
  · -- Along the `q`-torsion, the characters are `≡ 1` above `q`.
    intro x hx q hq hqp b hb A hA
    obtain ⟨χ, rfl, -⟩ := exists_apply_eq_and_pow_eq_one hS hζ hM hx
    obtain ⟨η, rfl, hη⟩ := exists_apply_eq_and_pow_eq_one hS hζ hqp hb
    rw [← map_add, ← ofMul_mul, val_jacobiFamily hS, val_jacobiFamily hS,
      MulChar.ringHomComp_mul]
    exact A.valuation.map_jacobiTypeQuotient_mul_div_sub_one_lt_one_of_pow_eq_one hq hA c _
      (by rw [MulChar.ringHomComp_pow, hη, MulChar.ringHomComp_one]) hψ

end Construction

/-- **The Jacobi family.** Let `p` be a prime, `Ω` a field of characteristic zero with a primitive
`p (p - 1)`-th root of unity (for example an algebraic closure of `ℚ`), `B` a place of `Ω` and `c`
a natural number. Some `J : ℚ/ℤ → Ωˣ` is a Jacobi family (`TauCeti.IsJacobiFamily`) at every level
`M ∣ p - 1`. It is built from the Jacobi-type quotients `J_c(χ, ψ)` of Gauss sums over `𝔽_p`, `χ`
indexed by `ℚ/ℤ` through Stickelberger's theorem at `B`. When `B` is not above `p`, the order
clause only says that `J x` is a unit at `B`. -/
theorem exists_isJacobiFamily [CharZero Ω] [HasEnoughRootsOfUnity Ω (p * (p - 1))]
    (B : ValuationSubring Ω) (c : ℕ) :
    ∃ J : AddCircle (1 : ℚ) → Ωˣ, ∀ (M : ℕ) [NeZero M], M ∣ p - 1 → IsJacobiFamily p B c M J := by
  have hp2 := hp.out.two_le
  have : NeZero (p * (p - 1)) := ⟨Nat.mul_ne_zero hp.out.ne_zero (by omega)⟩
  have hpk : ¬ p ∣ p - 1 := fun h ↦ absurd (Nat.le_of_dvd (by omega) h) (by omega)
  -- The cyclotomic field `K = ℚ(ζ_{p (p - 1)})` in `Ω`, with inclusion `ι`.
  obtain ⟨ζΩ, hζΩ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω (p * (p - 1))
  obtain ⟨K, hK⟩ : ∃ K : IntermediateField ℚ Ω, K = IntermediateField.adjoin ℚ {ζΩ} := ⟨_, rfl⟩
  have : IsCyclotomicExtension {p * (p - 1)} ℚ K :=
    hK ▸ hζΩ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : NumberField K := IsCyclotomicExtension.numberField {p * (p - 1)} ℚ K
  let ι : K →+* Ω := algebraMap K Ω
  have hζ := IsCyclotomicExtension.zeta_spec (p * (p - 1)) ℚ K
  have hζp : IsPrimitiveRoot (IsCyclotomicExtension.zeta (p * (p - 1)) ℚ K ^ (p - 1)) p :=
    hζ.pow (NeZero.pos _) (mul_comm _ _)
  have hζp' := hζp.map_of_injective ι.injective
  -- The additive character `ψ` in `K`, and `ψ' = ι ∘ ψ` in `Ω`.
  let ψ : AddChar (ZMod p) K := zmodChar p hζp.pow_eq_one
  have hψψ' : ι.toMonoidHom.compAddChar ψ = zmodChar p hζp'.pow_eq_one := by
    ext a
    simp [ψ, zmodChar_apply]
  -- A prime `v` of `K`, below `B` if `B` lies above `p`, and Stickelberger's theorem at `v`.
  obtain ⟨v, hv⟩ : ∃ v : HeightOneSpectrum (𝓞 K), B.valuation (p : Ω) < 1 → B.LiesOver v := by
    by_cases hB : B.valuation (p : Ω) < 1
    · obtain ⟨v, hv⟩ := B.exists_liesOver (K := K)
        ⟨p, by exact_mod_cast hp.out.ne_zero, by simpa using hB⟩
      exact ⟨v, fun _ ↦ hv⟩
    · obtain ⟨m, hm⟩ := Ideal.exists_maximal (𝓞 K)
      exact ⟨⟨m, hm.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hm
        (RingOfIntegers.not_isField K)⟩, fun h ↦ absurd h hB⟩
  obtain ⟨S, hS, hval⟩ := exists_addCircle_hom_valuation_jacobiTypeQuotient (k := p - 1) dvd_rfl
    hpk v (AddChar.IsPrimitive.ne_one (zmodChar_primitive_of_primitive_root p hζp))
  -- The orders at `B`: from `v` if `B` lies above `p`, and `0` otherwise.
  have hB' (χ : MulChar (ZMod p) K) :
      B.valuation (jacobiTypeQuotient c (χ.ringHomComp ι) (zmodChar p hζp'.pow_eq_one)) =
        B.valuation (p : Ω) ^ AddCircle.floorDiff c (S (Additive.ofMul χ)) := by
    rcases ((B.valuation_le_one_iff _).2 (natCast_mem B p)).lt_or_eq with hB | hB
    · have h := hval c χ
      rw [← map_zpow₀] at h
      have h' := (hv hB).isEquiv.eq_iff.2 h
      simp only [Valuation.comap_apply, map_zpow₀, map_natCast] at h'
      rw [← hψψ', ← map_jacobiTypeQuotient]
      exact h'
    · rw [hB, one_zpow]
      exact B.valuation.map_jacobiTypeQuotient_eq_one (by rwa [ZMod.ringChar_zmod_n]) c _
        (zmodChar_primitive_of_primitive_root p hζp')
  exact ⟨_, fun M _ hM ↦ isJacobiFamily_jacobiFamily
    (hψ := zmodChar_primitive_of_primitive_root p hζp') hS (hζ.pow (NeZero.pos _) rfl) hB' hM⟩

end TauCeti
