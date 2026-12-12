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
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Order
import TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Stickelberger
import TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Valuation
import TauCeti.NumberTheory.GaussSum.PrimeFieldOrder
import TauCeti.NumberTheory.MulChar.Basic
import TauCeti.NumberTheory.MulChar.Cyclic
import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.RingTheory.RootsOfUnity.PrimeOrder

/-!
# The distribution relation of Jacobi-type quotients

Let `p` be a prime, `ψ` a nontrivial additive character of `𝔽_p` and, for a natural number `c`,
`J_c(χ, ψ) = j_c(χ, ψ) / j_c(χ⁻¹, ψ)` with `j_c(χ, ψ) = g(χ, ψ) ^ c / g(χ ^ c, ψ)` the Jacobi-type
quotient of Gauss sums of `TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Basic`, for characters
with values in a field `L` of characteristic zero.

The quotients satisfy the *distribution relation* up to roots of unity: if `η` has order `r` and
`c` is prime to `r`, then

  `∏_{b < r} J_c(χ η ^ b, ψ) / J_c(χ ^ r, ψ)`

is a root of unity. As `b` runs below `r`, the characters `χ η ^ b` are the characters whose
`r`-th power is `χ ^ r`. In the parametrisation of the characters of `𝔽_p` by the `(p - 1)`-torsion
points `x` of `ℚ/ℤ` through a Teichmüller character, this is the statement that
`∏_{b mod r} J(x + b / r) / J(r x)` is a root of unity, the distribution relation of the Euler
system of Gauss sums. The Davenport–Hasse product formula gives the product exactly; here only the
orders of the quotients at the places of a number field are compared.

The proof first works in a cyclotomic field `K = ℚ(ζ_{p k})` with `p - 1 ∣ k` and `p ∤ k`, which
contains the values of all characters of `𝔽_p`, and compares orders at every place of `K`. Away
from `p` every `J_c(χ, ψ)` is a unit. At a prime `v` above `p`, Stickelberger's theorem
(`TauCeti.valuation_jacobiTypeQuotient_inv_pow_eq_zpow`) gives the order of `J_c(χ, ψ)` as
`m_c(S χ)` times the order of `p`, where `S` is an injective homomorphism from the characters to
`ℚ/ℤ` and `m_c(x) = ⌊c ⟨x⟩⌋ - ⌊c ⟨-x⟩⌋` (`AddCircle.floorDiff`). The distribution relation of `m_c`
(`AddCircle.sum_range_floorDiff_add_nsmul`) makes the order of the quotient zero at `v`. So the
quotient is a unit of the ring of integers, all of whose complex absolute values are `1`
(`TauCeti.norm_jacobiTypeQuotient`). By Kronecker's theorem
(`NumberField.Embeddings.pow_eq_one_of_norm_eq_one`) it is a root of unity. For a general `L`,
the field `ℚ(ζ_{p (p - 1)})` embeds into an algebraic closure of `L`, and every character of `𝔽_p`
with values there comes from one with values in `ℚ(ζ_{p (p - 1)})`.

## Main results

* `TauCeti.exists_addCircle_hom_valuation_jacobiTypeQuotient`: at a prime `v` of `ℚ(ζ_{p k})`,
  some injective homomorphism `S` from the characters to `ℚ/ℤ` gives the valuation of every
  `J_c(χ, ψ)` at `v` as that of `p` to the power `m_c(S χ)`.
* `TauCeti.isOfFinOrder_prod_jacobiTypeQuotient_div`: the distribution relation; for characters
  with values in any field of characteristic zero, that quotient is a root of unity.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., §6.2 (Stickelberger's theorem)
  and Chapter 15 (the Euler system of Gauss sums).
* K. Rubin, *The main conjecture*, appendix to S. Lang, *Cyclotomic Fields I and II* (1990).
* H. Davenport and H. Hasse, *Die Nullstellen der Kongruenzzetafunktionen in gewissen zyklischen
  Fällen*, J. Reine Angew. Math. 172 (1935), the product formula for Gauss sums.
* The relation is the distribution clause of `New.OddPart.IsJacobiFamily`, established in
  `New.OddPart.exists_isJacobiFamily`, in `src/Lib/Cyclotomic/Stickelberger.lean` of grh-lean
  (https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open AddChar Finset IsDedekindDomain MulChar NumberField

namespace TauCeti

variable {p k : ℕ} [Fact p.Prime] {K : Type*} [Field K]

/-- Along an injective ring homomorphism `σ : A → B` whose image contains a primitive `p`-th root
of unity, every additive character `ψ` of `𝔽_p` with values in `B` comes from a character
`x ↦ ζ₀ ^ x` with values in `A`, where `σ ζ₀ = ψ 1`. -/
private theorem exists_compAddChar_zmodChar_eq {A B : Type*} [CommRing A] [CommRing B]
    [IsDomain B] {σ : A →+* B} (hσ : Function.Injective σ) {ζ : A}
    (hζ : IsPrimitiveRoot (σ ζ) p) (ψ : AddChar (ZMod p) B) :
    ∃ (ζ₀ : A) (h : ζ₀ ^ p = 1), σ ζ₀ = ψ 1 ∧
      σ.toMonoidHom.compAddChar (AddChar.zmodChar p h) = ψ := by
  obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one (ψ.pow_char_eq_one p 1)
  have hζ₀ : (ζ ^ j) ^ p = 1 := hσ <| by
    rw [map_pow, map_pow, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, map_one]
  have hσζ₀ : σ (ζ ^ j) = ψ 1 := by rw [map_pow, hj]
  refine ⟨ζ ^ j, hζ₀, hσζ₀, ?_⟩
  ext x
  have hx : ψ x = ψ 1 ^ x.val := by
    simpa only [nsmul_one, ZMod.natCast_zmod_val] using ψ.map_nsmul_eq_pow x.val 1
  simp only [MonoidHom.coe_compAddChar, Function.comp_apply, AddChar.zmodChar_apply,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, map_pow, hσζ₀, hx]

variable [NumberField K] [IsCyclotomicExtension {p * k} ℚ K]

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

/-- Under the hypotheses of `TauCeti.isOfFinOrder_prod_jacobiTypeQuotient_div`, the quotient
`∏_{b < r} J_c(χ η ^ b, ψ) / J_c(χ ^ r, ψ)` has valuation `1` at every prime of `𝓞 K`: its order
is `∑_{b < r} m_c(S χ + b S η) - m_c(r S χ) = 0`, as `S η` has order `r` in `ℚ/ℤ`. -/
private theorem valuation_prod_jacobiTypeQuotient_div_eq_one (hk : p - 1 ∣ k) (hpk : ¬ p ∣ k)
    {ψ : AddChar (ZMod p) K} (hψ : ψ ≠ 1) {c r : ℕ} (hcr : c.Coprime r) (χ : MulChar (ZMod p) K)
    {η : MulChar (ZMod p) K} (hη : orderOf η = r) (v : HeightOneSpectrum (𝓞 K)) :
    v.valuation K ((∏ b ∈ range r, jacobiTypeQuotient c (χ * η ^ b) ψ) /
      jacobiTypeQuotient c (χ ^ r) ψ) = 1 := by
  obtain ⟨S, hS, hval⟩ := exists_addCircle_hom_valuation_jacobiTypeQuotient hk hpk v hψ
  have hp0 : IsUnit (v.valuation K (p : K)) := isUnit_iff_ne_zero.mpr
    ((Valuation.ne_zero_iff _).mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
  have hSη : addOrderOf (S (Additive.ofMul η)) = r := by
    rw [addOrderOf_injective S hS, addOrderOf_ofMul_eq_orderOf, hη]
  have hc : IsUnit ((c : ℤ) : ZMod r) := by
    rw [Int.cast_natCast, ZMod.isUnit_iff_coprime]
    exact hcr
  simp only [map_div₀, map_prod, hval, ofMul_mul, ofMul_pow, map_add, map_nsmul]
  rw [prod_zpow_eq_zpow_sum_of_isUnit _ hp0, AddCircle.sum_range_floorDiff_add_nsmul hc _ hSη,
    div_self (zpow_ne_zero _ hp0.ne_zero)]

/-- The distribution relation for characters with values in `K = ℚ(ζ_{p k})`, `p - 1 ∣ k`,
`p ∤ k`. -/
private theorem isOfFinOrder_prod_jacobiTypeQuotient_div_of_isCyclotomicExtension
    (hk : p - 1 ∣ k) (hpk : ¬ p ∣ k) {ψ : AddChar (ZMod p) K} (hψ : ψ ≠ 1) {c r : ℕ}
    (hcr : c.Coprime r) (χ : MulChar (ZMod p) K) {η : MulChar (ZMod p) K} (hη : orderOf η = r) :
    IsOfFinOrder ((∏ b ∈ range r, jacobiTypeQuotient c (χ * η ^ b) ψ) /
      jacobiTypeQuotient c (χ ^ r) ψ) := by
  set u := (∏ b ∈ range r, jacobiTypeQuotient c (χ * η ^ b) ψ) / jacobiTypeQuotient c (χ ^ r) ψ
  -- `u` has valuation `1` at every finite place, so it is an algebraic integer.
  obtain ⟨x, hx⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K u
    fun v ↦ (valuation_prod_jacobiTypeQuotient_div_eq_one hk hpk hψ hcr χ hη v).le
  -- Every complex absolute value of `u` is `1`.
  have hnorm (φ : K →+* ℂ) : ‖φ u‖ = 1 := by
    have hψφ : (φ.toMonoidHom.compAddChar ψ).IsPrimitive := by
      refine AddChar.IsPrimitive.of_ne_one fun h ↦ hψ ?_
      ext y
      simpa using (map_eq_one_iff φ φ.injective).mp (by simpa using DFunLike.congr_fun h y)
    simp only [u, map_div₀, map_prod, norm_div, norm_prod, map_jacobiTypeQuotient,
      norm_jacobiTypeQuotient _ _ hψφ, prod_const_one, div_one]
  obtain ⟨n, hn, hpow⟩ := Embeddings.pow_eq_one_of_norm_eq_one K ℂ
    (hx ▸ RingOfIntegers.isIntegral_coe x) hnorm
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hpow⟩

omit [NumberField K] [IsCyclotomicExtension {p * k} ℚ K]

/-- The distribution relation for characters with values in an algebraically closed field `Ω` of
characteristic zero. The cyclotomic field `ℚ(ζ_{p (p - 1)})` embeds into `Ω`, and every character
of `𝔽_p` with values in `Ω` comes from one with values in that field. -/
private theorem isOfFinOrder_prod_jacobiTypeQuotient_div_of_isAlgClosed {Ω : Type*} [Field Ω]
    [IsAlgClosed Ω] [CharZero Ω] {ψ : AddChar (ZMod p) Ω} (hψ : ψ ≠ 1) {c r : ℕ}
    (hcr : c.Coprime r) (χ : MulChar (ZMod p) Ω) {η : MulChar (ZMod p) Ω} (hη : orderOf η = r) :
    IsOfFinOrder ((∏ b ∈ range r, jacobiTypeQuotient c (χ * η ^ b) ψ) /
      jacobiTypeQuotient c (χ ^ r) ψ) := by
  have hp := (Fact.out : p.Prime)
  have hp2 := hp.two_le
  have : NeZero (p * (p - 1)) := ⟨Nat.mul_ne_zero hp.ne_zero (by omega)⟩
  have : NeZero ((p * (p - 1) : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne _)⟩
  let F := CyclotomicField (p * (p - 1)) ℚ
  have : IsCyclotomicExtension {p * (p - 1)} ℚ F := CyclotomicField.isCyclotomicExtension _ _
  have : NumberField F := inferInstanceAs (NumberField (CyclotomicField (p * (p - 1)) ℚ))
  let σ : F →+* Ω := (IsAlgClosed.lift (R := ℚ) (S := F) (M := Ω)).toRingHom
  have hζ := IsCyclotomicExtension.zeta_spec (p * (p - 1)) ℚ F
  -- Every character with values in `Ω` is a power of the image of a character `ω` of order
  -- `p - 1` with values in `F`.
  obtain ⟨ω, hω⟩ := MulChar.exists_mulChar_orderOf (ZMod p) (n := p - 1) (by rw [ZMod.card])
    (hζ.pow (NeZero.pos _) rfl)
  have hωσ : orderOf (ω.ringHomComp σ) = Nat.card (ZMod p)ˣ := by
    rw [MulChar.orderOf_ringHomComp σ.injective, hω, Nat.card_eq_fintype_card,
      Fintype.card_units, ZMod.card]
  have hdesc (θ : MulChar (ZMod p) Ω) : ∃ θ₀ : MulChar (ZMod p) F, θ₀.ringHomComp σ = θ := by
    obtain ⟨m, -, hm⟩ := (MulChar.existsUnique_lt_and_pow_eq _ hωσ θ).exists
    exact ⟨ω ^ m, by rw [← MulChar.ringHomComp_pow, hm]⟩
  obtain ⟨χ₀, rfl⟩ := hdesc χ
  obtain ⟨η₀, rfl⟩ := hdesc η
  obtain ⟨ζ₀, hζ₀, -, rfl⟩ := exists_compAddChar_zmodChar_eq σ.injective
    ((hζ.pow (NeZero.pos _) (mul_comm p (p - 1))).map_of_injective σ.injective) ψ
  have hψ₀ : AddChar.zmodChar p hζ₀ ≠ 1 := fun h ↦ hψ <| by
    rw [h]
    ext x
    simp [MonoidHom.coe_compAddChar]
  have hη₀ : orderOf η₀ = r := by rwa [← MulChar.orderOf_ringHomComp σ.injective]
  simp only [MulChar.ringHomComp_pow, ← MulChar.ringHomComp_mul, ← map_jacobiTypeQuotient,
    ← map_prod, ← map_div₀]
  have hpk : ¬ p ∣ p - 1 := fun h ↦ absurd (Nat.le_of_dvd (by omega) h) (by omega)
  exact (Function.Injective.isOfFinOrder_iff (f := σ.toMonoidHom) σ.injective).mpr
    (isOfFinOrder_prod_jacobiTypeQuotient_div_of_isCyclotomicExtension (k := p - 1) dvd_rfl hpk
      hψ₀ hcr χ₀ hη₀)

/-- **The distribution relation for Jacobi-type quotients.** Let `p` be a prime, `ψ` a nontrivial
additive character of `𝔽_p` with values in a field `L` of characteristic zero, and `c` a natural
number. If `η` is a character of `𝔽_p` of order `r` and `c` is prime to `r`, then for every
character `χ` the quotient `∏_{b < r} J_c(χ η ^ b, ψ) / J_c(χ ^ r, ψ)` is a root of unity. -/
theorem isOfFinOrder_prod_jacobiTypeQuotient_div {L : Type*} [Field L] [CharZero L]
    {ψ : AddChar (ZMod p) L} (hψ : ψ ≠ 1) {c r : ℕ} (hcr : c.Coprime r) (χ : MulChar (ZMod p) L)
    {η : MulChar (ZMod p) L} (hη : orderOf η = r) :
    IsOfFinOrder ((∏ b ∈ range r, jacobiTypeQuotient c (χ * η ^ b) ψ) /
      jacobiTypeQuotient c (χ ^ r) ψ) := by
  -- Pass to an algebraic closure of `L`.
  let ι := algebraMap L (AlgebraicClosure L)
  have hψι : ι.toMonoidHom.compAddChar ψ ≠ 1 := fun h ↦ hψ <| by
    ext y
    simpa using (map_eq_one_iff ι ι.injective).mp (by simpa using DFunLike.congr_fun h y)
  have h := isOfFinOrder_prod_jacobiTypeQuotient_div_of_isAlgClosed hψι hcr (χ.ringHomComp ι)
    ((MulChar.orderOf_ringHomComp ι.injective η).trans hη)
  rw [← Function.Injective.isOfFinOrder_iff (f := ι.toMonoidHom) ι.injective]
  simpa only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, map_div₀, map_prod,
    map_jacobiTypeQuotient, MulChar.ringHomComp_mul, ← MulChar.ringHomComp_pow] using h

end TauCeti
