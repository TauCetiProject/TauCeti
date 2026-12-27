/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Cyclotomic
import TauCeti.NumberTheory.MulChar.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.Character.Basic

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
(`TauCeti.exists_addCircle_hom_valuation_jacobiTypeQuotient`, in
`TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Cyclotomic`) gives the order of `J_c(χ, ψ)` as
`m_c(S χ)` times the order of `p`, where `S` is an injective homomorphism from the characters to
`ℚ/ℤ` and `m_c(x) = ⌊c ⟨x⟩⌋ - ⌊c ⟨-x⟩⌋` (`AddCircle.floorDiff`). The distribution relation of `m_c`
(`AddCircle.sum_range_floorDiff_add_nsmul`) makes the order of the quotient zero at `v`. So the
quotient is a unit of the ring of integers, all of whose complex absolute values are `1`
(`TauCeti.norm_jacobiTypeQuotient`). By Kronecker's theorem
(`NumberField.Embeddings.pow_eq_one_of_norm_eq_one`) it is a root of unity. For a general `L`,
the field `ℚ(ζ_{p (p - 1)})` embeds into an algebraic closure of `L`, and every character of `𝔽_p`
with values there comes from one with values in `ℚ(ζ_{p (p - 1)})`
(`RingHom.bijective_ringHomCompHom_of_isCyclotomicExtension` and
`RingHom.exists_ne_one_compAddChar_eq_of_isCyclotomicExtension`).

## Main results

* `TauCeti.isOfFinOrder_prod_jacobiTypeQuotient_div`: the distribution relation; for characters
  with values in any field of characteristic zero, that quotient is a root of unity.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., §6.2 (Stickelberger's theorem)
  and Theorem 15.1.
* K. Rubin, *Kolyvagin's system of Gauss sums*, in Arithmetic Algebraic Geometry (Texel, 1989),
  Progr. Math. 89 (1991), 309–324.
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

variable [NumberField K] [IsCyclotomicExtension {p * k} ℚ K]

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
    have hψφ : (φ.toMonoidHom.compAddChar ψ).IsPrimitive :=
      (AddChar.IsPrimitive.of_ne_one hψ).compMulHom_of_isPrimitive φ.injective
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
  have hp2 := (Fact.out : p.Prime).two_le
  have : NeZero (p - 1) := ⟨by omega⟩
  have : IsCyclotomicExtension {p * (p - 1)} ℚ (CyclotomicField (p * (p - 1)) ℚ) :=
    CyclotomicField.isCyclotomicExtension _ _
  let σ : CyclotomicField (p * (p - 1)) ℚ →+* Ω := (IsAlgClosed.lift (R := ℚ)).toRingHom
  -- All the characters involved come from characters with values in `ℚ(ζ_{p (p - 1)})`.
  have hdesc := σ.bijective_ringHomCompHom_of_isCyclotomicExtension (M := ZMod p) <|
    (Monoid.exponent_dvd_of_forall_pow_eq_one (ZMod.units_pow_card_sub_one_eq_one p)).trans
      (dvd_mul_left (p - 1) p)
  obtain ⟨χ₀, rfl⟩ := hdesc.surjective χ
  obtain ⟨η₀, rfl⟩ := hdesc.surjective η
  obtain ⟨ψ₀, hψ₀, rfl⟩ :=
    σ.exists_ne_one_compAddChar_eq_of_isCyclotomicExtension (dvd_mul_right p (p - 1)) hψ
  rw [MulChar.ringHomCompHom_apply] at hη
  have hη₀ : orderOf η₀ = r := by rwa [← MulChar.orderOf_ringHomComp σ.injective]
  simp only [MulChar.ringHomCompHom_apply, MulChar.ringHomComp_pow, ← MulChar.ringHomComp_mul,
    ← map_jacobiTypeQuotient, ← map_prod, ← map_div₀]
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
  have hψι : ι.toMonoidHom.compAddChar ψ ≠ 1 := fun h ↦ hψ <|
    MonoidHom.compAddChar_injective_right _ ι.injective (h.trans (by ext; simp))
  have h := isOfFinOrder_prod_jacobiTypeQuotient_div_of_isAlgClosed hψι hcr (χ.ringHomComp ι)
    ((MulChar.orderOf_ringHomComp ι.injective η).trans hη)
  rw [← Function.Injective.isOfFinOrder_iff (f := ι.toMonoidHom) ι.injective]
  simpa only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, map_div₀, map_prod,
    map_jacobiTypeQuotient, MulChar.ringHomComp_mul, ← MulChar.ringHomComp_pow] using h

end TauCeti
