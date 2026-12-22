/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Valuation.Basic
public import TauCeti.Algebra.AddCircle.FloorDiff
public import TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import TauCeti.Algebra.AddCircle
import TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Cyclotomic
import TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Distribution
import TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Valuation
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.NumberTheory.MulChar.Basic
import TauCeti.NumberTheory.MulChar.Cyclic
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import TauCeti.RingTheory.Valuation.Basic
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# The Jacobi family of Gauss sums on `ℚ/ℤ`

Let `p` be a prime, `ψ` a nontrivial additive character of `𝔽_p` with values in a field `L`, and,
for a natural number `c`, `J_c(χ, ψ) = j_c(χ, ψ) / j_c(χ⁻¹, ψ)` with
`j_c(χ, ψ) = g(χ, ψ) ^ c / g(χ ^ c, ψ)` the Jacobi-type quotient of Gauss sums of
`TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Basic`.

When `L` contains the `(p - 1)`-th roots of unity, the characters of `𝔽_p` with values in `L` form
a cyclic group of order `p - 1`, which an isomorphism `S` identifies with the `(p - 1)`-torsion of
`ℚ/ℤ`. Transporting `J_c` along `S` gives a family `J : ℚ/ℤ → L`, `J(S χ) = J_c(χ, ψ)`, extended
by `1` off the `(p - 1)`-torsion (`TauCeti.jacobiFamily`). This is the family of the Euler system of
Gauss sums. It has the following properties, for `x` killed by `p - 1` where this is needed:

* *Galois equivariance*: `σ (J x) = J (a x)` for every ring endomorphism `σ` of `L` raising the
  `M`-th roots of unity to the power `a`, if `M x = 0`;
* `J x` is a unit at every valuation of `L` at which `p` is a unit;
* `J x` has absolute value `1` under every embedding `L → ℂ`;
* the *distribution relation*: for `r ∣ p - 1` prime to `c`, `∏_{b < r} J(x + b / r) / J(r x)` is a
  root of unity;
* the *congruence*: for a prime `q ∣ p - 1` and `q b = 0`, `J(x + b) / J(x)` is congruent to `1`
  at every valuation at which `q` is not a unit;
* the *order at `𝔓`*: if `L = Ω` is algebraically closed of characteristic zero and `v` is a
  valuation of `Ω`, then for a suitable `S`, `v (J x) = v(p) ^ m_c(x)` with
  `m_c(x) = ⌊c ⟨x⟩⌋ - ⌊c ⟨-x⟩⌋` (`AddCircle.floorDiff`). At a place above `p`, where `v p < 1`, this
  says that the order of `J x` at `v`, normalised by `ord_v p = 1`, is `m_c(x)`; away from `p` both
  sides are `1`.

The first five are transported from the corresponding statements about `J_c`. The last one is
Stickelberger's theorem: in `F = ℚ(ζ_{p (p - 1)})`, which embeds into `Ω`, the restriction of `v`
is bounded by `1` on the integers of `F` and so is equivalent to the adic valuation of a prime `w`
above `p` (`Valuation.exists_heightOneSpectrum_isEquiv_of_le_one`), where
`TauCeti.exists_addCircle_hom_valuation_jacobiTypeQuotient` computes the orders.

## Main definitions

* `TauCeti.jacobiFamily c ψ S`: the family `J : ℚ/ℤ → L` with `J(S χ) = J_c(χ, ψ)`.

## Main results

* `TauCeti.jacobiFamily_apply`: `J(S χ) = J_c(χ, ψ)`.
* `TauCeti.map_jacobiFamily`: the Galois equivariance.
* `Valuation.map_jacobiFamily_eq_one`: `J x` is a unit away from `p`.
* `TauCeti.norm_jacobiFamily`: `J x` has absolute value `1` under every embedding into `ℂ`.
* `TauCeti.isOfFinOrder_prod_jacobiFamily_div`: the distribution relation.
* `Valuation.map_jacobiFamily_add_div_sub_one_lt_one`: the congruence at primes `q ∣ p - 1`.
* `TauCeti.exists_addEquiv_valuation_jacobiTypeQuotient`: at a valuation `v` of an algebraically
  closed field of characteristic zero, some identification `S` of the characters with the
  `(p - 1)`-torsion of `ℚ/ℤ` gives `v (J_c(χ, ψ)) = v(p) ^ m_c(S χ)`.
* `TauCeti.exists_addEquiv_valuation_jacobiFamily`: the same for the family,
  `v (J x) = v(p) ^ m_c(x)`.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., §6.2 (Stickelberger's theorem)
  and Chapter 15 (the Euler system of Gauss sums).
* K. Rubin, *The main conjecture*, appendix to S. Lang, *Cyclotomic Fields I and II* (1990).
* The properties are those of `New.OddPart.IsJacobiFamily`, and the family is that of
  `New.OddPart.exists_isJacobiFamily`, in `src/Lib/Cyclotomic/Stickelberger.lean` of grh-lean
  (https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open AddChar Finset IsDedekindDomain MulChar NumberField

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L]

/-- **The Jacobi family of Gauss sums on `ℚ/ℤ`.** For an identification `S` of the characters of
`𝔽_p` with values in `L` with the `(p - 1)`-torsion of `ℚ/ℤ`, the family sends `S χ` to the
Jacobi-type quotient `J_c(χ, ψ)` (`TauCeti.jacobiFamily_apply`), and every point of `ℚ/ℤ` not
killed by `p - 1` to `1`. -/
noncomputable def jacobiFamily (c : ℕ) (ψ : AddChar (ZMod p) L)
    (S : Additive (MulChar (ZMod p) L) ≃+
      AddSubgroup.torsionBy (AddCircle (1 : ℚ)) ((p - 1 : ℕ) : ℤ))
    (x : AddCircle (1 : ℚ)) : L :=
  open Classical in
  if hx : x ∈ AddSubgroup.torsionBy (AddCircle (1 : ℚ)) ((p - 1 : ℕ) : ℤ) then
    jacobiTypeQuotient c (S.symm ⟨x, hx⟩).toMul ψ
  else 1

variable {S : Additive (MulChar (ZMod p) L) ≃+
  AddSubgroup.torsionBy (AddCircle (1 : ℚ)) ((p - 1 : ℕ) : ℤ)}

/-- The Jacobi family at the point `S χ` is the Jacobi-type quotient `J_c(χ, ψ)`. -/
@[simp]
theorem jacobiFamily_apply (c : ℕ) (ψ : AddChar (ZMod p) L) (χ : MulChar (ZMod p) L) :
    jacobiFamily c ψ S (S (Additive.ofMul χ)) = jacobiTypeQuotient c χ ψ := by
  simp [jacobiFamily]

/-- Off the `(p - 1)`-torsion of `ℚ/ℤ` the Jacobi family is `1`. -/
theorem jacobiFamily_of_nsmul_ne_zero (c : ℕ) (ψ : AddChar (ZMod p) L) {x : AddCircle (1 : ℚ)}
    (hx : (p - 1) • x ≠ 0) : jacobiFamily c ψ S x = 1 := by
  simp [jacobiFamily, hx]

omit [Fact p.Prime] in
/-- A point of `ℚ/ℤ` killed by a divisor `M` of `p - 1` is `S χ` for a character `χ` with
`χ ^ M = 1`. -/
private theorem exists_coe_apply_eq_of_nsmul_eq_zero {M : ℕ} (hM : M ∣ p - 1)
    {x : AddCircle (1 : ℚ)} (hx : M • x = 0) :
    ∃ χ : MulChar (ZMod p) L, (S (Additive.ofMul χ) : AddCircle (1 : ℚ)) = x ∧ χ ^ M = 1 := by
  obtain ⟨k, hk⟩ := hM
  have hx' : x ∈ AddSubgroup.torsionBy (AddCircle (1 : ℚ)) ((p - 1 : ℕ) : ℤ) := by
    rw [AddSubgroup.torsionBy.nsmul_iff, hk, mul_nsmul, hx, nsmul_zero]
  refine ⟨(S.symm ⟨x, hx'⟩).toMul, by simp, ?_⟩
  apply Additive.ofMul.injective
  rw [ofMul_pow, ofMul_toMul, ofMul_one, ← S.map_eq_zero_iff, map_nsmul, S.apply_symm_apply]
  exact Subtype.ext hx

/-- Each value of the Jacobi family is nonzero. -/
theorem jacobiFamily_ne_zero (c : ℕ) {ψ : AddChar (ZMod p) L} (hψ : ψ ≠ 1)
    (x : AddCircle (1 : ℚ)) : jacobiFamily c ψ S x ≠ 0 := by
  rw [jacobiFamily]
  split_ifs
  · exact jacobiTypeQuotient_ne_zero c _ (AddChar.IsPrimitive.of_ne_one hψ)
  · exact one_ne_zero

/-- The case of `TauCeti.map_jacobiFamily` where `M` divides `p - 1`. -/
private theorem map_jacobiFamily_of_dvd (c : ℕ) (ψ : AddChar (ZMod p) L) {M : ℕ} [NeZero M]
    (hM : M ∣ p - 1) {x : AddCircle (1 : ℚ)} (hx : M • x = 0) {ζ : L} (hζ : IsPrimitiveRoot ζ M)
    {σ : L →+* L} {a : ℕ} (hσ : σ ζ = ζ ^ a) :
    σ (jacobiFamily c ψ S x) = jacobiFamily c ψ S (a • x) := by
  obtain ⟨χ, rfl, hχ⟩ := exists_coe_apply_eq_of_nsmul_eq_zero (S := S) hM hx
  rw [jacobiFamily_apply, map_jacobiTypeQuotient_of_apply_eq_pow hχ hζ hσ, ← AddSubgroup.coe_nsmul,
    ← map_nsmul, ← ofMul_pow, jacobiFamily_apply]

/-- **The Galois equivariance of the Jacobi family.** If `M x = 0` and a ring endomorphism `σ` of
`L` raises a primitive `M`-th root of unity to the power `a`, then `σ (J x) = J (a x)`. -/
theorem map_jacobiFamily (c : ℕ) (ψ : AddChar (ZMod p) L) {M : ℕ} [NeZero M]
    {x : AddCircle (1 : ℚ)} (hx : M • x = 0) {ζ : L} (hζ : IsPrimitiveRoot ζ M) {σ : L →+* L}
    {a : ℕ} (hσ : σ ζ = ζ ^ a) :
    σ (jacobiFamily c ψ S x) = jacobiFamily c ψ S (a • x) := by
  by_cases hxp : (p - 1) • x = 0
  · -- `x` is killed by `d = gcd(M, p - 1)`, and `σ` raises the primitive `d`-th root of unity
    -- `ζ ^ (M / d)` to the power `a`.
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_left M (p - 1)
    have : NeZero (M.gcd (p - 1)) := ⟨(Nat.gcd_pos_of_pos_left _ (NeZero.pos M)).ne'⟩
    refine map_jacobiFamily_of_dvd c ψ (Nat.gcd_dvd_right M (p - 1))
      (addOrderOf_dvd_iff_nsmul_eq_zero.mp (Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hx)
        (addOrderOf_dvd_of_nsmul_eq_zero hxp)))
      (hζ.pow (NeZero.pos M) (hk.trans (mul_comm _ _))) ?_
    rw [map_pow, hσ, ← pow_mul, ← pow_mul, mul_comm]
  -- Otherwise neither `x` nor `a • x` is killed by `p - 1`, as `a` is prime to `M`.
  have ha : a.Coprime M :=
    (hζ.pow_iff_coprime (NeZero.pos M) a).mp (hσ ▸ hζ.map_of_injective σ.injective)
  have hord : addOrderOf (a • x) = addOrderOf x := by
    rw [(isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨M, NeZero.pos M, hx⟩).addOrderOf_nsmul,
      ((ha.coprime_dvd_right (addOrderOf_dvd_of_nsmul_eq_zero hx)).symm).gcd_eq_one, Nat.div_one]
  have hax : (p - 1) • (a • x) ≠ 0 := by
    rwa [Ne, ← addOrderOf_dvd_iff_nsmul_eq_zero, hord, addOrderOf_dvd_iff_nsmul_eq_zero]
  rw [jacobiFamily_of_nsmul_ne_zero c ψ hxp, jacobiFamily_of_nsmul_ne_zero c ψ hax, map_one]

/-- **The norms of the Jacobi family.** Every value of the Jacobi family has absolute value `1`
under every embedding into `ℂ`. -/
theorem norm_jacobiFamily (c : ℕ) {ψ : AddChar (ZMod p) L} (hψ : ψ ≠ 1) (φ : L →+* ℂ)
    (x : AddCircle (1 : ℚ)) : ‖φ (jacobiFamily c ψ S x)‖ = 1 := by
  rw [jacobiFamily]
  split_ifs
  · rw [map_jacobiTypeQuotient, norm_jacobiTypeQuotient]
    exact (AddChar.IsPrimitive.of_ne_one hψ).compMulHom_of_isPrimitive φ.injective
  · simp

/-- **The distribution relation of the Jacobi family.** If `r ∣ p - 1` is prime to `c` and
`(p - 1) x = 0`, then `∏_{b < r} J(x + b / r) / J(r x)` is a root of unity. -/
theorem isOfFinOrder_prod_jacobiFamily_div [CharZero L] {c : ℕ} {ψ : AddChar (ZMod p) L}
    (hψ : ψ ≠ 1) {r : ℕ} (hr : r ∣ p - 1) (hcr : c.Coprime r) {x : AddCircle (1 : ℚ)}
    (hx : (p - 1) • x = 0) :
    IsOfFinOrder ((∏ b ∈ range r, jacobiFamily c ψ S (x + ((b / r : ℚ) : AddCircle (1 : ℚ)))) /
      jacobiFamily c ψ S (r • x)) := by
  have hp := (Fact.out : p.Prime).two_le
  have hr0 : 0 < r := Nat.pos_of_dvd_of_pos hr (by omega)
  obtain ⟨χ, rfl, -⟩ := exists_coe_apply_eq_of_nsmul_eq_zero (S := S) dvd_rfl hx
  -- The point `1 / r` is `S η` for a character `η` of order `r`.
  obtain ⟨η, hη, -⟩ := exists_coe_apply_eq_of_nsmul_eq_zero (S := S) hr
    (x := ((1 / r : ℚ) : AddCircle (1 : ℚ))) (by
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_one_div_cancel (by exact_mod_cast hr0.ne'),
        AddCircle.coe_period])
  have hηr : orderOf η = r := by
    rw [← addOrderOf_ofMul_eq_orderOf, ← addOrderOf_injective
      ((AddSubgroup.subtype _).comp S.toAddMonoidHom) (Subtype.val_injective.comp S.injective)]
    change addOrderOf (S (Additive.ofMul η) : AddCircle (1 : ℚ)) = r
    rw [hη]
    exact AddCircle.addOrderOf_period_div hr0
  have hb (b : ℕ) : (S (Additive.ofMul χ) : AddCircle (1 : ℚ)) + ((b / r : ℚ) : AddCircle (1 : ℚ)) =
      S (Additive.ofMul (χ * η ^ b)) := by
    rw [ofMul_mul, ofMul_pow, map_add, map_nsmul, AddSubgroup.coe_add, AddSubgroup.coe_nsmul, hη,
      ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_one_div]
  simp only [hb, ← AddSubgroup.coe_nsmul, ← map_nsmul, ← ofMul_pow, jacobiFamily_apply]
  exact isOfFinOrder_prod_jacobiTypeQuotient_div hψ hcr χ hηr

/-- The `n`-torsion of `ℚ/ℤ` has `n` elements. -/
private theorem natCard_torsionBy (n : ℕ) [NeZero n] :
    Nat.card (AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (n : ℤ)) = n := by
  rw [← ZMod.toRatAddCircle_range, ← Nat.card_congr
    (AddMonoidHom.ofInjective (ZMod.toRatAddCircle_injective n)).toEquiv, Nat.card_zmod]

/-- An injective homomorphism `f` from a group with `n` elements to `ℚ/ℤ` is an isomorphism onto
the `n`-torsion. -/
private theorem exists_addEquiv_torsionBy_coe_eq {A : Type*} [AddCommGroup A] {n : ℕ} [NeZero n]
    (hA : Nat.card A = n) {f : A →+ AddCircle (1 : ℚ)} (hf : Function.Injective f) :
    ∃ S : A ≃+ AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (n : ℤ),
      ∀ a, (S a : AddCircle (1 : ℚ)) = f a := by
  have hmem (a : A) : f a ∈ AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (n : ℤ) := by
    rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul, ← hA, card_nsmul_eq_zero', map_zero]
  have : Finite (AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (n : ℤ)) :=
    Nat.finite_of_card_ne_zero (by rw [natCard_torsionBy]; exact NeZero.ne n)
  have hinj : Function.Injective (f.codRestrict _ hmem) :=
    fun _ _ h ↦ hf (congrArg Subtype.val h)
  exact ⟨AddEquiv.ofBijective _ (hinj.bijective_of_nat_card_le (by rw [natCard_torsionBy, hA])),
    fun _ ↦ rfl⟩

/-- The restriction of a valuation `v` of a field `Ω` to a number field `K` along `σ : K →+* Ω` is
bounded by `1` on `𝓞 K`. If `v n < 1` for a positive integer `n`, it is therefore equivalent to the
adic valuation of a prime of `𝓞 K`. -/
private theorem exists_heightOneSpectrum_isEquiv_comap {K Ω : Type*} [Field K] [NumberField K]
    [Field Ω] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (σ : K →+* Ω)
    (v : Valuation Ω Γ₀) {n : ℕ} (hn : n ≠ 0) (hvn : v (n : Ω) < 1) :
    ∃ w : HeightOneSpectrum (𝓞 K), (w.valuation K).IsEquiv (v.comap σ) := by
  have hR (r : 𝓞 K) : v.comap σ (algebraMap (𝓞 K) K r) ≤ 1 :=
    (v.mem_valuationSubring_iff _).mp (v.valuationSubring.mem_of_isIntegral_int
      ((RingOfIntegers.isIntegral_coe r).map σ.toIntAlgHom))
  have : (v.comap σ).IsNontrivial :=
    ⟨⟨n, ((v.comap σ).ne_zero_iff).mpr (Nat.cast_ne_zero.mpr hn), by
      simpa only [Valuation.comap_apply, map_natCast] using hvn.ne⟩⟩
  obtain ⟨w, hw, -⟩ := Valuation.exists_heightOneSpectrum_isEquiv_of_le_one (𝓞 K) _ hR
  exact ⟨w, hw⟩

/-- If a field `F` contains a primitive `(p - 1)`-th root of unity, there are `p - 1` characters of
`𝔽_p` with values in `F`, and a ring homomorphism `σ : F →+* Ω` to a field identifies them with the
characters with values in `Ω`. -/
private theorem natCard_mulChar_eq_and_bijective_ringHomCompHom {F Ω : Type*} [Field F] [Field Ω]
    (σ : F →+* Ω) {ζ : F} (hζ : IsPrimitiveRoot ζ (p - 1)) :
    Nat.card (MulChar (ZMod p) F) = p - 1 ∧
      Function.Bijective (MulChar.ringHomCompHom (R := ZMod p) σ) := by
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  obtain ⟨ω, hω⟩ := MulChar.exists_mulChar_orderOf (ZMod p) (by rw [ZMod.card]) hζ
  have hωσ : orderOf (ω.ringHomComp σ) = Nat.card (ZMod p)ˣ := by
    rw [MulChar.orderOf_ringHomComp σ.injective, hω, hcard]
  exact ⟨(orderOf_eq_card_of_zpowers_eq_top
    (ω.zpowers_eq_top_of_orderOf_eq_card (hω.trans hcard.symm))).symm.trans hω,
    MulChar.injective_ringHomComp σ.injective,
    MulChar.surjective_ringHomComp_of_orderOf_eq_card σ hωσ⟩

/-- **The order of `J_c` at a place of `Ω` above `p`.** Let `Ω` be an algebraically closed field of
characteristic zero, `ψ` a nontrivial additive character of `𝔽_p` with values in `Ω`, and `v` a
valuation of `Ω`. Some isomorphism `S` from the characters of `𝔽_p` with values in `Ω` to the
`(p - 1)`-torsion of `ℚ/ℤ` gives, for every `c` and every `χ`, `v (J_c(χ, ψ)) = v(p) ^ m_c(S χ)`
with `m_c = AddCircle.floorDiff c`. This is Stickelberger's theorem when `v p < 1`; when `v p = 1`
both sides are `1`. -/
theorem exists_addEquiv_valuation_jacobiTypeQuotient {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    [CharZero Ω] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation Ω Γ₀)
    {ψ : AddChar (ZMod p) Ω} (hψ : ψ ≠ 1) :
    ∃ S : Additive (MulChar (ZMod p) Ω) ≃+
        AddSubgroup.torsionBy (AddCircle (1 : ℚ)) ((p - 1 : ℕ) : ℤ),
      ∀ (c : ℕ) (χ : MulChar (ZMod p) Ω),
        v (jacobiTypeQuotient c χ ψ) =
          v (p : Ω) ^ AddCircle.floorDiff c (S (Additive.ofMul χ) : AddCircle (1 : ℚ)) := by
  classical
  have hp := (Fact.out : p.Prime)
  have hp2 := hp.two_le
  have : NeZero (p - 1) := ⟨by omega⟩
  have : NeZero (p * (p - 1)) := ⟨Nat.mul_ne_zero hp.ne_zero (by omega)⟩
  have : NeZero ((p * (p - 1) : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne _)⟩
  -- Work in `F = ℚ(ζ_{p (p - 1)})`, embedded into `Ω` by `σ`.
  let F := CyclotomicField (p * (p - 1)) ℚ
  have : IsCyclotomicExtension {p * (p - 1)} ℚ F := CyclotomicField.isCyclotomicExtension _ _
  have : NumberField F := inferInstanceAs (NumberField (CyclotomicField (p * (p - 1)) ℚ))
  let σ : F →+* Ω := (IsAlgClosed.lift (R := ℚ) (S := F) (M := Ω)).toRingHom
  have hζ := IsCyclotomicExtension.zeta_spec (p * (p - 1)) ℚ F
  -- `σ` identifies the characters with values in `F` with those with values in `Ω`.
  obtain ⟨hcardF, he⟩ := natCard_mulChar_eq_and_bijective_ringHomCompHom σ
    (hζ.pow (NeZero.pos _) rfl)
  let e : MulChar (ZMod p) F ≃* MulChar (ZMod p) Ω := MulEquiv.ofBijective _ he
  -- `ψ` comes from an additive character `ψ₀` with values in `F`.
  obtain ⟨ζ₀, hζ₀, -, rfl⟩ := exists_compAddChar_zmodChar_eq σ.injective
    ((hζ.pow (NeZero.pos _) (mul_comm p (p - 1))).map_of_injective σ.injective) ψ
  have hψ₀ : AddChar.zmodChar p hζ₀ ≠ 1 := fun h ↦ hψ (by rw [h]; ext; simp)
  -- If `v p < 1`, the restriction of `v` to `F` is equivalent to the adic valuation of a prime `w`
  -- of `𝓞 F`, where Stickelberger's theorem computes the orders; otherwise any `w` will do.
  obtain ⟨w, hw⟩ : ∃ w : HeightOneSpectrum (𝓞 F),
      v (p : Ω) < 1 → (w.valuation F).IsEquiv (v.comap σ) := by
    by_cases hv : v (p : Ω) < 1
    · obtain ⟨w, hw⟩ := exists_heightOneSpectrum_isEquiv_comap σ v hp.ne_zero hv
      exact ⟨w, fun _ ↦ hw⟩
    obtain ⟨P, hP, hP0, -⟩ := NumberField.exists_prime_ne_zero_liesOver (K := F) p hp
    exact ⟨⟨P, hP, hP0⟩, fun h ↦ absurd h hv⟩
  have hpk : ¬ p ∣ p - 1 := fun h ↦ absurd (Nat.le_of_dvd (by omega) h) (by omega)
  obtain ⟨S₀, hS₀, hval⟩ :=
    exists_addCircle_hom_valuation_jacobiTypeQuotient (k := p - 1) dvd_rfl hpk w hψ₀
  obtain ⟨S₁, hS₁⟩ :=
    exists_addEquiv_torsionBy_coe_eq ((Nat.card_congr Additive.toMul).trans hcardF) hS₀
  refine ⟨(MulEquiv.toAdditive e.symm).trans S₁, fun c χ ↦ ?_⟩
  obtain ⟨χ₀, rfl⟩ := e.surjective χ
  have hS : (((MulEquiv.toAdditive e.symm).trans S₁ (Additive.ofMul (e χ₀)) :
      AddSubgroup.torsionBy (AddCircle (1 : ℚ)) ((p - 1 : ℕ) : ℤ)) : AddCircle (1 : ℚ)) =
      S₀ (Additive.ofMul χ₀) := by
    change (S₁ (Additive.ofMul (e.symm (e χ₀))) : AddCircle (1 : ℚ)) = _
    rw [e.symm_apply_apply, hS₁]
  rcases (v.map_natCast_le_one p).lt_or_eq with hv | hv
  · rw [hS, show e χ₀ = χ₀.ringHomComp σ from rfl, ← map_jacobiTypeQuotient, ← map_natCast σ p,
      ← map_zpow₀, ← map_zpow₀ σ]
    change v.comap σ _ = v.comap σ _
    rw [← Valuation.IsEquiv.eq_iff (hw hv), hval, map_zpow₀]
  -- If `v p = 1`, both sides are `1`.
  rw [v.map_jacobiTypeQuotient_eq_one (by rwa [ZMod.ringChar_zmod_n]) _ _
    (AddChar.IsPrimitive.of_ne_one hψ), hv, one_zpow]

/-- **The order of the Jacobi family at a place of `Ω` above `p`.** Let `Ω` be an algebraically
closed field of characteristic zero, `ψ` a nontrivial additive character of `𝔽_p` with values in
`Ω`, and `v` a valuation of `Ω`. For a suitable isomorphism `S` from the characters of `𝔽_p` with
values in `Ω` to the `(p - 1)`-torsion of `ℚ/ℤ`, the Jacobi family satisfies
`v (J x) = v(p) ^ m_c(x)` for every `c` and every `x` killed by `p - 1`, with
`m_c = AddCircle.floorDiff c`. At a place above `p`, where `v p < 1`, the order of `J x` at `v`,
normalised by `ord_v p = 1`, is `m_c(x)`. -/
theorem exists_addEquiv_valuation_jacobiFamily {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    [CharZero Ω] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation Ω Γ₀)
    {ψ : AddChar (ZMod p) Ω} (hψ : ψ ≠ 1) :
    ∃ S : Additive (MulChar (ZMod p) Ω) ≃+
        AddSubgroup.torsionBy (AddCircle (1 : ℚ)) ((p - 1 : ℕ) : ℤ),
      ∀ (c : ℕ) (x : AddCircle (1 : ℚ)), (p - 1) • x = 0 →
        v (jacobiFamily c ψ S x) = v (p : Ω) ^ AddCircle.floorDiff c x := by
  obtain ⟨S, hS⟩ := exists_addEquiv_valuation_jacobiTypeQuotient v hψ
  refine ⟨S, fun c x hx ↦ ?_⟩
  obtain ⟨χ, rfl, -⟩ := exists_coe_apply_eq_of_nsmul_eq_zero (S := S) dvd_rfl hx
  rw [jacobiFamily_apply, hS]

end TauCeti

namespace Valuation

open TauCeti

variable {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀)
  {p : ℕ} [Fact p.Prime]
  {S : Additive (MulChar (ZMod p) L) ≃+ AddSubgroup.torsionBy (AddCircle (1 : ℚ)) ((p - 1 : ℕ) : ℤ)}

/-- **The Jacobi family is a unit away from `p`.** At a valuation `v` with `v p = 1`, every value of
the Jacobi family has valuation `1`. -/
theorem map_jacobiFamily_eq_one (hv : v (p : L) = 1) (c : ℕ) {ψ : AddChar (ZMod p) L}
    (hψ : ψ ≠ 1) (x : AddCircle (1 : ℚ)) : v (jacobiFamily c ψ S x) = 1 := by
  rw [jacobiFamily]
  split_ifs
  · exact v.map_jacobiTypeQuotient_eq_one (by rwa [ZMod.ringChar_zmod_n]) _ _
      (AddChar.IsPrimitive.of_ne_one hψ)
  · exact v.map_one

/-- **The congruence of the Jacobi family at a prime `q ∣ p - 1`.** If `v q < 1` and `q b = 0`,
then `J(x + b) / J(x)` is congruent to `1` at `v`. -/
theorem map_jacobiFamily_add_div_sub_one_lt_one {q : ℕ} (hq : q.Prime) (hqp : q ∣ p - 1)
    (hvq : v q < 1) (c : ℕ) {ψ : AddChar (ZMod p) L} (hψ : ψ ≠ 1) (x : AddCircle (1 : ℚ))
    {b : AddCircle (1 : ℚ)} (hb : q • b = 0) :
    v (jacobiFamily c ψ S (x + b) / jacobiFamily c ψ S x - 1) < 1 := by
  by_cases hx : (p - 1) • x = 0
  swap
  · -- Off the `(p - 1)`-torsion both values are `1`.
    have hxb : (p - 1) • (x + b) ≠ 0 := by
      obtain ⟨k, hk⟩ := hqp
      have hb' : (p - 1) • b = 0 := by rw [hk, mul_nsmul, hb, nsmul_zero]
      rwa [nsmul_add, hb', add_zero]
    rw [jacobiFamily_of_nsmul_ne_zero c ψ hxb, jacobiFamily_of_nsmul_ne_zero c ψ hx, div_one,
      sub_self, map_zero]
    exact zero_lt_one
  obtain ⟨χ, rfl, -⟩ := exists_coe_apply_eq_of_nsmul_eq_zero (S := S) dvd_rfl hx
  obtain ⟨η, rfl, hη⟩ := exists_coe_apply_eq_of_nsmul_eq_zero (S := S) hqp hb
  rw [← AddSubgroup.coe_add, ← map_add, ← ofMul_mul, jacobiFamily_apply, jacobiFamily_apply]
  exact v.map_jacobiTypeQuotient_mul_div_sub_one_lt_one_of_pow_eq_one hq hvq c χ hη
    (AddChar.IsPrimitive.of_ne_one hψ)

end Valuation
