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
import TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Distribution
import TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Valuation
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.NumberTheory.MulChar.Cyclic
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Over
import TauCeti.NumberTheory.NumberField.Cyclotomic.PrimeFieldCharacter
import TauCeti.RingTheory.RootsOfUnity.Coprime
import TauCeti.RingTheory.RootsOfUnity.PrimeOrder
import TauCeti.RingTheory.Valuation.Basic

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
* the *distribution relation*: if `L` has characteristic zero, then for `r ∣ p - 1` prime to `c`,
  `∏_{b < r} J(x + b / r) / J(r x)` is a root of unity;
* the *congruence*: for a prime `q ∣ p - 1` and `q b = 0`, `J(x + b) / J(x)` is congruent to `1`
  at every valuation at which `q` is not a unit;
* the *order at `𝔓`*: at every valuation `v` of `L`, for a suitable `S` depending on `v`,
  `v (J x) = v(p) ^ m_c(x)` with `m_c(x) = ⌊c ⟨x⟩⌋ - ⌊c ⟨-x⟩⌋` (`AddCircle.floorDiff`). At a place
  above `p`, where `v p < 1`, this says that the order of `J x` at `v`, normalised by `ord_v p = 1`,
  is `m_c(x)`; away from `p` both sides are `1`.

The first five are transported from the corresponding statements about `J_c`. The last one is
Stickelberger's theorem when `v p < 1`: then `L` has characteristic zero, the field
`F = ℚ(ζ_{p (p - 1)})` embeds into `L`, and the restriction of `v` to `F` is equivalent to the adic
valuation of a prime `w` above `p` (`ValuationSubring.LiesOver.isEquiv`), where
`TauCeti.exists_addCircle_hom_valuation_jacobiTypeQuotient` computes the orders. When `v p = 1`,
both sides are `1` by `Valuation.map_jacobiTypeQuotient_eq_one`.

## Main definitions

* `TauCeti.jacobiFamily c ψ S`: the family `J : ℚ/ℤ → L` with `J(S χ) = J_c(χ, ψ)`.

## Main results

* `TauCeti.jacobiFamily_apply`: `J(S χ) = J_c(χ, ψ)`; `TauCeti.jacobiFamily_coe` and
  `TauCeti.jacobiFamily_of_nsmul_eq_zero` evaluate `J` at a point given as a member of the
  `(p - 1)`-torsion, or as a point of `ℚ/ℤ` killed by `p - 1`.
* `TauCeti.jacobiFamily_zero`, `TauCeti.jacobiFamily_neg`: `J 0 = 1` and `J (-x) = (J x)⁻¹`.
* `TauCeti.map_jacobiFamily`: the Galois equivariance.
* `Valuation.map_jacobiFamily_eq_one`: `J x` is a unit away from `p`.
* `TauCeti.norm_jacobiFamily`: `J x` has absolute value `1` under every embedding into `ℂ`.
* `TauCeti.isOfFinOrder_prod_jacobiFamily_div`: the distribution relation, in characteristic zero.
* `Valuation.map_jacobiFamily_add_div_sub_one_lt_one`: the congruence at primes `q ∣ p - 1`.
* `Valuation.exists_addEquiv_map_jacobiTypeQuotient_eq`: at a valuation `v` of a field with enough
  `(p - 1)`-th roots of unity, some identification `S` of the characters with the `(p - 1)`-torsion
  of `ℚ/ℤ` gives `v (J_c(χ, ψ)) = v(p) ^ m_c(S χ)`.
* `Valuation.exists_addEquiv_map_jacobiFamily_eq`: the same for the family,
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

open Finset MulChar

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

/-- The Jacobi family at a point `x` of `ℚ/ℤ` killed by `p - 1` is the Jacobi-type quotient of the
character `S⁻¹ x`. -/
theorem jacobiFamily_of_nsmul_eq_zero (c : ℕ) (ψ : AddChar (ZMod p) L) {x : AddCircle (1 : ℚ)}
    (hx : (p - 1) • x = 0) :
    jacobiFamily c ψ S x =
      jacobiTypeQuotient c (S.symm ⟨x, AddSubgroup.torsionBy.nsmul_iff.mpr hx⟩).toMul ψ :=
  dite_eq_left _

/-- The Jacobi family at a point `y` of the `(p - 1)`-torsion of `ℚ/ℤ` is the Jacobi-type quotient
of the character `S⁻¹ y`. -/
@[simp]
theorem jacobiFamily_coe (c : ℕ) (ψ : AddChar (ZMod p) L)
    (y : AddSubgroup.torsionBy (AddCircle (1 : ℚ)) ((p - 1 : ℕ) : ℤ)) :
    jacobiFamily c ψ S y = jacobiTypeQuotient c (S.symm y).toMul ψ :=
  jacobiFamily_of_nsmul_eq_zero c ψ (AddSubgroup.torsionBy.nsmul_iff.mp y.property)

/-- The Jacobi family at the point `S χ` is the Jacobi-type quotient `J_c(χ, ψ)`. -/
theorem jacobiFamily_apply (c : ℕ) (ψ : AddChar (ZMod p) L) (χ : MulChar (ZMod p) L) :
    jacobiFamily c ψ S (S (Additive.ofMul χ)) = jacobiTypeQuotient c χ ψ := by
  simp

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

/-- The Jacobi family is `1` at `0`, the point of the trivial character. This includes `ψ = 1`: then
the Gauss sum of the trivial character is `p - 1`, which is nonzero in `L` as `L` contains the
`(p - 1)`-th roots of unity. -/
@[simp]
theorem jacobiFamily_zero (c : ℕ) (ψ : AddChar (ZMod p) L) : jacobiFamily c ψ S 0 = 1 := by
  rw [← AddSubgroup.coe_zero, jacobiFamily_coe, map_zero, toMul_zero]
  rcases ne_or_eq ψ 1 with hψ | rfl
  · exact jacobiTypeQuotient_one c (AddChar.IsPrimitive.of_ne_one hψ)
  -- A character of order `p - 1`, which exists by `S`, takes a primitive `(p - 1)`-th root of unity
  -- as its value at a generator of `𝔽_pˣ`.
  have : NeZero (p - 1) := ⟨by have := (Fact.out : p.Prime).two_le; omega⟩
  have hcard : Nat.card (MulChar (ZMod p) L) = p - 1 :=
    (Nat.card_congr (Additive.ofMul.trans S.toEquiv)).trans (AddCircle.natCard_torsionBy (1 : ℚ))
  obtain ⟨ω, hω⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := MulChar (ZMod p) L)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hζ : IsPrimitiveRoot (ω g) (p - 1) := IsPrimitiveRoot.iff_orderOf.mpr <| by
    rw [ω.orderOf_apply_eq_orderOf hg, hω, hcard]
  have hp : ((p - 1 : ℕ) : L) ≠ 0 := hζ.neZero'.ne
  have hg1 : gaussSum (1 : MulChar (ZMod p) L) 1 = ((p - 1 : ℕ) : L) := by
    rw [gaussSum_one_one, Nat.card_eq_fintype_card, ZMod.card_units]
  rw [jacobiTypeQuotient_def, inv_one, div_self]
  rw [gaussSumPowDiv_def, one_pow, hg1]
  exact div_ne_zero (pow_ne_zero c hp) hp

/-- The Jacobi family sends `-x` to the inverse of its value at `x`, as `S χ⁻¹ = -S χ`. -/
@[simp]
theorem jacobiFamily_neg (c : ℕ) (ψ : AddChar (ZMod p) L) (x : AddCircle (1 : ℚ)) :
    jacobiFamily c ψ S (-x) = (jacobiFamily c ψ S x)⁻¹ := by
  by_cases hx : (p - 1) • x = 0
  · obtain ⟨χ, rfl, -⟩ := exists_coe_apply_eq_of_nsmul_eq_zero (S := S) dvd_rfl hx
    rw [← AddSubgroup.coe_neg, ← map_neg, ← ofMul_inv, jacobiFamily_apply, jacobiFamily_apply,
      jacobiTypeQuotient_inv]
  · rw [jacobiFamily_of_nsmul_ne_zero c ψ hx, inv_one,
      jacobiFamily_of_nsmul_ne_zero c ψ (by rwa [smul_neg, neg_ne_zero])]

/-- If `ψ` is nontrivial, every value of the Jacobi family is nonzero. -/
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
      (gcd_nsmul_eq_zero.mpr ⟨hx, hxp⟩) (hζ.pow (NeZero.pos M) (hk.trans (mul_comm _ _))) ?_
    rw [map_pow, hσ, ← pow_mul, ← pow_mul, mul_comm]
  -- Otherwise neither `x` nor `a • x` is killed by `p - 1`, as `a` is prime to `M`.
  have ha : a.Coprime M :=
    (hζ.pow_iff_coprime (NeZero.pos M) a).mp (hσ ▸ hζ.map_of_injective σ.injective)
  have hord : addOrderOf (a • x) = addOrderOf x :=
    (ha.coprime_dvd_right (addOrderOf_dvd_of_nsmul_eq_zero hx)).symm.addOrderOf_nsmul
  have hax : (p - 1) • (a • x) ≠ 0 := by
    rwa [Ne, ← addOrderOf_dvd_iff_nsmul_eq_zero, hord, addOrderOf_dvd_iff_nsmul_eq_zero]
  rw [jacobiFamily_of_nsmul_ne_zero c ψ hxp, jacobiFamily_of_nsmul_ne_zero c ψ hax, map_one]

/-- **The norms of the Jacobi family.** If `ψ` is nontrivial, every value of the Jacobi
family has absolute value `1` under every embedding into `ℂ`. -/
theorem norm_jacobiFamily (c : ℕ) {ψ : AddChar (ZMod p) L} (hψ : ψ ≠ 1) (φ : L →+* ℂ)
    (x : AddCircle (1 : ℚ)) : ‖φ (jacobiFamily c ψ S x)‖ = 1 := by
  rw [jacobiFamily]
  split_ifs
  · rw [map_jacobiTypeQuotient, norm_jacobiTypeQuotient]
    exact (AddChar.IsPrimitive.of_ne_one hψ).compMulHom_of_isPrimitive φ.injective
  · simp

/-- **The distribution relation of the Jacobi family.** Let `L` have characteristic zero and `ψ` be
nontrivial. If `r ∣ p - 1` is prime to `c` and `(p - 1) x = 0`, then
`∏_{b < r} J(x + b / r) / J(r x)` is a root of unity. -/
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
    have h : addOrderOf (S (Additive.ofMul η) : AddCircle (1 : ℚ)) = r :=
      hη ▸ AddCircle.addOrderOf_period_div hr0
    simpa using h
  have hb (b : ℕ) : (S (Additive.ofMul χ) : AddCircle (1 : ℚ)) + ((b / r : ℚ) : AddCircle (1 : ℚ)) =
      S (Additive.ofMul (χ * η ^ b)) := by
    have hbr : (b / r : ℚ) = b • (1 / r : ℚ) := by simp [div_eq_mul_inv]
    simp [hbr, hη]
  simp only [hb, ← AddSubgroup.coe_nsmul, ← map_nsmul, ← ofMul_pow, jacobiFamily_apply]
  exact isOfFinOrder_prod_jacobiTypeQuotient_div hψ hcr χ hηr

end TauCeti

namespace Valuation

open TauCeti

variable {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀)
  {p : ℕ} [Fact p.Prime]
  {S : Additive (MulChar (ZMod p) L) ≃+ AddSubgroup.torsionBy (AddCircle (1 : ℚ)) ((p - 1 : ℕ) : ℤ)}

/-- **The Jacobi family is a unit away from `p`.** If `ψ` is nontrivial, then at a valuation `v`
with `v p = 1` every value of the Jacobi family has valuation `1`. -/
theorem map_jacobiFamily_eq_one (hv : v (p : L) = 1) (c : ℕ) {ψ : AddChar (ZMod p) L}
    (hψ : ψ ≠ 1) (x : AddCircle (1 : ℚ)) : v (jacobiFamily c ψ S x) = 1 := by
  rw [jacobiFamily]
  split_ifs
  · exact v.map_jacobiTypeQuotient_eq_one (by rwa [ZMod.ringChar_zmod_n]) _ _
      (AddChar.IsPrimitive.of_ne_one hψ)
  · exact v.map_one

/-- **The congruence of the Jacobi family at a prime `q ∣ p - 1`.** If `ψ` is nontrivial,
`v q < 1` and `q b = 0`, then `J(x + b) / J(x)` is congruent to `1` at `v`. -/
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
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos _))
    (hψ1.mul_of_coprime hζ (hp.coprime_iff_not_dvd.mpr hpk))).exists
  let σ : F →+* L := τ.toRingHom
  let e : MulChar (ZMod p) F ≃* MulChar (ZMod p) L :=
    MulEquiv.ofBijective _ (σ.bijective_ringHomCompHom_of_isCyclotomicExtension dvd_rfl)
  obtain ⟨ψ₀, hψ₀, rfl⟩ := σ.exists_ne_one_compAddChar_eq_of_isCyclotomicExtension (p - 1) hψ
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

/-- **The order of `J_c` at a place above `p`.** Let `L` be a field with enough `(p - 1)`-th roots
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
    · -- In characteristic `ℓ > 0`, `p` is prime to `ℓ` and `v ℓ = 0`, so `v p` would be `1`.
      have : CharZero L := (CharP.ringChar_zero_iff_CharZero L).mp <| by
        by_contra h
        have hℓ := (CharP.char_is_prime_or_zero L (ringChar L)).resolve_right h
        have hpL : (p : L) ≠ 0 := by
          have := (AddChar.IsPrimitive.of_ne_one hψ).natCast_card_ne_zero
          rwa [Nat.card_zmod] at this
        refine hv.ne (v.map_natCast_eq_one_of_coprime ((Nat.coprime_primes hp hℓ).mpr ?_)
          (by simp : v (ringChar L : L) < 1))
        exact fun h ↦ hpL ((ringChar.spec L p).mpr h.symm.dvd)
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

/-- **The order of the Jacobi family at a place above `p`.** Let `L` be a field with enough
`(p - 1)`-th roots of unity, `ψ` a nontrivial additive character of `𝔽_p` with values in `L`, and
`v` a valuation of `L`. For a suitable isomorphism `S` from the characters of `𝔽_p` with values in
`L` to the `(p - 1)`-torsion of `ℚ/ℤ`, the Jacobi family satisfies `v (J x) = v(p) ^ m_c(x)` for
every `c` and every `x` killed by `p - 1`, with `m_c = AddCircle.floorDiff c`. At a place above `p`,
where `v p < 1`, the order of `J x` at `v`, normalised by `ord_v p = 1`, is `m_c(x)`. -/
theorem exists_addEquiv_map_jacobiFamily_eq [HasEnoughRootsOfUnity L (p - 1)]
    {ψ : AddChar (ZMod p) L} (hψ : ψ ≠ 1) :
    ∃ S : Additive (MulChar (ZMod p) L) ≃+
        AddSubgroup.torsionBy (AddCircle (1 : ℚ)) ((p - 1 : ℕ) : ℤ),
      ∀ (c : ℕ) (x : AddCircle (1 : ℚ)), (p - 1) • x = 0 →
        v (jacobiFamily c ψ S x) = v (p : L) ^ AddCircle.floorDiff c x := by
  obtain ⟨S, hS⟩ := v.exists_addEquiv_map_jacobiTypeQuotient_eq hψ
  refine ⟨S, fun c x hx ↦ ?_⟩
  obtain ⟨χ, rfl, -⟩ := exists_coe_apply_eq_of_nsmul_eq_zero (S := S) dvd_rfl hx
  rw [jacobiFamily_apply, hS]

end Valuation
