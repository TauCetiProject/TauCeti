/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.Algebra.AddCircle
public import TauCeti.Algebra.AddCircle.FloorDiff
public import TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Basic
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Distribution
import TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Place
import TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Valuation
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.NumberTheory.MulChar.Cyclic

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

* *Galois equivariance*: `σ (J x) = J (a x)` for every ring endomorphism `σ` of `L` raising a
  primitive `M`-th root of unity `ζ ∈ L` to the power `a`, if `M x = 0`;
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

All of them are transported from the corresponding statements about `J_c`; for the last one, that is
Stickelberger's theorem in the form `Valuation.exists_addEquiv_map_jacobiTypeQuotient_eq`.

The predicate `TauCeti.IsJacobiFamily` bundles these properties, at a level `M` and for a place `B`
of the field, for a family with values in the units. They are what the Kolyvagin derivative classes
of the odd part of the Selmer group use. `TauCeti.exists_isJacobiFamily` obtains such a family from
`TauCeti.jacobiFamily`.

## Main definitions

* `TauCeti.jacobiFamily c ψ S`: the family `J : ℚ/ℤ → L` with `J(S χ) = J_c(χ, ψ)`.
* `TauCeti.IsJacobiFamily p B c M J`: on the points `x` of `ℚ/ℤ` with `M • x = 0`, the family
  `J : ℚ/ℤ → Ωˣ` has the properties above, with order `m_c(x)` at the place `B`.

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
* `Valuation.exists_addEquiv_map_jacobiFamily_eq`: at a valuation `v` of a field with enough
  `(p - 1)`-th roots of unity, some `S` gives `v (J x) = v(p) ^ m_c(x)`.
* `TauCeti.exists_isJacobiFamily`: if `Ω` has characteristic zero and a primitive `p (p - 1)`-th
  root of unity, then for every place `B` of `Ω` and every `c`, some `J` is a Jacobi family at every
  level `M ∣ p - 1`.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., §6.2 (Stickelberger's theorem)
  and Theorem 15.1.
* K. Rubin, *Kolyvagin's system of Gauss sums*, in Arithmetic Algebraic Geometry (Texel, 1989),
  Progr. Math. 89 (1991), 309–324.
* B. Mazur, K. Rubin, *Kolyvagin systems*, Mem. Amer. Math. Soc. 168 (2004), for the use of such
  families in Euler and Kolyvagin systems.

## Provenance

The properties, the predicate and the existence statement follow `New.OddPart.IsJacobiFamily` and
`New.OddPart.exists_isJacobiFamily` in `src/Lib/Cyclotomic/Stickelberger.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), which descends from grh-lean (https://github.com/lsernau/grh-lean,
same file, commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026
Anthropic, PBC). **Adapted, not copied**: there `J` takes values in the
additive group of units of a fixed algebraic closure of `ℚ`, the places are the places of that
closure, the order is the rational order at `B`, the Galois action is through the cyclotomic
character modulo `M`, and the congruence is membership in the principal units. Here the family is an
explicit function with values in any field with a suitable `S`, the order is stated as an equality
of valuations, the Galois action is that of any ring endomorphism on a primitive `M`-th root of
unity, and the congruence is `v (J (x + b) / J x - 1) < 1`. The proofs assemble the corresponding
properties of `TauCeti.jacobiTypeQuotient` instead of rebuilding them from Gauss sums.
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

/-- If `S` exists, the characters of `𝔽_p` with values in `L` include one of order `p - 1`. -/
private theorem exists_orderOf_eq_sub_one (S : Additive (MulChar (ZMod p) L) ≃+
    AddSubgroup.torsionBy (AddCircle (1 : ℚ)) ((p - 1 : ℕ) : ℤ)) :
    ∃ ω : MulChar (ZMod p) L, orderOf ω = p - 1 := by
  have : NeZero (p - 1) := ⟨by have := (Fact.out : p.Prime).two_le; omega⟩
  have hcard : Nat.card (MulChar (ZMod p) L) = p - 1 :=
    (Nat.card_congr (Additive.ofMul.trans S.toEquiv)).trans (AddCircle.natCard_torsionBy (1 : ℚ))
  obtain ⟨ω, hω⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := MulChar (ZMod p) L)
  exact ⟨ω, hω.trans hcard⟩

/-- A point of `ℚ/ℤ` killed by a divisor `M` of `p - 1` is `S χ` for a character `χ` with
`χ ^ M = 1`. -/
private theorem exists_coe_apply_eq_of_nsmul_eq_zero {M : ℕ} (hM : M ∣ p - 1)
    {x : AddCircle (1 : ℚ)} (hx : M • x = 0) :
    ∃ χ : MulChar (ZMod p) L, (S (Additive.ofMul χ) : AddCircle (1 : ℚ)) = x ∧ χ ^ M = 1 := by
  obtain ⟨ω, hω⟩ := exists_orderOf_eq_sub_one S
  have hω0 : 0 < orderOf ω := by have := (Fact.out : p.Prime).two_le; omega
  exact AddCircle.exists_apply_ofMul_eq_and_pow_eq_one_of_nsmul_eq_zero 1
    (S := (AddSubgroup.subtype _).comp S.toAddMonoidHom) (Subtype.val_injective.comp S.injective)
    (orderOf_pos_iff.mp hω0) (hω ▸ hM) hx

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
  obtain ⟨ω, hω⟩ := exists_orderOf_eq_sub_one S
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hζ : IsPrimitiveRoot (ω g) (p - 1) := IsPrimitiveRoot.iff_orderOf.mpr <| by
    rw [ω.orderOf_apply_eq_orderOf hg, hω]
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

/-- **The order of the Jacobi family at a valuation.** Let `L` be a field with enough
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

/-- **The Jacobi family.** Let `p` be a prime, `Ω` a field of characteristic zero with a primitive
`p (p - 1)`-th root of unity (for example an algebraic closure of `ℚ`), `B` a place of `Ω` and `c`
a natural number. Some `J : ℚ/ℤ → Ωˣ` is a Jacobi family (`TauCeti.IsJacobiFamily`) at every level
`M ∣ p - 1`. It is the family `TauCeti.jacobiFamily` of Jacobi-type quotients `J_c(χ, ψ)` of Gauss
sums over `𝔽_p`, `χ` indexed by `ℚ/ℤ` through Stickelberger's theorem at `B`. When `B` is not above
`p`, the order clause only says that `J x` is a unit at `B`. -/
theorem exists_isJacobiFamily {p : ℕ} [Fact p.Prime] [CharZero Ω]
    [HasEnoughRootsOfUnity Ω (p * (p - 1))] (B : ValuationSubring Ω) (c : ℕ) :
    ∃ J : AddCircle (1 : ℚ) → Ωˣ, ∀ M : ℕ, M ∣ p - 1 → IsJacobiFamily p B c M J := by
  have hp2 := (Fact.out : p.Prime).two_le
  have hp1 : p - 1 ≠ 0 := by omega
  have : NeZero (p * (p - 1)) := ⟨Nat.mul_ne_zero (by omega) hp1⟩
  have : HasEnoughRootsOfUnity Ω (p - 1) := .of_dvd Ω (dvd_mul_left (p - 1) p)
  -- A nontrivial additive character `ψ`, from a primitive `p`-th root of unity.
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω (p * (p - 1))
  have hζp : IsPrimitiveRoot (ζ ^ (p - 1)) p := hζ.pow (NeZero.pos _) (mul_comm _ _)
  have hψ : AddChar.zmodChar p hζp.pow_eq_one ≠ 1 :=
    (AddChar.zmodChar_primitive_of_primitive_root p hζp).ne_one
  obtain ⟨S, hS⟩ := B.valuation.exists_addEquiv_map_jacobiFamily_eq hψ
  refine ⟨fun x ↦ Units.mk0 _ (jacobiFamily_ne_zero (S := S) c hψ x), fun M hM ↦ ?_⟩
  have : NeZero M := ⟨ne_zero_of_dvd_ne_zero hp1 hM⟩
  have hxp {x : AddCircle (1 : ℚ)} (hx : M • x = 0) : (p - 1) • x = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp ((addOrderOf_dvd_of_nsmul_eq_zero hx).trans hM)
  refine
    { isOfFinOrder_prod_div := fun {x} hx r _ hr hc ↦ ?_
      map_apply := fun hx _ _ hμ _ hσ ↦ map_jacobiFamily c _ hx hμ hσ
      valuation_eq_one := fun {x} _ A hA ↦ A.valuation.map_jacobiFamily_eq_one hA c hψ x
      norm_map_eq_one := fun {x} _ τ ↦ norm_jacobiFamily c hψ τ x
      valuation_eq_zpow := fun {x} hx ↦ hS c x (hxp hx)
      valuation_div_sub_one_lt_one := fun {x} _ _ hq hqp _ hb A hA ↦
        A.valuation.map_jacobiFamily_add_div_sub_one_lt_one hq hqp hA c hψ x hb }
  rw [← Function.Injective.isOfFinOrder_iff (f := Units.coeHom Ω) Units.val_injective]
  simp only [map_div, map_prod, Units.coeHom_apply, Units.val_mk0, ZMod.toRatAddCircle_apply]
  rw [ZMod.prod_val_eq_prod_range fun b ↦
    jacobiFamily c _ S (x + ((b / r : ℚ) : AddCircle (1 : ℚ)))]
  exact isOfFinOrder_prod_jacobiFamily_div hψ (hr.trans hM) hc (hxp hx)

end TauCeti
