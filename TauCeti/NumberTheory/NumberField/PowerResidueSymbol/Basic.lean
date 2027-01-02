/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.MulChar.Basic
public import TauCeti.NumberTheory.NumberField.Ideal.RootsOfUnity
import TauCeti.FieldTheory.Finite.RootsOfUnity
import TauCeti.GroupTheory.SpecificGroups.Cyclic.PowMonoidHom
import TauCeti.NumberTheory.MulChar.Basic
import TauCeti.NumberTheory.MulChar.Kernel
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# The `n`-th power residue symbol at a prime of a number field

Let `K` be a number field whose ring of integers contains a primitive `n`-th root of unity, and
let `P` be a maximal ideal of `𝓞 K` whose absolute norm `N P` is prime to `n`. Then
`n ∣ N P - 1` (`NumberField.dvd_absNorm_sub_one`), and reduction modulo `P` identifies the
`n`-th roots of unity of `𝓞 K` with those of the residue field (`Ideal.rootsOfUnityEquivQuot`).
For `x ≠ 0` in `𝓞 K ⧸ P` the power `x ^ ((N P - 1) / n)` is an `n`-th root of unity of the
residue field; the `n`-th power residue symbol `(x / P)_n` is its unique lift to an `n`-th root
of unity of `𝓞 K`. Together with `(0 / P)_n = 0` this is a multiplicative character
`Ideal.powerResidueSymbol P n` of the residue field with values in `𝓞 K`, of order exactly `n`.

At primes whose norm is not prime to `n` the symbol is, by convention, the trivial character.
Most lemmas below that describe its values assume `N P` prime to `n`, but
`powerResidueSymbol_pow_eq_one`, `powerResidueSymbol_pow_eq_self` and `map_powerResidueSymbol`
hold at every maximal `P`. The symbol is the basic object of the higher (cubic, quartic and
Eisenstein) reciprocity laws.

## Main definitions and results

* `Ideal.powerResidueSymbol P n`: the `n`-th power residue symbol at `P`.
* `Ideal.mk_powerResidueSymbol`: `(x / P)_n ≡ x ^ ((N P - 1) / n) (mod P)`.
* `Ideal.powerResidueSymbol_pow_eq_one`: `(x / P)_n` is an `n`-th root of unity for `x ≠ 0`.
* `Ideal.powerResidueSymbol_eq_iff`: for `x ≠ 0`, `(x / P)_n` is the only `n`-th root of unity of
  `𝓞 K` congruent to `x ^ ((N P - 1) / n)`; the equivalence also holds at `x = 0`, where both
  sides are false.
* `Ideal.powerResidueSymbol_mk_of_pow_eq_one`: `(ζ / P)_n = ζ ^ ((N P - 1) / n)` for an `n`-th
  root of unity `ζ` of `𝓞 K`.
* `Ideal.powerResidueSymbol_eq_one_iff`: for `x ≠ 0`, `(x / P)_n = 1` exactly when `x` is an `n`-th
  power in the residue field.
* `Ideal.powerResidueSymbol_pow_div`: `((x / P)_n) ^ (n / d) = (x / P)_d` for `d ∣ n`.
* `Ideal.orderOf_powerResidueSymbol`: the symbol has order `n`.
* `Ideal.exists_powerResidueSymbol_eq`: the symbol takes every `n`-th root of unity as a value.
* `Ideal.powerResidueSymbol_pow_eq_self`: the `q`-th power of the symbol is itself when
  `n ∣ q - 1`.
* `Ideal.powerResidueSymbol_intCast_eq_one`: `(m / P)_n = 1` for an integer `m` prime to the
  rational prime `q ∈ P` when `n (q - 1) ∣ N P - 1`.
* `Ideal.map_powerResidueSymbol`: Galois equivariance, `σ ((α / P)_n) = (σ α / σ P)_n` for a ring
  isomorphism `σ : 𝓞 K ≃+* 𝓞 L`.
* `Ideal.powerResidueSymbol_ringHomComp_eq_pow`: read in an extension `L` with a prime `𝔓` over
  `P`, the symbol is the power `ω ^ ((N P - 1) / n)` of any multiplicative character `ω` lifting
  the map of residue fields, such as the Teichmüller character.

## References

* S. D. Adhikari, *The early reciprocity laws: from Gauss to Eisenstein*, §4, Proposition 4.1.
* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, Chapter 14, §2.
-/

public section

open NumberField

namespace Ideal

variable {K : Type*} [Field K] [NumberField K] {P : Ideal (𝓞 K)} [P.IsMaximal] {n : ℕ} [NeZero n]
  [HasEnoughRootsOfUnity (𝓞 K) n]

variable (P n) in
/-- **The `n`-th power residue symbol** `(· / P)_n` at a maximal ideal `P` of `𝓞 K`, as a
multiplicative character of the residue field `𝓞 K ⧸ P` with values in `𝓞 K`. If `N P` is prime
to `n`, it sends `x ≠ 0` to the unique `n`-th root of unity of `𝓞 K` congruent to
`x ^ ((N P - 1) / n)` modulo `P`. If `N P` is not prime to `n`, it is the trivial character by
convention. -/
noncomputable def powerResidueSymbol : MulChar (𝓞 K ⧸ P) (𝓞 K) :=
  if hP : (absNorm P).Coprime n then
    MulChar.ofUnitHom <| (rootsOfUnity n (𝓞 K)).subtype.comp <|
      (rootsOfUnityEquivQuot P n hP).symm.toMonoidHom.comp <|
        (powMonoidHom ((absNorm P - 1) / n)).codRestrict _ fun u ↦ by
          rw [powMonoidHom_apply]
          exact pow_absNorm_sub_one_div_mem_rootsOfUnity hP u
  else 1

/-- At a prime whose norm is not prime to `n`, the `n`-th power residue symbol is trivial by
convention. -/
theorem powerResidueSymbol_of_not_coprime (hP : ¬(absNorm P).Coprime n) :
    powerResidueSymbol P n = 1 :=
  dite_eq_right hP

/-- The value of the power residue symbol at a unit `u`: the lift to `𝓞 K` of the root of unity
`u ^ ((N P - 1) / n)`. -/
private theorem powerResidueSymbol_coe_unit (hP : (absNorm P).Coprime n) (u : (𝓞 K ⧸ P)ˣ) :
    powerResidueSymbol P n u = (((rootsOfUnityEquivQuot P n hP).symm
      ⟨u ^ ((absNorm P - 1) / n), pow_absNorm_sub_one_div_mem_rootsOfUnity hP u⟩ :
        (𝓞 K)ˣ) : 𝓞 K) := by
  rw [powerResidueSymbol, dite_eq_left hP, MulChar.ofUnitHom_coe]
  simp [MonoidHom.codRestrict_apply]

/-- **The defining congruence of the power residue symbol.** If `N P` is prime to `n`, then
`(x / P)_n ≡ x ^ ((N P - 1) / n) (mod P)`. Both sides vanish at `x = 0`. -/
theorem mk_powerResidueSymbol (hP : (absNorm P).Coprime n) {x : 𝓞 K ⧸ P} :
    Ideal.Quotient.mk P (powerResidueSymbol P n x) = x ^ ((absNorm P - 1) / n) := by
  let _ := Ideal.Quotient.field P
  obtain rfl | hx := eq_or_ne x 0
  · rw [MulChar.map_zero, map_zero, zero_pow (absNorm_sub_one_div_ne_zero hP)]
  lift x to (𝓞 K ⧸ P)ˣ using hx.isUnit
  rw [powerResidueSymbol_coe_unit hP, mk_coe_rootsOfUnityEquivQuot_symm_apply,
    Units.val_pow_eq_pow_val]

/-- If `x ≠ 0`, then `(x / P)_n` is an `n`-th root of unity. At a prime whose norm is not prime
to `n` the symbol is trivial by convention. -/
theorem powerResidueSymbol_pow_eq_one {x : 𝓞 K ⧸ P} (hx : x ≠ 0) :
    powerResidueSymbol P n x ^ n = 1 := by
  let _ := Ideal.Quotient.field P
  by_cases hP : (absNorm P).Coprime n
  · lift x to (𝓞 K ⧸ P)ˣ using hx.isUnit
    rw [powerResidueSymbol_coe_unit hP, ← Units.val_pow_eq_pow_val,
      (mem_rootsOfUnity _ _).mp (SetLike.coe_mem _), Units.val_one]
  · rw [powerResidueSymbol_of_not_coprime hP, MulChar.one_apply hx.isUnit, one_pow]

/-- **Characterisation of the power residue symbol.** If `N P` is prime to `n` and `x ≠ 0`, then
`(x / P)_n` is the unique `n`-th root of unity of `𝓞 K` congruent to `x ^ ((N P - 1) / n)` modulo
`P`. The equivalence is stated for every `x`: at `x = 0` the symbol is `0` and `x ^ ((N P - 1) / n)`
is `0` modulo `P`, while a root of unity is a unit, so it is neither `0` nor in `P`, and both sides
are false. -/
theorem powerResidueSymbol_eq_iff (hP : (absNorm P).Coprime n) {x : 𝓞 K ⧸ P}
    {μ : 𝓞 K} (hμ : μ ^ n = 1) :
    powerResidueSymbol P n x = μ ↔ Ideal.Quotient.mk P μ = x ^ ((absNorm P - 1) / n) := by
  refine ⟨fun h ↦ h ▸ mk_powerResidueSymbol hP, fun h ↦ ?_⟩
  obtain rfl | hx := eq_or_ne x 0
  · -- Both sides are false: `μ` is a unit, so it is neither `0` nor in the proper ideal `P`.
    let _ := Ideal.Quotient.field P
    have hμu : IsUnit μ := IsUnit.of_pow_eq_one hμ (NeZero.ne n)
    rw [zero_pow (absNorm_sub_one_div_ne_zero hP)] at h
    exact absurd h ((hμu.map (Ideal.Quotient.mk P)).ne_zero)
  exact eq_of_pow_eq_one_of_mk_eq IsPrime.ne_top' hP (powerResidueSymbol_pow_eq_one hx) hμ
    (by rw [mk_powerResidueSymbol hP, h])

/-- **The power residue symbol of a root of unity.** If `N P` is prime to `n` and `ζ` is an
`n`-th root of unity of `𝓞 K`, then `(ζ / P)_n = ζ ^ ((N P - 1) / n)`. -/
theorem powerResidueSymbol_mk_of_pow_eq_one (hP : (absNorm P).Coprime n) {ζ : 𝓞 K}
    (hζ : ζ ^ n = 1) :
    powerResidueSymbol P n (Ideal.Quotient.mk P ζ) = ζ ^ ((absNorm P - 1) / n) := by
  rw [powerResidueSymbol_eq_iff hP (by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]),
    map_pow]

/-- **The criterion for `n`-th powers.** If `N P` is prime to `n`, an element `x ≠ 0` of the residue
field is an `n`-th power exactly when `(x / P)_n = 1`. -/
theorem powerResidueSymbol_eq_one_iff (hP : (absNorm P).Coprime n) {x : 𝓞 K ⧸ P} (hx : x ≠ 0) :
    powerResidueSymbol P n x = 1 ↔ ∃ y, y ^ n = x := by
  let _ := Ideal.Quotient.field P
  have hN : Nat.card (𝓞 K ⧸ P)ˣ = absNorm P - 1 := by
    rw [Nat.card_units, absNorm_eq_natCard]
  lift x to (𝓞 K ⧸ P)ˣ using hx.isUnit
  rw [powerResidueSymbol_eq_iff hP (one_pow n), map_one, eq_comm, ← Units.val_pow_eq_pow_val,
    Units.val_eq_one]
  have h := IsCyclic.mem_range_powMonoidHom_iff (G := (𝓞 K ⧸ P)ˣ) n (x := x)
  rw [hN, Nat.gcd_eq_right (dvd_absNorm_sub_one hP)] at h
  rw [← h]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, by simp [← hy]⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact x.ne_zero (by rw [← hy, zero_pow (NeZero.ne n)])
  exact ⟨Units.mk0 y hy0, Units.ext (by simpa using hy)⟩

/-- **Compatibility with divisors of `n`.** If `d ∣ n` and `N P` is prime to `n / d`, then
`((x / P)_n) ^ (n / d) = (x / P)_d`. -/
theorem powerResidueSymbol_pow_div {d : ℕ} [NeZero d] (h : (absNorm P).Coprime (n / d))
    [HasEnoughRootsOfUnity (𝓞 K) d] (hd : d ∣ n) (x : 𝓞 K ⧸ P) :
    powerResidueSymbol P n x ^ (n / d) = powerResidueSymbol P d x := by
  have hnd := (Nat.div_ne_zero_iff_of_dvd hd).mpr ⟨NeZero.ne n, NeZero.ne d⟩
  by_cases hPd : (absNorm P).Coprime d
  · have hP : (absNorm P).Coprime n := by
      simpa only [Nat.div_mul_cancel hd] using h.mul_right hPd
    obtain rfl | hx := eq_or_ne x 0
    · rw [MulChar.map_zero, MulChar.map_zero, zero_pow hnd]
    refine ((powerResidueSymbol_eq_iff hPd ?_).mpr ?_).symm
    · rw [← pow_mul, Nat.div_mul_cancel hd, powerResidueSymbol_pow_eq_one hx]
    · rw [map_pow, mk_powerResidueSymbol hP, ← pow_mul,
        Nat.div_mul_div (dvd_absNorm_sub_one hP) hd]
  · have hPn : ¬(absNorm P).Coprime n := fun hn ↦ hPd (hn.coprime_dvd_right hd)
    rw [powerResidueSymbol_of_not_coprime hPn, powerResidueSymbol_of_not_coprime hPd,
      ← MulChar.pow_apply' _ hnd, one_pow]

/-- **The power residue symbol has order `n`** when `N P` is prime to `n`. -/
theorem orderOf_powerResidueSymbol (hP : (absNorm P).Coprime n) :
    orderOf (powerResidueSymbol P n) = n := by
  let _ := Ideal.Quotient.field P
  have hdvd := dvd_absNorm_sub_one hP
  have hN := absNorm_sub_one_ne_zero P
  -- The symbol takes a primitive `n`-th root of unity as value at a primitive `(N P - 1)`-st root
  -- of unity `g` of the residue field.
  obtain ⟨g, hg⟩ := TauCeti.exists_isPrimitiveRoot_of_dvd_natCard_sub_one (F := 𝓞 K ⧸ P)
    (d := absNorm P - 1) (by rw [absNorm_eq_natCard])
  lift g to (𝓞 K ⧸ P)ˣ using hg.isUnit hN
  rw [IsPrimitiveRoot.coe_units_iff] at hg
  have hξ : IsPrimitiveRoot (powerResidueSymbol P n g) n := by
    have h := hg.pow_of_dvd (absNorm_sub_one_div_ne_zero hP) (Nat.div_dvd_of_dvd hdvd)
    rw [Nat.div_div_self hdvd hN] at h
    rw [powerResidueSymbol_coe_unit hP, IsPrimitiveRoot.coe_units_iff,
      IsPrimitiveRoot.coe_submonoidClass_iff]
    refine IsPrimitiveRoot.map_of_injective ?_ (rootsOfUnityEquivQuot P n hP).symm.injective
    rwa [← IsPrimitiveRoot.coe_submonoidClass_iff]
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) (hξ.dvd_of_pow_eq_one _ ?_)
  · ext u
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe,
      powerResidueSymbol_pow_eq_one u.ne_zero]
  · rw [← MulChar.pow_apply_coe, pow_orderOf_eq_one, MulChar.one_apply_coe]

/-- **Every `n`-th root of unity is a value of the power residue symbol** when `N P` is prime to
`n`. -/
theorem exists_powerResidueSymbol_eq (hP : (absNorm P).Coprime n) {ζ : 𝓞 K} (hζ : ζ ^ n = 1) :
    ∃ x : 𝓞 K ⧸ P, powerResidueSymbol P n x = ζ := by
  let _ := Ideal.Quotient.field P
  have hle : (powerResidueSymbol P n).toUnitHom.range ≤ rootsOfUnity n (𝓞 K) := by
    rintro _ ⟨u, rfl⟩
    rw [mem_rootsOfUnity', MulChar.coe_toUnitHom, powerResidueSymbol_pow_eq_one u.ne_zero]
  -- the image has order `n`, so it consists of all `n`-th roots of unity
  have heq := Subgroup.eq_of_le_of_card_ge hle <| by
    rw [MulChar.natCard_range_toUnitHom_of_isDomain, orderOf_powerResidueSymbol hP,
      HasEnoughRootsOfUnity.natCard_rootsOfUnity]
  obtain ⟨u, hu⟩ := heq.ge (rootsOfUnity.mkOfPowEq ζ hζ).property
  exact ⟨u, by rw [← MulChar.coe_toUnitHom, hu, rootsOfUnity.coe_mkOfPowEq]⟩

/-- The first power residue symbol is the trivial character. -/
@[simp]
theorem powerResidueSymbol_one : powerResidueSymbol P 1 = 1 :=
  orderOf_eq_one_iff.mp (orderOf_powerResidueSymbol (Nat.coprime_one_right _))

/-- The `q`-th power of the power residue symbol of `P` is itself when `q` is positive and `n`
divides `q - 1`. No condition on `N P` is needed, as the symbol is trivial when `N P` is not prime
to `n`. -/
theorem powerResidueSymbol_pow_eq_self {q : ℕ} (hnq : n ∣ q - 1) (hq : 0 < q) :
    powerResidueSymbol P n ^ q = powerResidueSymbol P n := by
  by_cases hP : (absNorm P).Coprime n
  · have h0 : powerResidueSymbol P n ^ n = 1 := by
      simpa [orderOf_powerResidueSymbol hP] using pow_orderOf_eq_one (powerResidueSymbol P n)
    simpa only [pow_one] using (pow_eq_pow_of_modEq ((Nat.modEq_iff_dvd' hq).2 hnq) h0).symm
  · rw [powerResidueSymbol_of_not_coprime hP, one_pow]

/-- **Rational integers at a prime of large residue degree.** Let `q` be a rational prime in `P`
with `n (q - 1) ∣ N P - 1`. Then `(m / P)_n = 1` for every integer `m` prime to `q`, since
`m ^ (q - 1) ≡ 1 (mod q)`. For instance, this applies with `n = 4` at a rational prime
`q ≡ 3 (mod 4)` of norm `N P = q²` in `ℤ[i]`. -/
theorem powerResidueSymbol_intCast_eq_one {q : ℕ} (hq : q.Prime)
    (hqP : (q : 𝓞 K) ∈ P) (hdvd : n * (q - 1) ∣ absNorm P - 1) {m : ℤ} (hm : IsCoprime m q) :
    powerResidueSymbol P n (m : 𝓞 K ⧸ P) = 1 := by
  let _ := Ideal.Quotient.field P
  -- Fermat's little theorem `q ∣ m ^ (q - 1) - 1`, read modulo `P ∋ q`.
  obtain ⟨t, ht⟩ := (Int.ModEq.pow_card_sub_one_eq_one hq hm).symm.dvd
  have hq0 : (q : 𝓞 K ⧸ P) = 0 := by
    rw [← map_natCast (Quotient.mk P)]
    exact Quotient.eq_zero_iff_mem.mpr hqP
  have hpow : (m : 𝓞 K ⧸ P) ^ (q - 1) = 1 := by
    have h := congrArg (Int.cast : ℤ → 𝓞 K ⧸ P) ht
    rwa [Int.cast_mul, Int.cast_natCast, hq0, zero_mul, Int.cast_sub, Int.cast_pow, Int.cast_one,
      sub_eq_zero] at h
  have hm0 : (m : 𝓞 K ⧸ P) ≠ 0 := by
    rintro h
    rw [h, zero_pow (Nat.sub_ne_zero_of_lt hq.one_lt)] at hpow
    exact zero_ne_one hpow
  by_cases hP : (absNorm P).Coprime n
  · obtain ⟨k, hk⟩ := hdvd
    rw [powerResidueSymbol_eq_iff hP (one_pow n), map_one, hk, mul_assoc,
      Nat.mul_div_cancel_left _ (NeZero.pos n), pow_mul, hpow, one_pow]
  · rw [powerResidueSymbol_of_not_coprime hP, MulChar.one_apply hm0.isUnit]

variable {L : Type*} [Field L] [NumberField L] [HasEnoughRootsOfUnity (𝓞 L) n]

/-- **Galois equivariance of the power residue symbol.** A ring isomorphism `σ : 𝓞 K ≃+* 𝓞 L`
carries the symbol at `P` to the symbol at `σ P`: `σ ((α / P)_n) = (σ α / σ P)_n`. Taking `L = K`,
this applies to every ring automorphism of `𝓞 K`, the restrictions of the automorphisms of `K`.
No coprimality is assumed: since `N (σ P) = N P`, if `N P` is not prime to `n` then both
symbols are the trivial character. -/
theorem map_powerResidueSymbol (P : Ideal (𝓞 K)) [P.IsMaximal] (σ : 𝓞 K ≃+* 𝓞 L) (α : 𝓞 K) :
    σ (powerResidueSymbol P n (Quotient.mk P α)) =
      powerResidueSymbol (P.map (σ : 𝓞 K →+* 𝓞 L)) n
        (Quotient.mk (P.map (σ : 𝓞 K →+* 𝓞 L)) (σ α)) := by
  -- Transport the residue class of `α` along the induced isomorphism of residue fields.
  let τ := quotientEquiv P (P.map (σ : 𝓞 K →+* 𝓞 L)) σ rfl
  rw [← quotientEquiv_mk P (P.map (σ : 𝓞 K →+* 𝓞 L)) σ rfl]
  generalize Quotient.mk P α = x
  have hN : absNorm (P.map (σ : 𝓞 K →+* 𝓞 L)) = absNorm P := absNorm_map_of_ringEquiv σ P
  by_cases hP : (absNorm P).Coprime n
  · obtain rfl | hx := eq_or_ne x 0
    · rw [MulChar.map_zero, map_zero, map_zero, MulChar.map_zero]
    -- `σ ((x / P)_n)` is an `n`-th root of unity congruent to `τ x ^ ((N P - 1) / n)`.
    refine ((powerResidueSymbol_eq_iff (hN ▸ hP) ?_).mpr ?_).symm
    · rw [← map_pow, powerResidueSymbol_pow_eq_one hx, map_one]
    · rw [← quotientEquiv_mk P (P.map (σ : 𝓞 K →+* 𝓞 L)) σ rfl, mk_powerResidueSymbol hP,
        map_pow, hN]
  · rw [powerResidueSymbol_of_not_coprime hP, powerResidueSymbol_of_not_coprime (hN ▸ hP),
      MulChar.map_one_apply σ τ]

/-- If an automorphism `σ` of `𝓞 K` raises the `n`-th root of unity `ζ` to the power `k`, then
both sides of `map_powerResidueSymbol` at `ζ`, computed directly, are `ζ ^ (k (N P - 1) / n)`,
because `N (σ P) = N P`. -/
example (σ : 𝓞 K ≃+* 𝓞 K) (hP : (absNorm P).Coprime n) {ζ : 𝓞 K} (hζ : ζ ^ n = 1) {k : ℕ}
    (hσ : σ ζ = ζ ^ k) :
    σ (powerResidueSymbol P n (Quotient.mk P ζ)) = ζ ^ (k * ((absNorm P - 1) / n)) ∧
      powerResidueSymbol (P.map (σ : 𝓞 K →+* 𝓞 K)) n
          (Quotient.mk (P.map (σ : 𝓞 K →+* 𝓞 K)) (σ ζ)) =
        ζ ^ (k * ((absNorm P - 1) / n)) := by
  have hζk : (ζ ^ k) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  refine ⟨by rw [powerResidueSymbol_mk_of_pow_eq_one hP hζ, map_pow, hσ, ← pow_mul], ?_⟩
  rw [hσ, powerResidueSymbol_mk_of_pow_eq_one (by rwa [absNorm_map_of_ringEquiv]) hζk,
    absNorm_map_of_ringEquiv, ← pow_mul]

section Extension

variable {L : Type*} [Field L] [NumberField L] [Algebra K L]

/-- **The power residue symbol through a multiplicative lift at a prime above.** Let `𝔓` be a
maximal ideal of `𝓞 L` over `P`, and let `ω` be a multiplicative
character of `𝓞 K ⧸ P` with values in `𝓞 L` lifting the residue map `𝓞 K ⧸ P → 𝓞 L ⧸ 𝔓`, such
as the Teichmüller character (`Ideal.exists_mulChar_mk_eq`). If `N P` is prime to `n`, then the
`n`-th power residue symbol at `P`, read in `𝓞 L`, is `ω ^ ((N P - 1) / n)`. -/
theorem powerResidueSymbol_ringHomComp_eq_pow (P : Ideal (𝓞 K)) [P.IsMaximal]
    (𝔓 : Ideal (𝓞 L)) [𝔓.IsMaximal] [𝔓.LiesOver P] (hP : (absNorm P).Coprime n)
    {ω : MulChar (𝓞 K ⧸ P) (𝓞 L)}
    (hω : ∀ x, Ideal.Quotient.mk 𝔓 (ω x) = algebraMap (𝓞 K ⧸ P) (𝓞 L ⧸ 𝔓) x) :
    (powerResidueSymbol P n).ringHomComp (algebraMap (𝓞 K) (𝓞 L)) = ω ^ ((absNorm P - 1) / n) := by
  let _ := Ideal.Quotient.field P
  refine MulChar.ext fun u ↦ ?_
  have hk : (absNorm P - 1) / n * n = absNorm P - 1 := Nat.div_mul_cancel (dvd_absNorm_sub_one hP)
  -- Both sides are `n`-th roots of unity of `𝓞 L` congruent to `u ^ ((N P - 1) / n)` modulo `𝔓`.
  have h𝔓 : (absNorm 𝔓).Coprime n := absNorm_pow_inertiaDeg P 𝔓 ▸ hP.pow_left _
  refine eq_of_pow_eq_one_of_mk_eq IsPrime.ne_top' h𝔓 ?_ ?_ ?_
  · rw [MulChar.ringHomComp_apply, ← map_pow, powerResidueSymbol_pow_eq_one u.ne_zero, map_one]
  · rw [MulChar.pow_apply_coe, ← pow_mul, hk, ← map_pow, ← Units.val_pow_eq_pow_val,
      pow_absNorm_sub_one_eq_one, Units.val_one, MulChar.map_one]
  · rw [MulChar.ringHomComp_apply, MulChar.pow_apply_coe, map_pow, hω,
      ← Quotient.algebraMap_mk_of_liesOver (P := 𝔓) (p := P), mk_powerResidueSymbol hP,
      map_pow]

end Extension

end Ideal
