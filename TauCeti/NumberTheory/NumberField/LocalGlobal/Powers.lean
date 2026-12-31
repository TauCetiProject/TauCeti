/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Units.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import TauCeti.NumberTheory.Cyclotomic.Exceptional
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import TauCeti.Algebra.Group.PowMonoidHom
import TauCeti.NumberTheory.Chebotarev.Density.LocalPowers
import TauCeti.NumberTheory.Cyclotomic.PowerDescent
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Local and global `n`-th powers in a number field

Let `K` be a number field and `n ≥ 1`. This file compares the elements of `Kˣ` that are `n`-th
powers in `K_vˣ` for all finite places `v` outside a finite set with the `n`-th powers in `Kˣ`.

1. If `μ_n ⊆ K`, the two groups agree. This follows from the case of a prime exponent, one prime
   factor of `n` at a time: the local roots of unity that appear are powers of elements of
   `μ_n ⊆ K`.
2. For a general number field `K` with `w` roots of unity, let `x ∈ Kˣ` be an `n`-th power at all
   finite places outside a finite set. By step 1 it is an `n`-th power in `K(μ_n)`, and
   `TauCeti.exists_pow_eq_pow_of_isCyclotomicExtension` shows that `x ^ w` is an `n`-th power in
   `Kˣ`. The exponent `w` does not depend on `n`.

The exponent `w` cannot be dropped, even if no place is excluded. By a theorem of Wang, `16` is an
eighth power in every completion of `K = ℚ(√7)`, but not in `K`. Here `w = 2` and `16 ^ 2 = 2 ^ 8`.
Over `ℚ`, the number `16` is an eighth power in `ℚ_p` for every odd `p`, but not in `ℚ_2`.

## Main results

* `NumberField.eq_one_of_forall_mem_range_powMonoidHom_zero`: for `n = 0` only `1` qualifies.
* `NumberField.mem_range_powMonoidHom_of_isPrimitiveRoot`: if `μ_n ⊆ K`, an element of `Kˣ` that is
  an `n`-th power in the completions at all finite places outside a finite set is an `n`-th power.
* `NumberField.map_mem_range_powMonoidHom`: if `L / K` is an extension of number fields and
  `8 ∤ n` or `L` is not exceptional, the image in `Lˣ` of such an element of `Kˣ` is an `n`-th
  power. `NumberField.map_mem_range_powMonoidHom_of_isPrimitiveRoot` is the case `μ_n ⊆ L`.
* `NumberField.pow_torsionOrder_mem_range_powMonoidHom`: if `x ∈ Kˣ` is an `n`-th power in the
  completions at all finite places outside a finite set, then `x ^ w` is an `n`-th power in `Kˣ`.

## References

* E. Artin and J. Tate, *Class field theory*, Chapter X, §1.
* S. Patrikis, *Variations on a theorem of Tate*, Mem. Amer. Math. Soc. 258 (2019), Lemma 2.3.6.
-/

public section

open IsDedekindDomain
open scoped NumberField AdicCompletionExtension

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- **Local `0`-th powers.** A `0`-th power in `K_vˣ` is `1`, so an element of `Kˣ` that is a `0`-th
power in `K_vˣ` for every finite place `v` outside a finite set `S` is `1`: there is a finite place
outside `S`. -/
theorem eq_one_of_forall_mem_range_powMonoidHom_zero {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : S.Finite) {x : Kˣ}
    (hx : ∀ v ∉ S,
      Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom x ∈
        (powMonoidHom 0 : (v.adicCompletion K)ˣ →* (v.adicCompletion K)ˣ).range) :
    x = 1 := by
  obtain ⟨v, hv⟩ := hS.infinite_compl.nonempty
  obtain ⟨c, hc⟩ := hx v hv
  refine Units.ext <| (algebraMap K (v.adicCompletion K)).injective ?_
  simpa using (congrArg Units.val hc).symm

/-- **Local `n`-th powers are global if `μ_n ⊆ K`.** Let `K` be a number field that contains a
primitive `n`-th root of unity, and let `S` be a finite set of finite places. If `x ∈ Kˣ` is an
`n`-th power in `K_vˣ` for every finite place `v ∉ S`, then `x` is an `n`-th power in `Kˣ`. -/
theorem mem_range_powMonoidHom_of_isPrimitiveRoot {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) {x : Kˣ}
    (hx : ∀ v ∉ S,
      Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom x ∈
        (powMonoidHom n : (v.adicCompletion K)ˣ →* (v.adicCompletion K)ˣ).range) :
    x ∈ (powMonoidHom n : Kˣ →* Kˣ).range := by
  suffices h : ∀ m, m ∣ n → x ∈ (powMonoidHom m : Kˣ →* Kˣ).range from h n dvd_rfl
  intro m
  induction m using induction_on_primes with
  | zero => exact fun h ↦ absurd (zero_dvd_iff.1 h) (NeZero.ne n)
  | one => exact fun _ ↦ ⟨x, pow_one x⟩
  | prime_mul p m hp ih =>
    rintro ⟨k, hn⟩
    obtain ⟨y, hy⟩ := ih ⟨p * k, by rw [hn]; ring⟩
    have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact NeZero.ne n (by simp [hn]))
    by_contra hxp
    -- `y` is not a `p`-th power, so it is not a local `p`-th power at some place `v ∉ S`
    have hyp : y ∉ (powMonoidHom p : Kˣ →* Kˣ).range := by
      rintro ⟨z, rfl⟩
      exact hxp ⟨z, by rw [← hy]; exact pow_mul z p m⟩
    obtain ⟨v, hvS, -, hv⟩ :=
      Chebotarev.exists_notMem_range_powMonoidHom_adicCompletion_of_notMem_range_powMonoidHom
        hp hS hyp
    obtain ⟨c, hc⟩ := hx v hvS
    have hc' : (c : v.adicCompletion K) ^ n = algebraMap K _ (y : K) ^ m := by
      rw [← hy] at hc
      simpa using congrArg Units.val hc
    have hck : (c : v.adicCompletion K) ^ k ≠ 0 := pow_ne_zero _ c.ne_zero
    -- `y` differs from a local `p`-th power by an `m`-th root of unity
    have hη : (algebraMap K _ (y : K) / ((c : v.adicCompletion K) ^ k) ^ p) ^ m = 1 := by
      have h : (((c : v.adicCompletion K) ^ k) ^ p) ^ m = (c : v.adicCompletion K) ^ n := by
        rw [hn]
        ring
      rw [div_pow, ← hc', h, div_self (pow_ne_zero _ c.ne_zero)]
    -- which is a `p`-th power, because `K` contains the `p * m`-th roots of unity
    have hξ : IsPrimitiveRoot (algebraMap K (v.adicCompletion K) ζ ^ k) (p * m) :=
      (hζ.map_of_injective (algebraMap K (v.adicCompletion K)).injective).pow (NeZero.pos n)
        (by rw [hn, mul_comm])
    have : NeZero (p * m) := ⟨mul_ne_zero hp.ne_zero hm.ne'⟩
    obtain ⟨i, -, hi⟩ := hξ.eq_pow_of_pow_eq_one
      (ξ := algebraMap K _ (y : K) / ((c : v.adicCompletion K) ^ k) ^ p)
      (by rw [mul_comm p m, pow_mul, hη, one_pow])
    obtain ⟨j, rfl⟩ : p ∣ i := Nat.dvd_of_mul_dvd_mul_right hm
      (hξ.dvd_of_pow_eq_one _ (by rw [pow_mul, hi, hη]))
    have hξ0 := hξ.ne_zero (NeZero.ne (p * m))
    refine hv ⟨Units.mk0 _ hξ0 ^ j * c ^ k, Units.ext ?_⟩
    have h := (eq_div_iff (pow_ne_zero p hck)).1 hi
    simpa [mul_pow, ← pow_mul, mul_comm j p] using h

/-- **Local `n`-th powers become global in a non-exceptional extension.** Let `L / K` be an
extension of number fields, and let `S` be a finite set of finite places of `K`. Suppose that
`8 ∤ n` or that `L` is not exceptional, for instance because `-1` is a square in `L`. If `x ∈ Kˣ`
is an `n`-th power in `K_vˣ` for every finite place `v ∉ S`, then the image of `x` is an `n`-th
power in `Lˣ`.

Some condition is needed: `16` is an eighth power in `ℚ_p` for every odd prime `p`, but not in
`ℚ`, while it is an eighth power in `ℚ(i)`, where `16 = (1 + i) ^ 8`. -/
theorem map_mem_range_powMonoidHom {L : Type*} [Field L] [NumberField L] [Algebra K L] {n : ℕ}
    (h : ¬ 8 ∣ n ∨ ¬ TauCeti.IsExceptional L) {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : S.Finite) {x : Kˣ}
    (hx : ∀ v ∉ S,
      Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom x ∈
        (powMonoidHom n : (v.adicCompletion K)ˣ →* (v.adicCompletion K)ˣ).range) :
    Units.map (algebraMap K L).toMonoidHom x ∈ (powMonoidHom n : Lˣ →* Lˣ).range := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [eq_one_of_forall_mem_range_powMonoidHom_zero hS hx, map_one]
    exact one_mem _
  rw [← QuotientGroup.eq_one_iff, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
  -- `x` is an `n`-th power in the completions of `L` outside the places above `S`
  refine Chebotarev.exists_pow_eq_of_forall_adicCompletion hn h
    (HeightOneSpectrum.primesAbove_finite (𝓞 K) (𝓞 L) hS) fun w hw _ ↦ ?_
  let v : HeightOneSpectrum (𝓞 K) := w.under (𝓞 K)
  have : w.asIdeal.LiesOver v.asIdeal := Ideal.over_under w.asIdeal
  obtain ⟨c, hc⟩ := hx v fun h ↦ hw ((HeightOneSpectrum.mem_primesAbove_iff ..).2 h)
  have hc' : (c : v.adicCompletion K) ^ n = algebraMap K (v.adicCompletion K) (x : K) := by
    simpa using congrArg Units.val hc
  refine ⟨algebraMap (v.adicCompletion K) (w.adicCompletion L) c, ?_⟩
  rw [← map_pow, hc', ← IsScalarTower.algebraMap_apply K (v.adicCompletion K),
    IsScalarTower.algebraMap_apply K L, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass]

/-- **Local `n`-th powers become global over a field containing `μ_n`.** Let `L / K` be an
extension of number fields such that `L` contains a primitive `n`-th root of unity, and let `S` be a
finite set of finite places of `K`. If `x ∈ Kˣ` is an `n`-th power in `K_vˣ` for every finite place
`v ∉ S`, then the image of `x` is an `n`-th power in `Lˣ`. This is the case of
`map_mem_range_powMonoidHom` where `L` is not exceptional when `8 ∣ n`, as `-1` is a square in `L`
then. -/
theorem map_mem_range_powMonoidHom_of_isPrimitiveRoot {L : Type*} [Field L] [NumberField L]
    [Algebra K L] {n : ℕ} {ζ : L} (hζ : IsPrimitiveRoot ζ n)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) {x : Kˣ}
    (hx : ∀ v ∉ S,
      Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom x ∈
        (powMonoidHom n : (v.adicCompletion K)ˣ →* (v.adicCompletion K)ˣ).range) :
    Units.map (algebraMap K L).toMonoidHom x ∈ (powMonoidHom n : Lˣ →* Lˣ).range := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [eq_one_of_forall_mem_range_powMonoidHom_zero hS hx, map_one]
    exact one_mem _
  refine map_mem_range_powMonoidHom (or_iff_not_imp_left.2 fun h8 ↦ ?_) hS hx
  -- If `8 ∣ n`, then `ζ ^ (n / 4)` is a square root of `-1` in `L`.
  obtain ⟨d, rfl⟩ := (by norm_num : 4 ∣ 8).trans (not_not.1 h8)
  have h4 : IsPrimitiveRoot (ζ ^ d) 4 := hζ.pow (Nat.pos_of_ne_zero hn) (mul_comm 4 d)
  exact TauCeti.IsExceptional.not_of_sqrt_neg_one_mem ⟨ζ ^ d, by rw [← sq, h4.sq_eq_neg_one]⟩

/-- **Everywhere local `n`-th powers of a number field.** Let `w` be the number of roots of unity
of `K`, and let `S` be a finite set of finite places. If `x ∈ Kˣ` is an `n`-th power in `K_vˣ` for
every finite place `v ∉ S`, then `x ^ w` is an `n`-th power in `Kˣ`. -/
theorem pow_torsionOrder_mem_range_powMonoidHom {n : ℕ}
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) {x : Kˣ}
    (hx : ∀ v ∉ S,
      Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom x ∈
        (powMonoidHom n : (v.adicCompletion K)ˣ →* (v.adicCompletion K)ˣ).range) :
    x ^ NumberField.Units.torsionOrder K ∈ (powMonoidHom n : Kˣ →* Kˣ).range := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [eq_one_of_forall_mem_range_powMonoidHom_zero hS hx, one_pow]
    exact one_mem _
  have : NeZero n := ⟨hn⟩
  let L := CyclotomicField n K
  have : NumberField L := IsCyclotomicExtension.numberField {n} K L
  obtain ⟨y, hy⟩ := map_mem_range_powMonoidHom_of_isPrimitiveRoot
    (IsCyclotomicExtension.zeta_spec n K L) hS hx
  obtain ⟨d, hd, ⟨ζ, hζ⟩, z, hz⟩ := TauCeti.exists_pow_eq_pow_of_isCyclotomicExtension
    (n := n) (L := L) (x := (x : K)) (y := (y : L)) (by simpa using congrArg Units.val hy)
  have : NeZero d := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) hd⟩
  obtain ⟨k, hk⟩ := NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot hζ
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne n)] at hz
    exact pow_ne_zero d x.ne_zero hz.symm
  refine ⟨Units.mk0 z hz0 ^ k, Units.ext ?_⟩
  rw [powMonoidHom_apply, hk, pow_right_comm, pow_mul]
  simp [hz]

end NumberField
