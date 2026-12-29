/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.FieldTheory.Minpoly.Finite

/-!
# The exponent of a finite purely inseparable extension: degree bound and denominators

Let `L / K` be a finite purely inseparable extension in exponential characteristic `p`. If
`[L : K] ≤ p ^ n`, then every `p ^ n`-th power of `L` lies in `K`, and so the exponent of `L / K`
is at most `n`. In particular a purely inseparable extension of degree `p ^ n` is cut out by
`p ^ n`-th powers.

Mathlib's `IsPurelyInseparable.hasExponent_of_finiteDimensional` shows that a finite purely
inseparable extension *has* an exponent, but keeps the bound inside the instance proof. This file
states the bound, in the pointwise form a caller holding a degree uses and as a bound on
`IsPurelyInseparable.exponent`.

When `K` is the fraction field of a ring `A`, the exponent also clears denominators: any `K`-basis
of `L` can be rescaled to one whose `p ^ n`-th powers all come from `A`. This needs only an
exponent, not finite dimensionality.

The exponent of a single element gives subextensions of the smallest possible degree: a purely
inseparable extension `L ≠ K`, finite or not, contains an extension of `K` of degree `p`.

## Main results

* `TauCeti.IsPurelyInseparable.pow_mem_of_finrank_le_pow`: if `[L : K] ≤ p ^ n`, every `p ^ n`-th
  power of `L` lies in `K`.
* `TauCeti.IsPurelyInseparable.exponent_le_of_finrank_le_pow`: if `[L : K] ≤ p ^ n`, the exponent
  of `L / K` is at most `n`.
* `TauCeti.IsPurelyInseparable.exists_prime_finrank_eq_expChar`: if `L ≠ K`, then `p` is prime and
  `L` contains an extension of `K` of degree `p`.
* `TauCeti.IsPurelyInseparable.exists_iterateFrobenius_unitsSMul_eq_algebraMap`: over the
  fraction field of a ring `A`, any basis rescales to one whose `p ^ n`-th powers lie in the image
  of `A`.
-/

public section

namespace TauCeti.IsPurelyInseparable

open _root_.IsPurelyInseparable

/-- **Rescaling a basis so that its `p ^ n`-th powers come from the base ring.** Let `K` be the
fraction field of `A` and `L / K` a purely inseparable extension of exponent at most `n`. Every
`K`-basis `b` of `L` can be rescaled by units `w` of `K` so that the `p ^ n`-th power of each
rescaled vector is the image of an element `g j` of `A`. -/
theorem exists_iterateFrobenius_unitsSMul_eq_algebraMap (A K L : Type*) [CommRing A] [Field K]
    [Algebra A K] [IsFractionRing A K] [Field L] [Algebra K L] [HasExponent K L] (p : ℕ)
    [ExpChar K p] {n : ℕ} (hn : exponent K L ≤ n) {ι : Type*} (b : Module.Basis ι K L) :
    ∃ (w : ι → Kˣ) (g : ι → A), ∀ j,
      iterateFrobenius K L p hn (b.unitsSMul w j) = algebraMap A K (g j) := by
  -- write the `p ^ n`-th power of `b j` as a fraction `a / s` and rescale `b j` by `s`
  choose x hx using fun j ↦
    IsLocalization.surj (nonZeroDivisors A) (iterateFrobenius K L p hn (b j))
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero (pow_pos (expChar_pos K p) n).ne'
  refine ⟨fun j ↦ (IsLocalization.map_units K (x j).2).unit, fun j ↦ (x j).2 ^ k * (x j).1,
    fun j ↦ ?_⟩
  simp only [Module.Basis.unitsSMul_apply, Units.smul_def, IsUnit.unit_spec, Algebra.smul_def,
    map_mul, map_pow, iterateFrobenius_algebraMap]
  rw [hk, ← hx j]
  ring

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [IsPurelyInseparable K L]
  [FiniteDimensional K L] (p : ℕ) [ExpChar K p]

/-- **A purely inseparable extension of degree at most `p ^ n` is cut out by `p ^ n`-th powers**:
every `a ^ p ^ n` lies in the base field. -/
theorem pow_mem_of_finrank_le_pow {n : ℕ} (h : Module.finrank K L ≤ p ^ n) (a : L) :
    a ^ p ^ n ∈ (algebraMap K L).range := by
  -- the minimal polynomial of `a` is `X ^ p ^ e - c` with `e` its exponent, of degree at most
  -- `[L : K] ≤ p ^ n`, so `e ≤ n`
  have he : elemExponent K a ≤ n := by
    rcases ‹ExpChar K p› with _ | ⟨hp⟩
    · simp [elemExponent_eq_zero_of_charZero]
    · exact (Nat.pow_le_pow_iff_right hp.one_lt).1 <|
        minpoly_natDegree_eq' K p a ▸ (minpoly.natDegree_le a).trans h
  rw [← Nat.add_sub_cancel' he, pow_add, pow_mul]
  exact pow_mem (elemExponent_def' K p a) _

/-- **The exponent of a purely inseparable extension of degree at most `p ^ n` is at most `n`.** -/
theorem exponent_le_of_finrank_le_pow {n : ℕ} (h : Module.finrank K L ≤ p ^ n) :
    exponent K L ≤ n :=
  not_lt.1 fun hn ↦ (exponent_min' p hn).elim fun a ha ↦ ha (pow_mem_of_finrank_le_pow K L p h a)

omit [FiniteDimensional K L] in
/-- **A nontrivial purely inseparable extension contains one of degree `p`**, the exponential
characteristic, which is then prime. The extension `L / K` may be infinite; then
`Module.finrank K L = 0`. -/
theorem exists_prime_finrank_eq_expChar (h : Module.finrank K L ≠ 1) :
    ∃ M : IntermediateField K L, (Module.finrank K M).Prime ∧ Module.finrank K M = p := by
  -- For `x ∉ K` of exponent `e + 1`, the element `x ^ p ^ e` has exponent `1`, so it generates an
  -- extension of degree `p`.
  obtain ⟨x, hx⟩ : ∃ x : L, x ∉ (algebraMap K L).range := by
    by_contra! hx
    exact h (Algebra.finrank_eq_one_iff_bijective_algebraMap.2 ⟨(algebraMap K L).injective, hx⟩)
  obtain ⟨e, he⟩ : ∃ e, elemExponent K x = e + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 ↦
    hx (by simpa [h0] using elemExponent_def' K p x)
  have hz : x ^ p ^ e ∉ (algebraMap K L).range := elemExponent_min' K p (by omega)
  have hz1 : elemExponent K (x ^ p ^ e) = 1 := by
    refine le_antisymm (elemExponent_le_of_pow_mem' p ?_) (Nat.one_le_iff_ne_zero.2 fun h0 ↦
      hz (by simpa [h0] using elemExponent_def' K p (x ^ p ^ e)))
    rw [← pow_mul, ← pow_add, ← he]
    exact elemExponent_def' K p x
  have hM : Module.finrank K (IntermediateField.adjoin K {x ^ p ^ e}) = p := by
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _),
      minpoly_natDegree_eq' K p, hz1, pow_one]
  -- If `p = 1`, then `x` is equal to its power `x ^ p ^ (e + 1) ∈ K`.
  have hp : p.Prime := (expChar_is_prime_or_one K p).resolve_right fun hp ↦
    hx (by simpa [hp] using elemExponent_def' K p x)
  exact ⟨_, hM.symm ▸ hp, hM⟩

end TauCeti.IsPurelyInseparable

end
