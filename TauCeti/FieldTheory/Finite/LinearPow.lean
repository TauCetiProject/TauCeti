/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Factorization.Basic
import TauCeti.FieldTheory.Finite.Card
import TauCeti.FieldTheory.Finite.Frobenius

/-!
# Power maps that are linear over a finite field

Let `K` be a finite field with `q` elements and `A` a commutative `K`-algebra. For every `j` the
map `a ↦ a ^ q ^ j` on `A` is `K`-linear, being an iterate of the Frobenius
`FiniteField.frobeniusAlgHom K A`. When `A` is an infinite domain these are the only `K`-linear
power maps: if `a ↦ a ^ i` is `K`-linear on `A`, then `i` is a power of `q`.

Additivity alone makes `i` a power `p ^ e` of the characteristic `p`. Write `i = p ^ e * m` with
`p ∤ m`. Since `a ↦ a ^ p ^ e` is additive and injective on a domain, `(a + 1) ^ m = a ^ m + 1`
for every `a`, so the polynomials `(X + 1) ^ m` and `X ^ m + 1` agree on the infinite domain `A`
and are equal. Comparing the coefficients of `X` gives `m = 0` in `A` unless `m = 1`, and `p ∤ m`
excludes the first case. Linearity over `K` then makes every element of `K` a fixed point of
`a ↦ a ^ p ^ e`, so `e` is a multiple of the degree of `K` over its prime field.

Some infinitude is needed: on `A = K = 𝔽₂` the map `a ↦ a ^ 3` is the identity.

## Main results

* `TauCeti.FiniteField.isLinearMap_pow_of_mem_powers`: for `i` a power of `q`, the map
  `a ↦ a ^ i` is `K`-linear on every commutative `K`-algebra.
* `TauCeti.FiniteField.isLinearMap_pow_iff_mem_powers`: on an infinite domain over `K`, the map
  `a ↦ a ^ i` is `K`-linear exactly when `i` is a power of `q`.

## References

Adapted from `New.Variety.mem_powers_card_of_isLinearMap_pow` in
`src/Lib/Shimura/Deformation/TangentCount.lean` of leanprover-community/riemann-hypothesis
(<https://github.com/leanprover-community/riemann-hypothesis>, commit `bc0e48a9c6`, Apache 2.0),
where `A` is algebraically closed.
-/

public section

namespace TauCeti.FiniteField

open Polynomial

variable (K : Type*) {A : Type*} [Field K] [Finite K] [CommSemiring A] [Algebra K A]

/-- For `i` a power of the number of elements of a finite field `K`, the map `a ↦ a ^ i` is
`K`-linear on every commutative `K`-algebra. -/
theorem isLinearMap_pow_of_mem_powers {i : ℕ} (hi : i ∈ Submonoid.powers (Nat.card K)) :
    IsLinearMap K fun a : A ↦ a ^ i := by
  have := Fintype.ofFinite K
  let _ : CommRing A := (algebraMap K A).commSemiringToCommRing
  obtain ⟨j, rfl⟩ := hi
  -- The map is the `j`-th iterate of the Frobenius over `K`.
  have h_eq : (fun a : A ↦ a ^ Nat.card K ^ j) = ⇑(FiniteField.frobeniusAlgHom K A ^ j) :=
    funext fun a ↦ (frobeniusAlgHom_pow_apply K A j a).symm
  rw [h_eq]
  exact (FiniteField.frobeniusAlgHom K A ^ j).toLinearMap.isLinear

/-- On an infinite domain `A` over a finite field `K`, the map `a ↦ a ^ i` is `K`-linear exactly
when `i` is a power of the number of elements of `K`. -/
theorem isLinearMap_pow_iff_mem_powers [IsDomain A] [Infinite A] {i : ℕ} :
    IsLinearMap K (fun a : A ↦ a ^ i) ↔ i ∈ Submonoid.powers (Nat.card K) := by
  refine ⟨fun h ↦ ?_, isLinearMap_pow_of_mem_powers K⟩
  have := Fintype.ofFinite K
  let _ : CommRing A := (algebraMap K A).commSemiringToCommRing
  obtain ⟨p, _, n, hp, hK⟩ := FiniteField.card' K
  have : Fact p.Prime := ⟨hp⟩
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  -- `0 ^ 0 = 1`, so `i ≠ 0`; write `i = p ^ e * m` with `p ∤ m`.
  have hi : i ≠ 0 := by
    rintro rfl
    simpa using h.map_zero
  obtain ⟨e, m, hpm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hi p hp.ne_one
  -- Since `a ↦ a ^ p ^ e` is additive and injective, `a ↦ a ^ m` is additive at `(a, 1)`.
  have h_add (a : A) : (a + 1) ^ m = a ^ m + 1 := by
    apply iterateFrobenius_inj A p e
    simp only [iterateFrobenius_def, add_pow_char_pow, one_pow, ← pow_mul, mul_comm m]
    simpa using h.map_add a 1
  -- So `(X + 1) ^ m = X ^ m + 1` as polynomials, and the coefficients of `X` give `m = 1`.
  have h_poly : ((X + 1) ^ m : A[X]) = X ^ m + 1 := Polynomial.funext fun a ↦ by simp [h_add]
  have hm : m = 1 := by
    by_contra hm
    have h_coeff : (m : A) = 0 := by
      simpa [coeff_X_add_one_pow, coeff_X_pow, coeff_one, Ne.symm hm] using
        congrArg (fun f : A[X] ↦ f.coeff 1) h_poly
    exact hpm ((CharP.cast_eq_zero_iff A p m).mp h_coeff)
  subst hm
  -- Linearity over `K` makes `p ^ e` fix every element of `K`, so `n ∣ e`.
  have h_fix (c : K) : c ^ p ^ e = c := by
    apply (algebraMap K A).injective
    simpa [Algebra.smul_def] using h.map_smul c 1
  have hK' : Nat.card K = p ^ (n : ℕ) := by rw [Nat.card_eq_fintype_card, hK]
  obtain ⟨d, rfl⟩ := (forall_pow_pow_eq_self_iff_dvd hp.one_lt hK').mp h_fix
  exact ⟨d, by rw [hK', mul_one, pow_mul]⟩

end TauCeti.FiniteField
