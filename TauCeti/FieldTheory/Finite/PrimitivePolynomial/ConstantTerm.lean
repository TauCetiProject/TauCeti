/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Finite.PrimitivePolynomial.Order
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Fintype
import Mathlib.RingTheory.Norm.Basic
import TauCeti.RingTheory.AdjoinRoot.Card
import TauCeti.RingTheory.Finite.Order

/-!
# Primitive polynomials and their constant term

Let `K` be a finite field with `q` elements and `f` a monic polynomial of degree `m` over `K`,
and write `R = (q ^ m - 1) / (q - 1)`. If `f` is irreducible, the class `α` of `X` in the field
`K[X]/(f)` has norm `(-1) ^ m * f(0)`, and over finite fields the norm is the power `α ^ R`; so
`X ^ R` is congruent to the constant `(-1) ^ m * f(0)` modulo `f`.

This gives Lidl and Niederreiter's characterization of primitive polynomials by their constant
term: `f` is primitive exactly when `(-1) ^ m * f(0)` has multiplicative order `q - 1` in `K` and
`R` is the least positive exponent `r` for which `X ^ r` is congruent to a constant modulo `f`.
Both directions compute the order of `f` from that least exponent with
`Polynomial.order_eq_orderOf_mul_sInf` (Lidl and Niederreiter's Lemma 3.17). No irreducibility
is assumed in the converse: the minimality of `R` alone makes the `R * (q - 1) = q ^ m - 1`
units `α ^ i * c`, `0 ≤ i < R`, `c ∈ Kˣ`, pairwise distinct, so every nonzero element of
`K[X]/(f)` is a unit and `f` is irreducible.

## Main results

* `Irreducible.dvd_X_pow_sub_C`: a monic irreducible `f` divides `X ^ R - C ((-1) ^ m * f(0))`.
* `Polynomial.isPrimitivePolynomial_iff_orderOf_coeff_zero`: the characterization of primitive
  polynomials by their constant term.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., 1997, Theorem 3.18, pp. 90–91.
-/

public section

open Polynomial

namespace Irreducible

variable {K : Type*} [Field K] [Finite K] {f : K[X]}

/-- Over a finite field with `q` elements, a monic irreducible polynomial `f` of degree `m`
divides `X ^ ((q ^ m - 1) / (q - 1)) - C ((-1) ^ m * f(0))`: the class of `X` in `K[X]/(f)` has
norm `(-1) ^ m * f(0)`, and the norm of an extension of finite fields is this power. -/
theorem dvd_X_pow_sub_C (hirr : Irreducible f) (hf : f.Monic) :
    f ∣ X ^ ((Nat.card K ^ f.natDegree - 1) / (Nat.card K - 1)) -
      C ((-1) ^ f.natDegree * f.coeff 0) := by
  have := Fact.mk hirr
  have : Module.Finite K (AdjoinRoot f) := hf.finite_adjoinRoot
  have : Finite (AdjoinRoot f) := Module.finite_of_finite K
  have hnorm : Algebra.norm K (AdjoinRoot.root f) = (-1) ^ f.natDegree * f.coeff 0 := by
    have := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (AdjoinRoot.powerBasis hirr.ne_zero)
    rwa [AdjoinRoot.powerBasis_gen, AdjoinRoot.powerBasis_dim,
      AdjoinRoot.minpoly_root hirr.ne_zero, hf.leadingCoeff, inv_one, C_1, mul_one] at this
  rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero,
    ← hnorm, ← AdjoinRoot.algebraMap_eq, FiniteField.algebraMap_norm_eq_pow,
    AdjoinRoot.natCard_eq_pow_natDegree_of_monic hf]

end Irreducible

namespace Polynomial

variable {K : Type*} [Field K] [Finite K] {f : K[X]}

/-- If no positive exponent `k < R` makes `X ^ k` congruent to a constant modulo `f`, with
`R = (q ^ m - 1) / (q - 1)`, `f(0) ≠ 0` and `f` not constant, then the units `α ^ i * c` with
`0 ≤ i < R` and `c ∈ Kˣ` of `K[X]/(f)` are pairwise distinct, so there are at least
`q ^ m - 1` units. -/
private theorem card_pow_sub_one_le_natCard_units (h0 : f.coeff 0 ≠ 0) (hdeg : f.degree ≠ 0)
    (hr : sInf {r : ℕ | 0 < r ∧ ∃ c : K, f ∣ X ^ r - C c} =
      (Nat.card K ^ f.natDegree - 1) / (Nat.card K - 1)) :
    Nat.card K ^ f.natDegree - 1 ≤ Nat.card (AdjoinRoot f)ˣ := by
  set R := (Nat.card K ^ f.natDegree - 1) / (Nat.card K - 1)
  let u := (AdjoinRoot.isUnit_root_of_isUnit_coeff_zero (isUnit_iff_ne_zero.mpr h0)).unit
  let ι : Kˣ →* (AdjoinRoot f)ˣ := Units.map (AdjoinRoot.of f).toMonoidHom
  have hι : Function.Injective ι :=
    Units.map_injective (AdjoinRoot.of.injective_of_degree_ne_zero hdeg)
  -- Two products `u ^ i * ι c`, `u ^ j * ι d` with `i ≤ j < R` agree only if `i = j`, `c = d`.
  have key (i j : ℕ) (hij : i ≤ j) (hj : j < R) (c d : Kˣ) (h : u ^ i * ι c = u ^ j * ι d) :
      i = j ∧ c = d := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [pow_add, mul_assoc, mul_right_inj] at h
    obtain rfl | hk := Nat.eq_zero_or_pos k
    · rw [pow_zero, one_mul] at h
      exact ⟨rfl, hι h⟩
    have hmem : k ∈ {r : ℕ | 0 < r ∧ ∃ c : K, f ∣ X ^ r - C c} := by
      refine ⟨hk, ((c * d⁻¹ : Kˣ) : K), ?_⟩
      rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
        sub_eq_zero]
      have h' : u ^ k = ι (c * d⁻¹) := by rw [map_mul, map_inv, h, mul_inv_cancel_right]
      simpa [u, ι] using congrArg Units.val h'
    have := Nat.sInf_le hmem
    omega
  have hφ : Function.Injective fun p : Fin R × Kˣ ↦ u ^ (p.1 : ℕ) * ι p.2 := by
    rintro ⟨i, c⟩ ⟨j, d⟩ h
    rcases le_total (i : ℕ) j with hij | hji
    · obtain ⟨h1, h2⟩ := key i j hij j.isLt c d h
      exact Prod.ext (Fin.ext h1) h2
    · obtain ⟨h1, h2⟩ := key j i hji i.isLt d c h.symm
      exact Prod.ext (Fin.ext h1.symm) h2.symm
  have : Finite (AdjoinRoot f) :=
    (AdjoinRoot.finite_and_card_le_of_isUnit_coeff_zero (isUnit_iff_ne_zero.mpr h0)).1
  have : Finite (AdjoinRoot f)ˣ := .of_injective _ Units.val_injective
  have hcard := Nat.card_le_card_of_injective _ hφ
  rwa [Nat.card_prod, Nat.card_fin, Nat.card_units, Nat.div_mul_cancel
    (Nat.sub_one_dvd_pow_sub_one _ _)] at hcard

/-- If `R = (q ^ m - 1) / (q - 1)` is the least positive exponent for which `X ^ R` is congruent
to a constant modulo the monic polynomial `f` of degree `m`, with `f(0) ≠ 0`, then `f` is
irreducible: `K[X]/(f)` has `q ^ m` elements and at least `q ^ m - 1` units, so it is a field. -/
private theorem irreducible_of_sInf_eq (hf : f.Monic) (h0 : f.coeff 0 ≠ 0)
    (hr : sInf {r : ℕ | 0 < r ∧ ∃ c : K, f ∣ X ^ r - C c} =
      (Nat.card K ^ f.natDegree - 1) / (Nat.card K - 1)) :
    Irreducible f := by
  -- The order of `f` is a positive exponent with `f ∣ X ^ order - C 1`, so `sInf` is positive
  -- and `f` is not constant.
  have hS : f.order ∈ {r : ℕ | 0 < r ∧ ∃ c : K, f ∣ X ^ r - C c} :=
    ⟨Nat.pos_of_ne_zero (order_eq_zero_iff.not.mpr h0), 1, by
      rw [C_1]; exact dvd_X_pow_order_sub_one f⟩
  have hR := hr ▸ (Nat.sInf_mem ⟨_, hS⟩).1
  have hdeg : f.degree ≠ 0 := by
    intro hd
    simp [natDegree_eq_zero_iff_degree_le_zero.mpr hd.le] at hR
  have := AdjoinRoot.nontrivial f hdeg
  have : Module.Finite K (AdjoinRoot f) := hf.finite_adjoinRoot
  have : Finite (AdjoinRoot f) := Module.finite_of_finite K
  have hcard := card_pow_sub_one_le_natCard_units h0 hdeg hr
  have hlt := natCard_units_lt (AdjoinRoot f)
  have hpos := Nat.one_le_pow f.natDegree _ (Nat.card_pos (α := K))
  rw [AdjoinRoot.natCard_eq_pow_natDegree_of_monic hf] at hlt
  refine AdjoinRoot.isField_iff_irreducible.mp
    (TauCeti.isField_of_natCard_units_add_one_eq_natCard ?_)
  rw [AdjoinRoot.natCard_eq_pow_natDegree_of_monic hf]
  omega

/-- **Primitive polynomials by their constant term** (Lidl and Niederreiter, *Finite Fields*,
Theorem 3.18). Over a finite field with `q` elements, a monic polynomial `f` of degree `m` is
primitive exactly when `(-1) ^ m * f(0)` has multiplicative order `q - 1` and the least positive
exponent `r` for which `X ^ r` is congruent to a constant modulo `f` is `(q ^ m - 1) / (q - 1)`.
Then `X ^ r` is congruent to `(-1) ^ m * f(0)` modulo `f`, by `Irreducible.dvd_X_pow_sub_C`. -/
theorem isPrimitivePolynomial_iff_orderOf_coeff_zero (hf : f.Monic) :
    f.IsPrimitivePolynomial ↔
      orderOf ((-1) ^ f.natDegree * f.coeff 0) = Nat.card K - 1 ∧
        sInf {r : ℕ | 0 < r ∧ ∃ c : K, f ∣ X ^ r - C c} =
          (Nat.card K ^ f.natDegree - 1) / (Nat.card K - 1) := by
  set R := (Nat.card K ^ f.natDegree - 1) / (Nat.card K - 1)
  have hq : 1 < Nat.card K := Finite.one_lt_card
  have hRq : R * (Nat.card K - 1) = Nat.card K ^ f.natDegree - 1 :=
    Nat.div_mul_cancel (Nat.sub_one_dvd_pow_sub_one _ _)
  constructor
  · intro hp
    have hirr := hp.irreducible
    have hdeg : f.degree ≠ 0 := (degree_pos_of_irreducible hirr).ne'
    have hord := ((isPrimitivePolynomial_iff_order_eq.mp hp).2.2).symm
    have hpow : 0 < Nat.card K ^ f.natDegree - 1 := by
      have := Nat.one_lt_pow hirr.natDegree_pos.ne' hq
      omega
    have hdvd := hirr.dvd_X_pow_sub_C hf
    have hR : 0 < R := Nat.pos_of_ne_zero fun h ↦ by rw [h, zero_mul] at hRq; omega
    -- `R ∈ S`, and Lemma 3.17 at the least element `sInf S` of `S` bounds it below by `R`.
    have hRS : R ∈ {r : ℕ | 0 < r ∧ ∃ c : K, f ∣ X ^ r - C c} := ⟨hR, _, hdvd⟩
    obtain ⟨-, c, hc⟩ := Nat.sInf_mem ⟨R, hRS⟩
    have h317 := order_eq_orderOf_mul_sInf hdeg hc
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [orderOf_zero, zero_mul] at h317
      omega
    have hcq : orderOf c ≤ Nat.card K - 1 := by
      have h := orderOf_dvd_natCard (Units.mk0 c hc0)
      rw [Nat.card_units, ← orderOf_units, Units.val_mk0] at h
      exact Nat.le_of_dvd (by omega) h
    have hS : sInf {r : ℕ | 0 < r ∧ ∃ c : K, f ∣ X ^ r - C c} = R := by
      refine le_antisymm (Nat.sInf_le hRS) (Nat.le_of_mul_le_mul_right ?_ (Nat.sub_pos_of_lt hq))
      rw [hRq, hord, h317, mul_comm]
      exact Nat.mul_le_mul_left _ hcq
    have h2 := order_eq_orderOf_mul_sInf hdeg (by rw [hS]; exact hdvd)
    rw [hS] at h2
    refine ⟨Nat.eq_of_mul_eq_mul_right hR ?_, hS⟩
    rw [mul_comm (Nat.card K - 1) R, hRq, hord, h2]
  · rintro ⟨ho, hr⟩
    have h0 : f.coeff 0 ≠ 0 := by
      rintro h
      rw [h, mul_zero, orderOf_zero] at ho
      omega
    have hirr := irreducible_of_sInf_eq hf h0 hr
    have hdeg : f.degree ≠ 0 := (degree_pos_of_irreducible hirr).ne'
    have h317 := order_eq_orderOf_mul_sInf hdeg (by rw [hr]; exact hirr.dvd_X_pow_sub_C hf)
    rw [ho, hr, mul_comm, hRq] at h317
    exact isPrimitivePolynomial_iff_order_eq.mpr ⟨hf, h0, h317⟩

end Polynomial
