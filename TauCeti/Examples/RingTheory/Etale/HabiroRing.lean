/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Etale.HabiroRing

import Mathlib.RingTheory.PowerSeries.WellKnown
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# Checks for the arithmetic Habiro ring

These checks test the re-expansion and the gluing equations of `TauCeti.arithmeticHabiroRing`.

* Translating the geometric series `∑ x ^ j` by `p` over a `p`-adically complete ring gives a series
  with constant coefficient `1 / (1 - p)`. A rule that drops the positive powers of the shift would
  give `1`.
* Over `ℤ` every completed Frobenius is the identity, so the gluing equation is plain re-expansion.
* The variable `q` of the classical Habiro ring gives the family `ζ_m + x` in every order `m`.
* If `i ∈ R` is a square root of `-1` and `3` is not invertible in `R`, as in `R = ℤ[i, 1 / 2]`, the
  constant family `i` does not belong to the arithmetic Habiro ring: at `p = 3` the two sides of the
  gluing equation are `i` and `-i`.
* If `φ i = -i`, as for the Frobenius of `ℤ_3[i]`, the reconstruction of the constant seed `i` has
  the components `i`, `-i`, `i` in the orders `1`, `3`, `9`. The twist changes the component `-i`
  of order `3` back to `i`.
* If `p` is invertible in `R`, the local Habiro ring of the `p`-adic completion of `R` is zero.
* If `2` is invertible in `R ≠ 0`, the family with component `1` in the odd orders and `0` in the
  even orders is an idempotent of the arithmetic Habiro ring other than `0` and `1`. For
  `R = ℤ[1 / 2]` it is therefore the Taylor family of a nontrivial idempotent of the completion of
  `R[q]`, while the completion of `ℤ[q]` is a domain, and so is its localization away from `2`.
* The family over `ℤ` with component `1` in order `1` and `0` elsewhere is not glued: it fails the
  equation of the edge `1 → 2`.
-/

public section

open Ideal Polynomial

namespace TauCeti.Examples.HabiroRing

open DeltaRing

/-- Translating the geometric series by `p`: the constant coefficient is inverse to `1 - p`. -/
example (p : ℕ) {B : Type*} [CommRing B] [IsAdicComplete (span {(p : B)}) B] :
    (1 - p) * PowerSeries.constantCoeff (PowerSeries.adicTaylorAlgHom (span {(p : B)})
      (le_radical (mem_span_singleton_self _)) (PowerSeries.mk 1)) = 1 := by
  have h := congr(PowerSeries.constantCoeff (PowerSeries.adicTaylorAlgHom (span {(p : B)})
    (le_radical (mem_span_singleton_self _))
    $(PowerSeries.mk_one_mul_one_sub_eq_one B)))
  simp only [map_mul, map_sub, map_one, PowerSeries.adicTaylorAlgHom_X, map_add,
    PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C, zero_add] at h
  rwa [mul_comm]

/-- Over `ℤ` the gluing equations are plain re-expansion. -/
example {f : TaylorProduct ℤ} :
    f ∈ arithmeticHabiroRing ℤ ↔ ∀ (p : ℕ) [Fact p.Prime] ⦃m n : ℕ+⦄ (h : (n : ℕ) = p * m),
      cyclotomicReexpand (AdicCompletion (span {(p : ℤ)}) ℤ) p h
          (TaylorProduct.map (algebraMap ℤ _) f m) =
        TaylorProduct.map (algebraMap ℤ (AdicCompletion (span {(p : ℤ)}) ℤ)) f n := by
  simp only [mem_arithmeticHabiroRing_iff, IsFrobeniusLift.completedEtaleFrobenius_eq_id,
    TaylorProduct.map_id, RingHom.id_apply]

variable {R : Type*} [CommRing R] [Algebra.FormallyEtale ℤ R]

/-- The variable `q` of the classical Habiro ring gives the family `ζ_m + x`. -/
example (m : ℕ+) :
    arithmeticHabiroRing.taylor m (arithmeticHabiroRing.ofCycloCompletion R ℤ
      (CycloCompletion.fromPoly ℤ _ X)) =
      PowerSeries.X + PowerSeries.C (AdjoinRoot.root (cyclotomic (m : ℕ) R)) := by
  simp [CycloCompletion.taylorAt_fromPoly]

/-- The constant family of a square root of `-1` is not glued at the prime `3`. -/
example {i : R} (hi : i ^ 2 = -1) (h3 : ¬IsUnit (3 : R)) :
    algebraMap R (TaylorProduct R) i ∉ arithmeticHabiroRing R := by
  intro h
  have h' := algebraMap_mem_arithmeticHabiroRing_iff.mp h 3
  rw [isFrobeniusLift_id_int.completedEtaleFrobenius_algebraMap_of_pow_eq_one (n := 4) (by decide)
    (by rw [pow_mul i 2 2, hi, neg_one_sq]), pow_succ, hi, neg_one_mul] at h'
  -- So `2 i = 0` in the completion, hence `2 = 0` and `3` divides `1` there, and then in `R`.
  have hi' : algebraMap R (AdicCompletion (span {((3 : ℕ) : R)}) R) i ^ 2 = -1 := by
    rw [← map_pow, hi, map_neg, map_one]
  rw [map_neg] at h'
  have h1 : ((3 : ℕ) : R) ^ 1 ∣ 1 := AdicCompletion.natCast_pow_dvd_algebraMap_iff.mp
    ⟨1, by
      push_cast
      linear_combination -(algebraMap R (AdicCompletion (span {((3 : ℕ) : R)}) R) i) * h' - 2 * hi'⟩
  exact h3 (isUnit_of_dvd_one (by simpa using h1))

section Local

variable {B : Type*} [CommRing B] {φ : B →+* B}

/-- If `φ i = -i`, the seed `i` gives `-i` in order `3` and `i` in order `9`. -/
example [IsAdicComplete (span {((3 : ℕ) : B)}) B] (hφ : Function.Bijective φ) {i : B}
    (hi : φ i = -i) :
    let f := (padicHabiroRing.toLocalEquiv 3 hφ).symm (algebraMap B _ i)
    (f : TaylorProduct B) 1 = algebraMap B _ i ∧ (f : TaylorProduct B) 3 = algebraMap B _ (-i) ∧
      (f : TaylorProduct B) 9 = algebraMap B _ i :=
  ⟨padicHabiroRing.toLocalEquiv_symm_algebraMap_apply hφ (k := 0) (by simp) ⟨1, by decide⟩ rfl,
    padicHabiroRing.toLocalEquiv_symm_algebraMap_apply hφ (k := 1) (by simp [hi]) ⟨1, by decide⟩
      rfl,
    padicHabiroRing.toLocalEquiv_symm_algebraMap_apply hφ (k := 2) (by simp [pow_succ, hi])
      ⟨1, by decide⟩ rfl⟩

/-- If `φ i = -i`, the twist at `3` sends the component `-i` of order `3` to `i`. -/
example {i : B} (hi : φ i = -i) :
    TaylorProduct.padicTwist 3 φ (algebraMap B _ (-i)) 3 = algebraMap B (TaylorProduct B) i 3 := by
  have h : ((3 : ℕ+) : ℕ).factorization 3 = 1 := Nat.prime_three.factorization_self
  rw [TaylorProduct.padicTwist_apply, h, pow_one, TaylorProduct.map_algebraMap, map_neg, hi,
    neg_neg]

/-- There are no local components at a prime which is invertible in `R`. -/
example {p : ℕ} (hp : IsUnit (p : R)) :
    Subsingleton (LocalHabiroRing (AdicCompletion (span {(p : R)}) R) p) := by
  have : Subsingleton (AdicCompletion (span {(p : R)}) R) :=
    subsingleton_adicCompletion_iff.mpr (span_singleton_eq_top.mpr hp)
  infer_instance

end Local

/-- If `2` is invertible in `R`, the indicator of the odd orders satisfies the gluing equations:
they do not relate odd orders to even ones. -/
theorem indicator_odd_mem (h2 : IsUnit (2 : R)) :
    (fun m ↦ if Odd (m : ℕ) then 1 else 0 : TaylorProduct R) ∈ arithmeticHabiroRing R := by
  refine (mem_arithmeticHabiroRing_iff_of_isUnit (Δ := 2) (by simpa using h2)).mpr
    fun p hp m n h hp2 ↦ ?_
  have hodd : Odd p := hp.out.odd_of_ne_two fun h ↦ hp2 (by simp [h])
  have hmn : Odd (n : ℕ) ↔ Odd (m : ℕ) := by rw [h, Nat.odd_mul, and_iff_right hodd]
  simp only [TaylorProduct.map_apply, hmn]
  split_ifs <;> simp

/-- Over a nonzero localization of `ℤ` in which `2` is invertible, the completion of `R[q]` at all
cyclotomic polynomials has an idempotent other than `0` and `1`. -/
example [Algebra.IsEpi ℤ R] [Nontrivial R] (h2 : IsUnit (2 : R)) :
    ∃ e : CycloCompletion R {n | 0 < n}, IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1 := by
  let e : arithmeticHabiroRing R := ⟨_, indicator_odd_mem h2⟩
  have (m : ℕ+) : Nontrivial (AdjoinRoot (cyclotomic (m : ℕ) R)) :=
    (AdjoinRoot.nontrivial_iff_of_monic (cyclotomic.monic _ R)).2
      (degree_cyclotomic_pos _ R m.pos)
  refine ⟨(arithmeticHabiroRing.cycloCompletionEquiv R).symm e, ?_, ?_, ?_⟩
  · refine .map (Subtype.ext (_root_.funext fun m ↦ ?_)) _
    by_cases hm : Odd (m : ℕ) <;> simp [e, hm]
  · rw [Ne, map_eq_zero_iff _ (RingEquiv.injective _)]
    intro h
    have h1 := congr(($h : TaylorProduct R) 1)
    exact one_ne_zero (α := PowerSeries (AdjoinRoot (cyclotomic ((1 : ℕ+) : ℕ) R)))
      (by simpa [e] using h1)
  · rw [Ne, map_eq_one_iff _ (RingEquiv.injective _)]
    intro h
    have h2 := congr(($h : TaylorProduct R) 2)
    exact zero_ne_one (α := PowerSeries (AdjoinRoot (cyclotomic ((2 : ℕ+) : ℕ) R)))
      (by simpa [e, show ¬Odd 2 by decide] using h2)

/-- The localization away from `2` of the arithmetic Habiro ring of `ℤ` is a domain, so its only
idempotents are `0` and `1`. -/
example : IsDomain (Localization.Away (2 : arithmeticHabiroRing ℤ)) := by
  refine IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ?_)
  intro h
  have h' := congr(TaylorProduct.coord 1 0 0 ((arithmeticHabiroRing ℤ).subtype $h))
  rw [map_ofNat, ← map_ofNat (algebraMap ℤ (TaylorProduct ℤ)) 2, TaylorProduct.coord_algebraMap,
    map_zero, map_zero] at h'
  simp at h'

/-- The family with component `1` in order `1` and `0` elsewhere fails the edge `1 → 2`. -/
example : (Pi.single 1 1 : TaylorProduct ℤ) ∉ arithmeticHabiroRing ℤ := by
  intro h
  have h' := mem_arithmeticHabiroRing_iff.mp h 2 (m := 1) (n := 2) rfl
  rw [IsFrobeniusLift.completedEtaleFrobenius_eq_id, TaylorProduct.map_id, RingHom.id_apply] at h'
  simp only [TaylorProduct.map_apply, Pi.single_eq_same, map_one] at h'
  rw [Pi.single_eq_of_ne (by decide), map_zero] at h'
  -- So the coefficient ring `A_2(ℤ̂_2)` is zero. But `ℤ̂_2` is nontrivial, as `2` is not a unit.
  have h1 : (1 : AdjoinRoot (cyclotomic 2 (AdicCompletion (span {((2 : ℕ) : ℤ)}) ℤ))) = 0 :=
    (map_one _).symm.trans (congr(PowerSeries.constantCoeff $h').trans (map_zero _))
  have : Nontrivial (AdicCompletion (span {((2 : ℕ) : ℤ)}) ℤ) := by
    rw [← not_subsingleton_iff_nontrivial, subsingleton_adicCompletion_iff, span_singleton_eq_top]
    decide
  have := (AdjoinRoot.nontrivial_iff_of_monic (cyclotomic.monic 2 _)).2
    (degree_cyclotomic_pos 2 (AdicCompletion (span {((2 : ℕ) : ℤ)}) ℤ) two_pos)
  exact one_ne_zero h1

end TauCeti.Examples.HabiroRing
