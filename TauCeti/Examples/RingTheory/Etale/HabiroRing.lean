/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Etale.HabiroRing

import Mathlib.RingTheory.PowerSeries.WellKnown
import TauCeti.RingTheory.DeltaRing.Completion
import TauCeti.RingTheory.Ideal.Maps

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
* The family over `ℤ` with component `1` in order `1` and `0` elsewhere is not glued: it fails the
  equation of the edge `1 → 2`.
-/

public section

open Ideal Polynomial

namespace TauCeti.Examples.HabiroRing

open DeltaRing

variable (p : ℕ)

/-- Translating the geometric series by `p`: the constant coefficient is inverse to `1 - p`. -/
example {B : Type*} [CommRing B] [IsAdicComplete (span {(p : B)}) B] :
    (1 - p) * PowerSeries.constantCoeff (PowerSeries.adicTaylorAlgHom (span {(p : B)})
      (le_radical (mem_span_singleton_self _)) (PowerSeries.mk 1)) = 1 := by
  have h := congr(PowerSeries.constantCoeff (PowerSeries.adicTaylorAlgHom (span {(p : B)})
    (le_radical (mem_span_singleton_self _))
    $(PowerSeries.mk_one_mul_one_sub_eq_one B)))
  simp only [map_mul, map_sub, map_one, PowerSeries.adicTaylorAlgHom_X, map_add,
    PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C, zero_add] at h
  rwa [mul_comm]

variable [hp : Fact p.Prime]

/-- Over `ℤ` every completed Frobenius is the identity. -/
theorem completedEtaleFrobenius_int :
    isFrobeniusLift_id_int.completedEtaleFrobenius (p := p) ℤ = RingHom.id _ :=
  (isFrobeniusLift_id_int.eq_completedEtaleFrobenius (Subsingleton.elim _ _) <|
    isFrobeniusLift_adicCompletion_iff.mpr fun x ↦ by
      simpa using _root_.map_dvd (algebraMap ℤ (AdicCompletion (span {(p : ℤ)}) ℤ))
        (isFrobeniusLift_id_int.dvd_sub_pow x)).symm

/-- Over `ℤ` the gluing equations are plain re-expansion. -/
example {f : TaylorProduct ℤ} :
    f ∈ arithmeticHabiroRing ℤ ↔ ∀ (p : ℕ) [Fact p.Prime] ⦃m n : ℕ+⦄ (h : (n : ℕ) = p * m),
      cyclotomicReexpand (AdicCompletion (span {(p : ℤ)}) ℤ) p h
          (TaylorProduct.map (algebraMap ℤ _) f m) =
        TaylorProduct.map (algebraMap ℤ (AdicCompletion (span {(p : ℤ)}) ℤ)) f n := by
  simp only [mem_arithmeticHabiroRing_iff, completedEtaleFrobenius_int, TaylorProduct.map_id,
    RingHom.id_apply]

variable {R : Type*} [CommRing R] [Algebra.FormallyEtale ℤ R]

/-- The variable `q` of the classical Habiro ring gives the family `ζ_m + x`. -/
example (m : ℕ+) :
    arithmeticHabiroRing.taylor m (arithmeticHabiroRing.ofCycloCompletion R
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

/-- The family with component `1` in order `1` and `0` elsewhere fails the edge `1 → 2`. -/
example : (Pi.single 1 1 : TaylorProduct ℤ) ∉ arithmeticHabiroRing ℤ := by
  intro h
  have h' := mem_arithmeticHabiroRing_iff.mp h 2 (m := 1) (n := 2) rfl
  rw [completedEtaleFrobenius_int, TaylorProduct.map_id, RingHom.id_apply] at h'
  simp only [TaylorProduct.map_apply, Pi.single_eq_same, map_one] at h'
  rw [Pi.single_eq_of_ne (by decide), map_zero] at h'
  -- So the coefficient ring `A_2(ℤ̂_2)` is zero, hence so is `ℤ̂_2`, and `2` divides `1` in `ℤ`.
  have h1 : (1 : AdjoinRoot (cyclotomic 2 (AdicCompletion (span {((2 : ℕ) : ℤ)}) ℤ))) = 0 :=
    (map_one _).symm.trans (congr(PowerSeries.constantCoeff $h').trans (map_zero _))
  have h2 : (1 : AdicCompletion (span {((2 : ℕ) : ℤ)}) ℤ) = 0 := by
    by_contra h2
    have := nontrivial_of_ne _ _ h2
    have := (AdjoinRoot.nontrivial_iff_of_monic (cyclotomic.monic 2 _)).2
      (degree_cyclotomic_pos 2 (AdicCompletion (span {((2 : ℕ) : ℤ)}) ℤ) two_pos)
    exact one_ne_zero h1
  have h3 : ((2 : ℕ) : ℤ) ^ 1 ∣ 1 := AdicCompletion.natCast_pow_dvd_algebraMap_iff.mp
    ⟨0, by rw [map_one, h2, mul_zero]⟩
  revert h3
  decide

end TauCeti.Examples.HabiroRing
