/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.NumberTheory.Computational.Hensel
import TauCeti.RingTheory.Henselian.Factorization

/-!
# Checks for Hensel lifting of coprime factorizations

* Over `ℤ`, `X ^ 2 - 2 ≡ (X - 3) (X + 3) (mod 7)`, and the unique lift of this factorization
  modulo `49` is `(X - 10) (X + 10)`.
* Coprimality cannot be dropped: modulo `4`, both `X * X` and `(X + 2) * (X + 2)` are monic
  factorizations of `X ^ 2` reducing to `X * X` modulo `2`.
* Over a complete discrete valuation ring, coprime monic factorizations over the residue field lift
  uniquely, because the ring is Henselian for its maximal ideal.
-/

open Polynomial TauCeti.Computational

/-- **`X ^ 2 - 2 ≡ (X - 3) (X + 3) (mod 7)` lifts to `(X - 10) (X + 10) (mod 49)`**, and this is
the only lift with monic factors reducing to `X - 3` and `X + 3`. -/
example (gh : (ZMod (7 ^ 2))[X] × (ZMod (7 ^ 2))[X]) :
    (gh.1.Monic ∧ gh.2.Monic ∧
      gh.1 * gh.2 = (X ^ 2 - 2 : ℤ[X]).map (Int.castRingHom (ZMod (7 ^ 2))) ∧
      gh.1.map (ZMod.castHom (dvd_pow_self 7 two_ne_zero) (ZMod 7)) = X - 3 ∧
      gh.2.map (ZMod.castHom (dvd_pow_self 7 two_ne_zero) (ZMod 7)) = X + 3) ↔
      gh = (X - 10, X + 10) := by
  -- `X - 3` and `X + 3` are coprime over `ℤ/7`, since their difference `6` is a unit.
  have hcop : IsCoprime (X - 3 : (ZMod 7)[X]) (X + 3) :=
    ⟨-6, 6, by linear_combination (5 : (ZMod 7)[X]) * CharP.cast_eq_zero (ZMod 7)[X] 7⟩
  have hfac : (X ^ 2 - 2 : ℤ[X]).map (Int.castRingHom (ZMod 7)) = (X - 3) * (X + 3) := by
    simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_ofNat]
    linear_combination (CharP.cast_eq_zero (ZMod 7)[X] 7)
  have hlift := existsUnique_monic_mul_eq_zmod_pow two_ne_zero (monic_X_pow_sub_C 2 two_ne_zero)
    (monic_X_sub_C 3) (monic_X_add_C 3) hcop hfac
  have h10 : (X - 10 : (ZMod (7 ^ 2))[X]).Monic ∧ (X + 10 : (ZMod (7 ^ 2))[X]).Monic ∧
      (X - 10) * (X + 10) = (X ^ 2 - 2 : ℤ[X]).map (Int.castRingHom (ZMod (7 ^ 2))) ∧
      (X - 10 : (ZMod (7 ^ 2))[X]).map (ZMod.castHom (dvd_pow_self 7 two_ne_zero) (ZMod 7)) =
        X - 3 ∧
      (X + 10 : (ZMod (7 ^ 2))[X]).map (ZMod.castHom (dvd_pow_self 7 two_ne_zero) (ZMod 7)) =
        X + 3 := by
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, map_X,
      Polynomial.map_ofNat]
    refine ⟨monic_X_sub_C 10, monic_X_add_C 10, ?_, ?_, ?_⟩
    · linear_combination (-2 : (ZMod (7 ^ 2))[X]) * CharP.cast_eq_zero (ZMod (7 ^ 2))[X] (7 ^ 2)
    · linear_combination (-1 : (ZMod 7)[X]) * CharP.cast_eq_zero (ZMod 7)[X] 7
    · linear_combination (CharP.cast_eq_zero (ZMod 7)[X] 7)
  exact ⟨fun h ↦ hlift.unique h h10, fun h ↦ h ▸ h10⟩

/-- **Coprimality cannot be dropped.** Modulo `4`, `X * X` and `(X + 2) * (X + 2)` are two
different monic factorizations of the same polynomial, with the same reductions `X` and `X`
modulo `2`. -/
example : (X + 2 : (ZMod (2 ^ 2))[X]) * (X + 2) = X * X ∧ (X + 2 : (ZMod (2 ^ 2))[X]) ≠ X ∧
    (X + 2 : (ZMod (2 ^ 2))[X]).map (ZMod.castHom (dvd_pow_self 2 two_ne_zero) (ZMod 2)) =
      (X : (ZMod (2 ^ 2))[X]).map (ZMod.castHom (dvd_pow_self 2 two_ne_zero) (ZMod 2)) := by
  refine ⟨?_, fun h ↦ ?_, ?_⟩
  · linear_combination (X + 1 : (ZMod (2 ^ 2))[X]) * CharP.cast_eq_zero (ZMod (2 ^ 2))[X] (2 ^ 2)
  · have := congrArg (fun q ↦ q.coeff 0) h
    simp only [coeff_add, coeff_X_zero, zero_add, coeff_ofNat_zero] at this
    exact absurd this (by decide)
  · simp only [Polynomial.map_add, map_X, Polynomial.map_ofNat]
    linear_combination (CharP.cast_eq_zero (ZMod 2)[X] 2)

/-- **Coprime factors over a complete DVR.** Over a discrete valuation ring `O` complete for its
maximal ideal, a factorization of the reduction of a monic `f` into coprime monic factors over the
residue field lifts to exactly one monic factorization of `f`. -/
example (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] {f : O[X]} (hf : f.Monic)
    {g₀ h₀ : (IsLocalRing.ResidueField O)[X]} (hg₀ : g₀.Monic) (hh₀ : h₀.Monic)
    (hcop : IsCoprime g₀ h₀) (hfac : f.map (IsLocalRing.residue O) = g₀ * h₀) :
    ∃! gh : O[X] × O[X], gh.1.Monic ∧ gh.2.Monic ∧ gh.1 * gh.2 = f ∧
      gh.1.map (IsLocalRing.residue O) = g₀ ∧ gh.2.map (IsLocalRing.residue O) = h₀ :=
  (IsLocalRing.maximalIdeal O).existsUnique_monic_mul_eq hf hg₀ hh₀ hcop hfac

/-- **Pairwise coprime factors over a complete DVR.** Over a discrete valuation ring `O` complete
for its maximal ideal, a factorization of the reduction of a monic `f` into finitely many pairwise
coprime monic factors over the residue field lifts to exactly one monic factorization of `f`. -/
example (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] {ι : Type*} [Fintype ι] {f : O[X]}
    (hf : f.Monic) {g₀ : ι → (IsLocalRing.ResidueField O)[X]} (hg₀ : ∀ i, (g₀ i).Monic)
    (hcop : Pairwise (Function.onFun IsCoprime g₀))
    (hfac : f.map (IsLocalRing.residue O) = ∏ i, g₀ i) :
    ∃! g : ι → O[X], (∀ i, (g i).Monic) ∧ ∏ i, g i = f ∧
      ∀ i, (g i).map (IsLocalRing.residue O) = g₀ i :=
  (IsLocalRing.maximalIdeal O).existsUnique_monic_prod_eq hf hg₀ hcop hfac
