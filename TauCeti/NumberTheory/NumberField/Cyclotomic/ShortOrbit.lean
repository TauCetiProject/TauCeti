/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.NumberTheory.NumberField.Cyclotomic.RealSubfield
import TauCeti.Data.ZMod.Units
import TauCeti.NumberTheory.Harmonic.SignClasses
import TauCeti.RingTheory.ZMod.UnitsTwoPow

/-!
# Logarithmic prime weight of short signed Frobenius orbits

When a cyclotomic subextension contains the real part of a large dyadic layer,
short signed Frobenius orbits restrict the eligible primes to two sparse residue
classes at a lower layer. The resulting logarithmic harmonic bound supplies the
cost of discarding these short orbits in a theta-chain loss estimate. The restriction
argument is the dyadic cyclotomic one (Washington, *Introduction to Cyclotomic Fields*,
Chapter 3).
-/

public section

open IntermediateField NumberField _root_.IsCyclotomicExtension.Rat

namespace TauCeti.IsCyclotomicExtension.Rat

variable {N : ℕ} [NeZero N] {L : Type*} [Field L] [NumberField L]
  [_root_.IsCyclotomicExtension {N} ℚ L]

/-- If `E` contains the real cyclotomic subfield of level `2 ^ (n + k + 2)` and the order of `σ`
on `E` is not divisible by `2 ^ (k + 1)`, for instance because it is less than `2 ^ (k + 1)`,
then the exponent of `σ` is a sign modulo `2 ^ (n + 2)`. -/
theorem unitsMap_eq_one_or_neg_one_of_not_two_pow_dvd_orderOf_restrictNormal {n k : ℕ}
    (h : 2 ^ (n + k + 2) ∣ N) (E : IntermediateField ℚ L) [Normal ℚ E]
    (hE : realCyclotomicSubfield h ≤ E) (σ : Gal(L/ℚ))
    (hord : ¬ 2 ^ (k + 1) ∣ orderOf (σ.restrictNormal E)) :
    ZMod.unitsMap ((pow_dvd_pow 2 (by omega : n + 2 ≤ n + k + 2)).trans h)
        (galEquivZMod N L σ) = 1 ∨
      ZMod.unitsMap ((pow_dvd_pow 2 (by omega : n + 2 ≤ n + k + 2)).trans h)
        (galEquivZMod N L σ) = -1 := by
  have hsign := TauCeti.ZMod.unitsMap_eq_one_or_neg_one_of_pow_mem_zpowers_neg_one _ hord
    (unitsMap_pow_orderOf_restrictNormal_mem_zpowers_neg_one h E hE σ)
  rwa [← MonoidHom.comp_apply, ZMod.unitsMap_comp] at hsign

/-- If the order of the Artin image of `-p` on `E` is not divisible by `2 ^ (k + 1)` (for instance,
it is less than `2 ^ (k + 1)`) and `E` contains the real cyclotomic subfield of level
`2 ^ (n + k + 2)`, then `p ≡ ±1` modulo `2 ^ (n + 2)`. For a prime coprime to `N`, this order is
the signed Frobenius orbit length on `Gal(E/ℚ)`. -/
theorem natCast_eq_one_or_neg_one_of_not_two_pow_dvd_orderOf_restrictNormal {n k p : ℕ}
    (h : 2 ^ (n + k + 2) ∣ N) (hp : p.Coprime N)
    (E : IntermediateField ℚ L) [Normal ℚ E] (hE : realCyclotomicSubfield h ≤ E)
    (hord : ¬ 2 ^ (k + 1) ∣
      orderOf (((galEquivZMod N L).symm (-ZMod.unitOfCoprime p hp)).restrictNormal E)) :
    (p : ZMod (2 ^ (n + 2))) = 1 ∨ (p : ZMod (2 ^ (n + 2))) = -1 := by
  have hs := unitsMap_eq_one_or_neg_one_of_not_two_pow_dvd_orderOf_restrictNormal h E hE _ hord
  rw [MulEquiv.apply_symm_apply, ZMod.unitsMap_neg, ZMod.unitsMap_unitOfCoprime, Units.ext_iff,
    Units.ext_iff] at hs
  simpa only [Units.val_neg, ZMod.coe_unitOfCoprime, Units.val_one, neg_eq_iff_eq_neg, neg_neg,
    or_comm] using hs

/-- The logarithmic harmonic weight of a finite set of primes whose signed Frobenius orbit length
is not divisible by `2 ^ (k + 1)` (in particular, short orbits of length less than `2 ^ (k + 1)`)
is at most `log X (1 + log X) / 2^n`, if the host contains the real cyclotomic subfield of level
`2^(n+k+2)`. The sum applies to arbitrary subsets of the eligible primes up to `X`, so it does not
need a splitting or density assumption. -/
theorem sum_log_div_le_of_not_two_pow_dvd_orderOf_restrictNormal {n k : ℕ}
    (h : 2 ^ (n + k + 2) ∣ N) (E : IntermediateField ℚ L) [Normal ℚ E]
    (hE : realCyclotomicSubfield h ≤ E) {s : Finset ℕ} {X : ℝ} (hX : 1 ≤ X)
    (hs : ∀ p ∈ s, (p : ℝ) ≤ X ∧ ∃ hp : p.Coprime N, ¬ 2 ^ (k + 1) ∣
      orderOf (((galEquivZMod N L).symm (-ZMod.unitOfCoprime p hp)).restrictNormal E)) :
    ∑ p ∈ s, Real.log p / (p : ℝ) ≤ Real.log X * (1 + Real.log X) / (2 : ℝ) ^ n := by
  have hsum := sum_log_div_le_of_natCast_eq_one_or_neg_one (q := 2 ^ (n + 2)) hX fun p hp ↦ by
    obtain ⟨hpX, hcop, horder⟩ := hs p hp
    exact ⟨hpX,
      natCast_eq_one_or_neg_one_of_not_two_pow_dvd_orderOf_restrictNormal h hcop E hE horder⟩
  calc
    _ ≤ _ := hsum
    _ = _ := by push_cast; rw [pow_add]; ring

end TauCeti.IsCyclotomicExtension.Rat
