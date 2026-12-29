/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius.Subfield
public import TauCeti.NumberTheory.Redei.Symbol
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.Algebra.CharP.Two
import TauCeti.NumberTheory.NumberField.Cyclotomic.Real.Subfield

/-!
# Rédei values of subfields of cyclotomic fields

The Rédei value `TauCeti.redeiValue E c` counts, modulo `2`, the primes `p ∣ c` of residue degree
greater than one in `E`, together with a contribution at infinity when `c < 0` and `E` is not
totally real. For a subfield `E` of a cyclotomic field of level `N` prime to `c`, the Artin map
`IntermediateField.cyclotomicArtin` sends `p mod N` to a Frobenius, whose order is the residue
degree of `p`, and `-1` to complex conjugation. If `E` is cyclic over `ℚ` and all these Frobenius
elements have square one, they lie in the subgroup of order at most two of `Gal(E/ℚ)`, and the
count is the Artin image of `c mod N` itself.

## Main results

* `TauCeti.redeiValue_eq_zero_iff_cyclotomicArtin_eq_one`: under these conditions the Rédei value
  of `E` at a squarefree `c` vanishes exactly when the Artin image of `c mod N` is trivial.

## References

* P. Stevenhagen, *Rédei reciprocity, governing fields, and negative Pell*, Math. Proc.
  Cambridge Philos. Soc. 172 (2022), Definition 7.8;
  [arXiv:1806.06250](https://arxiv.org/abs/1806.06250).
-/

public section

open NumberField

namespace TauCeti

/-- A cyclic group has at most one element of order two, so the product of two elements of square
one is trivial exactly when both or neither are trivial. -/
private theorem mul_eq_one_iff_of_sq_eq_one {G : Type*} [Group G] [Finite G] [IsCyclic G] {g h : G}
    (hg : g ^ 2 = 1) (hh : h ^ 2 = 1) : g * h = 1 ↔ (g = 1 ↔ h = 1) := by
  classical
  have := Fintype.ofFinite G
  refine ⟨fun hgh ↦ by rw [eq_inv_of_mul_eq_one_left hgh, inv_eq_one], fun hiff ↦ ?_⟩
  by_cases hg1 : g = 1
  · rw [hg1, hiff.mp hg1, one_mul]
  have hh1 := hiff.not.mp hg1
  suffices g = h by rw [this, ← sq, hh]
  by_contra hne
  have hcard := IsCyclic.card_pow_eq_one_le (α := G) two_pos
  have hsub : ({1, g, h} : Finset G) ⊆ Finset.univ.filter fun a ↦ a ^ 2 = 1 := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> simp [hg, hh]
  have h3 : ({1, g, h} : Finset G).card = 3 := Finset.card_eq_three.mpr
    ⟨1, g, h, Ne.symm hg1, Ne.symm hh1, hne, rfl⟩
  have := Finset.card_le_card hsub
  omega

variable {N : ℕ} [NeZero N] {L : Type*} [Field L] [NumberField L]
  [IsCyclotomicExtension {N} ℚ L] (E : IntermediateField ℚ L)

/-- The case of a squarefree natural number of
`TauCeti.redeiValue_eq_zero_iff_cyclotomicArtin_eq_one`, together with the fact that the Artin image
again has square one. -/
private theorem redeiValue_natCast_eq_zero_iff [IsCyclic (E ≃ₐ[ℚ] E)] {n : ℕ}
    (hn : Squarefree n) (u : (ZMod N)ˣ) (hu : (u : ZMod N) = n)
    (h : ∀ (p : ℕ) (hp : p.Coprime N), p.Prime → p ∣ n →
      E.cyclotomicArtin N (ZMod.unitOfCoprime p hp) ^ 2 = 1) :
    E.cyclotomicArtin N u ^ 2 = 1 ∧ (redeiValue E n = 0 ↔ E.cyclotomicArtin N u = 1) := by
  induction n using Nat.recOnPosPrimePosCoprime generalizing u with
  | zero => exact absurd rfl hn.ne_zero
  | one =>
    obtain rfl : u = 1 := Units.ext (by simpa using hu)
    simp
  | prime_pow p k hp hk =>
    obtain rfl : k = 1 := (Nat.squarefree_pow_iff hp.ne_one hk.ne').mp hn |>.2
    rw [pow_one] at hu ⊢
    have : Fact p.Prime := ⟨hp⟩
    have hpN : p.Coprime N := (ZMod.isUnit_iff_coprime p N).mp (hu ▸ u.isUnit)
    obtain rfl : u = ZMod.unitOfCoprime p hpN := Units.ext (by simpa using hu)
    refine ⟨h p hpN hp (by simp), ?_⟩
    have := IsCyclotomicExtension.isAbelianGalois {N} ℚ L
    obtain ⟨⟨P, hP, hPp⟩⟩ := (Ideal.span {(p : ℤ)}).nonempty_primesOver (S := 𝓞 E)
    rw [redeiValue_natCast_of_prime hp, splitDefect_eq_zero_iff_inertiaDeg_eq_one P,
      ← E.orderOf_cyclotomicArtin_unitOfCoprime hpN, orderOf_eq_one_iff]
  | coprime m n hm hn' hmn ihm ihn =>
    have := IsCyclotomicExtension.isAbelianGalois {N} ℚ L
    have hu' : IsUnit ((m : ZMod N) * n) := by simpa [hu] using u.isUnit
    obtain ⟨v, hv⟩ := isUnit_of_mul_isUnit_left hu'
    obtain ⟨w, hw⟩ := isUnit_of_mul_isUnit_right hu'
    obtain rfl : u = v * w := Units.ext (by simp [hu, hv, hw])
    obtain ⟨-, hsm, hsn⟩ := Nat.squarefree_mul_iff.mp hn
    obtain ⟨hv2, hv0⟩ := ihm hsm v hv fun p hp hpp hpm ↦ h p hp hpp (hpm.mul_right n)
    obtain ⟨hw2, hw0⟩ := ihn hsn w hw fun p hp hpp hpn ↦ h p hp hpp (hpn.mul_left m)
    refine ⟨by rw [← map_pow, mul_pow, map_mul, map_pow, map_pow, hv2, hw2, one_mul], ?_⟩
    rw [map_mul, mul_eq_one_iff_of_sq_eq_one hv2 hw2, Nat.cast_mul,
      redeiValue_mul (Nat.isCoprime_iff_coprime.mpr hmn) (by omega) (by omega),
      add_eq_zero_iff_eq_of_charTwo (ZMod 2), ← hv0, ← hw0]
    exact Fin.eq_iff_eq_zero_iff _ _

/-- **The Rédei value as an Artin symbol.** Let `E` be a subfield of a cyclotomic field of level `N`
that is cyclic over `ℚ`, and let `c` be a squarefree integer prime to `N` such that the Frobenius
in `E` of every prime factor of `c` has square one. Then the Rédei value of `E` at `c` vanishes
exactly when the Artin image of `c mod N` in `Gal(E/ℚ)` is trivial. -/
theorem redeiValue_eq_zero_iff_cyclotomicArtin_eq_one [IsCyclic (E ≃ₐ[ℚ] E)] {c : ℤ}
    (hc : Squarefree c) (u : (ZMod N)ˣ) (hu : (u : ZMod N) = c)
    (h : ∀ (p : ℕ) (hp : p.Coprime N), p.Prime → (p : ℤ) ∣ c →
      E.cyclotomicArtin N (ZMod.unitOfCoprime p hp) ^ 2 = 1) :
    redeiValue E c = 0 ↔ E.cyclotomicArtin N u = 1 := by
  have hn : Squarefree c.natAbs := Int.squarefree_natAbs.mpr hc
  rcases c.natAbs_eq with hc' | hc'
  · rw [hc'] at hu ⊢
    exact (redeiValue_natCast_eq_zero_iff E hn u (by simpa using hu) fun p hp hpp hpc ↦
      h p hp hpp (Int.natCast_dvd.mpr hpc)).2
  · rw [hc'] at hu ⊢
    obtain ⟨h2, h0⟩ := redeiValue_natCast_eq_zero_iff E hn (-u) (by simp [hu]) fun p hp hpp hpc ↦
      h p hp hpp (Int.natCast_dvd.mpr hpc)
    have hneg : E.cyclotomicArtin N (-1) ^ 2 = 1 := by rw [← map_pow]; simp
    have key : (redeiValue E c.natAbs = 0 ↔ redeiValue E (-1) = 0) ↔ E.cyclotomicArtin N u = 1 := by
      rw [h0, redeiValue_neg_one_eq_zero_iff, ← E.cyclotomicArtin_neg_one_eq_one_iff (N := N),
        ← mul_eq_one_iff_of_sq_eq_one h2 hneg, ← map_mul, neg_mul_neg, mul_one]
    rw [redeiValue_neg (by exact_mod_cast hn.ne_zero), add_eq_zero_iff_eq_of_charTwo (ZMod 2)]
    exact (Fin.eq_iff_eq_zero_iff _ _).trans key

end TauCeti
