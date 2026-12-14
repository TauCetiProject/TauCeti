/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.RingTheory.Jacobson.Ideal
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Discrete coefficients away from a prime

`TauCeti.IsPrimeToPTorsion p R` expresses the annihilator condition on discrete coefficients
for étale cohomology. It can be tested on the characteristic. For a two-sided ideal `I`,
the condition on `R ⧸ I` is equivalent to the condition modulo any positive power of `I`.

## References

* P. Scholze, *Étale cohomology of diamonds*, Introduction, p. 2, for the annihilator
  condition, §14, Definition 14.13, for the étale derived category, and §26, p. 161,
  for the corresponding condition on the coefficient ideal.
-/

public section

namespace TauCeti

variable {p : ℕ}

/-- Discrete coefficients away from `p`: some positive integer prime to `p` vanishes in `R`. -/
def IsPrimeToPTorsion (p : ℕ) (R : Type*) [AddMonoidWithOne R] : Prop :=
  ∃ n : ℕ, 0 < n ∧ n.Coprime p ∧ (n : R) = 0

section Discrete

variable {R : Type*} [AddMonoidWithOne R]

/-- The annihilator criterion for discrete coefficients. -/
theorem isPrimeToPTorsion_iff :
    IsPrimeToPTorsion p R ↔ ∃ n : ℕ, 0 < n ∧ n.Coprime p ∧ (n : R) = 0 :=
  Iff.rfl

/-- It suffices to test the characteristic itself, which divides every annihilator. -/
theorem isPrimeToPTorsion_iff_of_charP (q : ℕ) [CharP R q] :
    IsPrimeToPTorsion p R ↔ 0 < q ∧ q.Coprime p := by
  constructor
  · rintro ⟨n, hn, hnp, hz⟩
    have hd := (CharP.cast_eq_zero_iff R q n).mp hz
    exact ⟨Nat.pos_of_dvd_of_pos hd hn, hnp.of_dvd_left hd⟩
  · exact fun ⟨hq, hqp⟩ ↦ ⟨q, hq, hqp, CharP.cast_eq_zero R q⟩

/-- Characteristic zero excludes discrete torsion coefficients, in particular `ℤ_[ℓ]`. -/
@[simp]
theorem not_isPrimeToPTorsion_of_charZero [CharZero R] : ¬ IsPrimeToPTorsion p R := by
  simp [isPrimeToPTorsion_iff_of_charP 0]

/-- The zero ring admits the annihilator one for every `p`. -/
@[simp]
theorem isPrimeToPTorsion_of_subsingleton [Subsingleton R] : IsPrimeToPTorsion p R :=
  ⟨1, Nat.one_pos, Nat.coprime_one_left _, Subsingleton.elim _ _⟩

end Discrete

/-- For `p ≠ 1` (in particular for a prime), discrete coefficients can equivalently
be tested using an integer annihilator coprime to `p`. -/
theorem isPrimeToPTorsion_iff_exists_int {R : Type*} [AddGroupWithOne R] (hp : p ≠ 1) :
    IsPrimeToPTorsion p R ↔ ∃ z : ℤ, IsCoprime z (p : ℤ) ∧ (z : R) = 0 := by
  constructor
  · rintro ⟨n, _, hnp, hn⟩
    exact ⟨n, hnp.isCoprime, by rwa [Int.cast_natCast]⟩
  · rintro ⟨z, hzp, hz⟩
    have hcop : z.natAbs.Coprime p := by
      simpa only [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast,
        Nat.coprime_iff_gcd_eq_one] using hzp
    refine ⟨z.natAbs, Nat.pos_of_ne_zero ?_, hcop, ?_⟩
    · intro h
      exact hp ((Nat.coprime_zero_left _).mp (h ▸ hcop))
    · rcases Int.natAbs_eq z with h | h
      · rwa [h, Int.cast_natCast] at hz
      · rwa [h, Int.cast_neg, Int.cast_natCast, neg_eq_zero] at hz

/-- The residue characteristic `p` is invertible in a discrete coefficient semiring. -/
theorem IsPrimeToPTorsion.isUnit_natCast {R : Type*} [Semiring R]
    (h : IsPrimeToPTorsion p R) : IsUnit (p : R) :=
  isUnit_natCast_of_coprime (ringChar R) ((isPrimeToPTorsion_iff_of_charP (ringChar R)).mp h).2.symm

/-- A ring map carries an annihilating integer to the same annihilator in the target. -/
theorem IsPrimeToPTorsion.map {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    (h : IsPrimeToPTorsion p R) (f : R →+* S) : IsPrimeToPTorsion p S := by
  obtain ⟨n, hn, hnp, hz⟩ := h
  exact ⟨n, hn, hnp, by rw [← map_natCast f, hz, map_zero]⟩

variable {R : Type*} [Ring R] {I : Ideal R} [I.IsTwoSided]

/-- The quotient has discrete coefficients exactly when `I` contains the cast of a positive
natural number coprime to `p`. -/
theorem isPrimeToPTorsion_quotient_iff :
    IsPrimeToPTorsion p (R ⧸ I) ↔ ∃ n : ℕ, 0 < n ∧ n.Coprime p ∧ (n : R) ∈ I := by
  simp only [isPrimeToPTorsion_iff, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast]

/-- If a positive natural number `n` coprime to `p` kills the first reduction, then `n ^ m`
kills level `m` and is still positive and coprime to `p`. -/
theorem IsPrimeToPTorsion.quotient_pow (h : IsPrimeToPTorsion p (R ⧸ I)) (m : ℕ) :
    IsPrimeToPTorsion p (R ⧸ I ^ m) := by
  obtain ⟨n, hn, hnp, hnI⟩ := isPrimeToPTorsion_quotient_iff.mp h
  refine isPrimeToPTorsion_quotient_iff.mpr ⟨n ^ m, pow_pos hn m, hnp.pow_left m, ?_⟩
  simpa only [Nat.cast_pow] using Ideal.pow_mem_pow hnI m

/-- Every positive level gives the same test for the discrete coefficient condition. -/
@[simp]
theorem isPrimeToPTorsion_quotient_pow_iff {m : ℕ} (hm : m ≠ 0) :
    IsPrimeToPTorsion p (R ⧸ I ^ m) ↔ IsPrimeToPTorsion p (R ⧸ I) :=
  ⟨fun h ↦ h.map (Ideal.Quotient.factor (Ideal.pow_le_self hm)), fun h ↦ h.quotient_pow m⟩

/-- If the ideal lies in the Jacobson radical, discrete coefficients modulo the ideal
make `p` invertible in the original ring. -/
theorem IsPrimeToPTorsion.isUnit_natCast_of_le_jacobson (h : IsPrimeToPTorsion p (R ⧸ I))
    (hI : I ≤ Ring.jacobson R) : IsUnit (p : R) := by
  obtain ⟨_, _, hnp, hnI⟩ := isPrimeToPTorsion_quotient_iff.mp h
  exact Ring.isUnit_natCast_of_coprime_of_mem_jacobson (hI hnI) hnp

end TauCeti
