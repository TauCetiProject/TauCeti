/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Multiquadratic.Legendre.SignCondition

/-!
# Checks for prescribed quadratic residue symbols

Examples for the sign condition of
`TauCeti.Multiquadratic.hasDirichletDensity_setOf_jacobiSym_eq_of_signCondition`.

* `2`, `3` and `6` are never simultaneously nonresidues: `(6/n) = (2/n)(3/n)`. Their product is the
  square `36`, so the signs `(-1, -1, -1)` violate the sign condition, and only finitely many primes
  could have them by `TauCeti.Multiquadratic.finite_setOf_jacobiSym_eq_of_not_signCondition`; the
  direct computation shows there are none.
* `2` and `8` have square product `16` and are simultaneously nonresidues at every prime
  `p ≡ ±3 mod 8`, since `(8/p) = (2/p) ^ 3 = (2/p)` and `(2/p) = -1` exactly for `p ≡ ±3 mod 8`.
* For no integers at all (`r = 0`) the sign condition is empty and every prime qualifies.
-/

public section

open NumberField IsDedekindDomain

namespace TauCeti.Examples.Multiquadratic.SignCondition

open TauCeti.Multiquadratic

/-- **`2`, `3` and `6` are never simultaneously nonresidues**: `(6/n) = (2/n)(3/n)`. -/
theorem not_jacobiSym_two_three_six_eq_neg_one (n : ℕ) :
    ¬ (jacobiSym 2 n = -1 ∧ jacobiSym 3 n = -1 ∧ jacobiSym 6 n = -1) := by
  rintro ⟨h2, h3, h6⟩
  rw [show (6 : ℤ) = 2 * 3 by norm_num, jacobiSym.mul_left, h2, h3] at h6
  norm_num at h6

/-- The signs `(-1, -1, -1)` on `(2, 3, 6)` violate the sign condition: the product of all three
integers is the square `36`. -/
theorem not_signCondition_two_three_six :
    ¬ SignCondition ![(2 : ℤ), 3, 6] (fun _ ↦ -1) := by
  intro h
  have := h Finset.univ ⟨6, by simp [Fin.prod_univ_three]; norm_num⟩
  exact absurd this (by decide)

/-- **`2` and `8` are simultaneously nonresidues at every prime `p ≡ ±3 mod 8`.** -/
theorem jacobiSym_two_eight_eq_neg_one {p : ℕ} (hp : p % 8 = 3 ∨ p % 8 = 5) :
    jacobiSym 2 p = -1 ∧ jacobiSym 8 p = -1 := by
  have hodd : Odd p := Nat.odd_iff.2 (by omega)
  have h2 : jacobiSym 2 p = -1 := by
    rw [jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight]
    have : p % 2 ≠ 0 := by omega
    rcases hp with hp | hp <;> simp [this, hp]
  refine ⟨h2, ?_⟩
  rw [show (8 : ℤ) = 2 * 2 * 2 by norm_num, jacobiSym.mul_left, jacobiSym.mul_left, h2]
  norm_num

/-- `2` and `8` with signs `(-1, -1)` satisfy the sign condition: the only nonempty subproduct
that is a square is `2 · 8 = 16`, with sign product `1`. -/
theorem signCondition_two_eight : SignCondition ![(2 : ℤ), 8] (fun _ ↦ -1) := by
  intro S hS
  have h2 : ¬ IsSquare (2 : ℚ) := by
    rw [show (2 : ℚ) = ((2 : ℤ) : ℚ) by norm_num, Rat.isSquare_intCast_iff]
    decide +kernel
  have h8 : ¬ IsSquare (8 : ℚ) := by
    rw [show (8 : ℚ) = ((8 : ℤ) : ℚ) by norm_num, Rat.isSquare_intCast_iff]
    decide +kernel
  have hS' : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = Finset.univ := by
    clear hS
    revert S
    decide
  rcases hS' with rfl | rfl | rfl | rfl
  · simp
  · exact absurd (by simpa using hS) h2
  · exact absurd (by simpa using hS) h8
  · simp

/-- **No integers.** For the empty family the sign condition holds, and every prime has the
(empty) prescribed symbols. -/
example : SignCondition (Fin.elim0 : Fin 0 → ℤ) Fin.elim0 ∧
    {𝔭 : HeightOneSpectrum (𝓞 ℚ) |
      ∀ i, jacobiSym ((Fin.elim0 : Fin 0 → ℤ) i) (Ideal.absNorm 𝔭.asIdeal) =
        (Fin.elim0 : Fin 0 → ℤˣ) i} = Set.univ :=
  ⟨fun S _ ↦ by simp [Subsingleton.elim S ∅], by
    ext 𝔭; simp⟩

end TauCeti.Examples.Multiquadratic.SignCondition
