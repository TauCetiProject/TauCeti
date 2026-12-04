/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.RestrictedRamification.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.OfSquarefree
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant

/-!
# Check: Hermite's finiteness needs `S` to be finite

Hermite's theorem `TauCeti.RestrictedRamification.finite_unramifiedOutside_of_finrank_le` says
that for a finite set `S` of finite places of a number field `K`, only finitely many subextensions
of `Ω / K` of degree at most `n` are unramified outside `S`. Finiteness of `S` is needed: when `S`
contains every finite place of `ℚ`, the condition is empty, and the quadratic fields `ℚ(√q)`, `q`
prime, are pairwise distinct subfields of an algebraically closed `Ω`, all admitted for `n = 2`.

The fields `ℚ(√q)` are told apart by their discriminants
(`TauCeti.Multiquadratic.discr_adjoin_singleton_eq_fundamentalDiscriminant`): `ℚ(√q)` has
discriminant `q` or `4q`, which determines the prime `q`.
-/

public section

open IntermediateField IsDedekindDomain Module

open scoped NumberField

namespace TauCeti.Examples.RestrictedRamification

open TauCeti.Multiquadratic TauCeti.RestrictedRamification

/-- The fundamental discriminant of a prime determines the prime: `q` or `4q` equals `r` or `4r`
only for `q = r`. -/
theorem eq_of_fundamentalDiscriminant_eq {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (h : fundamentalDiscriminant (q : ℤ) = fundamentalDiscriminant (r : ℤ)) : q = r := by
  -- A prime is not four times a prime.
  have key {a b : ℕ} (ha : a.Prime) : (a : ℤ) ≠ 4 * b := fun hab ↦ by
    rcases ha.eq_one_or_self_of_dvd 2 ⟨2 * b, by omega⟩ with h | h <;> omega
  by_cases h₁ : (q : ℤ) % 4 = 1 <;> by_cases h₂ : (r : ℤ) % 4 = 1
  · rw [fundamentalDiscriminant_of_mod_four_eq_one h₁,
      fundamentalDiscriminant_of_mod_four_eq_one h₂] at h
    exact_mod_cast h
  · rw [fundamentalDiscriminant_of_mod_four_eq_one h₁,
      fundamentalDiscriminant_of_mod_four_ne_one h₂] at h
    exact (key hq h).elim
  · rw [fundamentalDiscriminant_of_mod_four_ne_one h₁,
      fundamentalDiscriminant_of_mod_four_eq_one h₂] at h
    exact (key hr h.symm).elim
  · rw [fundamentalDiscriminant_of_mod_four_ne_one h₁,
      fundamentalDiscriminant_of_mod_four_ne_one h₂] at h
    omega

variable {Ω : Type*} [Field Ω] [CharZero Ω]

/-- A square root `x` of a prime `q` generates a field `ℚ(x)` of discriminant `q` or `4q`. -/
theorem discr_adjoin_sqrt_prime {q : ℕ} (hq : q.Prime) {x : Ω} (hx : x ^ 2 = q) :
    let hxint : IsIntegral ℚ x := IsIntegral.of_pow (n := 2) (by norm_num) (by
      rw [hx, ← map_natCast (algebraMap ℚ Ω)]
      exact isIntegral_algebraMap)
    letI : NumberField ℚ⟮x⟯ := { to_finiteDimensional := adjoin.finiteDimensional hxint }
    NumberField.discr ℚ⟮x⟯ = fundamentalDiscriminant (q : ℤ) := by
  have hq' : Prime (q : ℤ) := Nat.prime_iff_prime_int.1 hq
  exact discr_adjoin_singleton_eq_fundamentalDiscriminant hq'.squarefree (by simpa using hx)
    (by rw [Rat.isSquare_intCast_iff]; exact hq'.not_isSquare)

/-- Square roots of distinct primes generate distinct subfields `ℚ(√q) ≠ ℚ(√r)`. -/
theorem adjoin_sqrt_prime_injective {q r : ℕ} (hq : q.Prime) (hr : r.Prime) {x y : Ω}
    (hx : x ^ 2 = q) (hy : y ^ 2 = r) (h : ℚ⟮x⟯ = ℚ⟮y⟯) : q = r := by
  have hdx := discr_adjoin_sqrt_prime hq hx
  have hdy := discr_adjoin_sqrt_prime hr hy
  extract_lets hxint at hdx
  extract_lets hyint at hdy
  let _ : NumberField ℚ⟮x⟯ := { to_finiteDimensional := adjoin.finiteDimensional hxint }
  let _ : NumberField ℚ⟮y⟯ := { to_finiteDimensional := adjoin.finiteDimensional hyint }
  refine eq_of_fundamentalDiscriminant_eq hq hr ?_
  rw [← hdx, ← hdy]
  exact NumberField.discr_eq_discr_of_algEquiv _ (IntermediateField.equivOfEq h)

/-- A square root `x` of a rational number generates a field `ℚ(x)` of degree at most `2`. -/
theorem finrank_adjoin_le_two_of_sq_eq {x : Ω} {a : ℚ} (hx : x ^ 2 = algebraMap ℚ Ω a) :
    FiniteDimensional ℚ ℚ⟮x⟯ ∧ finrank ℚ ℚ⟮x⟯ ≤ 2 := by
  have hp : (Polynomial.X ^ 2 - Polynomial.C a : Polynomial ℚ) ≠ 0 :=
    (Polynomial.monic_X_pow_sub_C a two_ne_zero).ne_zero
  have hroot : Polynomial.aeval x (Polynomial.X ^ 2 - Polynomial.C a) = 0 := by
    simp [hx]
  have hint : IsIntegral ℚ x := ⟨_, Polynomial.monic_X_pow_sub_C a two_ne_zero, by
    rwa [← Polynomial.aeval_def]⟩
  refine ⟨adjoin.finiteDimensional hint, ?_⟩
  rw [adjoin.finrank hint]
  have := minpoly.degree_le_of_ne_zero ℚ x hp hroot
  rw [Polynomial.degree_X_pow_sub_C two_pos] at this
  exact_mod_cast (Polynomial.natDegree_le_iff_degree_le.2 this)

variable [Algebra ℚ Ω] [IsAlgClosed Ω]

/-- **Hermite's finiteness needs a finite `S`.** When `S` is the set of all finite places of `ℚ`,
infinitely many subextensions of `Ω / ℚ` of degree at most `2` are unramified outside `S`: the
fields `ℚ(√q)`, `q` prime, are pairwise distinct. Compare
`TauCeti.RestrictedRamification.finite_unramifiedOutside_of_finrank_le`. -/
theorem infinite_unramifiedOutside_univ_finrank_le_two :
    {L : IntermediateField ℚ Ω | FiniteDimensional ℚ L ∧ finrank ℚ L ≤ 2 ∧
      ∀ v ∉ (Set.univ : Set (HeightOneSpectrum (𝓞 ℚ))),
        Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal}.Infinite := by
  -- The `ℚ`-algebra structure on `Ω` is unique; use the canonical one of a characteristic-zero
  -- field, in which the discriminants are computed.
  obtain rfl : ‹Algebra ℚ Ω› = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  choose root hroot using fun q : {q : ℕ // q.Prime} ↦
    IsAlgClosed.exists_pow_nat_eq ((q : ℕ) : Ω) two_pos
  have : Infinite {q : ℕ // q.Prime} := Nat.infinite_setOfPred_prime.to_subtype
  refine Set.infinite_of_injective_forall_mem (f := fun q ↦ ℚ⟮root q⟯)
    (fun q r h ↦ Subtype.ext
      (adjoin_sqrt_prime_injective q.property r.property (hroot q) (hroot r) h))
    fun q ↦ ?_
  obtain ⟨hfin, hle⟩ := finrank_adjoin_le_two_of_sq_eq (a := (q : ℕ)) (by
    rw [hroot q, map_natCast])
  exact ⟨hfin, hle, fun v hv ↦ (hv (Set.mem_univ v)).elim⟩

end TauCeti.Examples.RestrictedRamification
