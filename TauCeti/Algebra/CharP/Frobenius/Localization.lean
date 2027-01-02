/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import TauCeti.Algebra.CharP.Frobenius.Image
import TauCeti.Algebra.CharP.Lemmas

/-!
# Frobenius and localization

Let `R` be a commutative ring and `J` a prime ideal of `R`. If `R` has prime characteristic `p`,
so does its localization `R_J`, since `R_J` is a nontrivial ring receiving a ring map from `R`.
Frobenius of `R` sends the complement of `J` to itself, because `J` is its own preimage under
Frobenius (`Ideal.IsPrime.comap_frobenius`), and the induced endomorphism of `R_J` is Frobenius of
`R_J`.

For any localization `B` of a commutative `R`-algebra `A` at a submonoid `S` and any `p : ℕ`,
the Frobenius image of `B` consists of the elements `a / s ^ p` with `a ∈ frobeniusImage R A p`
and `s ∈ S` (`TauCeti.mem_frobeniusImage_iff_of_isLocalization`). For `p ≠ 0`, this reflects
that inverting `s` is the same as inverting `s ^ p`, which lies in `frobeniusImage R A p`.
This is what makes Cartier descent a Zariski-local statement (Katz, Theorem 5.1).

## Main results

* `TauCeti.charP_localization_atPrime`: the localization of a ring of prime characteristic `p`
  at a prime ideal has characteristic `p`.
* `TauCeti.localRingHom_frobenius`: Frobenius of `R` induces Frobenius of `R_J`.
* `TauCeti.mem_frobeniusImage_iff_of_isLocalization`: for any localization `B` of `A` at `S`, the
  Frobenius image of `B` consists of the elements `a / s ^ p` with `a ∈ frobeniusImage R A p` and
  `s ∈ S`.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Theorem 5.1.
  <https://www.numdam.org/item/PMIHES_1970__39__175_0/>
-/

public section

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- Localizing a ring of prime characteristic `p` at a prime ideal preserves the characteristic. -/
instance charP_localization_atPrime (p : ℕ) [Fact p.Prime] [CharP R p] (J : Ideal R)
    [J.IsPrime] : CharP (Localization.AtPrime J) p :=
  charP_of_ringHom_of_prime (algebraMap R _) p

/-- Frobenius of `R` induces Frobenius of the localization `R_J` at a prime ideal `J`. -/
theorem localRingHom_frobenius (p : ℕ) [ExpChar R p] (J : Ideal R) [J.IsPrime]
    [ExpChar (Localization.AtPrime J) p] (hJ : J = J.comap (frobenius R p)) :
    Localization.localRingHom J J (frobenius R p) hJ = frobenius (Localization.AtPrime J) p :=
  IsLocalization.ringHom_ext J.primeCompl <| RingHom.ext fun a ↦ by
    simp [Localization.localRingHom_to_map, frobenius_def]

section FrobeniusImage

variable {R A B : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B] [Algebra R A]
  [Algebra R B] [Algebra A B] [IsScalarTower R A B]

/-- An element `b` of a localization of `A` at `S` lies in the Frobenius image if and only if
`b = a / s ^ p` with `a` in the Frobenius image of `A` and `s ∈ S`. -/
theorem mem_frobeniusImage_iff_of_isLocalization (S : Submonoid A) [IsLocalization S B] {p : ℕ}
    {b : B} : b ∈ frobeniusImage R B p ↔
      ∃ a ∈ frobeniusImage R A p, ∃ s ∈ S, algebraMap A B s ^ p * b = algebraMap A B a := by
  constructor
  · intro hb
    induction hb using frobeniusImage_induction with
    | pow y =>
      obtain ⟨⟨a, s, hs⟩, h⟩ := IsLocalization.surj S y
      exact ⟨a ^ p, pow_mem_frobeniusImage R A p a, s, hs, by
        rw [map_pow, ← h, mul_pow, mul_comm]⟩
    | algebraMap r =>
      exact ⟨algebraMap R A r, Subalgebra.algebraMap_mem _ r, 1, S.one_mem, by
        rw [map_one, one_pow, one_mul, IsScalarTower.algebraMap_apply R A B]⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨a, ha, s, hs, h⟩, a', ha', t, ht, h'⟩ := hx, hy
      have hpow := pow_mem_frobeniusImage R A p
      refine ⟨t ^ p * a + s ^ p * a', add_mem (mul_mem (hpow t) ha) (mul_mem (hpow s) ha'),
        s * t, S.mul_mem hs ht, ?_⟩
      simp only [map_add, map_mul, map_pow, ← h, ← h']
      ring
    | mul x y _ _ hx hy =>
      obtain ⟨⟨a, ha, s, hs, h⟩, a', ha', t, ht, h'⟩ := hx, hy
      refine ⟨a * a', mul_mem ha ha', s * t, S.mul_mem hs ht, ?_⟩
      rw [map_mul, map_mul, ← h, ← h']
      ring
  · rintro ⟨a, ha, s, hs, h⟩
    obtain ⟨u, hu⟩ := IsLocalization.map_units B (⟨s, hs⟩ : S)
    have hb : b = (↑u⁻¹ : B) ^ p * algebraMap A B a := by
      rw [← h, ← mul_assoc, ← mul_pow, ← hu, Units.inv_mul, one_pow, one_mul]
    exact hb ▸ mul_mem (pow_mem_frobeniusImage R B p _)
      (map_frobeniusImage_le p (IsScalarTower.toAlgHom R A B) ⟨a, ha, rfl⟩)

end FrobeniusImage

end TauCeti
