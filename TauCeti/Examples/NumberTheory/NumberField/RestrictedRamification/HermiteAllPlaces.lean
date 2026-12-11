/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.RestrictedRamification.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.FieldTheory.IntermediateField.Quadratic

/-!
# Check: Hermite's finiteness needs `S` to be finite

Hermite's theorem `TauCeti.RestrictedRamification.finite_unramifiedOutside_of_finrank_le` says
that for a finite set `S` of finite places of a number field `K`, only finitely many subextensions
of `Ω / K` of degree at most `n` are unramified outside `S`. Finiteness of `S` is needed: when `S`
contains every finite place of `ℚ`, the condition is empty, and the quadratic fields `ℚ(√q)`, `q`
prime, are pairwise distinct subfields of an algebraically closed `Ω`, all admitted for `n = 2`.

The fields `ℚ(√q)` are told apart by their radicands: equal fields `ℚ(√q) = ℚ(√r)` make `q * r`
a square (`TauCeti.IntermediateField.isSquare_mul_of_adjoin_simple_eq`), and two squarefree
integers with a square product are equal (`Int.eq_of_squarefree_of_isSquare_mul`).
-/

public section

open IntermediateField IsDedekindDomain Module

open scoped NumberField

namespace TauCeti.Examples.RestrictedRamification

variable {Ω : Type*} [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω]

/-- **Hermite's finiteness needs a finite `S`.** When `S` is the set of all finite places of `ℚ`,
infinitely many subextensions of `Ω / ℚ` of degree at most `2` are unramified outside `S`: the
fields `ℚ(√q)`, `q` prime, are pairwise distinct. Compare
`TauCeti.RestrictedRamification.finite_unramifiedOutside_of_finrank_le`. -/
theorem infinite_unramifiedOutside_univ_finrank_le_two :
    {L : IntermediateField ℚ Ω | FiniteDimensional ℚ L ∧ finrank ℚ L ≤ 2 ∧
      ∀ v ∉ (Set.univ : Set (HeightOneSpectrum (𝓞 ℚ))),
        Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal}.Infinite := by
  choose root hroot using fun q : {q : ℕ // q.Prime} ↦
    IsAlgClosed.exists_pow_nat_eq ((q : ℕ) : Ω) two_pos
  have hsq (q : {q : ℕ // q.Prime}) : root q ^ 2 = algebraMap ℚ Ω (((q : ℕ) : ℤ) : ℚ) := by
    rw [hroot q, map_intCast, Int.cast_natCast]
  have hprime (q : {q : ℕ // q.Prime}) : Prime ((q : ℕ) : ℤ) := Nat.prime_iff_prime_int.1 q.property
  have : Infinite {q : ℕ // q.Prime} := Nat.infinite_setOfPred_prime.to_subtype
  refine Set.infinite_of_injective_forall_mem (f := fun q ↦ ℚ⟮root q⟯) (fun q r h ↦ ?_) fun q ↦ ?_
  · -- Equal fields `ℚ(√q) = ℚ(√r)` make `q * r` a square, so the squarefree `q` and `r` agree.
    have hqr := TauCeti.IntermediateField.isSquare_mul_of_adjoin_simple_eq (hsq q) (hsq r) h
    rw [← Int.cast_mul, Rat.isSquare_intCast_iff] at hqr
    have := Int.eq_of_squarefree_of_isSquare_mul (hprime q).squarefree (hprime r).squarefree hqr
    exact Subtype.ext (by exact_mod_cast this)
  · -- A prime is not a square in `ℚ`, so `ℚ(√q)` is quadratic.
    have h2 : finrank ℚ ℚ⟮root q⟯ = 2 :=
      TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare (hsq q)
        (by rw [Rat.isSquare_intCast_iff]; exact (hprime q).not_isSquare)
    exact ⟨Module.finite_of_finrank_eq_succ h2, h2.le, fun v hv ↦ (hv (Set.mem_univ v)).elim⟩

end TauCeti.Examples.RestrictedRamification
