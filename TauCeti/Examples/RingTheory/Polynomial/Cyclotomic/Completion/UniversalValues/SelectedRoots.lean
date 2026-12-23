/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.UniversalValues.SelectedRoots
import TauCeti.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Evaluation uniqueness at selected roots: examples

Over `ℤ` every cyclotomic polynomial is irreducible over `ℚ`, and the order one is adjacent to every
prime. So an element of the Habiro ring `ℤ[q]^{n > 0}` is determined by its values at the primitive
roots `exp (2 π i / p)` in `ℂ`, `p` prime. For a subring `R` of an algebraic closure of `ℚ`,
irreducibility over the fraction field of `R` is enough for Habiro's Theorem 6.2. The roots are
taken in the algebraic closure, which is a faithful `R`-algebra.

The empty family of roots detects no element of the Habiro ring. Selected-root evaluation sends `q`,
`q ^ 2` and `1 - q` to `ζ`, `ζ ^ 2` and `1 - ζ`.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, Theorem 6.2.
-/

open Polynomial

namespace TauCeti.Examples

open CycloCompletion

/-- Over `ℤ`, an element of the Habiro ring is determined by its values at the primitive roots
`exp (2 π i / p)` in `ℂ`, `p` prime. -/
example : Function.Injective (AlgHom.pi fun p : {p : ℕ | p.Prime} ↦
    evalRoot (R := ℤ) (S := {n | 0 < n}) p.property.pos (Complex.exp (2 * Real.pi * Complex.I / p))
      (by
        have : NeZero (p : ℕ) := ⟨p.property.ne_zero⟩
        exact (Complex.isPrimitiveRoot_exp p p.property.ne_zero).aeval_cyclotomic)) :=
  pi_evalRoot_injective (F := ℚ) (T := {p | p.Prime}) isCycloAdjConnected_int_pos
    (fun _ hp ↦ hp.pos) Nat.one_pos (Nat.infinite_setOfPred_prime.mono fun p hp ↦ ⟨hp, by
      simpa using (cycloAdjacent_self_mul_prime_pow_iff one_ne_zero hp one_ne_zero).2
        hp.isHausdorff_int_span_singleton⟩) _ _ fun p ↦ cyclotomic.irreducible_rat p.property.pos

/-- Habiro's Theorem 6.2 over a subring `R` of an algebraic closure of `ℚ`, with irreducibility over
the fraction field of `R`. -/
example (R : Subring (AlgebraicClosure ℚ)) {S T : Set ℕ} (hS : IsCycloAdjConnected R S)
    (hTS : T ⊆ S) {n : ℕ} (hn : n ∈ S) (hadj : {m | m ∈ T ∧ CycloAdjacent R n m}.Infinite)
    (ζ : T → AlgebraicClosure ℚ) (hζ : ∀ m : T, aeval (ζ m) (cyclotomic (m : ℕ) R) = 0)
    (hirr : ∀ m : T, Irreducible (cyclotomic (m : ℕ) (FractionRing R))) :
    Function.Injective (AlgHom.pi fun m : T ↦ evalRoot (hTS m.property) (ζ m) (hζ m)) := by
  have : Algebra.IsAlgebraic ℤ R := ⟨fun x ↦ (isAlgebraic_algHom_iff R.subtype.toIntAlgHom
    Subtype.val_injective).1 ((IsFractionRing.isAlgebraic_iff ℤ ℚ _).2
      (Algebra.IsAlgebraic.isAlgebraic _))⟩
  exact pi_evalRoot_injective hS hTS hn hadj ζ hζ hirr

/-- No element of the Habiro ring is detected by the empty family of roots. -/
example : ¬Function.Injective (AlgHom.pi fun m : (∅ : Set ℕ) ↦
    evalRoot (R := ℤ) (S := {n | 0 < n}) (B := ℂ) (n := m) m.property.elim 0 m.property.elim) := by
  have := nontrivial_of_pos (R := ℤ) (S := {n | 0 < n}) Nat.one_pos Nat.one_pos
  exact fun h ↦ one_ne_zero (h (Subsingleton.elim _ _))

/-- Selected-root evaluation sends `q`, `q ^ 2` and `1 - q` to `ζ`, `ζ ^ 2` and `1 - ζ`. -/
example {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] {S : Set ℕ} {n : ℕ} (hn : n ∈ S)
    {ζ : B} (hζ : aeval ζ (cyclotomic n R) = 0) :
    evalRoot hn ζ hζ (fromPoly R S X) = ζ ∧ evalRoot hn ζ hζ (fromPoly R S (X ^ 2)) = ζ ^ 2 ∧
      evalRoot hn ζ hζ (fromPoly R S (1 - X)) = 1 - ζ := by
  simp

end TauCeti.Examples
