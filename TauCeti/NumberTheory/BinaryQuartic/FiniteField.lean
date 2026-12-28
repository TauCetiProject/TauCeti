/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Set.Card
public import TauCeti.NumberTheory.BinaryQuartic.Basic
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.NumberTheory.BinaryQuartic.Dehomogenize
import TauCeti.RingTheory.Polynomial.Monic.Squarefree

/-!
# Nonsingular binary quartic forms over a finite field

Over a finite field `𝔽_q` there are `q² (q + 1) (q - 1)²` binary quartic forms with nonzero
discriminant, in every characteristic. This is the count of nonsingular quartics that Bhargava
and Shankar compare with the size of `PGL₂(𝔽_q)` times the number of invariant pairs `(I, J)` of
nonzero discriminant, in order to show that every nonsingular quartic over `𝔽_p` is soluble.

A form `f` has `Δ(f) ≠ 0` exactly when its dehomogenization `f(X, 1)` is squarefree of degree
four or three (`TauCeti.BinaryQuartic.disc_ne_zero_iff`, finite fields being perfect). The
dehomogenization identifies binary quartics with the polynomials of degree at most four, and
there are `(q - 1)(q⁴ - q²)` squarefree polynomials of degree four or three
(`Polynomial.ncard_setOf_squarefree_natDegree_eq_or_eq_sub_one_of_three_le`).

## References

* M. Bhargava, A. Shankar, *Binary quartic forms having bounded invariants, and the
  boundedness of the average rank of elliptic curves*, Ann. of Math. 181 (2015), §3.4,
  proof of Lemma 3.15.
-/

public section

open Polynomial

namespace TauCeti.BinaryQuartic

variable (K : Type*) [Field K] [Finite K]

/-- **Count of nonsingular binary quartic forms over a finite field.** Over a finite field with
`q` elements, `q² (q + 1) (q - 1)²` binary quartic forms have nonzero discriminant. -/
theorem ncard_setOf_disc_ne_zero :
    {f : BinaryQuartic K | f.disc ≠ 0}.ncard =
      Nat.card K ^ 2 * (Nat.card K + 1) * (Nat.card K - 1) ^ 2 := by
  let S : Set K[X] := {g | Squarefree g ∧ (g.natDegree = 4 ∨ g.natDegree = 4 - 1)}
  have hS : {f : BinaryQuartic K | f.disc ≠ 0} = dehomogenize ⁻¹' S := by
    ext f
    have := f.natDegree_dehomogenize_le
    simp only [Set.mem_ofPred_eq, disc_ne_zero_iff, PerfectField.separable_iff_squarefree,
      Set.mem_preimage, S]
    by_cases hsq : Squarefree f.dehomogenize
    · simp only [hsq, true_and, and_true]
      omega
    · simp [hsq]
  have hrange : S ⊆ Set.range dehomogenize := by
    rw [range_dehomogenize]
    rintro g ⟨-, hg⟩
    rw [Set.mem_ofPred_eq]
    omega
  rw [hS, Set.ncard_preimage_of_injective_subset_range dehomogenize_injective hrange,
    ncard_setOf_squarefree_natDegree_eq_or_eq_sub_one_of_three_le K (by norm_num)]
  -- With `q = r + 1`, `r ((r + 1)⁴ - (r + 1)²)` is `(r + 1)² (r + 2) r²`.
  obtain ⟨r, hr⟩ : ∃ r, Nat.card K = r + 1 := Nat.exists_eq_succ_of_ne_zero Nat.card_pos.ne'
  rw [hr, Nat.add_sub_cancel, Nat.sub_eq_of_eq_add (show (r + 1) ^ 4 =
    r * (r + 2) * (r + 1) ^ 2 + (r + 1) ^ (4 - 2) by ring)]
  ring

end TauCeti.BinaryQuartic
