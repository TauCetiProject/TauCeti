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
import TauCeti.FieldTheory.Finite.BinaryFormDiscriminant
import TauCeti.NumberTheory.BinaryQuartic.Dehomogenize

/-!
# Nonsingular binary quartic forms over a finite field

Over a finite field `𝔽_q` there are `q² (q + 1) (q - 1)²` binary quartic forms with nonzero
discriminant, in every characteristic. This is the count of nonsingular quartics that Bhargava
and Shankar compare with the size of `PGL₂(𝔽_q)` times the number of invariant pairs `(I, J)` of
nonzero discriminant, in order to show that every nonsingular quartic over `𝔽_p` is soluble.

The discriminant `Δ(f)` is the discriminant of `f(X, 1)` as a binary form of degree four
(`TauCeti.BinaryQuartic.disc_eq_formDiscr_dehomogenize`), and the dehomogenization identifies
binary quartics with the polynomials of degree at most four. So this is the case `n = 4` of the
count of `(q - 1)(qⁿ - qⁿ⁻²)` binary forms of degree `n ≥ 3` with nonzero discriminant
(`Polynomial.ncard_setOf_formDiscr_ne_zero_of_three_le`).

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
  let S : Set K[X] := {g | g.natDegree ≤ 4 ∧ g.formDiscr 4 ≠ 0}
  have hS : {f : BinaryQuartic K | f.disc ≠ 0} = dehomogenize ⁻¹' S := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, disc_eq_formDiscr_dehomogenize,
      natDegree_dehomogenize_le, true_and]
  have hrange : S ⊆ Set.range dehomogenize := by
    rw [range_dehomogenize]
    exact Set.ofPred_subset_ofPred.2 fun _ hg ↦ hg.1
  rw [hS, Set.ncard_preimage_of_injective_subset_range dehomogenize_injective hrange,
    ncard_setOf_formDiscr_ne_zero_of_three_le K (by norm_num)]
  -- With `q = r + 1`, `r ((r + 1)⁴ - (r + 1)²)` is `(r + 1)² (r + 2) r²`.
  obtain ⟨r, hr⟩ : ∃ r, Nat.card K = r + 1 := Nat.exists_eq_succ_of_ne_zero Nat.card_pos.ne'
  rw [hr, Nat.add_sub_cancel, Nat.sub_eq_of_eq_add (show (r + 1) ^ 4 =
    r * (r + 2) * (r + 1) ^ 2 + (r + 1) ^ (4 - 2) by ring)]
  ring

end TauCeti.BinaryQuartic
