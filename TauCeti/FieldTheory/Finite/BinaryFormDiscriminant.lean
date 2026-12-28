/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import TauCeti.RingTheory.Polynomial.Monic.Squarefree
public import TauCeti.RingTheory.Polynomial.Resultant.FormDiscriminant
import Mathlib.FieldTheory.Perfect

/-!
# Binary forms with nonzero discriminant over a finite field

A binary form of degree `n` over a field `K` is a polynomial `G` of degree at most `n`, and its
discriminant is `Polynomial.formDiscr n G`. For `n ≥ 2` this discriminant is nonzero exactly when
`G` is squarefree of degree `n` or `n - 1`, the second case being a form with a simple root at
infinity (`Polynomial.formDiscr_ne_zero_iff`, finite fields being perfect). Counting squarefree
polynomials of a given degree over a finite field with `q` elements
(`Polynomial.ncard_setOf_squarefree_natDegree_eq`, `Polynomial.ncard_monicSquarefreePolysOfDegree`)
shows that `(q - 1)(q ^ n - q ^ (n - 2))` binary forms of degree `n ≥ 3` have nonzero
discriminant, and `(q - 1) q ^ 2` binary quadratic forms do. In proportion, a binary form of
degree `n ≥ 3` has nonzero discriminant with probability `(1 - 1/q)(1 - 1/q²)`, and a binary
quadratic form with probability `1 - 1/q`. Over `𝔽_p` these are the probabilities that an integral
binary form has discriminant prime to `p`, the valuation-zero part of the local densities of
binary forms with squarefree discriminant.

For quartics the count is `TauCeti.BinaryQuartic.ncard_setOf_disc_ne_zero`, and for even degree
`2g + 2` it is `TauCeti.card_hyperellipticPolynomials`; this file treats every degree.

## Main results

* `Polynomial.ncard_setOf_formDiscr_ne_zero`: for `n ≥ 2` the number of binary forms of degree
  `n` with nonzero discriminant is `(q - 1)(s_n + s_(n-1))`, where `s_d` counts the monic
  squarefree polynomials of degree `d`.
* `Polynomial.ncard_setOf_formDiscr_ne_zero_of_three_le`: for `n ≥ 3` it is
  `(q - 1)(q ^ n - q ^ (n - 2))`.
* `Polynomial.ncard_setOf_formDiscr_two_ne_zero`: for `n = 2` it is `(q - 1) q ^ 2`.

## References

* M. Bhargava, A. Shankar and X. Wang, *Squarefree values of polynomial discriminants II*,
  Forum Math. Pi 13 (2025), e17, Appendix A.
-/

public section

namespace Polynomial

variable (K : Type*) [Field K] [Finite K]

/-- **Binary forms with nonzero discriminant over a finite field.** For `n ≥ 2`, the polynomials
of degree at most `n` whose discriminant as a binary form of degree `n` is nonzero are the
squarefree polynomials of degree `n` or `n - 1`. Over a finite field with `q` elements there are
`(q - 1)(s_n + s_(n-1))` of them, where `s_d` is the number of monic squarefree polynomials of
degree `d`. -/
theorem ncard_setOf_formDiscr_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    {G : K[X] | G.natDegree ≤ n ∧ G.formDiscr n ≠ 0}.ncard =
      (Nat.card K - 1) * ((monicSquarefreePolysOfDegree K n).ncard +
        (monicSquarefreePolysOfDegree K (n - 1)).ncard) := by
  let T (d : ℕ) : Set K[X] := {G | Squarefree G ∧ G.natDegree = d}
  have hS : {G : K[X] | G.natDegree ≤ n ∧ G.formDiscr n ≠ 0} = T n ∪ T (n - 1) := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_union, T]
    constructor
    · rintro ⟨hG, h⟩
      obtain ⟨hsq, hd⟩ := (formDiscr_ne_zero_iff hn hG).1 h
      rw [PerfectField.separable_iff_squarefree] at hsq
      rcases (show G.natDegree = n ∨ G.natDegree = n - 1 by omega) with h | h
      exacts [.inl ⟨hsq, h⟩, .inr ⟨hsq, h⟩]
    · rintro (⟨hsq, hd⟩ | ⟨hsq, hd⟩) <;>
        exact ⟨by omega, (formDiscr_ne_zero_iff hn (by omega)).2
          ⟨PerfectField.separable_iff_squarefree.2 hsq, by omega⟩⟩
  -- Both pieces consist of polynomials of degree at most `n`, of which there are finitely many.
  have hfin : {G : K[X] | G.natDegree ≤ n}.Finite :=
    (Set.finite_range (Subtype.val : degreeLT K (n + 1) → K[X])).subset fun G hG ↦
      ⟨⟨G, mem_degreeLT_succ_iff_natDegree_le.2 hG⟩, rfl⟩
  have hdisj : Disjoint (T n) (T (n - 1)) :=
    Set.disjoint_left.2 fun G (h₁ : _ ∧ _) (h₂ : _ ∧ _) ↦ by omega
  rw [hS, Set.ncard_union_eq hdisj (hfin.subset fun G (hG : _ ∧ _) ↦ hG.2.le)
      (hfin.subset fun G (hG : _ ∧ _) ↦ by simp only [Set.mem_ofPred_eq]; omega),
    ncard_setOf_squarefree_natDegree_eq, ncard_setOf_squarefree_natDegree_eq, Nat.mul_add]

/-- **Binary forms of degree at least three with nonzero discriminant.** Over a finite field with
`q` elements and for `n ≥ 3`, there are `(q - 1)(q ^ n - q ^ (n - 2))` polynomials of degree at
most `n` with nonzero discriminant as a binary form of degree `n`: a proportion
`(1 - 1/q)(1 - 1/q²)` of all `q ^ (n + 1)` binary forms of degree `n`. -/
theorem ncard_setOf_formDiscr_ne_zero_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    {G : K[X] | G.natDegree ≤ n ∧ G.formDiscr n ≠ 0}.ncard =
      (Nat.card K - 1) * (Nat.card K ^ n - Nat.card K ^ (n - 2)) := by
  rw [ncard_setOf_formDiscr_ne_zero K (by omega), ncard_monicSquarefreePolysOfDegree K (by omega),
    ncard_monicSquarefreePolysOfDegree K (show 2 ≤ n - 1 by omega), show n - 1 - 1 = n - 2 by omega,
    tsub_add_tsub_cancel (Nat.pow_le_pow_right Nat.card_pos (by omega))
      (Nat.pow_le_pow_right Nat.card_pos (by omega))]

/-- **Binary quadratic forms with nonzero discriminant.** Over a finite field with `q` elements
there are `(q - 1) q ^ 2` polynomials of degree at most two with nonzero discriminant as a binary
quadratic form: a proportion `1 - 1/q` of all `q ^ 3` binary quadratic forms. -/
theorem ncard_setOf_formDiscr_two_ne_zero :
    {G : K[X] | G.natDegree ≤ 2 ∧ G.formDiscr 2 ≠ 0}.ncard = (Nat.card K - 1) * Nat.card K ^ 2 := by
  rw [ncard_setOf_formDiscr_ne_zero K le_rfl, ncard_monicSquarefreePolysOfDegree K le_rfl,
    ncard_monicSquarefreePolysOfDegree_one, show 2 - 1 = 1 from rfl, pow_one,
    Nat.sub_add_cancel (Nat.le_self_pow two_ne_zero _)]

end Polynomial
