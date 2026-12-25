/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.FieldTheory.Finite.Extension
import TauCeti.RingTheory.Norm.Generic

/-!
# Norm forms and the sharpness of Warning's first theorem

Over a finite field `𝔽_q`, the norm form `Module.Basis.normForm` of the extension of degree `n`
is a form of degree `n` in `n` variables whose only zero is `0`. Its number of zeros is `1`,
which the characteristic does not divide: Warning's first theorem (Mathlib's
`char_dvd_card_solutions_of_sum_lt`) fails for forms of degree `d = n`, and Warning's second theorem
gives only `N ≥ 1` there.

## Main results

* `MvPolynomial.exists_isHomogeneous_eval_eq_zero_iff`: over a finite field, for every `n` there
  is a form of degree `n` in `n` variables whose only zero is `0` (Lidl–Niederreiter,
  Example 6.7).

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge University Press, 1997,
  Example 6.7, pp. 272–273.
* The proof is adapted from B. Braams, `lean-POLY`, file
  `POLY/FiniteField/ChevalleyWarning.lean`, <https://github.com/bjbraams/lean-POLY>.
-/

public section

namespace MvPolynomial

/-- **Sharpness of `d < n` in Warning's first theorem** (Lidl–Niederreiter, Example 6.7): over a
finite field, for every `n` there is a form of degree `n` in `n` variables whose only zero is
`0`, the norm form of the extension of degree `n`. For `n = 0` it is the zero polynomial on the
one-point space. -/
theorem exists_isHomogeneous_eval_eq_zero_iff {K : Type*} [Field K] [Finite K] (n : ℕ) :
    ∃ f : MvPolynomial (Fin n) K,
      f.IsHomogeneous n ∧ ∀ x : Fin n → K, eval x f = 0 ↔ x = 0 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact ⟨0, isHomogeneous_zero _ _ _, fun x ↦ by simp [Subsingleton.elim x 0]⟩
  have := Fact.mk (CharP.char_is_prime K (ringChar K))
  have : NeZero n := ⟨hn.ne'⟩
  let b : Module.Basis (Fin n) K (FiniteField.Extension K (ringChar K) n) :=
    Module.finBasisOfFinrankEq K _ (FiniteField.finrank_extension K (ringChar K) n)
  exact ⟨b.normForm, by simpa using b.isHomogeneous_normForm, b.eval_normForm_eq_zero_iff⟩

end MvPolynomial
