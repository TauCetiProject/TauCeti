/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HilbertSymbol.Conic
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.OfSquarefree
import TauCeti.NumberTheory.HilbertSymbol.RationalConic
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.LocalSquareClass
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Values
import TauCeti.NumberTheory.QuadraticForm.Global.Ternary.Rat

/-!
# Rational points on conics in terms of the discriminants of the coefficients

Let `a` and `b` be integers. The conic `a x² + b y² = 1` has a rational point as soon as every prime
that ramifies in one of the fields `ℚ(√a)`, `ℚ(√b)` splits in the other. At a prime `p` that splits
in one of the fields, one of the coefficients is a nonzero square in `ℚ_p`; at a prime that ramifies
in neither, the conic has a point over `ℚ_p` by the formulas for the Hilbert symbol. So the conic
has a point over every `ℚ_p`, and the Hasse principle `Rat.conicSymbol_eq_one_iff_forall_padic`
gives a rational point.

Ramification and splitting are expressed by `TauCeti.Multiquadratic.fundamentalDiscriminant` and the
Kronecker symbol, which makes sense for all integers and has the usual meaning for squarefree ones.

## Main results

* `TauCeti.conicSymbol_eq_one_of_forall_kroneckerSym_eq_one`: the criterion above.

## References

* P. Stevenhagen, *Rédei reciprocity, governing fields, and negative Pell*, Math. Proc.
  Cambridge Philos. Soc. 172 (2022), Lemma 4.2;
  [arXiv:1806.06250](https://arxiv.org/abs/1806.06250).
-/

public section

open TauCeti.Multiquadratic

namespace TauCeti

/-- **Solubility.** Let `a` and `b` be integers such that every prime dividing the discriminant of
one of the fields `ℚ(√a)`, `ℚ(√b)` splits in the other. Then the conic `a x² + b y² = 1` has a
rational point. Here the discriminants are given by `TauCeti.Multiquadratic.fundamentalDiscriminant`
and splitting by the Kronecker symbol; for squarefree `a` and `b` they have their usual meaning. -/
theorem conicSymbol_eq_one_of_forall_kroneckerSym_eq_one {a b : ℤ}
    (hab : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ fundamentalDiscriminant a →
      kroneckerSym (fundamentalDiscriminant b) p = 1)
    (hba : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ fundamentalDiscriminant b →
      kroneckerSym (fundamentalDiscriminant a) p = 1) : conicSymbol ℚ (a : ℚ) b = 1 := by
  rw [Rat.conicSymbol_eq_one_iff_forall_padic]
  intro p hp
  rw [Rat.cast_intCast, Rat.cast_intCast]
  -- An integer whose Kronecker symbol at `p` is `1` is not divisible by `p`, so it is not zero.
  have hne {d : ℤ} (h : kroneckerSym (fundamentalDiscriminant d) p = 1) : (d : ℚ_[p]) ≠ 0 :=
    Int.cast_ne_zero.mpr fun h0 ↦ not_dvd_of_kroneckerSym_fundamentalDiscriminant_ne_zero
      hp.out.ne_one (h.trans_ne one_ne_zero) (h0 ▸ dvd_zero _)
  by_cases hpa : (p : ℤ) ∣ fundamentalDiscriminant a
  · have h := hab p hp.out hpa
    exact conicSymbol_eq_one_of_isSquare_right _ (hne h)
      (isSquare_intCast_padic_of_kroneckerSym_fundamentalDiscriminant_eq_one h)
  by_cases hpb : (p : ℤ) ∣ fundamentalDiscriminant b
  · have h := hba p hp.out hpb
    exact conicSymbol_eq_one_of_isSquare_left _ (hne h)
      (isSquare_intCast_padic_of_kroneckerSym_fundamentalDiscriminant_eq_one h)
  · exact conicSymbol_padic_eq_one_of_not_dvd_fundamentalDiscriminant hpa hpb

end TauCeti
