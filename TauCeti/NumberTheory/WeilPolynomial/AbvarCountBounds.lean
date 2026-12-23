/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilPolynomial.PointCount
import TauCeti.NumberTheory.WeilPolynomial.RealWeil

/-!
# The sign and the bounds of the abelian counts of a symmetric Weil polynomial

Let `P` be a Weil `q`-polynomial which is `q`-symmetric of genus `g`
(`TauCeti.IsWeilSymmetric`). Its abelian counts `A_r = ∏ (1 - αᵢ ^ r)` are nonnegative, so that
the bounds for `|A_r|` become bounds for `A_r`.

## Main results

* `TauCeti.IsWeilPolynomial.virtualAbvarCount_nonneg`,
  `TauCeti.IsWeilPolynomial.virtualAbvarCount_mem_Icc`: for a symmetric Weil polynomial of genus
  `g`, `(√q ^ r - 1) ^ (2 g) ≤ A_r ≤ (√q ^ r + 1) ^ (2 g)`.

## References

* W. C. Waterhouse, *Abelian varieties over finite fields*, Ann. Sci. École Norm. Sup. (4) 2
  (1969), Chapter 2.
-/

public section

namespace TauCeti

open Polynomial

/-- **The abelian counts are nonnegative.** If `P` is a Weil `q`-polynomial which is
`q`-symmetric of genus `g`, then `0 ≤ A_r` for every `r`. -/
theorem IsWeilPolynomial.virtualAbvarCount_nonneg {q g : ℕ} {P : ℤ[X]}
    (hP : IsWeilPolynomial q P) (hs : IsWeilSymmetric q g P) (r : ℕ) :
    0 ≤ virtualAbvarCount hP.monic r := by
  rw [virtualAbvarCount_def]
  exact (hP.weilPower r).eval_one_nonneg (hs.weilPower hP.monic r)

/-- **The bounds for the abelian counts.** If `P` is a Weil `q`-polynomial which is
`q`-symmetric of genus `g`, then `(√q ^ r - 1) ^ (2 g) ≤ A_r ≤ (√q ^ r + 1) ^ (2 g)` for
every `r`. -/
theorem IsWeilPolynomial.virtualAbvarCount_mem_Icc {q g : ℕ} {P : ℤ[X]}
    (hP : IsWeilPolynomial q P) (hs : IsWeilSymmetric q g P) (r : ℕ) :
    (virtualAbvarCount hP.monic r : ℝ) ∈
      Set.Icc ((Real.sqrt q ^ r - 1) ^ (2 * g)) ((Real.sqrt q ^ r + 1) ^ (2 * g)) := by
  have h0 : (0 : ℝ) ≤ virtualAbvarCount hP.monic r :=
    Int.cast_nonneg (hP.virtualAbvarCount_nonneg hs r)
  rw [← hs.natDegree_eq, Set.mem_Icc]
  have hlo := hP.le_abs_virtualAbvarCount r
  have hhi := hP.abs_virtualAbvarCount_le r
  rw [abs_of_nonneg h0] at hlo hhi
  exact ⟨hlo, hhi⟩

end TauCeti
