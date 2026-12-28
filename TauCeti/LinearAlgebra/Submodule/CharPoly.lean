/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.CharPoly
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.RingTheory.Length
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Algebra.Ring.QPochhammer.Polynomial
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Submodule
import TauCeti.LinearAlgebra.Submodule.QPochhammer
import TauCeti.Order.Grade.Height

/-!
# The characteristic polynomial of the lattice of subspaces

Let `V` be a vector space of dimension `n` over a division ring with `q` elements. The
characteristic polynomial `∑ W, μ(0, W) X ^ (n - dim W)` of the graded order `Submodule K V` is
`∏ i < n, (X - q ^ i)`. It is the `q`-analogue of the characteristic polynomial `(X - 1) ^ n` of the
finite subsets of a set with `n` elements (`TauCeti.charPoly_finset`).

This is the characteristic polynomial `TauCeti.charPoly` of a graded order, not the characteristic
polynomial of a linear map.

## Main results

* `TauCeti.charPoly_submodule`: the characteristic polynomial of `Submodule K V`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, Cambridge University Press,
  2012, §3.10, (3.39) and Example 3.10.2.
* G.-C. Rota, *On the foundations of combinatorial theory I. Theory of Möbius functions*,
  Z. Wahrscheinlichkeitstheorie 2 (1964), 340–368, §7, for the characteristic polynomials of
  geometric lattices.
-/

public section

open Finset IncidenceAlgebra Module Polynomial

namespace TauCeti

/-- The characteristic polynomial of the lattice of subspaces of a vector space `V` of dimension `n`
with finitely many subspaces, over a division ring with `q` elements, is `∏ i < n, (X - q ^ i)`.
The lattice may carry any grading by `ℕ`. If the division ring is infinite, then `n ≤ 1` and the
formula holds with `q = Nat.card K = 0`. -/
@[simp]
theorem charPoly_submodule (K V : Type*) [DivisionRing K] [AddCommGroup V] [Module K V]
    [Fintype (Submodule K V)] [LocallyFiniteOrder (Submodule K V)] [GradeOrder ℕ (Submodule K V)] :
    charPoly (Submodule K V) = ∏ i ∈ range (finrank K V), (X - C ((Nat.card K : ℤ) ^ i)) := by
  classical
  have : IsNoetherian K V := isNoetherian_iff.2 inferInstance
  have hgrade (W : Submodule K V) :
      grade ℕ (⊤ : Submodule K V) - grade ℕ W = finrank K V - finrank K W := by
    rw [← W.finrank_quotient, ← Nat.cast_inj (R := ℕ∞), grade_top_sub_grade_eq_coheight,
      ← length_quotient, length_eq_finrank]
  -- The polynomial with the order of its coefficients reversed is `∑ W, μ(0, W) X ^ dim W`, a
  -- `q`-Pochhammer polynomial.
  have hprod := reflect_qPochhammer (1 : ℤ) (Nat.card K) (finrank K V)
  simp only [C_1, one_mul] at hprod
  rw [← hprod, map_natCast, ← sum_submodule_neg_pow_mul_pow_choose, reflect_sum, charPoly_def]
  refine sum_congr rfl fun W _ ↦ ?_
  have hW : (-X : ℤ[X]) ^ finrank K W * (Nat.card K : ℤ[X]) ^ (finrank K W).choose 2 =
      C (mu ℤ ⊥ W) * X ^ finrank K W := by
    rw [Submodule.mu_bot, neg_pow]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  rw [hW, reflect_C_mul_X_pow, revAt_le W.finrank_le, hgrade]

end TauCeti
