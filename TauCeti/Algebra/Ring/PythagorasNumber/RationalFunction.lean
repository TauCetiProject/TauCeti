/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Ring.Semireal.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.Algebra.Ring.PythagorasNumber.Basic
import TauCeti.Algebra.MvPolynomial.SumsOfSquares.RationalFunction
import TauCeti.Algebra.Ring.Semireal
import TauCeti.Algebra.Ring.SumsOfSquares

/-!
# Growth of the Pythagoras number in rational function fields

Over a semireal field, adjoining `n` variables raises the Pythagoras number by at least `n`.
The proof applies `TauCeti.exists_C_add_sum_X_sq_eq_sum_sq_iff` to each sum of squares in the
base field after adding the squares of the variables.

## References

* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998, Corollary 6.4.8,
  p. 117.
-/

public section

/-- **Growth of the Pythagoras number**: if `K = F(x₁, …, xₙ)` is the field of rational functions in
a finite family of `n` variables over a semireal field `F`, then `p(F) + n ≤ p(K)`. -/
theorem TauCeti.pythagorasNumber_add_le (F σ K : Type*) [Field F] [IsSemireal F] [Fintype σ]
    [CommSemiring K] [Algebra (MvPolynomial σ F) K] [IsFractionRing (MvPolynomial σ F) K] :
    pythagorasNumber F + Fintype.card σ ≤ pythagorasNumber K := by
  cases hN : pythagorasNumber K using ENat.recTopCoe with
  | top => exact le_top
  | coe N =>
    have h := pythagorasNumber_le_iff.1 hN.le
    -- If `a` is a sum of squares in `F`, then `a + ∑ i, xᵢ²` is a sum of `N` squares in `K`.
    have hsum {a : F} (ha : IsSumSq a) : ∃ v : Fin N → K,
        algebraMap (MvPolynomial σ F) K (MvPolynomial.C a + ∑ i, MvPolynomial.X i ^ 2) =
          ∑ i, v i ^ 2 :=
      h _ (((ha.map MvPolynomial.C).add (.sum_sq _ _)).map (algebraMap (MvPolynomial σ F) K))
    have hle : Fintype.card σ ≤ N := by
      by_contra! hlt
      exact TauCeti.not_exists_one_add_sum_sq_eq_sum_sq (R := F) (ι := Fin N)
        (by simpa only [Fintype.card_fin] using hlt.le) (by
          simpa only [MvPolynomial.C_1] using hsum (a := 1) .one)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hle
    rw [Nat.cast_add]
    gcongr
    refine pythagorasNumber_le_iff.2 fun a ha ↦ ?_
    obtain ⟨v, hv⟩ := hsum ha
    obtain ⟨v', hv'⟩ := exists_sum_sq_eq_sum_sq_of_card_le (κ := Fin k ⊕ σ)
      (by simp only [Fintype.card_fin, Fintype.card_sum, le_refl]) v
    exact TauCeti.exists_C_add_sum_X_sq_eq_sum_sq_iff.1 ⟨v', hv.trans hv'⟩
