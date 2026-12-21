/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination

/-!
# Gram matrices with constant off-diagonal entries

`TauCeti.linearIndependent_of_dotProduct_self_eq_add_of_dotProduct_eq` gives a linear independence
criterion for a Gram matrix that is the sum of a nonnegative diagonal matrix and a nonnegative
constant matrix. The Gram diagonal must be positive, and the diagonal summand may have at most
one zero on its diagonal.

## References

* J. Matoušek, *Thirty-three Miniatures*, Miniature 4, p. 9 (quadratic-form argument).
-/

public section

open scoped BigOperators

namespace TauCeti

/-- A family with Gram matrix given by a nonnegative diagonal `d` plus a nonnegative constant
`t` is linearly independent if the Gram diagonal is positive and at most one entry
of `d` is zero. -/
theorem linearIndependent_of_dotProduct_self_eq_add_of_dotProduct_eq {R ι α : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [Fintype α]
    {v : ι → α → R} {d : ι → R} {t : R}
    (hdiagGram : ∀ i, v i ⬝ᵥ v i = d i + t) (hoffGram : ∀ i j, i ≠ j → v i ⬝ᵥ v j = t)
    (hd : ∀ i, 0 ≤ d i) (ht : 0 ≤ t) (hdiag : ∀ i, 0 < d i + t)
    (hsep : Pairwise fun i j ↦ 0 < d i + d j) :
    LinearIndependent R v := by
  refine linearIndependent_iff'.mpr ?_
  intro s c hc i hi
  classical
  have hgram (i j : ι) : v i ⬝ᵥ v j = (if j = i then d i else 0) + t := by
    by_cases hji : j = i
    · subst j
      simpa only [ite_true] using hdiagGram i
    · simpa only [hji, ite_false, zero_add] using hoffGram i j (Ne.symm hji)
  have hrow (j : ι) (hj : j ∈ s) : d j * c j + t * (∑ k ∈ s, c k) = 0 := by
    have h := congrArg (dotProduct (v j)) hc
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, dotProduct_zero, hgram] at h
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      ite_eq_left hj, ← Finset.sum_mul] at h
    linear_combination h
  -- Multiply each row equation by its coefficient and add the equations.
  have hquad : (∑ j ∈ s, d j * c j ^ 2) + t * (∑ j ∈ s, c j) ^ 2 = 0 := by
    calc
      _ = ∑ j ∈ s, (d j * c j + t * (∑ k ∈ s, c k)) * c j := by
        simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun j _ ↦ by ring
        · ring
      _ = 0 := Finset.sum_eq_zero fun j hj ↦ mul_eq_zero_of_left (hrow j hj) (c j)
  have hnonneg (j : ι) : 0 ≤ d j * c j ^ 2 := mul_nonneg (hd j) (sq_nonneg _)
  have hz : (∑ j ∈ s, d j * c j ^ 2) = 0 :=
    ((add_eq_zero_iff_of_nonneg_left (Finset.sum_nonneg fun j _ ↦ hnonneg j)
      (mul_nonneg ht (sq_nonneg _))).mp hquad).1
  have hcoeff (j : ι) (hj : j ∈ s) (hdj : d j ≠ 0) : c j = 0 := by
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hnonneg k)).mp hz j hj
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hj0).resolve_left hdj)
  by_cases hdi : d i = 0
  · have hothers (j : ι) (hj : j ∈ s) (hji : j ≠ i) : c j = 0 :=
      hcoeff j hj (by simpa only [hdi, add_zero] using (hsep hji).ne')
    have ht0 : t ≠ 0 := by simpa only [hdi, zero_add] using (hdiag i).ne'
    simpa only [hdi, zero_mul, zero_add, Finset.sum_eq_single_of_mem i hi hothers, mul_eq_zero,
      ht0, false_or] using hrow i hi
  · exact hcoeff i hi hdi

end TauCeti
