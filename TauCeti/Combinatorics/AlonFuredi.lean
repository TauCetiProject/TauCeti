/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.Module.LinearMap.Polynomial
import Mathlib.Combinatorics.Nullstellensatz
import TauCeti.RingTheory.MvPolynomial.ProdXSubC

/-!
# Covering all but one point of a grid by hyperplanes

Let `F` be an integral domain and `S i ⊆ F`, for `i` in a finite type `σ`, finite sets. If the
solution sets of finitely many affine equations `a j ⬝ᵥ x = b j` cover every point of the grid
`∏ S i` except one point `u` of the grid, and `u` satisfies none of them, then there are at
least `∑ i, (#(S i) - 1)` equations. This is the theorem of Alon and Füredi; for the
cube `{0, 1}ⁿ` it says that `n` hyperplanes are needed to cover all of the cube but one vertex.

The bound is attained by the equations `x i = s` with `s ∈ S i` different from `u i`.

The proof is the polynomial method. If there were fewer equations, the polynomial
`Q(u) * ∏ j, (a j ⬝ᵥ X - b j) - L(u) * ∏ i, ∏ s ∈ S i \ {u i}, (X i - s)`, where `L(u)` and
`Q(u)` are the (nonzero) values of the two products at `u`, so that it vanishes at `u`, would
have total degree `∑ i, (#(S i) - 1)` and the nonzero coefficient `-L(u)` at
`∏ i, X i ^ (#(S i) - 1)`, coming from the second product only. The
Combinatorial Nullstellensatz then gives a point of the grid where it does not vanish; that point
is not `u`, so it satisfies some equation and differs from `u` in some coordinate, and both
products vanish there.

## Main results

* `TauCeti.sum_card_sub_one_le_card_of_covers`: the theorem of Alon and Füredi.

## References

* N. Alon and Z. Füredi, *Covering the cube by affine hyperplanes*, European J. Combin. 14
  (1993), 79–83.
* N. Alon, *Combinatorial Nullstellensatz*, Combin. Probab. Comput. 8 (1999), 7–29, Theorem 6.3;
  the proof here follows this one.
-/

public section

open Finset MvPolynomial

namespace TauCeti

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {F : Type*} [CommRing F] [IsDomain F]
  {ι : Type*} [Fintype ι]

/-- **The theorem of Alon and Füredi**: if the solution sets of the affine equations
`a j ⬝ᵥ x = b j`, `j : ι`, cover every point of the grid `∏ S i` except the point `u` of the grid,
and `u` satisfies none of them, there are at least `∑ i, (#(S i) - 1)` equations. -/
theorem sum_card_sub_one_le_card_of_covers (S : σ → Finset F) (u : σ → F)
    (hu : ∀ i, u i ∈ S i) (a : ι → σ → F) (b : ι → F)
    (hcover : ∀ x ∈ Fintype.piFinset S, x ≠ u → ∃ j, a j ⬝ᵥ x = b j)
    (hmiss : ∀ j, a j ⬝ᵥ u ≠ b j) :
    ∑ i, (#(S i) - 1) ≤ Fintype.card ι := by
  classical
  by_contra! hlt
  set T : σ → Finset F := fun i ↦ (S i).erase (u i)
  set t : σ →₀ ℕ := ∑ i, #(T i) • Finsupp.single i 1
  set L : MvPolynomial σ F := ∏ j, ((Matrix.of a).toMvPolynomial j - C (b j))
  set Q : MvPolynomial σ F := ∏ i, ∏ s ∈ T i, (X i - C s)
  have hevalL (x : σ → F) : eval x L = ∏ j, (a j ⬝ᵥ x - b j) := by
    simp [L, Matrix.toMvPolynomial_eval_eq_apply, Matrix.mulVec]
  have hevalQ (x : σ → F) : eval x Q = ∏ i, ∏ s ∈ T i, (x i - s) := by simp [Q]
  have hLu : eval u L ≠ 0 := by
    rw [hevalL]; exact prod_ne_zero_iff.2 fun j _ ↦ sub_ne_zero.2 (hmiss j)
  have hQu : eval u Q ≠ 0 := by
    rw [hevalQ]
    exact prod_ne_zero_iff.2 fun i _ ↦ prod_ne_zero_iff.2 fun s hs ↦
      sub_ne_zero.2 (Ne.symm (ne_of_mem_erase hs))
  have hti (i : σ) : t i = #(T i) := by simp [t, Finsupp.single_apply]
  have hdegT : t.degree = ∑ i, #(T i) := by
    simp only [t, map_sum, map_nsmul, Finsupp.degree_single, smul_eq_mul, mul_one]
  have hdegt : t.degree = ∑ i, (#(S i) - 1) := by
    simp only [hdegT, T, card_erase_of_mem (hu _)]
  have hfactor (j : ι) : ((Matrix.of a).toMvPolynomial j - C (b j)).totalDegree ≤ 1 :=
    (totalDegree_sub_C_le _ _).trans (Matrix.toMvPolynomial_totalDegree_le _ _)
  have hLdeg : L.totalDegree < t.degree := by
    refine hdegt ▸ ((totalDegree_finsetProd _ _).trans ?_).trans_lt hlt
    exact (sum_le_sum fun j _ ↦ hfactor j).trans (by simp)
  have hQdeg : Q.totalDegree ≤ t.degree := hdegT ▸ totalDegree_prod_prod_X_sub_C_le univ T
  set P : MvPolynomial σ F := C (eval u Q) * L - C (eval u L) * Q
  have hcoeff : P.coeff t ≠ 0 := by
    have hcQ : Q.coeff t = 1 := coeff_prod_prod_X_sub_C univ T
    simpa [P, coeff_C_mul, coeff_eq_zero_of_totalDegree_lt hLdeg, hcQ] using hLu
  have hdeg : P.totalDegree = t.degree := by
    refine le_antisymm ((totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_
    · exact (totalDegree_mul _ _).trans (by simpa using hLdeg.le)
    · exact (totalDegree_mul _ _).trans (by simpa using hQdeg)
    · exact le_totalDegree (mem_support_iff.2 hcoeff)
  obtain ⟨x, hx, hPx⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero _ t hcoeff hdeg S
    fun i ↦ hti i ▸ card_erase_lt_of_mem (hu i)
  apply hPx
  by_cases hxu : x = u
  · subst hxu
    simp [P, mul_comm]
  obtain ⟨j, hj⟩ := hcover x (Fintype.mem_piFinset.2 hx) hxu
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hxu
  rw [eval_sub, eval_mul, eval_mul, eval_C, eval_C, hevalL x, hevalQ x,
    prod_eq_zero (mem_univ j) (sub_eq_zero.2 hj),
    prod_eq_zero (mem_univ i) (prod_eq_zero (mem_erase.2 ⟨hi, hx i⟩) (sub_self _))]
  simp

end TauCeti
