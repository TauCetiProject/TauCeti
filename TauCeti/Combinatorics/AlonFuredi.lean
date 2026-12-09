/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Combinatorics.Nullstellensatz

/-!
# Covering all but one point of a grid by hyperplanes

Let `F` be a field and `S i ⊆ F`, for `i` in a finite type `σ`, finite sets. If the solution sets
of finitely many affine equations `a j ⬝ᵥ x = b j` cover every point of the grid `∏ S i` except
one point `u` of the grid, and `u` satisfies none of them, then there are at least
`∑ i, (#(S i) - 1)` equations. This is the theorem of Alon and Füredi; for the cube `{0, 1}ⁿ`
it says that `n` hyperplanes are needed to cover all of the cube but one vertex.

The bound is attained by the equations `x i = s` with `s ∈ S i` different from `u i`.

The proof is the polynomial method. If there were fewer equations, the polynomial
`∏ j, (a j ⬝ᵥ X - b j) - c * ∏ i, ∏ s ∈ S i \ {u i}, (X i - s)`, with the nonzero constant `c`
chosen so that it vanishes at `u`, would have total degree `∑ i, (#(S i) - 1)` and a nonzero
coefficient at `∏ i, X i ^ (#(S i) - 1)`, coming from the second product only. The
Combinatorial Nullstellensatz then gives a point of the grid where it does not vanish; that point
is not `u`, so it satisfies some equation and differs from `u` in some coordinate, and both
products vanish there.

## Main results

* `TauCeti.sum_card_sub_one_le_card_of_covers`: the theorem of Alon and Füredi.
-/

public section

open Finset MvPolynomial

namespace TauCeti

variable {σ R : Type*} [Fintype σ] [CommRing R]

/-- The product of the linear polynomials `X i - s`, over `i` and `s ∈ T i`, has coefficient `1`
at the monomial `∏ i, X i ^ #(T i)`. -/
private lemma coeff_prod_prod_X_sub_C (T : σ → Finset R) :
    (∏ i, ∏ s ∈ T i, (X i - C s : MvPolynomial σ R)).coeff
      (∑ i, #(T i) • Finsupp.single i 1) = 1 := by
  nontriviality R
  let _ : LinearOrder σ := WellOrderingRel.isWellOrder.linearOrder
  let m : MonomialOrder σ := MonomialOrder.lex
  have hmonic (i : σ) : m.Monic (∏ s ∈ T i, (X i - C s : MvPolynomial σ R)) :=
    MonomialOrder.Monic.prod fun s _ ↦ m.monic_X_sub_C i s
  have hdeg (i : σ) :
      m.degree (∏ s ∈ T i, (X i - C s : MvPolynomial σ R)) = #(T i) • Finsupp.single i 1 := by
    rw [m.degree_prod_of_regular fun s _ ↦ by
      rw [(m.monic_X_sub_C i s).leadingCoeff_eq_one]; exact isRegular_one]
    simp [m.degree_X_sub_C]
  simp_rw [← hdeg, m.coeff_prod_sum_degree, fun i ↦ (hmonic i).leadingCoeff_eq_one,
    prod_const_one]

/-- The polynomial `∑ i, a i * X i - b`, whose value at `x` is `a ⬝ᵥ x - b`, has total degree at
most `1`. -/
private lemma totalDegree_sum_C_mul_X_sub_C_le (a : σ → R) (b : R) :
    (∑ i, C (a i) * X i - C b : MvPolynomial σ R).totalDegree ≤ 1 := by
  refine (totalDegree_sub_C_le _ _).trans (totalDegree_finsetSum_le fun i _ ↦ ?_)
  rw [C_mul_X_eq_monomial]
  exact (totalDegree_monomial_le _ _).trans (by simp)

/-- The product of the linear polynomials `X i - s`, over `i` and `s ∈ T i`, has total degree at
most `∑ i, #(T i)`. -/
private lemma totalDegree_prod_prod_X_sub_C_le (T : σ → Finset R) :
    (∏ i, ∏ s ∈ T i, (X i - C s : MvPolynomial σ R)).totalDegree ≤ ∑ i, #(T i) := by
  cases subsingleton_or_nontrivial R with
  | inl _ => simp [Subsingleton.elim (∏ i, ∏ s ∈ T i, (X i - C s : MvPolynomial σ R)) 0]
  | inr _ =>
    refine (totalDegree_finsetProd _ _).trans (sum_le_sum fun i _ ↦ ?_)
    refine (totalDegree_finsetProd _ _).trans ?_
    exact (sum_le_sum fun s _ ↦ (totalDegree_sub_C_le _ _).trans (totalDegree_X _).le).trans
      (by simp)

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq σ]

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
  set L : MvPolynomial σ F := ∏ j, (∑ i, C (a j i) * X i - C (b j))
  set Q : MvPolynomial σ F := ∏ i, ∏ s ∈ T i, (X i - C s)
  have hevalL (x : σ → F) : eval x L = ∏ j, (a j ⬝ᵥ x - b j) := by simp [L, dotProduct]
  have hevalQ (x : σ → F) : eval x Q = ∏ i, ∏ s ∈ T i, (x i - s) := by simp [Q]
  have hLu : eval u L ≠ 0 := by
    rw [hevalL]; exact prod_ne_zero_iff.2 fun j _ ↦ sub_ne_zero.2 (hmiss j)
  have hQu : eval u Q ≠ 0 := by
    rw [hevalQ]
    exact prod_ne_zero_iff.2 fun i _ ↦ prod_ne_zero_iff.2 fun s hs ↦
      sub_ne_zero.2 (Ne.symm (ne_of_mem_erase hs))
  obtain ⟨c, hc⟩ : ∃ c, c = eval u L / eval u Q := ⟨_, rfl⟩
  have hti (i : σ) : t i = #(T i) := by simp [t, Finsupp.single_apply]
  have hdegT : t.degree = ∑ i, #(T i) := by
    simp only [t, map_sum, map_nsmul, Finsupp.degree_single, smul_eq_mul, mul_one]
  have hdegt : t.degree = ∑ i, (#(S i) - 1) := by
    simp only [hdegT, T, card_erase_of_mem (hu _)]
  have hLdeg : L.totalDegree < t.degree := by
    refine hdegt ▸ ((totalDegree_finsetProd _ _).trans ?_).trans_lt hlt
    exact (sum_le_sum fun j _ ↦ totalDegree_sum_C_mul_X_sub_C_le _ _).trans (by simp)
  have hQdeg : Q.totalDegree ≤ t.degree := hdegT ▸ totalDegree_prod_prod_X_sub_C_le T
  have hcoeff : (L - C c * Q).coeff t ≠ 0 := by
    have hcQ : Q.coeff t = 1 := coeff_prod_prod_X_sub_C T
    simpa [coeff_C_mul, coeff_eq_zero_of_totalDegree_lt hLdeg, hcQ] using
      hc ▸ div_ne_zero hLu hQu
  have hdeg : (L - C c * Q).totalDegree = t.degree := by
    refine le_antisymm ((totalDegree_sub _ _).trans (max_le hLdeg.le ?_)) ?_
    · exact (totalDegree_mul _ _).trans (by simpa using hQdeg)
    · exact le_totalDegree (mem_support_iff.2 hcoeff)
  obtain ⟨x, hx, hPx⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero _ t hcoeff hdeg S
    fun i ↦ hti i ▸ card_erase_lt_of_mem (hu i)
  apply hPx
  by_cases hxu : x = u
  · subst hxu
    simp [hc, div_mul_cancel₀ _ hQu]
  obtain ⟨j, hj⟩ := hcover x (Fintype.mem_piFinset.2 hx) hxu
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hxu
  rw [eval_sub, eval_mul, hevalL, hevalQ, prod_eq_zero (mem_univ j) (sub_eq_zero.2 hj),
    prod_eq_zero (mem_univ i) (prod_eq_zero (mem_erase.2 ⟨hi, hx i⟩) (sub_self _))]
  simp

end TauCeti
