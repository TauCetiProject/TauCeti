/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.EntryFiltration
public import TauCeti.RingTheory.MvPolynomial.GaussFiltration

/-!
# Two-sided Gauss bounds for ordered matrix products and their cofactors

Suppose each factor has an entrywise Gauss bound for a chosen weight and its negative.
When the intermediate shifts match, coefficients of an ordered product that survive modulo
`w ^ k` lie in a weight interval centered at the endpoint difference. In the cofactor matrix
the center is the sum of the initial row shifts minus the sum of the final column shifts,
omitting the deleted row and column. The sum of the factor errors is charged once per
surviving row, and `k - 1` is added once.

These are the two matrix cases of weight telescoping in the Frobenius substitution argument
of [grh-lean, `FrobeniusFactors.lean`][frob].

[frob]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/UpperBound/ElementaryDivisors/FrobeniusFactors.lean
-/

public section

open Finsupp Matrix MvPolynomial

namespace TauCeti

variable {R σ n : Type*} [CommRing R] [Fintype n] [DecidableEq n] {l : ℕ}
  {w : R} {c : σ → ℝ} {u : Fin (l + 1) → n → ℝ} {e : Fin l → ℝ}
  {A : Fin l → Matrix n n (MvPolynomial σ R)}

/-- For an ordered product of polynomial matrices, opposite Gauss bounds on the factors
confine the weight of an entry's coefficient not divisible by `w ^ k` to within the sum of the
factor errors plus `k - 1` of its endpoint weight. -/
theorem abs_weight_sub_le_of_not_dvd_coeff_list_prod_ofFn
    (hpos : ∀ s, A s ∈ entryFiltration (gaussFiltration (adicFiltration w) c)
      (u s.castSucc) (u s.succ) (-e s))
    (hneg : ∀ s, A s ∈ entryFiltration (gaussFiltration (adicFiltration w) (-c))
      (-u s.castSucc) (-u s.succ) (-e s))
    {i j : n} {α : σ →₀ ℕ} {k : ℕ} (hk : ¬ w ^ k ∣ ((List.ofFn A).prod i j).coeff α) :
    |weight c α - (u 0 i - u (Fin.last l) j)| ≤ (∑ s, e s) + (k : ℝ) - 1 := by
  have hp := mem_entryFiltration_iff.mp (list_prod_ofFn_mem_entryFiltration u (-e) A hpos) i j
  have hn := mem_entryFiltration_iff.mp (list_prod_ofFn_mem_entryFiltration (-u) (-e) A hneg) i j
  simp only [Pi.neg_apply, Finset.sum_neg_distrib] at hp hn
  refine abs_weight_sub_le_of_not_dvd_coeff ?_ ?_ hk
  · convert hp using 2
    ring
  · convert hn using 2
    ring

/-- The analogous coefficient bound for a cofactor of the ordered product. Omit the row and
column of the cofactor from the center and charge the sum of factor errors once per surviving
row. The bound also applies to the constant cofactor of a one-by-one matrix. -/
theorem abs_weight_sub_le_of_not_dvd_coeff_transpose_adjugate_list_prod_ofFn
    (hpos : ∀ s, A s ∈ entryFiltration (gaussFiltration (adicFiltration w) c)
      (u s.castSucc) (u s.succ) (-e s))
    (hneg : ∀ s, A s ∈ entryFiltration (gaussFiltration (adicFiltration w) (-c))
      (-u s.castSucc) (-u s.succ) (-e s))
    {i j : n} {α : σ →₀ ℕ} {k : ℕ}
    (hk : ¬ w ^ k ∣ ((List.ofFn A).prod.adjugateᵀ i j).coeff α) :
    |weight c α - ((∑ b, u 0 b) - u 0 i - ((∑ b, u (Fin.last l) b) - u (Fin.last l) j))| ≤
      (Fintype.card n - 1 : ℕ) * (∑ s, e s) + (k : ℝ) - 1 := by
  have hp := mem_entryFiltration_iff.mp (transpose_mem_entryFiltration_iff.mpr
    (adjugate_mem_entryFiltration (list_prod_ofFn_mem_entryFiltration u (-e) A hpos))) i j
  have hn := mem_entryFiltration_iff.mp (transpose_mem_entryFiltration_iff.mpr
    (adjugate_mem_entryFiltration (list_prod_ofFn_mem_entryFiltration (-u) (-e) A hneg))) i j
  simp only [Pi.neg_apply, neg_neg, Finset.sum_neg_distrib, nsmul_eq_mul] at hp hn
  refine abs_weight_sub_le_of_not_dvd_coeff ?_ ?_ hk
  · convert hp using 2
    ring
  · convert hn using 2
    ring

end TauCeti
