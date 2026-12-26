/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Positive.SquareRoot
public import TauCeti.LinearAlgebra.Charpoly.EigenvalueModuli
import TauCeti.Analysis.InnerProductSpace.EigenvalueInequalities.GelfandNaimark
import TauCeti.Analysis.InnerProductSpace.EigenvalueInequalities.PositiveProduct.Basic
import TauCeti.Analysis.InnerProductSpace.Positive.EigenvalueModuli
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.LinearAlgebra.Charpoly.Comp

/-!
# A lower bound for the eigenvalues of a product of positive operators

Let `A` and `B` be positive operators on a complex inner product space of dimension `n`, with `B`
invertible, and write `aᵢ = λᵢ(A)` for the decreasing eigenvalues of `A` and
`bᵢ = λₙ₋₁₋ᵢ(B)` for the increasing eigenvalues of `B`. The tuple `(aᵢ bᵢ)` is log-majorized by
the eigenvalues of `A B`: the product of any `k` of the numbers `aᵢ bᵢ` is at most the product of
the `k` largest eigenvalue moduli of `A B`, and the product of all of them is `det (A B)`
(Bhatia, Corollary III.4.6, left half of (III.21)). Since `(aᵢ bᵢ)` need not be sorted, the
statement is phrased for every set of `k` indices, which is the same as log-majorization of the
decreasing rearrangement.

The proof applies the Gelfand–Naimark inequality to `A^{1/2} = (A^{1/2} B^{1/2}) B^{-1/2}`, with
the selected indices on the factor `B^{-1/2}`: the squared singular values of `A^{1/2}` are the
`aᵢ`, those of `B^{-1/2}` are the `bᵢ⁻¹` in decreasing order, and those of
`T = A^{1/2} B^{1/2}` are the eigenvalues of `T T† = A^{1/2} B A^{1/2}`, which has the
characteristic polynomial of `A B`.

## Main results

* `LinearMap.IsPositive.prod_eigenvalues_mul_rev_le_prod_eigenvalueModuli_comp`: the product of
  `λᵢ(A) λₙ₋₁₋ᵢ(B)` over any `k` indices `i` is at most the product of the `k` largest eigenvalue
  moduli of `A B`.
* `LinearMap.IsPositive.prod_eigenvalues_mul_rev_eq_prod_eigenvalueModuli_comp`: equality for
  the full products.

## References

* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, 1997, Theorem III.4.5
  and Corollary III.4.6, (III.21), pp. 71–73.
* A. W. Marshall, I. Olkin, B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer, 2011, 9.H.1.d, p. 340.
-/

public section

open Module Finset

namespace LinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {A B : E →ₗ[ℂ] E} {n : ℕ}

/-- The eigenvalue moduli of `A B` are the squared singular values of `A^{1/2} B^{1/2}`. -/
private theorem IsPositive.eigenvalueModuli_comp_eq_sq_singularValues (hA : A.IsPositive)
    (hB : B.IsPositive) (j : ℕ) :
    (A ∘ₗ B).eigenvalueModuli j = (hA.sqrt ∘ₗ hB.sqrt).singularValues j ^ 2 := by
  -- From the dimension on, both sides vanish.
  rcases lt_or_ge j (finrank ℂ E) with hj | hj
  swap
  · rw [eigenvalueModuli_of_finrank_le _ hj, singularValues_of_finrank_le _ hj,
      zero_pow two_ne_zero]
  set R := hA.sqrt
  set T := R ∘ₗ hB.sqrt
  have hTT : T ∘ₗ adjoint T = (R ∘ₗ B) ∘ₗ R := by
    rw [adjoint_comp, hA.sqrt_isSymmetric.adjoint_eq, hB.sqrt_isSymmetric.adjoint_eq, comp_assoc,
      ← comp_assoc hA.sqrt hB.sqrt hB.sqrt, hB.sqrt_sq, comp_assoc]
  have hcp : (T ∘ₗ adjoint T).charpoly = (A ∘ₗ B).charpoly := by
    rw [hTT, charpoly_comp_comm R (R ∘ₗ B) rfl, ← comp_assoc, hA.sqrt_sq]
  rw [T.sq_singularValues_eq_eigenvalues_self_comp_adjoint rfl hj,
    ← (isPositive_self_comp_adjoint T).eigenvalueModuli_eq_eigenvalues rfl, eigenvalueModuli_def,
    eigenvalueModuli_def, hcp]

/-- **Lower bound for the eigenvalues of a product of positive operators** (Bhatia, Corollary
III.4.6, left half of (III.21)). For positive `A` and invertible positive `B`, the product of
`λᵢ(A) λₙ₋₁₋ᵢ(B)` over any set `s` of indices is at most the product of the `#s` largest
eigenvalue moduli of `A B`. -/
theorem IsPositive.prod_eigenvalues_mul_rev_le_prod_eigenvalueModuli_comp (hA : A.IsPositive)
    (hB : B.IsPositive) (hBu : IsUnit B) (hn : finrank ℂ E = n) (s : Finset (Fin n)) :
    ∏ i ∈ s, hA.isSymmetric.eigenvalues hn i * hB.isSymmetric.eigenvalues hn i.rev ≤
      ∏ j ∈ Finset.range #s, (A ∘ₗ B).eigenvalueModuli j := by
  have hSu : IsUnit hB.sqrt := (hB.sqrt_isUnit_iff).2 hBu
  set W : E →ₗ[ℂ] E := ↑hSu.unit⁻¹
  have hSW : hB.sqrt * W = 1 := hSu.mul_val_inv
  have hRSW : (hA.sqrt ∘ₗ hB.sqrt) ∘ₗ W = hA.sqrt := by
    rw [comp_assoc, ← Module.End.mul_eq_comp hB.sqrt W, hSW, Module.End.one_eq_id, comp_id]
  -- Gelfand–Naimark with the indices of `s` on the factor `W = B^{-1/2}`.
  have hGN := prod_singularValues_comp_le_of_strictMono (hA.sqrt ∘ₗ hB.sqrt) W
    (i := fun j ↦ ((s.orderEmbOfFin rfl j : Fin n) : ℕ))
    (fun _ _ h ↦ Fin.lt_def.1 ((s.orderEmbOfFin rfl).strictMono h))
  have hs (f : Fin n → ℝ) : ∏ j, f (s.orderEmbOfFin rfl j) = ∏ i ∈ s, f i := by
    conv_rhs => rw [← s.map_orderEmbOfFin_univ rfl]
    rw [prod_map, RelEmbedding.coe_toEmbedding]
  rw [hRSW, hs (fun i ↦ hA.sqrt.singularValues i), hs (fun i ↦ W.singularValues i)] at hGN
  have hsq := pow_le_pow_left₀ (prod_nonneg fun i _ ↦ hA.sqrt.singularValues_nonneg _) hGN 2
  rw [mul_pow, ← prod_pow, ← prod_pow, ← prod_pow] at hsq
  simp only [hA.sq_singularValues_sqrt hn, hB.sq_singularValues_inv_sqrt hSW hn] at hsq
  rw [prod_congr rfl fun j _ ↦ (hA.eigenvalueModuli_comp_eq_sq_singularValues hB j).symm,
    prod_inv_distrib] at hsq
  rw [prod_mul_distrib, mul_comm]
  exact (le_inv_mul_iff₀ (prod_pos fun i _ ↦ hB.eigenvalues_pos hBu hn _)).1 hsq

/-- The product of `λᵢ(A) λₙ₋₁₋ᵢ(B)` over all indices is the product of all eigenvalue moduli
of `A B`, both being `det A det B`. -/
theorem IsPositive.prod_eigenvalues_mul_rev_eq_prod_eigenvalueModuli_comp (hA : A.IsPositive)
    (hB : B.IsPositive) (hn : finrank ℂ E = n) :
    ∏ i, hA.isSymmetric.eigenvalues hn i * hB.isSymmetric.eigenvalues hn i.rev =
      ∏ j ∈ Finset.range n, (A ∘ₗ B).eigenvalueModuli j := by
  rw [hA.prod_eigenvalueModuli_comp_eq hB hn, prod_mul_distrib, prod_mul_distrib,
    Fintype.prod_equiv Fin.revPerm (fun i ↦ hB.isSymmetric.eigenvalues hn i.rev)
      (hB.isSymmetric.eigenvalues hn) (fun i ↦ by simp)]

end LinearMap
