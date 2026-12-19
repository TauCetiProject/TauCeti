/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Positive.SquareRoot
public import TauCeti.LinearAlgebra.Charpoly.EigenvalueModuli
import TauCeti.Analysis.InnerProductSpace.EigenvalueInequalities.GelfandNaimark
import TauCeti.Analysis.InnerProductSpace.EigenvalueInequalities.PositiveProduct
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

* `LinearMap.IsPositive.eigenvalueModuli_eq_eigenvalues`: the eigenvalue moduli of a positive
  operator are its sorted eigenvalues.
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

/-- The eigenvalue moduli of a positive operator are its eigenvalues in decreasing order. -/
theorem IsPositive.eigenvalueModuli_eq_eigenvalues (hA : A.IsPositive) (hn : finrank ℂ E = n)
    (i : Fin n) : A.eigenvalueModuli i = hA.isSymmetric.eigenvalues hn i := by
  have hre : A.charpoly.roots.map (‖·‖) = A.charpoly.roots.map RCLike.re := by
    refine Multiset.map_congr rfl fun z hz ↦ ?_
    rw [hA.isSymmetric.roots_charpoly_eq_eigenvalues hn] at hz
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hz
    simp [abs_of_nonneg (hA.nonneg_eigenvalues hn j)]
  rw [eigenvalueModuli_def, hre, hA.isSymmetric.sort_roots_charpoly_eq_eigenvalues hn]
  simp

/-- The squared singular values of the square root of a positive operator `A` are the
eigenvalues of `A`. -/
private theorem IsPositive.sq_singularValues_sqrt (hA : A.IsPositive) (hn : finrank ℂ E = n)
    (i : Fin n) : hA.sqrt.singularValues i ^ 2 = hA.isSymmetric.eigenvalues hn i :=
  hA.sqrt.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
    (hA.isSymmetric.eigenvectorBasis hn) (hA.isSymmetric.eigenvalues_antitone hn)
    (fun j ↦ by
      rw [hA.sqrt_isSymmetric.adjoint_eq, hA.sqrt_sq, hA.isSymmetric.apply_eigenvectorBasis]) i

/-- The eigenvalues of an invertible positive operator are positive. -/
private theorem IsPositive.eigenvalues_pos (hB : B.IsPositive) (hBu : IsUnit B)
    (hn : finrank ℂ E = n) (i : Fin n) : 0 < hB.isSymmetric.eigenvalues hn i := by
  refine (hB.nonneg_eigenvalues hn i).lt_of_ne' fun h ↦ ?_
  have hv := hB.isSymmetric.apply_eigenvectorBasis hn i
  rw [h, RCLike.ofReal_zero, zero_smul, ← map_zero B] at hv
  have h0 := ker_eq_bot.1 ((isUnit_iff_ker_eq_bot B).1 hBu) hv
  simpa [h0] using (hB.isSymmetric.eigenvectorBasis hn).orthonormal.1 i

/-- If `W` inverts the square root of an invertible positive operator `B`, the squared singular
values of `W` are the reciprocals of the eigenvalues of `B` in increasing order. -/
private theorem IsPositive.sq_singularValues_inv_sqrt (hB : B.IsPositive) (hBu : IsUnit B)
    {W : E →ₗ[ℂ] E} (hSW : hB.sqrt ∘ₗ W = 1) (hWS : W ∘ₗ hB.sqrt = 1) (hn : finrank ℂ E = n)
    (i : Fin n) : W.singularValues i ^ 2 = (hB.isSymmetric.eigenvalues hn i.rev)⁻¹ := by
  set S := hB.sqrt
  set v := hB.isSymmetric.eigenvectorBasis hn
  have hpos := hB.eigenvalues_pos hBu hn
  -- `W` is self-adjoint, being the inverse of the self-adjoint `S`.
  have hWadj : adjoint W = W := by
    refine IsSymmetric.adjoint_eq fun x y ↦ ?_
    have hx : S (W x) = x := by rw [← comp_apply, hSW, one_apply_eq_self]
    have hy : S (W y) = y := by rw [← comp_apply, hSW, one_apply_eq_self]
    conv_lhs => rw [← hy]
    rw [← hB.sqrt_isSymmetric (W x) (W y), hx]
  have hWv (j : Fin n) :
      W (W (v j)) = (RCLike.ofReal (hB.isSymmetric.eigenvalues hn j) : ℂ)⁻¹ • v j := by
    have h1 : v j = (RCLike.ofReal (hB.isSymmetric.eigenvalues hn j) : ℂ)⁻¹ • S (S (v j)) := by
      rw [← comp_apply S S, hB.sqrt_sq, hB.isSymmetric.apply_eigenvectorBasis, smul_smul,
        inv_mul_cancel₀ (RCLike.ofReal_ne_zero.2 (hpos j).ne'), one_smul]
    conv_lhs => rw [h1]
    rw [map_smul, map_smul, ← comp_apply W S, hWS, one_apply_eq_self, ← comp_apply W S, hWS,
      one_apply_eq_self]
  have h := W.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis (v.reindex Fin.revPerm)
    (μ := fun j ↦ (hB.isSymmetric.eigenvalues hn j.rev)⁻¹)
    (fun j k hjk ↦ inv_anti₀ (hpos _) (hB.isSymmetric.eigenvalues_antitone hn
      (Fin.rev_le_rev.2 hjk)))
    (fun j ↦ by simp [hWadj, hWv]) i
  simpa using h

/-- The eigenvalue moduli of `A B` are the squared singular values of `A^{1/2} B^{1/2}`. -/
private theorem IsPositive.eigenvalueModuli_comp_eq_sq_singularValues (hA : A.IsPositive)
    (hB : B.IsPositive) (hn : finrank ℂ E = n) {j : ℕ} (hj : j < n) :
    (A ∘ₗ B).eigenvalueModuli j = (hA.sqrt ∘ₗ hB.sqrt).singularValues j ^ 2 := by
  set R := hA.sqrt
  set T := R ∘ₗ hB.sqrt
  have hTT : T ∘ₗ adjoint T = (R ∘ₗ B) ∘ₗ R := by
    rw [adjoint_comp, hA.sqrt_isSymmetric.adjoint_eq, hB.sqrt_isSymmetric.adjoint_eq, comp_assoc,
      ← comp_assoc hA.sqrt hB.sqrt hB.sqrt, hB.sqrt_sq]
    rfl
  have hcp : (T ∘ₗ adjoint T).charpoly = (A ∘ₗ B).charpoly := by
    rw [hTT, charpoly_comp_comm R (R ∘ₗ B) rfl, ← comp_assoc, hA.sqrt_sq]
  rw [T.sq_singularValues_eq_eigenvalues_self_comp_adjoint hn hj,
    ← (isPositive_self_comp_adjoint T).eigenvalueModuli_eq_eigenvalues hn, eigenvalueModuli_def,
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
  have hSW : hB.sqrt ∘ₗ W = 1 := hSu.mul_val_inv
  have hWS : W ∘ₗ hB.sqrt = 1 := hSu.val_inv_mul
  have hRSW : (hA.sqrt ∘ₗ hB.sqrt) ∘ₗ W = hA.sqrt := by rw [comp_assoc, hSW]; rfl
  -- Gelfand–Naimark with the indices of `s` on the factor `W = B^{-1/2}`.
  have hGN := prod_singularValues_comp_le_of_strictMono (hA.sqrt ∘ₗ hB.sqrt) W
    (i := fun j ↦ ((s.orderEmbOfFin rfl j : Fin n) : ℕ))
    (fun _ _ h ↦ Fin.lt_def.1 ((s.orderEmbOfFin rfl).strictMono h))
  have hs (f : Fin n → ℝ) : ∏ j, f (s.orderEmbOfFin rfl j) = ∏ i ∈ s, f i := by
    conv_rhs => rw [← s.map_orderEmbOfFin_univ rfl]
    rw [prod_map]
    rfl
  rw [hRSW, hs (fun i ↦ hA.sqrt.singularValues i), hs (fun i ↦ W.singularValues i)] at hGN
  have hsq := pow_le_pow_left₀ (prod_nonneg fun i _ ↦ hA.sqrt.singularValues_nonneg _) hGN 2
  have hk : #s ≤ n := by simpa using card_le_univ s
  rw [mul_pow, ← prod_pow, ← prod_pow, ← prod_pow] at hsq
  simp only [hA.sq_singularValues_sqrt hn, hB.sq_singularValues_inv_sqrt hBu hSW hWS hn] at hsq
  rw [prod_congr rfl fun j hj ↦ (hA.eigenvalueModuli_comp_eq_sq_singularValues hB hn
    ((Finset.mem_range.1 hj).trans_le hk)).symm, prod_inv_distrib] at hsq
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
