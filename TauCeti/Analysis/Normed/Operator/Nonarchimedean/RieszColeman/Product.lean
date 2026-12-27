/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Nonarchimedean.RieszColeman.Basic
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.Submodule.EqOn
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.IdempotentRange
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Intertwining

/-!
# Riesz–Coleman projections for products

Factoring a spectral polynomial into pairwise coprime factors in reciprocal coordinates
splits its spectral summand as a direct sum. The projections onto the pieces are orthogonal
and add up to the original projection. In particular one can refine a slope cutoff by
factoring its polynomial, without choosing eigenvalues or extending scalars.

The range statements use `Module.End.iSupIndep_ker_aeval` and
`Module.End.iSup_ker_aeval_eq_ker_aeval_prod`. We state the product identity on reversals
so that it also applies over rings with zero divisors when reversal respects this product.
-/

public section

open Polynomial

namespace ContinuousLinearMap.IsRieszColemanProjection

variable {R M ι : Type*} [SeminormedCommRing R] [TauCeti.NormedRing.IsTate R]
  [SeminormedAddCommGroup M] [Module R M] [IsBoundedSMul R M]
  {u E F : M →L[R] M} {P Q : R[X]} {g : ι → R[X]} {e : ι → M →L[R] M} {s : Finset ι}

/-- Spectral projections for polynomials with coprime reversals annihilate one another. -/
theorem mul_eq_zero_of_isCoprime (hE : IsRieszColemanProjection u P E)
    (hF : IsRieszColemanProjection u Q F) (h : IsCoprime P.reverse Q.reverse) :
    E * F = 0 := by
  have hd : Disjoint E.range F.range := by
    rw [hE.toIsSpectralProjection.range_eq_ker_spectral,
      hF.toIsSpectralProjection.range_eq_ker_spectral, toLinearMap_aeval, toLinearMap_aeval]
    exact Polynomial.disjoint_ker_aeval_of_isCoprime u.toLinearMap h
  have hc : Commute E F := hF.commute_of_commute hE.toIsSpectralProjection.commute.symm
  ext x
  exact Submodule.disjoint_def.mp hd _ ⟨F x, rfl⟩ ⟨E x, (DFunLike.congr_fun hc.eq x).symm⟩

/-- A family of spectral summands for pairwise coprime reversals is independent. -/
theorem iSupIndep_range (he : ∀ i, IsRieszColemanProjection u (g i) (e i))
    (hg : Pairwise fun i j ↦ IsCoprime (g i).reverse (g j).reverse) :
    iSupIndep fun i ↦ (e i).range := by
  simp_rw [fun i ↦ (he i).toIsSpectralProjection.range_eq_ker_spectral, toLinearMap_aeval]
  exact Module.End.iSupIndep_ker_aeval u.toLinearMap (p := fun i ↦ (g i).reverse) hg

/-- The ranges of the projections for the factors span the range for their product. -/
theorem iSup_range_eq_of_prod_reverse_eq (hE : IsRieszColemanProjection u Q E)
    (he : ∀ i ∈ s, IsRieszColemanProjection u (g i) (e i))
    (hg : (s : Set ι).Pairwise fun i j ↦ IsCoprime (g i).reverse (g j).reverse)
    (hprod : ∏ i ∈ s, (g i).reverse = Q.reverse) :
    ⨆ i ∈ s, (e i).range = E.range := by
  rw [hE.toIsSpectralProjection.range_eq_ker_spectral, toLinearMap_aeval, ← hprod,
    ← Module.End.iSup_ker_aeval_eq_ker_aeval_prod u.toLinearMap
      (p := fun i ↦ (g i).reverse) hg]
  refine iSup_congr fun i ↦ iSup_congr fun hi ↦ ?_
  rw [(he i hi).toIsSpectralProjection.range_eq_ker_spectral, toLinearMap_aeval]

/-- The projector for a product of pairwise coprime reversals is the sum of the projectors
for the individual factors. Only the projectors indexed by `s` enter the hypotheses. -/
theorem sum_eq_of_prod_reverse_eq (hE : IsRieszColemanProjection u Q E)
    (he : ∀ i ∈ s, IsRieszColemanProjection u (g i) (e i))
    (hg : (s : Set ι).Pairwise fun i j ↦ IsCoprime (g i).reverse (g j).reverse)
    (hprod : ∏ i ∈ s, (g i).reverse = Q.reverse) :
    ∑ i ∈ s, e i = E := by
  classical
  have hspan := hE.iSup_range_eq_of_prod_reverse_eq he hg hprod
  -- The sum acts as the identity on each piece, hence on the whole spectral summand.
  have hfix : Set.EqOn (∑ i ∈ s, e i : M →L[R] M) (ContinuousLinearMap.id R M) E.range := by
    rw [← hspan, Submodule.eqOn_iSup_iff]
    intro i
    rw [Submodule.eqOn_iSup_iff]
    rintro hi _ ⟨x, rfl⟩
    have hmul : (∑ j ∈ s, e j) * e i = e i := by
      rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i hi]
      · exact (he i hi).toIsSpectralProjection.isIdempotentElem.eq
      · exact fun j hj hji ↦ (he j hj).mul_eq_zero_of_isCoprime (he i hi) (hg hj hi hji)
    exact DFunLike.congr_fun hmul x
  -- Each piece already factors through E, since its projector commutes with E.
  calc
    ∑ i ∈ s, e i = (∑ i ∈ s, e i) * E := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(hE.commute_of_commute (he i hi).toIsSpectralProjection.commute.symm).eq]
      apply Eq.symm
      rw [ContinuousLinearMap.IsIdempotentElem.mul_eq_right_iff
        hE.toIsSpectralProjection.isIdempotentElem, ← hspan]
      exact le_iSup₂_of_le i hi le_rfl
    _ = E := by
      ext x
      exact hfix (show E x ∈ E.range from ⟨x, rfl⟩)

end ContinuousLinearMap.IsRieszColemanProjection
