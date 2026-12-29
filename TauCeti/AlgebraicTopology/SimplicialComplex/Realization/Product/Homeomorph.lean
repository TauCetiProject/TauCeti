/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Product.Injective
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Product.Existence

/-!
# Realizing finite ordered products

For partial-order vertex types and factors whose faces are original chains, a product with
finitely many faces realizes homeomorphically to the product of its factor realizations.
The homeomorphism is the canonical marginal map on barycentric coordinates. Its inverse is
the unique nonnegative, original-chain-supported coupling of the two coordinate vectors.

Finiteness is imposed on the product's face collection, rather than on ambient vertex types.
It makes the realized product compact, so the already continuous, injective marginal map is a
closed embedding. Existence of staircase couplings supplies surjectivity. This identification
is used to realize simplicial cylinders as topological cylinders.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer (2008), Theorem 10.21,
  pp. 169–170 (the partial-order product portion).
* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer (1972),
  Chapter 2 (triangulating products of polyhedra).
-/

public section

noncomputable section

namespace AbstractSimplicialComplex

variable {α β : Type*} [PartialOrder α] [PartialOrder β] [DecidableEq α] [DecidableEq β]
  (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β)
  (hprod : (K.orderedProd L).faces.Finite)
  (hK : ∀ σ ∈ K, IsChain (· ≤ ·) (σ : Set α))
  (hL : ∀ σ ∈ L, IsChain (· ≤ ·) (σ : Set β))

include hK hL in
/-- Every pair of points has a lift to the original chain-face ordered product.
This pointwise statement imposes no finiteness on either factor or the product. -/
theorem orderedProdRealizationMap_surjective :
    Function.Surjective (K.orderedProdRealizationMap L) := by
  intro p
  obtain ⟨z, hz₁, hz₂⟩ := K.exists_realization_orderedProd L hK hL p.1 p.2
  refine ⟨z, Prod.ext ?_ ?_⟩
  · apply Subtype.ext
    simpa only [orderedProdRealizationMap_fst_val,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      PreAbstractSimplicialComplex.SimplicialMap.coe_domainRestrict,
      PreAbstractSimplicialComplex.SimplicialMap.coe_orderedProdFst]
      using congrArg Subtype.val hz₁
  · apply Subtype.ext
    simpa only [orderedProdRealizationMap_snd_val,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      PreAbstractSimplicialComplex.SimplicialMap.coe_domainRestrict,
      PreAbstractSimplicialComplex.SimplicialMap.coe_orderedProdSnd]
      using congrArg Subtype.val hz₂

/-- The canonical homeomorphism from a finite realized chain-face product to its factors.
Only the product face collection is required to be finite. -/
def orderedProdRealizationHomeomorph :
    Realization (K.orderedProd L) ≃ₜ Realization K × Realization L :=
  (K.isClosedEmbedding_orderedProdRealizationMap L hprod).toIsEmbedding.toHomeomorphOfSurjective
    (K.orderedProdRealizationMap_surjective L hK hL)

/-- The homeomorphism uses the existing continuous marginal map. -/
@[simp]
theorem orderedProdRealizationHomeomorph_apply (x : Realization (K.orderedProd L)) :
    K.orderedProdRealizationHomeomorph L hprod hK hL x = K.orderedProdRealizationMap L x :=
  (rfl)

/-- The inverse's first barycentric marginal is the first prescribed coordinate vector. -/
@[simp]
theorem orderedProdRealizationHomeomorph_symm_fst_val
    (p : Realization K × Realization L) :
    Finsupp.mapDomain Prod.fst
      ((K.orderedProdRealizationHomeomorph L hprod hK hL).symm p).val = p.1.val := by
  have h := congrArg (fun q => q.1.val)
    ((K.orderedProdRealizationHomeomorph L hprod hK hL).apply_symm_apply p)
  simpa only [orderedProdRealizationHomeomorph_apply,
    orderedProdRealizationMap_fst_val] using h

/-- The inverse's second barycentric marginal is the second prescribed coordinate vector. -/
@[simp]
theorem orderedProdRealizationHomeomorph_symm_snd_val
    (p : Realization K × Realization L) :
    Finsupp.mapDomain Prod.snd
      ((K.orderedProdRealizationHomeomorph L hprod hK hL).symm p).val = p.2.val := by
  have h := congrArg (fun q => q.2.val)
    ((K.orderedProdRealizationHomeomorph L hprod hK hL).apply_symm_apply p)
  simpa only [orderedProdRealizationHomeomorph_apply,
    orderedProdRealizationMap_snd_val] using h

end AbstractSimplicialComplex
