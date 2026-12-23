/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Relative
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Excisive

/-!
# Singular simplices small for a family of subsets, inside those of the union

Let `U` be a family of subsets of a space `X`. The singular simplices of `X` lying in a member of
`U` form a subcomplex `TopCat.smallSingularSubcomplex` of the singular simplicial set of `X`, whose
chains are the sum `∑ᵢ C(Uᵢ)` of the chains of the members. It is contained in the subcomplex of
the simplices lying in the union `⋃ᵢ Uᵢ`, and the family is *excisive* when the inclusion of chains
`∑ᵢ C(Uᵢ) ⟶ C(⋃ᵢ Uᵢ)` is a quasi-isomorphism. For open subsets this is the small-chain theorem;
this file makes no assumption on the subsets, and relates three forms of the condition:

* the inclusion of the simplices of the subspace `⋃ᵢ Uᵢ` lying in a member into all its simplices;
* the inclusion of the two subcomplexes of the singular simplicial set of the ambient space `X`,
  which is the form suited to lattice arguments
  (`TopCat.quasiIso_chainComplexMap_smallSingularSubcomplex_ι_iff_homOfLE`);
* the map from the chains of `X` relative to the simplices lying in a member to the relative chains
  of `(X, ⋃ᵢ Uᵢ)`, which is a quasi-isomorphism when the family is excisive
  (`TopCat.quasiIso_chainComplexMap_smallSingularSubcomplexPairToSubset_of_quasiIso`, for
  `S = ⋃ᵢ Uᵢ`).

A family is excisive as soon as its finite subfamilies are, provided that every compact subset of
the union lies in finitely many members, since the image of a singular simplex is compact
(`TopCat.quasiIso_chainComplexMap_homOfLE_iUnion_of_finset`).

## Main results

* `TopCat.smallSingularSubcomplex_eq_iSup`: the simplices lying in a member are the union of those
  of the members.
* `TopCat.quasiIso_chainComplexMap_smallSingularSubcomplex_ι_iff_homOfLE`: the comparison of the
  first two forms above.
* `TopCat.quasiIso_chainComplexMap_homOfLE_iUnion_of_finset`: passage from the finite subfamilies to
  the whole family.

## References

* E. H. Spanier, *Algebraic Topology*, McGraw-Hill, 1966, Chapter 4, Section 6, excisive couples.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 2.1, Proposition 2.21
  on small chains.
-/

public section

open CategoryTheory Limits

universe w v u

namespace TopCat

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  (X : TopCat.{w}) {ι : Type*} (U : ι → Set X)

/-- The singular simplices of `X` lying in a member of the family `U` are those of the subspaces
`U i`. -/
lemma smallSingularSubcomplex_eq_iSup :
    X.smallSingularSubcomplex U =
      ⨆ i, SSet.Subcomplex.range (toSSet.map (ofHom (ContinuousMap.subtypeVal (U i)))) := by
  ext n σ
  rw [mem_smallSingularSubcomplex_iff, Subfunctor.iSup_obj, Set.mem_iUnion]
  exact exists_congr fun i ↦ (mem_range_toSSet_subtypeVal_iff (U i) n σ).symm

/-- For a family `U` of subsets of a subspace `S` of `X`, the chains of the singular simplices of
`S` lying in a member of `U` include into the singular chains of `S` by a quasi-isomorphism exactly
when, among the singular simplices of `X`, those lying in a member of `U` include into those lying
in `S` by a quasi-isomorphism on chains. -/
lemma quasiIso_chainComplexMap_smallSingularSubcomplex_ι_iff_homOfLE {S : Set X}
    (h : X.smallSingularSubcomplex U ≤
      SSet.Subcomplex.range (toSSet.map (ofHom (ContinuousMap.subtypeVal S)))) :
    QuasiIso (SSet.chainComplexMap
        ((of S).smallSingularSubcomplex fun i ↦ Subtype.val ⁻¹' U i).ι R) ↔
      QuasiIso (SSet.chainComplexMap (SSet.Subcomplex.homOfLE h) R) := by
  rw [← SSet.quasiIso_chainComplexMap_preimage_ι_iff, preimage_smallSingularSubcomplex]
  exact Iff.rfl

/-- **Passage from finite families to arbitrary ones.** Let `U` be a family of subsets of `X` such
that every compact subset of `⋃ᵢ Uᵢ` lies in the union of finitely many members. If the finite
subfamilies are excisive, then so is `U`: the singular simplices of `X` lying in a member of `U`
include into those lying in `⋃ᵢ Uᵢ` by a quasi-isomorphism on chains. -/
theorem quasiIso_chainComplexMap_homOfLE_iUnion_of_finset
    [HasColimitsOfShape (Finset ι) (Type w)] [HasColimitsOfShape (Finset ι) C]
    [HasExactColimitsOfShape (Finset ι) C]
    (hU : ∀ K : Set X, IsCompact K → K ⊆ ⋃ i, U i → ∃ s : Finset ι, K ⊆ ⋃ i ∈ s, U i)
    (h : ∀ s : Finset ι, QuasiIso (SSet.chainComplexMap (SSet.Subcomplex.homOfLE
      (X.smallSingularSubcomplex_le_range (fun i : s ↦ U i) (Set.subset_iUnion _))) R)) :
    QuasiIso (SSet.chainComplexMap (SSet.Subcomplex.homOfLE
      (X.smallSingularSubcomplex_le_range U (Set.subset_iUnion U))) R) := by
  classical
  -- Both sides are the directed unions of those of the finite subfamilies.
  have h₁ : ⨆ s : Finset ι, X.smallSingularSubcomplex (fun i : s ↦ U i) =
      X.smallSingularSubcomplex U := by
    refine le_antisymm (iSup_le fun s n σ hσ ↦ ?_) fun n σ hσ ↦ ?_
    · obtain ⟨i, hi⟩ := (mem_smallSingularSubcomplex_iff X _ σ).1 hσ
      exact (mem_smallSingularSubcomplex_iff X _ σ).2 ⟨i, hi⟩
    · obtain ⟨i, hi⟩ := (mem_smallSingularSubcomplex_iff X _ σ).1 hσ
      exact le_iSup (fun s : Finset ι ↦ X.smallSingularSubcomplex fun i : s ↦ U i) {i} n
        ((mem_smallSingularSubcomplex_iff X _ σ).2 ⟨⟨i, Finset.mem_singleton_self i⟩, hi⟩)
  have h₂ : ⨆ s : Finset ι,
      SSet.Subcomplex.range (toSSet.map (ofHom (ContinuousMap.subtypeVal (⋃ i : s, U i)))) =
        SSet.Subcomplex.range (toSSet.map (ofHom (ContinuousMap.subtypeVal (⋃ i, U i)))) := by
    refine le_antisymm (iSup_le fun s n σ hσ ↦ ?_) fun n σ hσ ↦ ?_
    · exact (mem_range_toSSet_subtypeVal_iff _ n σ).2
        (((mem_range_toSSet_subtypeVal_iff _ n σ).1 hσ).trans
          (Set.iUnion_subset fun i ↦ Set.subset_iUnion U i))
    · -- The image of a singular simplex is compact.
      obtain ⟨s, hs⟩ := hU _ (isCompact_range (X.toSSetObjEquiv n σ).continuous)
        ((mem_range_toSSet_subtypeVal_iff _ n σ).1 hσ)
      exact le_iSup (fun s : Finset ι ↦ SSet.Subcomplex.range
        (toSSet.map (ofHom (ContinuousMap.subtypeVal (⋃ i : s, U i))))) s n
          ((mem_range_toSSet_subtypeVal_iff _ n σ).2 (hs.trans (Set.biUnion_eq_iUnion _ _).subset))
  have hq := SSet.quasiIso_chainComplexMap_homOfLE_iSup R
    (K := fun s : Finset ι ↦ X.smallSingularSubcomplex fun i : s ↦ U i)
    (K' := fun s : Finset ι ↦ SSet.Subcomplex.range
      (toSSet.map (ofHom (ContinuousMap.subtypeVal (⋃ i : s, U i)))))
    (fun s t hst n σ hσ ↦ by
      obtain ⟨i, hi⟩ := (mem_smallSingularSubcomplex_iff X _ σ).1 hσ
      exact (mem_smallSingularSubcomplex_iff X _ σ).2
        ⟨⟨i, Finset.mem_of_subset hst i.property⟩, hi⟩)
    (fun s t hst n σ hσ ↦ (mem_range_toSSet_subtypeVal_iff _ n σ).2
      (((mem_range_toSSet_subtypeVal_iff _ n σ).1 hσ).trans (Set.iUnion_subset fun i ↦
        Set.subset_iUnion (fun i : t ↦ U i) ⟨i, Finset.mem_of_subset hst i.property⟩)))
    (fun s ↦ X.smallSingularSubcomplex_le_range (fun i : s ↦ U i) (Set.subset_iUnion _)) h
  exact (SSet.quasiIso_chainComplexMap_homOfLE_congr R h₁ h₂).1 hq

end TopCat
