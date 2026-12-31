/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Additivity
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic
public import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Subcomplex
import TauCeti.AlgebraicTopology.SimplicialSet.Subcomplex
import TauCeti.AlgebraicTopology.Singular.Subspace
import TauCeti.CategoryTheory.Subfunctor.Coproduct

/-!
# Comparing a subcomplex of singular simplices with all of them, over open sets

Let `S` be an affinely stable subcomplex of the singular simplicial set of a space `M`
(`SSet.Subcomplex.IsAffineStable`), such as the smooth singular simplices of a manifold or the
Lipschitz singular simplices of a metric space. For an open set `U` of `M`, the singular simplices
of `U` which lie in `S` as simplices of `M` form the preimage of `S` along the inclusion of `U`.
Say that `U` is good if the inclusion of the chains of this preimage into the singular chains of `U`
is a quasi-isomorphism. This file proves the two steps of a Mayer–Vietoris induction for this
property.

* If `U`, `V` and `U ∩ V` are good, so is `U ∪ V`. Inside the singular simplices of `W = U ∪ V`,
  the simplices lying in `U ∩ V`, in `U` and in `V` and those lying in `U` or in `V` form a
  bicartesian square, and so do their intersections with the simplices belonging to `S`. Comparing
  the two Mayer–Vietoris sequences gives a quasi-isomorphism on the chains of simplices lying in
  `U` or in `V`, and the small-chain theorems identify it with the comparison over `W`.
* If the members of a family of pairwise disjoint open sets are good, so is their union: a simplex
  is connected, so it lies in a single member.

On a manifold, `TauCeti.quasiIso_chainComplexMap_preimage_subtypeVal_ι_of_extChartAt` in
`TauCeti.AlgebraicTopology.Singular.MayerVietoris.Manifold` concludes that all open sets are good
once those with convex image in a chart are.

## Main results

* `TauCeti.quasiIso_chainComplexMap_preimage_subtypeVal_ι_sup`: the union of two open sets.
* `TauCeti.quasiIso_chainComplexMap_preimage_subtypeVal_ι_iSup` and
  `TauCeti.quasiIso_chainComplexMap_preimage_subtypeVal_ι_iSup_nat`: a disjoint union of open sets,
  indexed by a type in the universe of `M` or by `ℕ`.
* `TauCeti.quasiIso_chainComplexMap_preimage_subtypeVal_ι_top_iff`: the comparison over the open
  set `⊤` is the comparison over `M`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 18, proof of Theorem 18.7.
* A. Hatcher, *Algebraic Topology*, Section 2.2, the Mayer–Vietoris sequences.
-/

public section

noncomputable section

open CategoryTheory Limits Function TopologicalSpace TopCat

universe u v w

namespace TauCeti

variable {M : Type u} [TopologicalSpace M] {C : Type v} [Category.{w} C] [HasCoproducts.{u} C]
  (R : C) (S : (toSSet.obj (of M)).Subcomplex)

section Preadditive

variable [Preadditive C] [CategoryWithHomology C]

/-- The comparison over the open set `⊤` is a quasi-isomorphism exactly when the comparison over
`M` is one. -/
theorem quasiIso_chainComplexMap_preimage_subtypeVal_ι_top_iff :
    QuasiIso (SSet.chainComplexMap (S.preimage
        (toSSet.map (ofHom (ContinuousMap.subtypeVal ((⊤ : Opens M) : Set M))))).ι R) ↔
      QuasiIso (SSet.chainComplexMap S.ι R) := by
  let e : of ((⊤ : Opens M) : Set M) ≅ of M := isoOfHomeo (Homeomorph.Set.univ M)
  have he : ofHom (ContinuousMap.subtypeVal ((⊤ : Opens M) : Set M)) = e.hom := by
    ext x
    simp [e]
  rw [he]
  exact (SSet.Subcomplex.morphismProperty_ι_iff_of_preimage_eq
    ((HomologicalComplex.quasiIso C _).inverseImage ((SSet.chainComplexFunctor C).obj R))
    (toSSet.mapIso e).symm (A := S) (by rw [Iso.symm_inv, Functor.mapIso_hom])).symm

/-- For open sets `U ≤ W`, the comparison over `U` is a quasi-isomorphism exactly when it is one
for the simplices of `W` lying in `U`. -/
private lemma quasiIso_preimage_subtypeVal_ι_iff_homOfLE {U W : Opens M} (h : U ≤ W) :
    QuasiIso (SSet.chainComplexMap
        (S.preimage (toSSet.map (ofHom (ContinuousMap.subtypeVal (U : Set M))))).ι R) ↔
      QuasiIso (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (inf_le_right :
        S.preimage (toSSet.map (ofHom (ContinuousMap.subtypeVal (W : Set M)))) ⊓
            SSet.Subcomplex.range
              (toSSet.map (ofHom ⟨Opens.inclusion h, continuous_inclusion h⟩)) ≤
          SSet.Subcomplex.range
            (toSSet.map (ofHom ⟨Opens.inclusion h, continuous_inclusion h⟩)))) R) := by
  have : Mono (ofHom ⟨Opens.inclusion h, continuous_inclusion h⟩) :=
    (TopCat.mono_iff_injective _).2 (Set.inclusion_injective h)
  rw [← preimage_subtypeVal_preimage_inclusion S h]
  exact SSet.Subcomplex.morphismProperty_preimage_ι_iff
    ((HomologicalComplex.quasiIso C _).inverseImage ((SSet.chainComplexFunctor C).obj R)) _ _

end Preadditive

section Abelian

variable [Abelian C]

/-- **The Mayer–Vietoris step.** Let `S` be an affinely stable subcomplex of the singular simplices
of `M`. If the chains of the simplices in `S` include into singular chains by a quasi-isomorphism
over the open sets `U`, `V` and `U ∩ V`, then they do so over `U ∪ V`. -/
theorem quasiIso_chainComplexMap_preimage_subtypeVal_ι_sup [S.IsAffineStable] (U V : Opens M)
    (hU : QuasiIso (SSet.chainComplexMap
      (S.preimage (toSSet.map (ofHom (ContinuousMap.subtypeVal (U : Set M))))).ι R))
    (hV : QuasiIso (SSet.chainComplexMap
      (S.preimage (toSSet.map (ofHom (ContinuousMap.subtypeVal (V : Set M))))).ι R))
    (hUV : QuasiIso (SSet.chainComplexMap
      (S.preimage (toSSet.map (ofHom (ContinuousMap.subtypeVal ((U ⊓ V : Opens M) : Set M))))).ι
      R)) :
    QuasiIso (SSet.chainComplexMap
      (S.preimage (toSSet.map (ofHom (ContinuousMap.subtypeVal ((U ⊔ V : Opens M) : Set M))))).ι
      R) := by
  -- Comparing Mayer–Vietoris sequences gives a quasi-isomorphism on the chains of the simplices of
  -- `U ∪ V` lying in `U` or in `V`.
  have h := SSet.quasiIso_chainComplexMap_homOfLE_inf_of_bicartSq R
    (bicartSq_range_toSSet_map_inclusion U V)
    ((quasiIso_preimage_subtypeVal_ι_iff_homOfLE R S _).1 hUV)
    ((quasiIso_preimage_subtypeVal_ι_iff_homOfLE R S (le_sup_left : U ≤ U ⊔ V)).1 hU)
    ((quasiIso_preimage_subtypeVal_ι_iff_homOfLE R S (le_sup_right : V ≤ U ⊔ V)).1 hV)
  -- By the small-chain theorems, this is the conclusion.
  have hcov : ⋃ i, ![{x : ↥(U ⊔ V) | (x : M) ∈ U}, {x | (x : M) ∈ V}] i = Set.univ := by
    rw [Set.iUnion_vecCons_pair]
    exact Set.eq_univ_of_forall fun x ↦ Opens.mem_sup.1 x.property
  exact (quasiIso_chainComplexMap_ι_iff_homOfLE_inf_smallSingularSubcomplex R _ _
    (IsOpen.vecCons (U.isOpen.preimage continuous_subtypeVal)
      (V.isOpen.preimage continuous_subtypeVal)) hcov).2 h

/-- **The disjoint-union step.** If the chains of the simplices in `S` include into singular chains
by a quasi-isomorphism over each member of a family of pairwise disjoint open sets, and coproducts
over the index set are exact, then they do so over the union. -/
theorem quasiIso_chainComplexMap_preimage_subtypeVal_ι_iSup {ι : Type u}
    [HasExactColimitsOfShape (Discrete ι) C] (s : ι → Opens M) (hs : Pairwise (Disjoint on s))
    (h : ∀ i, QuasiIso (SSet.chainComplexMap
      (S.preimage (toSSet.map (ofHom (ContinuousMap.subtypeVal (s i : Set M))))).ι R)) :
    QuasiIso (SSet.chainComplexMap (S.preimage
      (toSSet.map (ofHom (ContinuousMap.subtypeVal ((⨆ i, s i : Opens M) : Set M))))).ι R) := by
  let T (U : Opens M) := S.preimage (toSSet.map (ofHom (ContinuousMap.subtypeVal (U : Set M))))
  let j (i : ι) := toSSet.map (ofHom ⟨Opens.inclusion (le_iSup s i), continuous_inclusion _⟩)
  have hT (i : ι) : T (s i) = (T (⨆ i, s i)).preimage (j i) :=
    (preimage_subtypeVal_preimage_inclusion S (le_iSup s i)).symm
  let g (i : ι) : (T (s i) : SSet) ⟶ (T (⨆ i, s i) : SSet) :=
    SSet.Subcomplex.homOfLE (hT i).le ≫ SSet.Subcomplex.fromPreimage _ (j i)
  have hg (i : ι) : g i ≫ (T (⨆ i, s i)).ι = (T (s i)).ι ≫ j i := by simp [g]
  -- The simplices in `S` over the union are the coproduct of those over the members.
  have hc : IsColimit (Cofan.mk (T (⨆ i, s i) : SSet) g) :=
    Subfunctor.isColimitCofanOfPreimageLE _ _ (isColimitCofanToSSetOpens s hs) _
      (fun i ↦ by rw [← SSet.Subcomplex.preimage_eq_subfunctor_preimage]; exact (hT i).ge) _ hg
  rw [quasiIso_iff]
  intro k
  rw [quasiIsoAt_iff_isIso_homologyMap]
  -- Homology commutes with these coproducts, and the comparison is the coproduct of comparisons.
  have hc₁ := isColimitCofanMkObjOfIsColimit (HomologicalComplex.homologyFunctor C _ k) _ _
    (isColimitCofanMkObjOfIsColimit ((SSet.chainComplexFunctor C).obj R) _ _ hc)
  have hc₂ := isColimitCofanSingularHomologyOpens s C R k hs
  let e := hc₁.coconePointsIsoOfNatIso hc₂
    (Discrete.natIso fun i ↦ asIso (SSet.homologyMap (T (s i.as)).ι R k))
  have he : e.hom = SSet.homologyMap (T (⨆ i, s i)).ι R k := by
    refine hc₁.hom_ext fun ⟨i⟩ ↦ ?_
    rw [IsColimit.comp_coconePointsIsoOfNatIso_hom]
    simp only [Cofan.mk_ι_app, Discrete.natIso_hom_app, asIso_hom]
    exact (SSet.homologyMap_comp (f := (T (s i)).ι) (g := j i) ..).symm.trans
      ((congrArg (SSet.homologyMap · R k) (hg i)).symm.trans
        (SSet.homologyMap_comp (f := g i) (g := (T (⨆ i, s i)).ι) ..))
  have he' : IsIso e.hom := inferInstance
  rw [he] at he'
  exact he'

/-- **The countable disjoint-union step.** If countable coproducts are exact in the coefficient
category and the chains of the simplices in `S` include into singular chains by a quasi-isomorphism
over each member of a sequence of pairwise disjoint open sets, then they do so over the union. -/
theorem quasiIso_chainComplexMap_preimage_subtypeVal_ι_iSup_nat
    [HasExactColimitsOfShape (Discrete ℕ) C] (s : ℕ → Opens M) (hs : Pairwise (Disjoint on s))
    (h : ∀ n, QuasiIso (SSet.chainComplexMap
      (S.preimage (toSSet.map (ofHom (ContinuousMap.subtypeVal (s n : Set M))))).ι R)) :
    QuasiIso (SSet.chainComplexMap (S.preimage
      (toSSet.map (ofHom (ContinuousMap.subtypeVal ((⨆ n, s n : Opens M) : Set M))))).ι R) := by
  have : HasCoproducts.{0} C := hasCoproducts_shrink
  have : HasExactColimitsOfShape (Discrete (ULift.{u} ℕ)) C :=
    .of_domain_equivalence C (Discrete.equivalence (Equiv.ulift.symm : ℕ ≃ ULift.{u} ℕ))
  have hsup : ⨆ n, s n = ⨆ i : ULift.{u} ℕ, s i.down :=
    (Equiv.ulift.{u}.surjective.iSup_comp s).symm
  rw [hsup]
  exact quasiIso_chainComplexMap_preimage_subtypeVal_ι_iSup R S (fun i : ULift.{u} ℕ ↦ s i.down)
    (fun i j hij ↦ hs fun hd ↦ hij (ULift.ext hd)) fun i ↦ h i.down

end Abelian

end TauCeti
