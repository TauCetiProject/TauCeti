/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Cochains.Naturality
public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Map
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Functoriality

/-!
# Cellular maps act on cellular cochains with values in a local system

Let `f : C ⟶ C'` be a cellular map between relative CW complexes, so that `f` carries each
skeleton `Xⁿ` of `C` into the skeleton `X'ⁿ` of `C'`, and let `L` be a local coefficient system
on `C'`. Pulling cochains back along the restriction of `f` to the skeletal pairs gives maps

`Hⁿ(X'ⁿ, X'ⁿ⁻¹; L) ⟶ Hⁿ(Xⁿ, Xⁿ⁻¹; f*L)`

of cellular cochain groups with values in a local system (`TauCeti.directCellularCochainGroupMap`).
They commute with the cellular coboundaries
(`TauCeti.directCellularCoboundary_comp_directCellularCochainGroupMap`), so they form a cochain map
`TauCeti.directCellularCochainComplexMap` from the cellular cochain complex of `C'` with values in
`L` to that of `C` with values in `f*L`. It is the cohomological counterpart of
`TauCeti.twistedCellularChainComplexMap`. With values in the local system `H⁰(F; M)` of a Serre
fibration, it is the action of a map of bases on the row `E₂^{s,0} ≅ H^s(B; H⁰(F; M))` of the second
page of the cohomological Serre spectral sequence.

The cellular coboundary is the map from relative to absolute cohomology followed by the connecting
morphism of the next skeletal pair, and both are natural in maps of pairs. Restricted to the
skeleta, the pullback of `f*L` and that of `L` along the restriction of `f` agree
(`TauCeti.skeletonSystem_pullback_obj`), so the coefficients are matched by equalities of local
systems.

## Main definitions

* `TauCeti.directCellularCochainGroupMap`: the map of cellular cochain groups with values in a local
  system induced by a cellular map.
* `TauCeti.directCellularCochainComplexMap`: the cochain map they form.

## Main results

* `TauCeti.directCellularCoboundary_comp_directCellularCochainGroupMap`: the maps of cellular
  cochain groups commute with the cellular coboundaries.
* `TauCeti.directCellularCochainComplexMap_naturality_coefficient`: the cochain map is natural in
  the local coefficient system.
* `TauCeti.directCellularCochainComplexMap_id`, `TauCeti.directCellularCochainComplexMap_comp`: the
  identity and composition laws, with the pullbacks along the identity and along a composite matched
  by the canonical isomorphisms.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.1 (cellular cohomology, Theorem 3.5) and
  Section 3.H.
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter VI.
-/

public section

noncomputable section

open CategoryTheory Topology Topology.RelCWComplex

universe w v u

namespace TauCeti

open LocalCoefficientSystem

section Generic

variable {P Q : TopPair.{w}} (g : P ⟶ Q) {R : Type u} [Ring R] {s : P.fst ⟶ Q.fst}
  (hs : s = TopPair.Hom.fst g) {N N₀ N₁ : LocalCoefficientSystem.{u, w, max w v} R P.fst}
  {M S : LocalCoefficientSystem.{u, w, max w v} R Q.fst}

/-- The step of the comparison of cellular coboundaries before the connecting morphisms: the map
from relative to absolute cohomology, followed by the pullback along the map of ambient spaces, is
the pullback along the map of pairs followed by the map to absolute cohomology. It is stated for an
arbitrary map `s` equal to the ambient component of the map of pairs, so that it applies to the
restriction of a cellular map to the subspace of the pair `(Xⁿ⁺¹, Xⁿ)`, which is the ambient space
of `(Xⁿ, Xⁿ⁻¹)` only after unfolding the skeletal pairs. -/
private lemma directCohomologyπ_comp_cohomologyPullback_comp_coefficientMap
    (c : M ⟶ S) (a₁ : (pullback s.hom).obj S ⟶ N₀) (a₂ : N₀ ⟶ N)
    (γ₁ : (pullback (TopPair.Hom.fst g).hom).obj M ⟶ N₁) (γ₂ : N₁ ⟶ N)
    (hγ : γ₁ ≫ γ₂ = eqToHom (congrArg (fun t : P.fst ⟶ Q.fst ↦ (pullback t.hom).obj M) hs.symm) ≫
      (pullback s.hom).map c ≫ a₁ ≫ a₂) (k : ℕ) :
    Q.directCohomologyπ M k ≫ cohomologyCoefficientMap c k ≫ cohomologyPullback s S k ≫
        cohomologyCoefficientMap a₁ k ≫ cohomologyCoefficientMap a₂ k =
      TopPair.directCohomologyMap g M k ≫ P.directCohomologyCoefficientMap γ₁ k ≫
        P.directCohomologyπ N₁ k ≫ cohomologyCoefficientMap γ₂ k := by
  subst hs
  rw [eqToHom_refl, Category.id_comp] at hγ
  rw [← TopPair.directCohomologyπ_naturality_coefficient,
    ← TopPair.directCohomologyCoefficientMap_comp_assoc, hγ,
    TopPair.directCohomologyπ_naturality_coefficient, TopPair.directCohomologyπ_naturality_assoc,
    cohomologyPullback_coefficient_naturality_assoc, cohomologyCoefficientMap_comp,
    cohomologyCoefficientMap_comp]

end Generic

variable {X Y : Type w} [TopologicalSpace X] [T2Space X]
  [TopologicalSpace Y] [T2Space Y] {D : Set X} {E : Set Y}
  (C : Set X) [RelCWComplex C D] (C' : Set Y) [RelCWComplex C' E]
  {f : TopCat.of C ⟶ TopCat.of C'} (hf : IsCellular C C' f)
  {R : Type u} [Ring R] (L : LocalCoefficientSystem.{u, w, max w v} R (TopCat.of C'))

/-- The identification of the two restricted systems acts by transport in each fibre. -/
lemma skeletonSystem_pullback_obj_eq_pullback_skeletonPairMap_app (n : ℕ)
    (x : FundamentalGroupoid (skeletonPair C n).fst) :
    (eqToHom (skeletonSystem_pullback_obj_eq_pullback_skeletonPairMap C C' hf L n).symm).app x =
      eqToHom (congrArg (fun K : LocalCoefficientSystem.{u, w, max w v} R
        (skeletonPair C n).fst ↦ K.obj x)
        (skeletonSystem_pullback_obj_eq_pullback_skeletonPairMap C C' hf L n).symm) :=
  eqToHom_app _ _

/-- The map `Hⁿ(X'ⁿ, X'ⁿ⁻¹; L) ⟶ Hⁿ(Xⁿ, Xⁿ⁻¹; f*L)` of cellular cochain groups with values in a
local system induced by a cellular map `f`. -/
def directCellularCochainGroupMap (n : ℕ) :
    directCellularCochainGroup C' L n ⟶ directCellularCochainGroup C ((pullback f.hom).obj L) n :=
  TopPair.directCohomologyMap (skeletonPairMap C C' hf n) (skeletonSystem C' L (n + 1)) n ≫
    (skeletonPair C n).directCohomologyCoefficientMap
      (eqToHom (skeletonSystem_pullback_obj_eq_pullback_skeletonPairMap C C' hf L n).symm) n

/-- The map of cellular cochain groups is the map of relative cohomology induced by the skeletal
pair map, followed by the matching of the coefficient systems. -/
lemma directCellularCochainGroupMap_def (n : ℕ) :
    directCellularCochainGroupMap C C' hf L n =
      TopPair.directCohomologyMap (skeletonPairMap C C' hf n) (skeletonSystem C' L (n + 1)) n ≫
        (skeletonPair C n).directCohomologyCoefficientMap
          (eqToHom (skeletonSystem_pullback_obj_eq_pullback_skeletonPairMap C C' hf L n).symm) n :=
  (rfl)

/-- **The maps of cellular cochain groups induced by a cellular map commute with the cellular
coboundaries with values in a local system.** -/
@[reassoc]
lemma directCellularCoboundary_comp_directCellularCochainGroupMap (n : ℕ) :
    directCellularCoboundary C' L n ≫ directCellularCochainGroupMap C C' hf L (n + 1) =
      directCellularCochainGroupMap C C' hf L n ≫
        directCellularCoboundary C ((pullback f.hom).obj L) n := by
  -- Move the map of pairs `(Xⁿ⁺¹, Xⁿ)` and the coefficient identification past the connecting
  -- morphisms, so that both sides end with the connecting morphism for `C`.
  have hδ := TopPair.directCohomologyδ_naturality (skeletonPairMap C C' hf (n + 1))
    (skeletonSystem C' L (n + 1 + 1)) n (n + 1) rfl
  have h₁ := TopPair.directCohomologyδ_naturality_coefficient (P := skeletonPair C (n + 1))
    (eqToHom (skeletonSystem_pullback_obj_eq_pullback_skeletonPairMap C C' hf L (n + 1)).symm)
    n (n + 1) rfl
  -- The subspace component of the map of `(Xⁿ⁺¹, Xⁿ)` is the ambient component of that of
  -- `(Xⁿ, Xⁿ⁻¹)`; the remaining coefficient maps identify fibres of `L` over equal points.
  have e : TopPair.Hom.snd (skeletonPairMap C C' hf (n + 1)) =
      TopPair.Hom.fst (skeletonPairMap C C' hf n) :=
    (skeletonPairMap_snd C C' hf (n + 1)).trans (skeletonPairMap_fst C C' hf n).symm
  have key := directCohomologyπ_comp_cohomologyPullback_comp_coefficientMap
    (skeletonPairMap C C' hf n) e (skeletonPairSubspaceSystemIso C' L (n + 1)).inv
    (TopPair.subspaceSystemPullbackIso (skeletonPairMap C C' hf (n + 1))
      (skeletonSystem C' L (n + 1 + 1))).inv
    ((pullback (skeletonPair C (n + 1)).map.hom).map
      (eqToHom (skeletonSystem_pullback_obj_eq_pullback_skeletonPairMap C C' hf L (n + 1)).symm))
    (eqToHom (skeletonSystem_pullback_obj_eq_pullback_skeletonPairMap C C' hf L n).symm)
    (skeletonPairSubspaceSystemIso C ((pullback f.hom).obj L) (n + 1)).inv ?_ n
  · rw [directCellularCoboundary_def, directCellularCoboundary_def,
      directCellularCochainGroupMap_def, directCellularCochainGroupMap_def]
    simp only [Category.assoc] at key ⊢
    -- The skeletal pairs agree with the pairs of the lemmas above only after unfolding them, so
    -- `erw` is needed to rewrite.
    erw [reassoc_of% hδ, h₁, reassoc_of% key]
  · ext x : 2
    -- Normalize components before comparing the two transports of the same fibre.
    simp only [NatTrans.comp_app]
    erw [skeletonSystem_pullback_obj_eq_pullback_skeletonPairMap_app C C' hf L n]
    simp only [
      eqToHom_app, pullback_map_app,
      skeletonPairSubspaceSystemIso_inv_app, TopPair.subspaceSystemPullbackIso_inv_app]
    -- The skeletal inclusions in the fibres agree after unfolding.
    erw [Category.id_comp, Category.comp_id, eqToHom_trans, eqToHom_trans]
    -- Both sides are now identifications of the same two fibres of `L`, stated over the skeletal
    -- pairs and their unfoldings, so they agree definitionally.
    rfl

/-- **A cellular map induces a cochain map of cellular cochain complexes with values in a local
system**, from the complex of `C'` with values in `L` to that of `C` with values in `f*L`. -/
def directCellularCochainComplexMap :
    directCellularCochainComplex C' L ⟶
      directCellularCochainComplex C ((pullback f.hom).obj L) where
  f n := eqToHom (directCellularCochainComplex_X C' L n) ≫
    directCellularCochainGroupMap C C' hf L n ≫ eqToHom (directCellularCochainComplex_X C _ n).symm
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    rw [directCellularCochainComplex_d, directCellularCochainComplex_d]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [directCellularCoboundary_comp_directCellularCochainGroupMap_assoc]

/-- The components of the cellular cochain map are the maps of cellular cochain groups, transported
across `TauCeti.directCellularCochainComplex_X`. -/
@[simp]
lemma directCellularCochainComplexMap_f (n : ℕ) :
    (directCellularCochainComplexMap C C' hf L).f n =
      eqToHom (directCellularCochainComplex_X C' L n) ≫ directCellularCochainGroupMap C C' hf L n ≫
        eqToHom (directCellularCochainComplex_X C _ n).symm :=
  (rfl)

/-- The maps of cellular cochain groups induced by a cellular map are natural in the local
coefficient system. -/
@[reassoc]
lemma directCellularCochainGroupMap_naturality_coefficient
    {L K : LocalCoefficientSystem.{u, w, max w v} R (TopCat.of C')} (η : L ⟶ K) (n : ℕ) :
    directCellularCochainGroupCoefficientMap C' η n ≫ directCellularCochainGroupMap C C' hf K n =
      directCellularCochainGroupMap C C' hf L n ≫
        directCellularCochainGroupCoefficientMap C ((pullback f.hom).map η) n := by
  rw [directCellularCochainGroupCoefficientMap_def, directCellularCochainGroupCoefficientMap_def,
    directCellularCochainGroupMap_def, directCellularCochainGroupMap_def,
    TopPair.directCohomologyMap_naturality_assoc, Category.assoc,
    ← TopPair.directCohomologyCoefficientMap_comp, ← TopPair.directCohomologyCoefficientMap_comp]
  refine congrArg (fun φ ↦ _ ≫ (skeletonPair C n).directCohomologyCoefficientMap φ n) ?_
  ext x : 2
  -- The restriction of `f` to the skeleton is `f` on points.
  have hx : (FundamentalGroupoid.map
      (ContinuousMap.inclusion (skeletonLT C' ((n + 1 : ℕ) : ℕ∞)).subset_complex)).obj
        ((FundamentalGroupoid.map (TopPair.Hom.fst (skeletonPairMap C C' hf n)).hom).obj x) =
      (FundamentalGroupoid.map f.hom).obj ((FundamentalGroupoid.map
        (ContinuousMap.inclusion (skeletonLT C ((n + 1 : ℕ) : ℕ∞)).subset_complex)).obj x) := by
    rw [skeletonPairMap_fst]
    exact congrArg FundamentalGroupoid.mk
      (ConcreteCategory.congr_hom (skeletonMap_comp_inclusion_complex C C' hf (n + 1)) x.as)
  -- Both sides evaluate η between the same transported fibres.
  simp only [NatTrans.comp_app, eqToHom_app]
  exact eqToHom_naturality (fun y ↦ η.app y) hx

/-- The cochain map induced by a cellular map is natural in the local coefficient system. -/
@[reassoc]
lemma directCellularCochainComplexMap_naturality_coefficient
    {L K : LocalCoefficientSystem.{u, w, max w v} R (TopCat.of C')} (η : L ⟶ K) :
    directCellularCochainComplexCoefficientMap C' η ≫ directCellularCochainComplexMap C C' hf K =
      directCellularCochainComplexMap C C' hf L ≫
        directCellularCochainComplexCoefficientMap C ((pullback f.hom).map η) := by
  ext n : 1
  simp [reassoc_of% directCellularCochainGroupMap_naturality_coefficient C C' hf η n]

/-- The identity cellular map acts on the cellular cochain groups as the identification of `L` with
its pullback along the identity. -/
@[simp]
lemma directCellularCochainGroupMap_id
    (L : LocalCoefficientSystem.{u, w, max w v} R (TopCat.of C)) (n : ℕ) :
    directCellularCochainGroupMap C C (isCellular_id C) L n =
      directCellularCochainGroupCoefficientMap C ((pullbackIdIso (TopCat.of C)).inv.app L) n := by
  have h := TopPair.directCohomologyMap_congr (f := skeletonPairMap C C (isCellular_id C) n)
    (f' := 𝟙 _) (skeletonSystem C L (n + 1)) (congrArg TopPair.Hom.fst (skeletonPairMap_id C n)) n
  rw [directCellularCochainGroupMap_def, h, TopPair.directCohomologyMap_id,
    directCellularCochainGroupCoefficientMap_def, ← TopPair.directCohomologyCoefficientMap_comp,
    ← TopPair.directCohomologyCoefficientMap_comp]
  refine congrArg ((skeletonPair C n).directCohomologyCoefficientMap · n) ?_
  ext x : 2
  -- Both composites identify the same two fibres.
  simp only [NatTrans.comp_app]
  erw [skeletonSystem_pullback_obj_eq_pullback_skeletonPairMap_app C C (isCellular_id C) L n]
  simp only [
    eqToHom_app, pullback_map_app,
    TopPair.fstPullbackIdIso_inv_app, pullbackIdIso_inv_app_app]
  -- Pullback along the identity agrees with the original system after unfolding.
  erw [Category.id_comp, eqToHom_trans]
  rfl

/-- The identity cellular map acts on the cellular cochain complex as the identification of `L` with
its pullback along the identity. -/
@[simp]
lemma directCellularCochainComplexMap_id
    (L : LocalCoefficientSystem.{u, w, max w v} R (TopCat.of C)) :
    directCellularCochainComplexMap C C (isCellular_id C) L =
      directCellularCochainComplexCoefficientMap C ((pullbackIdIso (TopCat.of C)).inv.app L) := by
  ext n : 1
  rw [directCellularCochainComplexMap_f, directCellularCochainComplexCoefficientMap_f,
    directCellularCochainGroupMap_id]

section Comp

variable {Z : Type w} [TopologicalSpace Z] [T2Space Z] {F : Set Z}
  (C'' : Set Z) [RelCWComplex C'' F]
  {g : TopCat.of C' ⟶ TopCat.of C''} (hg : IsCellular C' C'' g)

/-- The maps of cellular cochain groups with values in a local system respect composition of
cellular maps, once the pullback of `L` along the composite is identified with the iterated
pullback. -/
@[reassoc]
lemma directCellularCochainGroupMap_comp
    (L : LocalCoefficientSystem.{u, w, max w v} R (TopCat.of C'')) (n : ℕ) :
    directCellularCochainGroupMap C C'' (IsCellular.comp C C' hf hg) L n ≫
        directCellularCochainGroupCoefficientMap C ((pullbackCompIso f.hom g.hom).hom.app L) n =
      directCellularCochainGroupMap C' C'' hg L n ≫
        directCellularCochainGroupMap C C' hf ((pullback g.hom).obj L) n := by
  have h := TopPair.directCohomologyMap_congr
    (f := skeletonPairMap C C'' (IsCellular.comp C C' hf hg) n)
    (f' := skeletonPairMap C C' hf n ≫ skeletonPairMap C' C'' hg n) (skeletonSystem C'' L (n + 1))
    (congrArg TopPair.Hom.fst (skeletonPairMap_comp C C' hf C'' hg n)) n
  simp only [directCellularCochainGroupMap_def, directCellularCochainGroupCoefficientMap_def, h,
    TopPair.directCohomologyMap_comp, Category.assoc,
    TopPair.directCohomologyMap_naturality_assoc,
    ← TopPair.directCohomologyCoefficientMap_comp]
  refine congrArg (fun φ ↦ _ ≫ _ ≫ (skeletonPair C n).directCohomologyCoefficientMap φ n) ?_
  ext x : 2
  -- Both composites identify the same two fibres.
  simp only [NatTrans.comp_app]
  erw [skeletonSystem_pullback_obj_eq_pullback_skeletonPairMap_app C C''
    (IsCellular.comp C C' hf hg) L n]
  simp only [
    eqToHom_app, pullback_map_app,
    TopPair.fstPullbackCompIso_inv_app, pullbackCompIso_hom_app_app]
  -- Iterated pullback agrees with pullback along the composite after unfolding.
  erw [Category.id_comp,
    Category.comp_id, eqToHom_trans, eqToHom_trans]
  rfl

/-- The maps of cellular cochain complexes with values in a local system respect composition of
cellular maps, once the pullback of `L` along the composite is identified with the iterated
pullback. -/
@[reassoc]
lemma directCellularCochainComplexMap_comp
    (L : LocalCoefficientSystem.{u, w, max w v} R (TopCat.of C'')) :
    directCellularCochainComplexMap C C'' (IsCellular.comp C C' hf hg) L ≫
        directCellularCochainComplexCoefficientMap C ((pullbackCompIso f.hom g.hom).hom.app L) =
      directCellularCochainComplexMap C' C'' hg L ≫
        directCellularCochainComplexMap C C' hf ((pullback g.hom).obj L) := by
  ext n : 1
  simp [reassoc_of% directCellularCochainGroupMap_comp C C' hf C'' hg L n]

end Comp

end TauCeti
