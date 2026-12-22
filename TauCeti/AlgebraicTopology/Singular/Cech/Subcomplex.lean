/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cech.QuasiIso
public import TauCeti.AlgebraicTopology.SimplicialObject.RestrictAugmentation

/-!
# Čech augmentation over a singular subcomplex

The Čech--singular augmentation over small chains restricts over any subcomplex of the
small singular simplices. Its degreewise extra degeneracies are preserved by restriction,
so the restricted total complex computes the homology of the chosen subcomplex.

The row equivalence and its map formula adapt `openCoverSmallSingularAugmentationRowHomotopyEquiv`
and `openCoverSmallSingularAugmentationRowHomotopyEquiv_hom` from `SmallChains.lean`.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology TopologicalSpace Opposite
open scoped Simplicial

universe v u

namespace TauCeti.TopCat

variable {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
  (S : (X.smallSingularSubcomplex (fun i ↦ (U i : Set X))).toSSet.Subcomplex)

/-- Restrict the Čech--singular nerve over a subcomplex of the small singular simplices. -/
abbrev openCoverSubcomplexAugmentedSingularNerve : SimplicialObject.Augmented SSet.{u} :=
  (openCoverSmallAugmentedSingularNerve U).restrictSubcomplex S

/-- In each singular degree the restricted nerve retains the extra degeneracy. -/
def openCoverSubcomplexAugmentedSingularNerveExtraDegeneracy (q : ℕ) :
    SimplicialObject.Augmented.ExtraDegeneracy
      (((SimplicialObject.Augmented.whiskering SSet.{u} (Type u)).obj
        ((evaluation _ _).obj (op ⦋q⦌))).obj
          (openCoverSubcomplexAugmentedSingularNerve U S)) :=
  .ofIso
    ((openCoverSmallAugmentedSingularNerve U).restrictSubcomplexEvaluationIso S (op ⦋q⦌)).symm
    ((openCoverSmallAugmentedSingularNerveExtraDegeneracy U q).restrictPoint (S.obj (op ⦋q⦌)))

section Preadditive

variable {C : Type v} [Category C] [Preadditive C] [HasZeroObject C] [HasCoproducts.{u} C]
  (R : C)

/-- The augmented simplicial chain complexes of the restricted Čech nerve. -/
abbrev openCoverSubcomplexAugmentedSingularChains :
    SimplicialObject.Augmented (ChainComplex C ℕ) :=
  (((SimplicialObject.Augmented.whiskering SSet.{u} (ChainComplex C ℕ)).obj
    ((SSet.chainComplexFunctor C).obj R)).obj (openCoverSubcomplexAugmentedSingularNerve U S))

/-- The Čech--singular bicomplex restricted over a subcomplex of small simplices. -/
abbrev openCoverSubcomplexSingularBicomplex : HomologicalComplex₂ C (ComplexShape.down ℕ)
    (ComplexShape.down ℕ) :=
  (AlgebraicTopology.alternatingFaceMapComplex _).obj
    (openCoverSubcomplexAugmentedSingularChains U S R).left

/-- The augmentation of the restricted bicomplex onto the chains of the subcomplex. -/
def openCoverSubcomplexSingularAugmentation :
    openCoverSubcomplexSingularBicomplex U S R ⟶
      (ChainComplex.single₀ (ChainComplex C ℕ)).obj (S.toSSet.chainComplex R) :=
  AlternatingFaceMapComplex.ε.app (openCoverSubcomplexAugmentedSingularChains U S R)

/-- Each row of the restricted bicomplex resolves the corresponding subcomplex chains. -/
def openCoverSubcomplexSingularAugmentationRowHomotopyEquiv (q : ℕ) :
    HomotopyEquiv
      (((HomologicalComplex.eval C (ComplexShape.down ℕ) q).mapHomologicalComplex _).obj
        (openCoverSubcomplexSingularBicomplex U S R))
      (((HomologicalComplex.eval C (ComplexShape.down ℕ) q).mapHomologicalComplex _).obj
        ((ChainComplex.single₀ (ChainComplex C ℕ)).obj (S.toSSet.chainComplex R))) :=
  (HomotopyEquiv.ofIso ((alternatingFaceMapComplexCompMapHomologicalComplexIso
      (HomologicalComplex.eval C (ComplexShape.down ℕ) q)).app
        (openCoverSubcomplexAugmentedSingularChains U S R).left)).trans
    ((((openCoverSubcomplexAugmentedSingularNerveExtraDegeneracy U S q).map
      (sigmaConst.obj R)).homotopyEquiv).trans
      (HomotopyEquiv.ofIso ((HomologicalComplex.singleMapHomologicalComplex
        (HomologicalComplex.eval C (ComplexShape.down ℕ) q) (ComplexShape.down ℕ) 0).app
          (S.toSSet.chainComplex R)).symm))

/-- The homotopy equivalence of each row is induced by the augmentation. -/
theorem openCoverSubcomplexSingularAugmentationRowHomotopyEquiv_hom (q : ℕ) :
    (openCoverSubcomplexSingularAugmentationRowHomotopyEquiv U S R q).hom =
      ((HomologicalComplex.eval C (ComplexShape.down ℕ) q).mapHomologicalComplex _).map
        (openCoverSubcomplexSingularAugmentation U S R) := by
  ext (_ | _)
  · -- In degree zero the outer comparison isomorphisms act by identities. Their
    -- sources use the respective chain functors, so unfold the composite first.
    dsimp only [openCoverSubcomplexSingularAugmentationRowHomotopyEquiv, HomotopyEquiv.trans,
      HomotopyEquiv.ofIso, SimplicialObject.Augmented.ExtraDegeneracy.homotopyEquiv]
    exact (Category.id_comp (obj := C) _).trans (Category.comp_id _)
  · exact ((HomologicalComplex.eval C (ComplexShape.down ℕ) q).map_isZero
      (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by simp))).eq_of_tgt _ _

/-- Forget the restriction on the simplices of the Čech nerve. -/
def openCoverSubcomplexSingularBicomplexInclusion :
    openCoverSubcomplexSingularBicomplex U S R ⟶ openCoverSingularBicomplex U R :=
  (AlgebraicTopology.alternatingFaceMapComplex _).map
    ((((SimplicialObject.Augmented.whiskering SSet.{u} (ChainComplex C ℕ)).obj
      ((SSet.chainComplexFunctor C).obj R)).map
        ((openCoverSmallAugmentedSingularNerve U).restrictSubcomplexι S)).left)

omit [HasZeroObject C] in
/-- The column component of the restricted bicomplex inclusion is induced by
the preimage subcomplex inclusion in the corresponding Čech degree. -/
theorem openCoverSubcomplexSingularBicomplexInclusion_f (p : ℕ) :
    (openCoverSubcomplexSingularBicomplexInclusion U S R).f p =
      SSet.chainComplexMap
        (S.preimage ((openCoverSmallAugmentedSingularNerve U).hom.app (op ⦋p⦌))).ι R := by
  let F := (SSet.chainComplexFunctor C).obj R
  let B := openCoverSmallAugmentedSingularNerve U
  -- A degree component of the alternating-face-map complex is evaluation at `op ⦋p⦌`.
  -- Evaluating the whiskered inclusion applies the chain functor to that component.
  change F.map ((B.restrictSubcomplexι S).left.app (op ⦋p⦌)) = _
  exact congrArg F.map (B.restrictSubcomplexι_left_app S (op ⦋p⦌))

/-- Inclusion commutes with the restricted and ordinary small-chain augmentations. -/
theorem openCoverSubcomplexSingularAugmentation_comp_inclusion :
    openCoverSubcomplexSingularAugmentation U S R ≫
      (ChainComplex.single₀ (ChainComplex C ℕ)).map (SSet.chainComplexMap S.ι R) =
    openCoverSubcomplexSingularBicomplexInclusion U S R ≫
      openCoverSmallSingularAugmentation U R := by
  let F := (SimplicialObject.Augmented.whiskering SSet.{u} (ChainComplex C ℕ)).obj
    ((SSet.chainComplexFunctor C).obj R)
  let e := F.map ((openCoverSmallAugmentedSingularNerve U).restrictSubcomplexι S)
  have he : e.right = SSet.chainComplexMap S.ι R := by
    -- Whiskering applies the simplicial chain functor to the inclusion at the point.
    change ((SSet.chainComplexFunctor C).obj R).map
      ((openCoverSmallAugmentedSingularNerve U).restrictSubcomplexι S).right = _
    exact congrArg (fun f ↦ ((SSet.chainComplexFunctor C).obj R).map f)
      ((openCoverSmallAugmentedSingularNerve U).restrictSubcomplexι_right S)
  rw [openCoverSmallSingularAugmentation_def, ← he]
  exact (AlternatingFaceMapComplex.ε.naturality e).symm

variable [HasCoproducts.{0} C]

/-- The total Čech--singular chains restricted over a small subcomplex augment to its chains. -/
def openCoverSubcomplexSingularTotalAugmentation :
    (openCoverSubcomplexSingularBicomplex U S R).total (ComplexShape.down ℕ) ⟶
      S.toSSet.chainComplex R :=
  (openCoverSubcomplexSingularBicomplex U S R).totalAugmentation
    ((openCoverSubcomplexSingularAugmentation U S R).f 0 ≫
      (HomologicalComplex.singleObjXSelf _ 0 _).hom)
    (HomologicalComplex₂.d_comp_f_zero_singleObjXSelf_hom _
      (openCoverSubcomplexSingularAugmentation U S R))

/-- The map from restricted to ordinary total Čech--singular chains. -/
def openCoverSubcomplexSingularTotalInclusion :
    (openCoverSubcomplexSingularBicomplex U S R).total (ComplexShape.down ℕ) ⟶
      openCoverSingularTotal U R :=
  HomologicalComplex₂.total.map (openCoverSubcomplexSingularBicomplexInclusion U S R) _

/-- The total-complex inclusion induces the native inclusion on the augmentations. -/
theorem openCoverSubcomplexSingularTotalAugmentation_comp_inclusion :
    openCoverSubcomplexSingularTotalAugmentation U S R ≫
      SSet.chainComplexMap (S.ι ≫ (X.smallSingularSubcomplex (fun i ↦ (U i : Set X))).ι) R =
    openCoverSubcomplexSingularTotalInclusion U S R ≫ openCoverSingularTotalAugmentation U R := by
  have h₁ := congrArg (fun f ↦ f.f 0)
    (openCoverSubcomplexSingularAugmentation_comp_inclusion U S R)
  have h₂ := congrArg (fun f ↦ f.f 0)
    (openCoverSmallSingularAugmentation_comp_single₀_map U R)
  simp only [HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero] at h₁ h₂
  rw [openCoverSubcomplexSingularTotalAugmentation, openCoverSubcomplexSingularTotalInclusion,
    openCoverSingularTotalAugmentation_def, HomologicalComplex₂.totalAugmentation_comp]
  refine Eq.trans ?_ (HomologicalComplex₂.total_map_totalAugmentation
    (openCoverSubcomplexSingularBicomplex U S R)
    (openCoverSubcomplexSingularBicomplexInclusion U S R) _
    (HomologicalComplex₂.d_comp_f_zero_singleObjXSelf_hom _
      (openCoverSingularAugmentation U R))).symm
  congr 1
  simp only [ChainComplex.single₀ObjXSelf, Iso.refl_hom, Category.comp_id,
    Functor.map_comp]
  rw [← Category.assoc, h₁, Category.assoc, h₂]
  rfl

end Preadditive

variable {C : Type v} [Category C] [Abelian C] [HasCoproducts.{u} C]
  [HasCoproducts.{0} C] (R : C)

/-- The restricted total Čech--singular complex computes the homology of the small subcomplex. -/
theorem quasiIso_openCoverSubcomplexSingularTotalAugmentation :
    QuasiIso (openCoverSubcomplexSingularTotalAugmentation U S R) :=
  HomologicalComplex₂.quasiIso_totalAugmentation_of_rows
    (openCoverSubcomplexSingularAugmentation U S R) (fun q ↦ by
      rw [← openCoverSubcomplexSingularAugmentationRowHomotopyEquiv_hom U S R q]
      infer_instance)

/-- On an open cover, comparison of the restricted and ordinary total complexes is equivalent
to comparison of the subcomplex chains and ordinary singular chains. -/
theorem quasiIso_openCoverSubcomplexSingularTotalInclusion_iff
    (hU : ⋃ i, (U i : Set X) = Set.univ) :
    QuasiIso (openCoverSubcomplexSingularTotalInclusion U S R) ↔
      QuasiIso (SSet.chainComplexMap
        (S.ι ≫ (X.smallSingularSubcomplex (fun i ↦ (U i : Set X))).ι) R) := by
  have := quasiIso_openCoverSingularTotalAugmentation U R hU
  have := quasiIso_openCoverSubcomplexSingularTotalAugmentation U S R
  rw [← quasiIso_iff_comp_right _ (openCoverSingularTotalAugmentation U R),
    ← openCoverSubcomplexSingularTotalAugmentation_comp_inclusion U S R]
  exact quasiIso_iff_comp_left (openCoverSubcomplexSingularTotalAugmentation U S R) _

/-- If comparison is a quasi-isomorphism in every Čech degree, the restricted small chains
compute the full singular homology of a covered space. -/
theorem quasiIso_openCoverSubcomplexSingularChainMap_of_columns
    (hU : ⋃ i, (U i : Set X) = Set.univ)
    (hcols : ∀ p, QuasiIso ((openCoverSubcomplexSingularBicomplexInclusion U S R).f p)) :
    QuasiIso (SSet.chainComplexMap
      (S.ι ≫ (X.smallSingularSubcomplex (fun i ↦ (U i : Set X))).ι) R) := by
  let K := openCoverSubcomplexSingularBicomplex U S R
  let L := openCoverSingularBicomplex U R
  let φ : K ⟶ L := openCoverSubcomplexSingularBicomplexInclusion U S R
  let ψ : K.flip ⟶ L.flip := (HomologicalComplex₂.flipFunctor C _ _).map φ
  have hψ : QuasiIso (HomologicalComplex₂.total.map ψ (ComplexShape.down ℕ)) :=
    HomologicalComplex₂.quasiIso_total_map_of_rows ψ hcols
  have hcomm :
      (HomologicalComplex₂.totalFlipIso K (ComplexShape.down ℕ)).hom ≫
        openCoverSubcomplexSingularTotalInclusion U S R =
      HomologicalComplex₂.total.map ψ (ComplexShape.down ℕ) ≫
        (HomologicalComplex₂.totalFlipIso L (ComplexShape.down ℕ)).hom :=
    (HomologicalComplex₂.total_map_flip_totalFlipIso_hom φ _).symm
  apply (quasiIso_openCoverSubcomplexSingularTotalInclusion_iff U S R hU).1
  rw [← quasiIso_iff_comp_left
    (HomologicalComplex₂.totalFlipIso K (ComplexShape.down ℕ)).hom, hcomm]
  exact (quasiIso_iff_comp_right (HomologicalComplex₂.total.map ψ (ComplexShape.down ℕ))
    (HomologicalComplex₂.totalFlipIso L (ComplexShape.down ℕ)).hom).2 hψ

end TauCeti.TopCat
