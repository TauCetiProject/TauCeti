/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.MixedComplex.Functor.NegativeCyclic
public import TauCeti.Algebra.Homology.MixedComplex.NormSequence

/-!
# Additive functors and the periodic cyclic complex

Let `F : C ⥤ D` be an additive functor which preserves sequential colimits, for instance a left
adjoint such as extension of scalars, and let `M` be a mixed complex in `C`. The periodic cyclic
complex `CP(M)` is the colimit of the stages `u ^ (-r) CC⁻(M)`, so the comparison map
`F (CC⁻(M)) ⟶ CC⁻(F M)` of `TauCeti.Algebra.Homology.MixedComplex.Functor.NegativeCyclic` extends
to a comparison map `F (CP(M)) ⟶ CP(F M)` (`CategoryTheory.Functor.mapPeriodicCyclic`). It is an
isomorphism if `F` preserves countable products as well.

Conversely, `CC⁻(M)_n` is a natural retract of `CP(M)_n`, so the comparison map for `CP` is an
epimorphism in degree `n` only if the one for `CC⁻` is.

## Main definitions

* `CategoryTheory.Functor.mapPeriodicCyclicStage`: the comparison map for a stage.
* `CategoryTheory.Functor.mapPeriodicCyclic`: the comparison map `F (CP(M)) ⟶ CP(F M)`.
* `CategoryTheory.Functor.mapPeriodicCyclicIso`: it is an isomorphism if `F` preserves countable
  products.

## Main results

* `CategoryTheory.Functor.map_toPeriodicCyclic_mapPeriodicCyclic`: the comparison map on a stage.
* `CategoryTheory.Functor.mapPeriodicCyclic_naturality`: it is natural in `M`.
* `CategoryTheory.Functor.map_negativeCyclicToPeriodicCyclic_mapPeriodicCyclic`: it is compatible
  with the canonical map `CC⁻(M) ⟶ CP(M)`.
* `CategoryTheory.Functor.epi_mapNegativeCyclic_f_of_epi_mapPeriodicCyclic_f`: if the comparison map
  for `CP` is an epimorphism in some degree, so is the one for `CC⁻`.
-/

public section

open CategoryTheory Limits TauCeti

namespace CategoryTheory.Functor

-- lets `rw` and `simp` see that the terms of `F.mapMixedComplex.obj M` are the images under `F` of
-- those of `M`; `Functor.mapHomologicalComplex` has this attribute in Mathlib
attribute [local implicit_reducible] mapMixedComplex

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  (F : C ⥤ D) [F.Additive] [HasProductsOfShape ℕ C] [HasProductsOfShape ℕ D] (M : MixedComplex C)

/-- The comparison map `F (u ^ (-r) CC⁻(M)) ⟶ u ^ (-r) CC⁻(F M)` for the stage `r` of the periodic
cyclic complex: the map `F.mapNegativeCyclic M` reindexed by `n ↦ n - 2 r`. -/
noncomputable def mapPeriodicCyclicStage (r : ℕ) :
    (F.mapHomologicalComplex _).obj (M.periodicCyclicStage r) ⟶
      (F.mapMixedComplex.obj M).periodicCyclicStage r where
  f n := (F.mapNegativeCyclic M).f (n - 2 * r)
  -- the differential of the stage `r` is that of `CC⁻`, reindexed by `n ↦ n - 2 r`, by definition
  -- (`MixedComplex.periodicCyclicStage_d`)
  comm' _ _ _ := (F.mapNegativeCyclic M).comm _ _

/-- In degree `n`, the comparison map for the stage `r` is the one for `CC⁻` in degree
`n - 2 r`. -/
lemma mapPeriodicCyclicStage_f (r : ℕ) (n : ℤ) :
    (F.mapPeriodicCyclicStage M r).f n = (F.mapNegativeCyclic M).f (n - 2 * r) :=
  (rfl)

/-- The coefficients of the comparison map for the stage `r`. -/
@[reassoc (attr := simp)]
lemma mapPeriodicCyclicStage_f_π (r : ℕ) (n : ℤ) (i : ℕ) :
    (F.mapPeriodicCyclicStage M r).f n ≫ (F.mapMixedComplex.obj M).periodicCyclicStageπ r n i =
      F.map (M.periodicCyclicStageπ r n i) :=
  -- the stage `r` and its coefficients are those of `CC⁻`, reindexed by `n ↦ n - 2 r`, by
  -- definition (`MixedComplex.periodicCyclicStageπ_eq`)
  F.mapNegativeCyclic_f_π M _ i

/-- The comparison maps for the stages commute with the stage inclusions. -/
@[reassoc]
lemma map_periodicCyclicStageInclusion_mapPeriodicCyclicStage (r : ℕ) :
    (F.mapHomologicalComplex _).map (M.periodicCyclicStageInclusion r) ≫
        F.mapPeriodicCyclicStage M (r + 1) =
      F.mapPeriodicCyclicStage M r ≫ (F.mapMixedComplex.obj M).periodicCyclicStageInclusion r := by
  ext n (_ | i)
  · rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, Category.assoc,
      mapPeriodicCyclicStage_f_π, MixedComplex.periodicCyclicStageInclusion_f_π_zero, comp_zero,
      mapHomologicalComplex_map_f, ← F.map_comp, M.periodicCyclicStageInclusion_f_π_zero,
      F.map_zero]
  · rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, Category.assoc,
      mapPeriodicCyclicStage_f_π, MixedComplex.periodicCyclicStageInclusion_f_π_succ,
      mapPeriodicCyclicStage_f_π_assoc, mapHomologicalComplex_map_f, ← F.map_comp,
      M.periodicCyclicStageInclusion_f_π_succ]
    simp [HomologicalComplex.XIsoOfEq, eqToHom_map]

/-- The comparison map for each stage is natural in the mixed complex. -/
@[reassoc]
lemma mapPeriodicCyclicStage_naturality {M N : MixedComplex C} (f : M ⟶ N) (r : ℕ) :
    (F.mapHomologicalComplex _).map (MixedComplex.periodicCyclicStageMap f r) ≫
        F.mapPeriodicCyclicStage N r =
      F.mapPeriodicCyclicStage M r ≫
        MixedComplex.periodicCyclicStageMap (F.mapMixedComplex.map f) r := by
  ext n : 1
  -- the stages and the maps between them are those of `CC⁻`, reindexed by `n ↦ n - 2 r`, by
  -- definition
  exact congrArg (HomologicalComplex.Hom.f · (n - 2 * r)) (F.mapNegativeCyclic_naturality f)

/-- The comparison map for each stage is an isomorphism if `F` preserves countable products. -/
instance isIso_mapPeriodicCyclicStage [PreservesLimitsOfShape (Discrete ℕ) F] (r : ℕ) :
    IsIso (F.mapPeriodicCyclicStage M r) := by
  have (n : ℤ) : IsIso ((F.mapPeriodicCyclicStage M r).f n) := by
    rw [mapPeriodicCyclicStage_f]
    -- the term of the stage `r` in degree `n` is that of `CC⁻` in degree `n - 2 r`, by definition
    exact inferInstanceAs (IsIso ((F.mapNegativeCyclic M).f (n - 2 * r)))
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The inverse of the comparison map for the stage `r` is the identity on each coefficient. -/
@[reassoc (attr := simp)]
lemma inv_mapPeriodicCyclicStage_f_map_π [PreservesLimitsOfShape (Discrete ℕ) F] (r : ℕ) (n : ℤ)
    (i : ℕ) :
    CategoryTheory.inv ((F.mapPeriodicCyclicStage M r).f n) ≫ F.map (M.periodicCyclicStageπ r n i) =
      (F.mapMixedComplex.obj M).periodicCyclicStageπ r n i := by
  rw [IsIso.inv_comp_eq, mapPeriodicCyclicStage_f_π]

/-- The comparison maps for the stages, as a natural transformation of sequences. -/
private noncomputable def mapPeriodicCyclicDiagram :
    M.periodicCyclicDiagram ⋙ F.mapHomologicalComplex _ ⟶
      (F.mapMixedComplex.obj M).periodicCyclicDiagram :=
  NatTrans.ofSequence (F.mapPeriodicCyclicStage M) fun r ↦ by
    rw [Functor.comp_map, M.periodicCyclicDiagram_map_succ,
      MixedComplex.periodicCyclicDiagram_map_succ]
    exact F.map_periodicCyclicStageInclusion_mapPeriodicCyclicStage M r

private lemma mapPeriodicCyclicDiagram_app (r : ℕ) :
    (F.mapPeriodicCyclicDiagram M).app r = F.mapPeriodicCyclicStage M r :=
  NatTrans.ofSequence_app _ _ _

variable [HasColimitsOfShape ℕ C] [HasColimitsOfShape ℕ D] [PreservesColimitsOfShape ℕ F]

/-- The image under `F` of `CP(M)` is the colimit of the images of the stages. -/
private noncomputable def isColimitMapPeriodicCyclic :
    IsColimit ((F.mapHomologicalComplex _).mapCocone (colimit.cocone M.periodicCyclicDiagram)) :=
  isColimitOfPreserves _ (colimit.isColimit _)

/-- The comparison map `F (CP(M)) ⟶ CP(F M)` for an additive functor `F` which preserves sequential
colimits: on each stage it is `F.mapPeriodicCyclicStage M r`. -/
noncomputable def mapPeriodicCyclic :
    (F.mapHomologicalComplex _).obj M.periodicCyclic ⟶ (F.mapMixedComplex.obj M).periodicCyclic :=
  (F.isColimitMapPeriodicCyclic M).map (colimit.cocone _) (F.mapPeriodicCyclicDiagram M)

/-- The comparison map `F (CP(M)) ⟶ CP(F M)` restricts to the comparison map for each stage. -/
@[reassoc (attr := simp)]
lemma map_toPeriodicCyclic_mapPeriodicCyclic (r : ℕ) :
    (F.mapHomologicalComplex _).map (M.toPeriodicCyclic r) ≫ F.mapPeriodicCyclic M =
      F.mapPeriodicCyclicStage M r ≫ (F.mapMixedComplex.obj M).toPeriodicCyclic r := by
  rw [← mapPeriodicCyclicDiagram_app]
  -- `toPeriodicCyclic r` is the map from the stage `r` to the colimit, by definition
  exact (F.isColimitMapPeriodicCyclic M).ι_map _ _ r

omit [HasProductsOfShape ℕ D] [HasColimitsOfShape ℕ D] in
/-- Two chain maps out of `F (CP(M))` agreeing on the image of every stage are equal. -/
lemma mapHomologicalComplex_periodicCyclic_hom_ext {K : ChainComplex D ℤ}
    {f g : (F.mapHomologicalComplex _).obj M.periodicCyclic ⟶ K}
    (h : ∀ r, (F.mapHomologicalComplex _).map (M.toPeriodicCyclic r) ≫ f =
      (F.mapHomologicalComplex _).map (M.toPeriodicCyclic r) ≫ g) : f = g :=
  -- `toPeriodicCyclic r` is the map from the stage `r` to the colimit, by definition
  (F.isColimitMapPeriodicCyclic M).hom_ext h

omit [HasProductsOfShape ℕ D] in
/-- Two morphisms out of `F (CP(M)_n)` agreeing on the image of every stage are equal. -/
lemma map_periodicCyclicX_hom_ext {n : ℤ} {Z : D} {f g : F.obj (M.periodicCyclic.X n) ⟶ Z}
    (h : ∀ r, F.map ((M.toPeriodicCyclic r).f n) ≫ f = F.map ((M.toPeriodicCyclic r).f n) ≫ g) :
    f = g :=
  -- `toPeriodicCyclic r` is the map from the stage `r` to the colimit, by definition
  (isColimitOfPreserves (HomologicalComplex.eval D _ n)
    (F.isColimitMapPeriodicCyclic M)).hom_ext h

/-- The comparison map `F (CP(M)) ⟶ CP(F M)` is an isomorphism if `F` preserves countable
products. -/
instance isIso_mapPeriodicCyclic [PreservesLimitsOfShape (Discrete ℕ) F] :
    IsIso (F.mapPeriodicCyclic M) := by
  have (r : ℕ) : IsIso ((F.mapPeriodicCyclicDiagram M).app r) := by
    rw [mapPeriodicCyclicDiagram_app]
    exact F.isIso_mapPeriodicCyclicStage M r
  have := NatIso.isIso_of_isIso_app (F.mapPeriodicCyclicDiagram M)
  -- `mapPeriodicCyclic` is the map of colimits induced by `mapPeriodicCyclicDiagram`, which is the
  -- isomorphism of colimits below, by definition
  exact ((F.isColimitMapPeriodicCyclic M).coconePointsIsoOfNatIso (colimit.isColimit _)
    (asIso (F.mapPeriodicCyclicDiagram M))).isIso_hom

/-- **Functors preserving countable products and sequential colimits commute with the periodic
cyclic complex**: the isomorphism `F (CP(M)) ≅ CP(F M)`. -/
noncomputable def mapPeriodicCyclicIso [PreservesLimitsOfShape (Discrete ℕ) F] :
    (F.mapHomologicalComplex _).obj M.periodicCyclic ≅ (F.mapMixedComplex.obj M).periodicCyclic :=
  asIso (F.mapPeriodicCyclic M)

/-- The isomorphism `F (CP(M)) ≅ CP(F M)` is the comparison map. -/
@[simp]
lemma mapPeriodicCyclicIso_hom [PreservesLimitsOfShape (Discrete ℕ) F] :
    (F.mapPeriodicCyclicIso M).hom = F.mapPeriodicCyclic M :=
  (rfl)

/-- The inverse isomorphism `CP(F M) ≅ F (CP(M))` restricts on each stage to the inverse of the
comparison map for the stage. -/
@[reassoc (attr := simp)]
lemma toPeriodicCyclic_mapPeriodicCyclicIso_inv [PreservesLimitsOfShape (Discrete ℕ) F] (r : ℕ) :
    (F.mapMixedComplex.obj M).toPeriodicCyclic r ≫ (F.mapPeriodicCyclicIso M).inv =
      CategoryTheory.inv (F.mapPeriodicCyclicStage M r) ≫
        (F.mapHomologicalComplex _).map (M.toPeriodicCyclic r) := by
  rw [Iso.comp_inv_eq, Category.assoc, mapPeriodicCyclicIso_hom,
    map_toPeriodicCyclic_mapPeriodicCyclic, IsIso.inv_hom_id_assoc]

/-- The comparison maps `F (CC⁻(M)) ⟶ CC⁻(F M)` and `F (CP(M)) ⟶ CP(F M)` are compatible with the
canonical map from `CC⁻` to `CP`. -/
@[reassoc]
lemma map_negativeCyclicToPeriodicCyclic_mapPeriodicCyclic :
    (F.mapHomologicalComplex _).map M.negativeCyclicToPeriodicCyclic ≫ F.mapPeriodicCyclic M =
      F.mapNegativeCyclic M ≫ (F.mapMixedComplex.obj M).negativeCyclicToPeriodicCyclic := by
  have h : (F.mapHomologicalComplex _).map M.periodicCyclicStageZeroIso.hom ≫
      F.mapNegativeCyclic M = F.mapPeriodicCyclicStage M 0 ≫
        (F.mapMixedComplex.obj M).periodicCyclicStageZeroIso.hom := by
    ext n i
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, Category.assoc,
      mapNegativeCyclic_f_π, MixedComplex.periodicCyclicStageZeroIso_hom_f_π,
      mapPeriodicCyclicStage_f_π_assoc, mapHomologicalComplex_map_f, ← F.map_comp,
      M.periodicCyclicStageZeroIso_hom_f_π]
    simp [HomologicalComplex.XIsoOfEq, eqToHom_map]
  rw [← cancel_epi ((F.mapHomologicalComplex _).map M.periodicCyclicStageZeroIso.hom),
    reassoc_of% h, MixedComplex.periodicCyclicStageZeroIso_hom_negativeCyclicToPeriodicCyclic,
    ← Functor.map_comp_assoc,
    MixedComplex.periodicCyclicStageZeroIso_hom_negativeCyclicToPeriodicCyclic,
    map_toPeriodicCyclic_mapPeriodicCyclic]

variable {M} {N : MixedComplex C}

/-- The comparison map `F (CP(M)) ⟶ CP(F M)` is natural in `M`. -/
@[reassoc]
lemma mapPeriodicCyclic_naturality (f : M ⟶ N) :
    (F.mapHomologicalComplex _).map (MixedComplex.periodicCyclicMap f) ≫ F.mapPeriodicCyclic N =
      F.mapPeriodicCyclic M ≫ MixedComplex.periodicCyclicMap (F.mapMixedComplex.map f) := by
  refine F.mapHomologicalComplex_periodicCyclic_hom_ext M fun r ↦ ?_
  rw [← Functor.map_comp_assoc, MixedComplex.toPeriodicCyclic_comp_periodicCyclicMap,
    Functor.map_comp_assoc, map_toPeriodicCyclic_mapPeriodicCyclic,
    map_toPeriodicCyclic_mapPeriodicCyclic_assoc, mapPeriodicCyclicStage_naturality_assoc,
    MixedComplex.toPeriodicCyclic_comp_periodicCyclicMap]

variable (M)

/-- The comparison maps are compatible with the maps `CP(M)_n ⟶ CC⁻(M)_n` which take the regular
part of a Laurent series. -/
@[reassoc]
lemma map_periodicCyclicRegularPart_mapNegativeCyclic_f (n : ℤ) :
    F.map (M.periodicCyclicRegularPart n) ≫ (F.mapNegativeCyclic M).f n =
      (F.mapPeriodicCyclic M).f n ≫ (F.mapMixedComplex.obj M).periodicCyclicRegularPart n := by
  refine F.map_periodicCyclicX_hom_ext M fun r ↦ MixedComplex.negativeCyclic_hom_ext _ fun i ↦ ?_
  have h₁ := congrArg (HomologicalComplex.Hom.f · n) (F.map_toPeriodicCyclic_mapPeriodicCyclic M r)
  simp only [HomologicalComplex.comp_f, mapHomologicalComplex_map_f] at h₁
  have h₂ := (F.mapPeriodicCyclicStage M r).f n ≫=
    (F.mapMixedComplex.obj M).toPeriodicCyclic_f_periodicCyclicRegularPart_π r n i
  rw [mapPeriodicCyclicStage_f_π_assoc, ← reassoc_of% h₁] at h₂
  have h₃ := congrArg F.map (M.toPeriodicCyclic_f_periodicCyclicRegularPart_π r n i)
  rw [F.map_comp, F.map_comp, F.map_comp, ← mapNegativeCyclic_f_π] at h₃
  simp only [HomologicalComplex.XIsoOfEq, eqToIso.hom, eqToHom_map] at h₂ h₃
  simp only [Category.assoc]
  rw [h₂, h₃]

/-- If the comparison map `F (CP(M)) ⟶ CP(F M)` is an epimorphism in degree `n`, so is the
comparison map `F (CC⁻(M)) ⟶ CC⁻(F M)`. -/
lemma epi_mapNegativeCyclic_f_of_epi_mapPeriodicCyclic_f (n : ℤ)
    [Epi ((F.mapPeriodicCyclic M).f n)] : Epi ((F.mapNegativeCyclic M).f n) := by
  have : IsSplitEpi ((F.mapMixedComplex.obj M).periodicCyclicRegularPart n) :=
    .mk' ⟨_, MixedComplex.negativeCyclicToPeriodicCyclic_f_periodicCyclicRegularPart _ n⟩
  have : Epi (F.map (M.periodicCyclicRegularPart n) ≫ (F.mapNegativeCyclic M).f n) :=
    F.map_periodicCyclicRegularPart_mapNegativeCyclic_f M n ▸ epi_comp _ _
  exact epi_of_epi (F.map (M.periodicCyclicRegularPart n)) _

end CategoryTheory.Functor
