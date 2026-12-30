/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Basic
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Map
import TauCeti.CategoryTheory.Functor.Whiskering

/-!
# Left derived monoidal functors and derived tensor products

Let `F : C ⥤ D` be an additive functor between abelian categories with a derived tensor product. We
do not assume that `F` is exact. Instead, let `LF : D(C) ⥤ D(D)` be a functor with a natural
transformation `α : LF K ⟶ F K` of complexes `K`, as for a left derived functor of `F`, which is
invertible on K-flat complexes.

A natural map `χ : F K ⊗ F L ⟶ F (K ⊗ L)` of complexes then induces a comparison
`LF X ⊗ᴸ LF Y ⟶ LF (X ⊗ᴸ Y)`, natural in `X` and `Y`
(`CategoryTheory.Functor.leftDerivedTensorComparison`). It comes from the universal property of the
left derived bifunctor `(X, Y) ↦ LF (X ⊗ᴸ Y)`, so it does not depend on resolutions. It is an
isomorphism if `F` preserves K-flat complexes and `χ` is a quasi-isomorphism on them; more
generally, it suffices to have suitable replacements of the left inputs
(`CategoryTheory.Functor.isIso_leftDerivedTensorComparison_of_exists_quasiIso_isKFlat_map`).

The main case is that of a lax monoidal functor `F` with invertible tensorators
`F X ⊗ F Y ⟶ F (X ⊗ Y)` which preserves the coproducts in the tensor product of cochain complexes,
so that `F K ⊗ F L ≅ F (K ⊗ L)` for unbounded complexes `K` and `L`
(`CategoryTheory.Functor.mapCochainTensorIso`). If `F` preserves K-flat complexes, then `LF`
commutes with derived tensor products (`CategoryTheory.Functor.leftDerivedTensorIso`). The intended
example is extension of scalars along a ring homomorphism, which need not be flat. For an exact
functor `F` and its derived functor, the comparison is
`CategoryTheory.Functor.mapDerivedTensorComparison`.

## Main results

* `CategoryTheory.Functor.leftDerivedTensorComparison`: the comparison
  `LF X ⊗ᴸ LF Y ⟶ LF (X ⊗ᴸ Y)`. It is characterized on complexes by
  `CategoryTheory.Functor.leftDerivedTensorComparison_fac_app_app` and
  `CategoryTheory.Functor.leftDerivedTensorComparison_unique`.
* `CategoryTheory.Functor.leftDerivedTensorIso`: the natural isomorphism
  `LF X ⊗ᴸ LF Y ≅ LF (X ⊗ᴸ Y)`, whose underlying map is the comparison.
* `CategoryTheory.Functor.leftDerivedTensorComparison_app_app_braiding`: if `F` is lax braided, the
  comparison is compatible with the braidings.
* `CategoryTheory.Functor.leftDerivedUnitIso`,
  `CategoryTheory.Functor.leftDerivedTensorComparison_left_unitality` and
  `CategoryTheory.Functor.leftDerivedTensorComparison_right_unitality`: if `F` is monoidal, then
  `LF` preserves the unit in degree `0`, compatibly with the unitors.

Compatibility with the associators is part of the monoidal structure on `LF` constructed in
`TauCeti.Algebra.Homology.Monoidal.KFlat.MapDerivedTensor.Braided`.

## References

* [Stacks Project, Section 15.60](https://stacks.math.columbia.edu/tag/06XY), for derived tensor
  products of complexes of modules and K-flat complexes.
* The comparison and its isomorphism criterion are adapted from the canonical comparison for exact
  functors in [Tau Ceti PR #47483](https://github.com/TauCetiProject/TauCeti/pull/47483).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomologicalComplex
open scoped MonoidalCategory

universe w₁ w₂

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [HasDerivedCategory.{w₁} C]
  {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory.{w₂} D]

namespace CategoryTheory.Functor

variable (LF : DerivedCategory C ⥤ DerivedCategory D) {F : C ⥤ D} [F.Additive]
  (α : DerivedCategory.Q ⋙ LF ⟶ F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)

variable
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

section UnitIso

variable [MonoidalCategory D] [MonoidalPreadditive D] [F.Monoidal]
  [∀ (X₁ X₂ : GradedObject ℤ D), GradedObject.HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

/-- If `F` is monoidal and `α` is invertible at the unit complex, then `LF` sends the unit of `C` in
degree `0` to the unit of `D` in degree `0`. -/
def leftDerivedUnitIso (hα : IsIso (α.app (𝟙_ (CochainComplex C ℤ)))) :
    (DerivedCategory.singleFunctor D 0).obj (𝟙_ D) ≅
      LF.obj ((DerivedCategory.singleFunctor C 0).obj (𝟙_ C)) :=
  haveI := hα
  -- The unit complex is the single complex of the unit: `DerivedCategory.Q_obj_single_obj`.
  DerivedCategory.Q.mapIso F.mapCochainUnitIso ≪≫ (asIso (α.app (𝟙_ _))).symm

/-- The comparison of units `leftDerivedUnitIso`, followed by `α`, is the comparison of unit
complexes. The unit complex is the single complex of the unit
(`DerivedCategory.Q_obj_single_obj`). -/
@[reassoc (attr := simp)]
lemma leftDerivedUnitIso_hom_comp_app (hα : IsIso (α.app (𝟙_ (CochainComplex C ℤ)))) :
    (LF.leftDerivedUnitIso α hα).hom ≫ α.app (𝟙_ (CochainComplex C ℤ)) =
      DerivedCategory.Q.map F.mapCochainUnitIso.hom := by
  simp [leftDerivedUnitIso]

end UnitIso

variable
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]

section Source

variable [BraidedCategory C]
  [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]

/-- The comparison of `LF (K ⊗ᴸ L)` with `F (K ⊗ L)` for complexes `K` and `L`: the image of the
derived tensor counit followed by `α`. -/
def mapDerivedTensorLeftDerivedCounit :
    (((whiskeringLeft₂ (DerivedCategory D)).obj DerivedCategory.Q).obj DerivedCategory.Q).obj
        (TauCeti.derivedTensor C ⋙ (whiskeringRight _ _ _).obj LF) ⟶
      MonoidalCategory.curriedTensor (CochainComplex C ℤ) ⋙
        (whiskeringRight _ _ _).obj (F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q) :=
  whiskerRight (TauCeti.derivedTensorCounit C) ((whiskeringRight _ _ _).obj LF) ≫
    whiskerLeft (MonoidalCategory.curriedTensor (CochainComplex C ℤ))
      ((whiskeringRight _ _ _).map α)

/-- The components of `mapDerivedTensorLeftDerivedCounit`. -/
@[simp]
lemma mapDerivedTensorLeftDerivedCounit_app_app (K L : CochainComplex C ℤ) :
    ((LF.mapDerivedTensorLeftDerivedCounit α).app K).app L =
      LF.map (((TauCeti.derivedTensorCounit C).app K).app L) ≫ α.app (K ⊗ L) := by
  simp [mapDerivedTensorLeftDerivedCounit]

/-- If `α` is invertible on K-flat complexes, then `(K, L) ↦ LF (K ⊗ᴸ L)` is the left derived
bifunctor of `(K, L) ↦ F (K ⊗ L)`. -/
theorem isLeftDerivedFunctor₂_derivedTensor_comp
    (hα : ∀ (P : CochainComplex C ℤ) [P.IsKFlat], IsIso (α.app P)) :
    (TauCeti.derivedTensor C ⋙ (whiskeringRight _ _ _).obj LF).IsLeftDerivedFunctor₂
      (LF.mapDerivedTensorLeftDerivedCounit α) (quasiIso C (.up ℤ)) (quasiIso C (.up ℤ)) :=
  have hF := LocalizerMorphism.Derives.of_isIso_app
    (Φ := CochainComplex.KFlat.localizerMorphism C)
    (Localization.inverts DerivedCategory.Q (quasiIso C (.up ℤ))) α fun P ↦ by
      rw [CochainComplex.KFlat.localizerMorphism_functor, ObjectProperty.ι_obj]
      have := (CochainComplex.kFlat_iff _).1 P.property
      exact hα P.obj
  (CochainComplex.KFlat.isLeftDerivedFunctor₂_tensor_iff_isIso_of_derives hF _).2
    fun P R _ _ ↦ by
      have := hα (P ⊗ R)
      rw [mapDerivedTensorLeftDerivedCounit_app_app]
      infer_instance

end Source

variable [MonoidalCategory D] [MonoidalPreadditive D]
  [∀ (X₁ X₂ : GradedObject ℤ D), GradedObject.HasTensor X₁ X₂]
  [∀ X₁, PreservesColimit (Functor.empty.{0} D) ((MonoidalCategory.curriedTensor D).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} D) ((MonoidalCategory.curriedTensor D).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ D), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [BraidedCategory D] [(CochainComplex.KFlat.localizerMorphism D).IsLeftDerivabilityStructure]

variable (χ : (((whiskeringLeft₂ (CochainComplex D ℤ)).obj (F.mapHomologicalComplex (.up ℤ))).obj
      (F.mapHomologicalComplex (.up ℤ))).obj
        (MonoidalCategory.curriedTensor (CochainComplex D ℤ)) ⟶
    MonoidalCategory.curriedTensor (CochainComplex C ℤ) ⋙
      (whiskeringRight _ _ _).obj (F.mapHomologicalComplex (.up ℤ)))

private def derivedTensorOfLeftDerivedCounit :
    (((whiskeringLeft₂ (DerivedCategory D)).obj DerivedCategory.Q).obj DerivedCategory.Q).obj
        ((((whiskeringLeft₂ (DerivedCategory D)).obj LF).obj LF).obj (TauCeti.derivedTensor D)) ⟶
      MonoidalCategory.curriedTensor (CochainComplex C ℤ) ⋙
        (whiskeringRight _ _ _).obj (F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q) :=
  let W := whiskeringLeft₂ (C₁ := CochainComplex C ℤ) (C₂ := CochainComplex C ℤ)
    (D₁ := DerivedCategory D) (D₂ := DerivedCategory D) (DerivedCategory D)
  ((W.map α).app (DerivedCategory.Q ⋙ LF)).app (TauCeti.derivedTensor D) ≫
    ((W.obj (F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)).map α).app
      (TauCeti.derivedTensor D) ≫
    (((whiskeringLeft₂ (DerivedCategory D)).obj (F.mapHomologicalComplex (.up ℤ))).obj
      (F.mapHomologicalComplex (.up ℤ))).map (TauCeti.derivedTensorCounit D) ≫
    whiskerRight χ ((whiskeringRight _ _ _).obj DerivedCategory.Q)

private lemma derivedTensorOfLeftDerivedCounit_app_app (K L : CochainComplex C ℤ) :
    ((LF.derivedTensorOfLeftDerivedCounit α χ).app K).app L =
      ((TauCeti.derivedTensor D).map (α.app K)).app _ ≫
        ((TauCeti.derivedTensor D).obj _).map (α.app L) ≫
        ((TauCeti.derivedTensorCounit D).app _).app _ ≫
        DerivedCategory.Q.map ((χ.app K).app L) := by
  simp [derivedTensorOfLeftDerivedCounit]

variable [BraidedCategory C]
  [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  (hα : ∀ (P : CochainComplex C ℤ) [P.IsKFlat], IsIso (α.app P))

section Comparison

/-- The canonical comparison `LF X ⊗ᴸ LF Y ⟶ LF (X ⊗ᴸ Y)`, natural in `X` and `Y`, for a natural
map `χ : F K ⊗ F L ⟶ F (K ⊗ L)` of complexes and a natural map `α : LF K ⟶ F K` which is invertible
on K-flat complexes. Neither the comparison nor `χ` need be invertible. It comes from the universal
property of the left derived bifunctor `(X, Y) ↦ LF (X ⊗ᴸ Y)`. -/
def leftDerivedTensorComparison :
    (((whiskeringLeft₂ (DerivedCategory D)).obj LF).obj LF).obj (TauCeti.derivedTensor D) ⟶
      TauCeti.derivedTensor C ⋙ (whiskeringRight _ _ _).obj LF :=
  haveI := LF.isLeftDerivedFunctor₂_derivedTensor_comp α hα
  leftDerived₂Lift _ (LF.mapDerivedTensorLeftDerivedCounit α) (quasiIso C (.up ℤ))
    (quasiIso C (.up ℤ)) _ (LF.derivedTensorOfLeftDerivedCounit α χ)

/-- On complexes `K` and `L`, the comparison `leftDerivedTensorComparison` lies over the map
`χ : F K ⊗ F L ⟶ F (K ⊗ L)` of complexes. -/
@[reassoc (attr := simp)]
lemma leftDerivedTensorComparison_fac_app_app (K L : CochainComplex C ℤ) :
    ((LF.leftDerivedTensorComparison α χ hα).app (DerivedCategory.Q.obj K)).app
          (DerivedCategory.Q.obj L) ≫
        LF.map (((TauCeti.derivedTensorCounit C).app K).app L) ≫ α.app (K ⊗ L) =
      ((TauCeti.derivedTensor D).map (α.app K)).app _ ≫
        ((TauCeti.derivedTensor D).obj _).map (α.app L) ≫
        ((TauCeti.derivedTensorCounit D).app _).app _ ≫
        DerivedCategory.Q.map ((χ.app K).app L) := by
  have := LF.isLeftDerivedFunctor₂_derivedTensor_comp α hα
  rw [← derivedTensorOfLeftDerivedCounit_app_app, ← mapDerivedTensorLeftDerivedCounit_app_app]
  exact leftDerived₂_fac_app_app _ _ (quasiIso C (.up ℤ)) (quasiIso C (.up ℤ)) _ _ K L

/-- The comparison `leftDerivedTensorComparison` is the only natural transformation compatible with
the counits on pairs of K-flat complexes. -/
theorem leftDerivedTensorComparison_unique
    (γ : (((whiskeringLeft₂ (DerivedCategory D)).obj LF).obj LF).obj (TauCeti.derivedTensor D) ⟶
      TauCeti.derivedTensor C ⋙ (whiskeringRight _ _ _).obj LF)
    (hγ : ∀ (K L : CochainComplex C ℤ) [K.IsKFlat] [L.IsKFlat],
      (γ.app (DerivedCategory.Q.obj K)).app (DerivedCategory.Q.obj L) ≫
          LF.map (((TauCeti.derivedTensorCounit C).app K).app L) ≫ α.app (K ⊗ L) =
        ((TauCeti.derivedTensor D).map (α.app K)).app _ ≫
          ((TauCeti.derivedTensor D).obj _).map (α.app L) ≫
          ((TauCeti.derivedTensorCounit D).app _).app _ ≫
          DerivedCategory.Q.map ((χ.app K).app L)) :
    γ = LF.leftDerivedTensorComparison α χ hα := by
  refine DerivedCategory.natTrans₂_ext_of_isKFlat fun P R _ _ ↦ ?_
  have := hα (P ⊗ R)
  rw [← cancel_mono (LF.map (((TauCeti.derivedTensorCounit C).app P).app R) ≫ α.app (P ⊗ R)),
    leftDerivedTensorComparison_fac_app_app]
  exact hγ P R

/-- Suppose every left input has a replacement `P` such that `F P` is K-flat, `α` is invertible at
`P` and at `P ⊗ L`, and `χ` is a quasi-isomorphism at `(P, L)`, for every K-flat second input `L`.
Then the comparison `LF X ⊗ᴸ LF Y ⟶ LF (X ⊗ᴸ Y)` is an isomorphism. The replacements need neither be
functorial nor K-flat before applying `F`. -/
theorem isIso_leftDerivedTensorComparison_of_exists_quasiIso_isKFlat_map
    (h : ∀ K : CochainComplex C ℤ, ∃ (P : CochainComplex C ℤ) (f : P ⟶ K),
      QuasiIso f ∧ IsIso (α.app P) ∧
        CochainComplex.IsKFlat ((F.mapHomologicalComplex (.up ℤ)).obj P) ∧
        ∀ L : CochainComplex C ℤ, L.IsKFlat →
          IsIso (α.app (P ⊗ L)) ∧ QuasiIso ((χ.app P).app L)) :
    IsIso (LF.leftDerivedTensorComparison α χ hα) := by
  let Φ := CochainComplex.KFlat.localizerMorphism C
  rw [Φ.isIso_iff_of_hasLeftResolutions DerivedCategory.Q]
  intro K
  rw [CochainComplex.KFlat.localizerMorphism_functor, ObjectProperty.ι_obj]
  obtain ⟨P, f, hf, hαP, hFP, hP⟩ := h K.obj
  -- Transport the first variable along the chosen replacement `f : P ⟶ K.obj`.
  refine (NatTrans.isIso_app_iff_of_iso (LF.leftDerivedTensorComparison α χ hα)
    (asIso (DerivedCategory.Q.map f))).1 ?_
  rw [Φ.isIso_iff_of_hasLeftResolutions DerivedCategory.Q]
  intro L
  rw [CochainComplex.KFlat.localizerMorphism_functor, ObjectProperty.ι_obj]
  have := (CochainComplex.kFlat_iff _).1 L.property
  have := hα L.obj
  obtain ⟨_, _⟩ := hP L.obj inferInstance
  refine IsIso.of_isIso_fac_right
    (LF.leftDerivedTensorComparison_fac_app_app α χ hα P L.obj) (hh := ?_)
  infer_instance

/-- If `χ` is a quasi-isomorphism on pairs of K-flat complexes and `F` preserves K-flat complexes,
then the comparison `LF X ⊗ᴸ LF Y ⟶ LF (X ⊗ᴸ Y)` is an isomorphism. -/
theorem isIso_leftDerivedTensorComparison
    (hF : ∀ (P : CochainComplex C ℤ) [P.IsKFlat],
      CochainComplex.IsKFlat ((F.mapHomologicalComplex (.up ℤ)).obj P))
    (hχ : ∀ (P R : CochainComplex C ℤ) [P.IsKFlat] [R.IsKFlat], QuasiIso ((χ.app P).app R)) :
    IsIso (LF.leftDerivedTensorComparison α χ hα) :=
  LF.isIso_leftDerivedTensorComparison_of_exists_quasiIso_isKFlat_map α χ hα fun K ↦ by
    obtain ⟨P, f, hf, _⟩ := CochainComplex.exists_quasiIso_isKFlat_of_hasLeftResolutions K
    exact ⟨P, f, hf, hα P, hF P, fun L _ ↦ ⟨hα (P ⊗ L), hχ P L⟩⟩

end Comparison

variable [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) F]

section Iso

variable [F.LaxMonoidal] [∀ X Y, IsIso (LaxMonoidal.μ F X Y)]
  (hF : ∀ (P : CochainComplex C ℤ) [P.IsKFlat],
    CochainComplex.IsKFlat ((F.mapHomologicalComplex (.up ℤ)).obj P))

/-- **Left derived functors of monoidal functors commute with derived tensor products**:
`LF X ⊗ᴸ LF Y ≅ LF (X ⊗ᴸ Y)`, naturally in `X` and `Y`. Here `α : LF K ⟶ F K` is invertible on
K-flat complexes and `F` preserves them. -/
def leftDerivedTensorIso :
    (((whiskeringLeft₂ (DerivedCategory D)).obj LF).obj LF).obj (TauCeti.derivedTensor D) ≅
      TauCeti.derivedTensor C ⋙ (whiskeringRight _ _ _).obj LF :=
  haveI := LF.isIso_leftDerivedTensorComparison α F.mapCochainTensorCurriedIso.hom hα hF
    fun P R _ _ ↦ by rw [mapCochainTensorCurriedIso_hom_app_app]; infer_instance
  asIso (LF.leftDerivedTensorComparison α F.mapCochainTensorCurriedIso.hom hα)

/-- The isomorphism `leftDerivedTensorIso` is the comparison `leftDerivedTensorComparison` for
`F K ⊗ F L ≅ F (K ⊗ L)`. -/
@[simp]
lemma leftDerivedTensorIso_hom :
    (LF.leftDerivedTensorIso α hα hF).hom =
      LF.leftDerivedTensorComparison α F.mapCochainTensorCurriedIso.hom hα :=
  (rfl)

end Iso

/-- If `F` is lax braided, then the comparison `LF X ⊗ᴸ LF Y ⟶ LF (X ⊗ᴸ Y)` is compatible with the
braidings of the derived tensor products. -/
@[reassoc]
theorem leftDerivedTensorComparison_app_app_braiding [F.LaxBraided]
    [∀ X Y, IsIso (LaxMonoidal.μ F X Y)] (X Y : DerivedCategory C) :
    ((LF.leftDerivedTensorComparison α F.mapCochainTensorCurriedIso.hom hα).app X).app Y ≫
        LF.map (((TauCeti.derivedTensorBraiding C).hom.app X).app Y) =
      ((TauCeti.derivedTensorBraiding D).hom.app (LF.obj X)).app (LF.obj Y) ≫
        ((LF.leftDerivedTensorComparison α F.mapCochainTensorCurriedIso.hom hα).app Y).app X := by
  let γ := LF.leftDerivedTensorComparison α F.mapCochainTensorCurriedIso.hom hα
  let τ₁ := γ ≫ whiskerRight (TauCeti.derivedTensorBraiding C).hom ((whiskeringRight _ _ _).obj LF)
  let τ₂ := (((whiskeringLeft₂ (DerivedCategory D)).obj LF).obj LF).map
      (TauCeti.derivedTensorBraiding D).hom ≫ (flipFunctor _ _ _).map γ
  suffices h : τ₁ = τ₂ from congr(($(h).app X).app Y)
  refine DerivedCategory.natTrans₂_ext_of_isKFlat fun P R _ _ ↦ ?_
  have := hα (R ⊗ P)
  have hα' := α.naturality (β_ P R).hom
  have hβ := F.mapCochainTensorIso_hom_tensorBraiding P R
  rw [← TauCeti.braiding_eq_tensorBraiding, ← TauCeti.braiding_eq_tensorBraiding] at hβ
  rw [← cancel_mono (LF.map (((TauCeti.derivedTensorCounit C).app R).app P) ≫ α.app (R ⊗ P))]
  dsimp [τ₁, τ₂, γ] at hα' ⊢
  simp only [Category.assoc, leftDerivedTensorComparison_fac_app_app,
    ← LF.map_comp_assoc, CochainComplex.derivedTensorBraiding_hom_app_app_comp_counit]
  rw [LF.map_comp_assoc, hα', leftDerivedTensorComparison_fac_app_app_assoc,
    mapCochainTensorCurriedIso_hom_app_app, mapCochainTensorCurriedIso_hom_app_app,
    ← DerivedCategory.Q.map_comp, hβ, DerivedCategory.Q.map_comp,
    ← CochainComplex.derivedTensorBraiding_hom_app_app_comp_counit_assoc]
  exact NatTrans.naturality₂_of_flip_assoc (TauCeti.derivedTensorBraiding D).hom
    (α.app P) (α.app R) _

section Unit

variable [F.Monoidal]

/-- The comparison `LF X ⊗ᴸ LF Y ⟶ LF (X ⊗ᴸ Y)` is compatible with the left unitors and the
comparison `leftDerivedUnitIso` of units. -/
@[reassoc]
theorem leftDerivedTensorComparison_left_unitality (X : DerivedCategory C) :
    ((TauCeti.derivedTensor D).map (LF.leftDerivedUnitIso α (hα (𝟙_ _))).hom).app (LF.obj X) ≫
        ((LF.leftDerivedTensorComparison α F.mapCochainTensorCurriedIso.hom hα).app _).app X ≫
        LF.map ((TauCeti.derivedTensorLeftUnitor C).hom.app X) =
      (TauCeti.derivedTensorLeftUnitor D).hom.app (LF.obj X) := by
  let τ : LF ⋙ (TauCeti.derivedTensor D).obj ((DerivedCategory.singleFunctor D 0).obj (𝟙_ D)) ⟶
      LF :=
    whiskerLeft LF ((TauCeti.derivedTensor D).map (LF.leftDerivedUnitIso α (hα (𝟙_ _))).hom) ≫
      (LF.leftDerivedTensorComparison α F.mapCochainTensorCurriedIso.hom hα).app _ ≫
      whiskerRight (TauCeti.derivedTensorLeftUnitor C).hom LF
  suffices h : τ = whiskerLeft LF (TauCeti.derivedTensorLeftUnitor D).hom from congr($(h).app X)
  refine DerivedCategory.natTrans_ext_of_isKFlat fun K _ ↦ ?_
  have := hα K
  rw [← cancel_mono (α.app K)]
  have hu := (TauCeti.derivedTensorLeftUnitor D).hom.naturality (α.app K)
  have hl := α.naturality (λ_ K).hom
  have hε := TauCeti.derivedTensorCounit_naturality F.mapCochainUnitIso.hom
    (𝟙 ((F.mapHomologicalComplex (.up ℤ)).obj K))
  -- The unit complex is the single complex of the unit: `DerivedCategory.Q_obj_single_obj`.
  have hi : ((TauCeti.derivedTensor D).map (LF.leftDerivedUnitIso α (hα (𝟙_ _))).hom).app
        (LF.obj (DerivedCategory.Q.obj K)) ≫
      ((TauCeti.derivedTensor D).map (α.app (𝟙_ (CochainComplex C ℤ)))).app _ =
      ((TauCeti.derivedTensor D).map (DerivedCategory.Q.map F.mapCochainUnitIso.hom)).app _ := by
    rw [← LF.leftDerivedUnitIso_hom_comp_app α (hα (𝟙_ _)), Functor.map_comp]
    rfl
  dsimp [τ] at hu hl hε hi ⊢
  refine Eq.trans ?_ hu
  simp only [TauCeti.derivedTensorLeftUnitor_hom_app_Q C, LF.map_comp, Category.assoc, hl]
  simp only [CategoryTheory.Functor.map_id, Category.id_comp,
    MonoidalCategory.tensorHom_id] at hε
  refine congr(_ ≫ $(LF.leftDerivedTensorComparison_fac_app_app_assoc α
    F.mapCochainTensorCurriedIso.hom hα (𝟙_ _) K
    (DerivedCategory.Q.map ((F.mapHomologicalComplex (.up ℤ)).map (λ_ K).hom)))).trans ?_
  dsimp
  rw [reassoc_of% hi, ← NatTrans.naturality_assoc, reassoc_of% hε, ← Functor.map_comp,
    ← Functor.map_comp, mapCochainTensorCurriedIso_hom_app_app,
    F.mapCochainTensorIso_left_unitality]
  -- The unit complex is the single complex of the unit: `DerivedCategory.Q_obj_single_obj`.
  exact congr(_ ≫ $((TauCeti.derivedTensorLeftUnitor_hom_app_Q D _).symm))

/-- The comparison `LF X ⊗ᴸ LF Y ⟶ LF (X ⊗ᴸ Y)` is compatible with the right unitors and the
comparison `leftDerivedUnitIso` of units. -/
@[reassoc]
theorem leftDerivedTensorComparison_right_unitality (X : DerivedCategory C) :
    ((TauCeti.derivedTensor D).obj (LF.obj X)).map (LF.leftDerivedUnitIso α (hα (𝟙_ _))).hom ≫
        ((LF.leftDerivedTensorComparison α F.mapCochainTensorCurriedIso.hom hα).app X).app _ ≫
        LF.map ((TauCeti.derivedTensorRightUnitor C).hom.app X) =
      (TauCeti.derivedTensorRightUnitor D).hom.app (LF.obj X) := by
  let γ := LF.leftDerivedTensorComparison α F.mapCochainTensorCurriedIso.hom hα
  let τ : LF ⋙ (TauCeti.derivedTensor D).flip.obj
      ((DerivedCategory.singleFunctor D 0).obj (𝟙_ D)) ⟶ LF :=
    whiskerLeft LF ((TauCeti.derivedTensor D).flip.map (LF.leftDerivedUnitIso α (hα (𝟙_ _))).hom) ≫
      ((flipFunctor _ _ _).map γ).app _ ≫
      whiskerRight (TauCeti.derivedTensorRightUnitor C).hom LF
  suffices h : τ = whiskerLeft LF (TauCeti.derivedTensorRightUnitor D).hom from congr($(h).app X)
  refine DerivedCategory.natTrans_ext_of_isKFlat fun K _ ↦ ?_
  have := hα K
  rw [← cancel_mono (α.app K)]
  have hu := (TauCeti.derivedTensorRightUnitor D).hom.naturality (α.app K)
  have hl := α.naturality (ρ_ K).hom
  have hε := TauCeti.derivedTensorCounit_naturality
    (𝟙 ((F.mapHomologicalComplex (.up ℤ)).obj K)) F.mapCochainUnitIso.hom
  -- The unit complex is the single complex of the unit: `DerivedCategory.Q_obj_single_obj`.
  have hi : ((TauCeti.derivedTensor D).obj (LF.obj (DerivedCategory.Q.obj K))).map
        (LF.leftDerivedUnitIso α (hα (𝟙_ _))).hom ≫ ((TauCeti.derivedTensor D).map (α.app K)).app
          (LF.obj (DerivedCategory.Q.obj (𝟙_ (CochainComplex C ℤ)))) ≫
      ((TauCeti.derivedTensor D).obj _).map (α.app (𝟙_ (CochainComplex C ℤ))) =
      ((TauCeti.derivedTensor D).map (α.app K)).app _ ≫
        ((TauCeti.derivedTensor D).obj _).map
          (DerivedCategory.Q.map F.mapCochainUnitIso.hom) := by
    rw [← LF.leftDerivedUnitIso_hom_comp_app α (hα (𝟙_ _)), Functor.map_comp]
    exact NatTrans.naturality_assoc _ _ _
  dsimp [τ, γ] at hu hl hε hi ⊢
  refine Eq.trans ?_ hu
  simp only [TauCeti.derivedTensorRightUnitor_hom_app_Q C, LF.map_comp, Category.assoc, hl]
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
    MonoidalCategory.id_tensorHom] at hε
  refine congr(_ ≫ $(LF.leftDerivedTensorComparison_fac_app_app_assoc α
    F.mapCochainTensorCurriedIso.hom hα K (𝟙_ _)
    (DerivedCategory.Q.map ((F.mapHomologicalComplex (.up ℤ)).map (ρ_ K).hom)))).trans ?_
  dsimp
  rw [reassoc_of% hi, reassoc_of% hε, ← Functor.map_comp,
    ← Functor.map_comp, mapCochainTensorCurriedIso_hom_app_app,
    F.mapCochainTensorIso_right_unitality]
  -- The unit complex is the single complex of the unit: `DerivedCategory.Q_obj_single_obj`.
  exact congr(_ ≫ $((TauCeti.derivedTensorRightUnitor_hom_app_Q D _).symm))

end Unit

end CategoryTheory.Functor
