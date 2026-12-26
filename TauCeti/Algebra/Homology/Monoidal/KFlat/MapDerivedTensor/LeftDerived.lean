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

Let `F : C ⥤ D` be an additive functor between abelian categories with a derived tensor product.
Suppose that `F` is lax monoidal with invertible tensorators `F X ⊗ F Y ⟶ F (X ⊗ Y)` and preserves
the coproducts in the tensor product of cochain complexes, so that `F K ⊗ F L ≅ F (K ⊗ L)` for
unbounded complexes `K` and `L` (`CategoryTheory.Functor.mapCochainTensorIso`). We do not assume
that `F` is exact. Instead, let `LF : D(C) ⥤ D(D)` be a functor with a natural transformation
`α : LF K ⟶ F K` of complexes `K`, as for a left derived functor of `F`, such that

* `α` is invertible on K-flat complexes, and
* `F` preserves K-flat complexes.

Then `LF` commutes with derived tensor products: `LF X ⊗ᴸ LF Y ≅ LF (X ⊗ᴸ Y)`, naturally in `X` and
`Y` (`CategoryTheory.Functor.leftDerivedTensorIso`). On K-flat complexes `K` and `L` the two sides
are `F K ⊗ F L` and `F (K ⊗ L)`, and the isomorphism is the comparison of these complexes. It comes
from the universal property of the left derived bifunctor `(X, Y) ↦ LF (X ⊗ᴸ Y)`, so it does not
depend on resolutions. The intended example is extension of scalars along a ring homomorphism, which
need not be flat.

For an exact functor, `CategoryTheory.Functor.mapDerivedTensorComparison` is a comparison map which
needs neither invertible tensorators nor K-flat images, and which need not be invertible.

## Main results

* `CategoryTheory.Functor.leftDerivedTensorIso`: the natural isomorphism
  `LF X ⊗ᴸ LF Y ≅ LF (X ⊗ᴸ Y)`. It is characterized on complexes by
  `CategoryTheory.Functor.leftDerivedTensorIso_hom_app_app_comp_counit` and
  `CategoryTheory.Functor.eq_leftDerivedTensorIso_hom`.
* `CategoryTheory.Functor.leftDerivedTensorIso_hom_app_app_braiding`: if `F` is lax braided, the
  isomorphism is compatible with the braidings.
* `CategoryTheory.Functor.leftDerivedUnitIso`,
  `CategoryTheory.Functor.leftDerivedTensorIso_left_unitality` and
  `CategoryTheory.Functor.leftDerivedTensorIso_right_unitality`: if `F` is monoidal, then `LF`
  preserves the unit in degree `0`, compatibly with the unitors.

Compatibility with associativity is not treated here.

## References

* [Stacks Project, Section 15.60](https://stacks.math.columbia.edu/tag/06XY), for derived tensor
  products of complexes of modules and K-flat complexes.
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

variable {F : C ⥤ D} [F.Additive] {LF : DerivedCategory C ⥤ DerivedCategory D}
  (α : DerivedCategory.Q ⋙ LF ⟶ F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)

/-- If `α : Q ⋙ LF ⟶ F ⋙ Q` is invertible on K-flat complexes, then resolving by K-flat complexes
derives the functor `F` on complexes, followed by `Q`. -/
theorem derives_mapHomologicalComplex_comp_Q
    (hα : ∀ (P : CochainComplex C ℤ) [P.IsKFlat], IsIso (α.app P)) :
    (CochainComplex.KFlat.localizerMorphism C).Derives
      (F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q) := by
  rw [LocalizerMorphism.Derives, CochainComplex.KFlat.localizerMorphism_functor]
  intro P R g hg
  have : QuasiIso g.hom := (CochainComplex.KFlat.quasiIso_iff g).1 hg
  have := (CochainComplex.kFlat_iff _).1 P.property
  have := (CochainComplex.kFlat_iff _).1 R.property
  have := hα P.obj
  have := hα R.obj
  have : IsIso ((DerivedCategory.Q ⋙ LF).map g.hom) := by dsimp; infer_instance
  exact IsIso.of_isIso_fac_left (α.naturality g.hom).symm

variable
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

section UnitIso

variable [MonoidalCategory D] [MonoidalPreadditive D] [F.Monoidal]
  [∀ (X₁ X₂ : GradedObject ℤ D), GradedObject.HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

/-- If `F` is monoidal and `α` is invertible on K-flat complexes, then `LF` sends the unit of `C` in
degree `0` to the unit of `D` in degree `0`. -/
def leftDerivedUnitIso (hα : ∀ (P : CochainComplex C ℤ) [P.IsKFlat], IsIso (α.app P)) :
    (DerivedCategory.singleFunctor D 0).obj (𝟙_ D) ≅
      LF.obj ((DerivedCategory.singleFunctor C 0).obj (𝟙_ C)) :=
  haveI := hα (𝟙_ _)
  DerivedCategory.Q.mapIso F.mapCochainUnitIso ≪≫ (asIso (α.app (𝟙_ _))).symm

/-- The comparison of units `leftDerivedUnitIso`, followed by `α`, is the comparison of unit
complexes. -/
@[reassoc (attr := simp)]
lemma leftDerivedUnitIso_hom_comp
    (hα : ∀ (P : CochainComplex C ℤ) [P.IsKFlat], IsIso (α.app P)) :
    (leftDerivedUnitIso α hα).hom ≫ α.app (𝟙_ (CochainComplex C ℤ)) =
      DerivedCategory.Q.map F.mapCochainUnitIso.hom := by
  have := hα (𝟙_ _)
  simp [leftDerivedUnitIso]

end UnitIso

variable
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).obj X₁)]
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
    ((mapDerivedTensorLeftDerivedCounit α).app K).app L =
      LF.map (((TauCeti.derivedTensorCounit C).app K).app L) ≫ α.app (K ⊗ L) := by
  simp [mapDerivedTensorLeftDerivedCounit]

/-- If `α` is invertible on K-flat complexes, then `(K, L) ↦ LF (K ⊗ᴸ L)` is the left derived
bifunctor of `(K, L) ↦ F (K ⊗ L)`. -/
theorem isLeftDerivedFunctor₂_derivedTensor_comp
    (hα : ∀ (P : CochainComplex C ℤ) [P.IsKFlat], IsIso (α.app P)) :
    (TauCeti.derivedTensor C ⋙ (whiskeringRight _ _ _).obj LF).IsLeftDerivedFunctor₂
      (mapDerivedTensorLeftDerivedCounit α) (quasiIso C (.up ℤ)) (quasiIso C (.up ℤ)) :=
  (CochainComplex.KFlat.isLeftDerivedFunctor₂_tensor_iff_isIso_of_derives
    (derives_mapHomologicalComplex_comp_Q α hα) _).2 fun P R _ _ ↦ by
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
  [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) F]

section Target

variable [F.LaxMonoidal] [∀ X Y, IsIso (LaxMonoidal.μ F X Y)]

/-- The comparison of `LF K ⊗ᴸ LF L` with `F (K ⊗ L)` for complexes `K` and `L`: apply `α` to both
factors, then the derived tensor counit, then the comparison `F K ⊗ F L ≅ F (K ⊗ L)`. -/
def derivedTensorOfLeftDerivedCounit :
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
    whiskerRight F.mapCochainTensorCurriedIso.hom ((whiskeringRight _ _ _).obj DerivedCategory.Q)

/-- The components of `derivedTensorOfLeftDerivedCounit`. -/
@[simp]
lemma derivedTensorOfLeftDerivedCounit_app_app (K L : CochainComplex C ℤ) :
    ((derivedTensorOfLeftDerivedCounit α).app K).app L =
      ((TauCeti.derivedTensor D).map (α.app K)).app _ ≫
        ((TauCeti.derivedTensor D).obj _).map (α.app L) ≫
        ((TauCeti.derivedTensorCounit D).app _).app _ ≫
        DerivedCategory.Q.map (F.mapCochainTensorIso K L).hom := by
  simp [derivedTensorOfLeftDerivedCounit]

end Target

variable [BraidedCategory C]
  [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  (hα : ∀ (P : CochainComplex C ℤ) [P.IsKFlat], IsIso (α.app P))

section Comparison

variable [F.LaxMonoidal] [∀ X Y, IsIso (LaxMonoidal.μ F X Y)]

private def leftDerivedTensorHom :
    (((whiskeringLeft₂ (DerivedCategory D)).obj LF).obj LF).obj (TauCeti.derivedTensor D) ⟶
      TauCeti.derivedTensor C ⋙ (whiskeringRight _ _ _).obj LF :=
  haveI := isLeftDerivedFunctor₂_derivedTensor_comp α hα
  leftDerived₂Lift _ (mapDerivedTensorLeftDerivedCounit α) (quasiIso C (.up ℤ))
    (quasiIso C (.up ℤ)) _ (derivedTensorOfLeftDerivedCounit α)

private lemma leftDerivedTensorHom_fac (K L : CochainComplex C ℤ) :
    ((leftDerivedTensorHom α hα).app (DerivedCategory.Q.obj K)).app (DerivedCategory.Q.obj L) ≫
        LF.map (((TauCeti.derivedTensorCounit C).app K).app L) ≫ α.app (K ⊗ L) =
      ((TauCeti.derivedTensor D).map (α.app K)).app _ ≫
        ((TauCeti.derivedTensor D).obj _).map (α.app L) ≫
        ((TauCeti.derivedTensorCounit D).app _).app _ ≫
        DerivedCategory.Q.map (F.mapCochainTensorIso K L).hom := by
  have := isLeftDerivedFunctor₂_derivedTensor_comp α hα
  simpa [leftDerivedTensorHom] using leftDerived₂_fac_app_app _
    (mapDerivedTensorLeftDerivedCounit α) (quasiIso C (.up ℤ)) (quasiIso C (.up ℤ)) _
    (derivedTensorOfLeftDerivedCounit α) K L

variable (hF : ∀ (P : CochainComplex C ℤ) [P.IsKFlat],
  CochainComplex.IsKFlat ((F.mapHomologicalComplex (.up ℤ)).obj P))

include hF in
private lemma isIso_leftDerivedTensorHom : IsIso (leftDerivedTensorHom α hα) := by
  let Φ := CochainComplex.KFlat.localizerMorphism C
  rw [Φ.isIso_iff_of_hasLeftResolutions DerivedCategory.Q]
  intro P
  rw [Φ.isIso_iff_of_hasLeftResolutions DerivedCategory.Q]
  intro R
  rw [CochainComplex.KFlat.localizerMorphism_functor, ObjectProperty.ι_obj, ObjectProperty.ι_obj]
  have := (CochainComplex.kFlat_iff _).1 P.property
  have := (CochainComplex.kFlat_iff _).1 R.property
  have := hα P.obj
  have := hα R.obj
  have := hα (P.obj ⊗ R.obj)
  have := hF P.obj
  refine IsIso.of_isIso_fac_right (leftDerivedTensorHom_fac α hα P.obj R.obj) (hh := ?_)
  infer_instance

/-- **Left derived functors of monoidal functors commute with derived tensor products**:
`LF X ⊗ᴸ LF Y ≅ LF (X ⊗ᴸ Y)`, naturally in `X` and `Y`. Here `α : LF K ⟶ F K` is invertible on
K-flat complexes and `F` preserves them. -/
def leftDerivedTensorIso :
    (((whiskeringLeft₂ (DerivedCategory D)).obj LF).obj LF).obj (TauCeti.derivedTensor D) ≅
      TauCeti.derivedTensor C ⋙ (whiskeringRight _ _ _).obj LF :=
  haveI := isIso_leftDerivedTensorHom α hα hF
  asIso (leftDerivedTensorHom α hα)

/-- On complexes `K` and `L`, the comparison `leftDerivedTensorIso` lies over the comparison
`F K ⊗ F L ≅ F (K ⊗ L)` of complexes. -/
@[reassoc (attr := simp)]
lemma leftDerivedTensorIso_hom_app_app_comp_counit (K L : CochainComplex C ℤ) :
    ((leftDerivedTensorIso α hα hF).hom.app (DerivedCategory.Q.obj K)).app
          (DerivedCategory.Q.obj L) ≫
        LF.map (((TauCeti.derivedTensorCounit C).app K).app L) ≫ α.app (K ⊗ L) =
      ((TauCeti.derivedTensor D).map (α.app K)).app _ ≫
        ((TauCeti.derivedTensor D).obj _).map (α.app L) ≫
        ((TauCeti.derivedTensorCounit D).app _).app _ ≫
        DerivedCategory.Q.map (F.mapCochainTensorIso K L).hom :=
  leftDerivedTensorHom_fac α hα K L

/-- The comparison `leftDerivedTensorIso` is the only natural transformation compatible with the
counits on pairs of K-flat complexes. -/
theorem eq_leftDerivedTensorIso_hom
    (γ : (((whiskeringLeft₂ (DerivedCategory D)).obj LF).obj LF).obj (TauCeti.derivedTensor D) ⟶
      TauCeti.derivedTensor C ⋙ (whiskeringRight _ _ _).obj LF)
    (hγ : ∀ (K L : CochainComplex C ℤ) [K.IsKFlat] [L.IsKFlat],
      (γ.app (DerivedCategory.Q.obj K)).app (DerivedCategory.Q.obj L) ≫
          LF.map (((TauCeti.derivedTensorCounit C).app K).app L) ≫ α.app (K ⊗ L) =
        ((TauCeti.derivedTensor D).map (α.app K)).app _ ≫
          ((TauCeti.derivedTensor D).obj _).map (α.app L) ≫
          ((TauCeti.derivedTensorCounit D).app _).app _ ≫
          DerivedCategory.Q.map (F.mapCochainTensorIso K L).hom) :
    γ = (leftDerivedTensorIso α hα hF).hom := by
  refine DerivedCategory.natTrans₂_ext_of_isKFlat fun P R _ _ ↦ ?_
  have := hα (P ⊗ R)
  rw [← cancel_mono (LF.map (((TauCeti.derivedTensorCounit C).app P).app R) ≫ α.app (P ⊗ R)),
    leftDerivedTensorIso_hom_app_app_comp_counit]
  exact hγ P R

end Comparison

section Braiding

variable [F.LaxBraided] [∀ X Y, IsIso (LaxMonoidal.μ F X Y)]
  (hF : ∀ (P : CochainComplex C ℤ) [P.IsKFlat],
    CochainComplex.IsKFlat ((F.mapHomologicalComplex (.up ℤ)).obj P))

/-- If `F` is lax braided, then the comparison `leftDerivedTensorIso` is compatible with the
braidings of the derived tensor products. -/
@[reassoc]
theorem leftDerivedTensorIso_hom_app_app_braiding (X Y : DerivedCategory C) :
    ((leftDerivedTensorIso α hα hF).hom.app X).app Y ≫
        LF.map (((TauCeti.derivedTensorBraiding C).hom.app X).app Y) =
      ((TauCeti.derivedTensorBraiding D).hom.app (LF.obj X)).app (LF.obj Y) ≫
        ((leftDerivedTensorIso α hα hF).hom.app Y).app X := by
  let τ₁ := (leftDerivedTensorIso α hα hF).hom ≫
    whiskerRight (TauCeti.derivedTensorBraiding C).hom ((whiskeringRight _ _ _).obj LF)
  let τ₂ := (((whiskeringLeft₂ (DerivedCategory D)).obj LF).obj LF).map
      (TauCeti.derivedTensorBraiding D).hom ≫
    (flipFunctor _ _ _).map (leftDerivedTensorIso α hα hF).hom
  suffices h : τ₁ = τ₂ from congr(($(h).app X).app Y)
  refine DerivedCategory.natTrans₂_ext_of_isKFlat fun P R _ _ ↦ ?_
  have := hα (R ⊗ P)
  have hα' := α.naturality (β_ P R).hom
  have hβ := F.mapCochainTensorIso_hom_tensorBraiding P R
  rw [← TauCeti.braiding_eq_tensorBraiding, ← TauCeti.braiding_eq_tensorBraiding] at hβ
  rw [← cancel_mono (LF.map (((TauCeti.derivedTensorCounit C).app R).app P) ≫ α.app (R ⊗ P))]
  dsimp [τ₁, τ₂] at hα' ⊢
  simp only [Category.assoc, leftDerivedTensorIso_hom_app_app_comp_counit, ← LF.map_comp_assoc,
    CochainComplex.derivedTensorBraiding_hom_app_app_comp_counit]
  rw [LF.map_comp_assoc, hα', leftDerivedTensorIso_hom_app_app_comp_counit_assoc,
    ← DerivedCategory.Q.map_comp, hβ, DerivedCategory.Q.map_comp,
    ← CochainComplex.derivedTensorBraiding_hom_app_app_comp_counit_assoc]
  exact map_app_comp_map_comp_flip_app_app_assoc (TauCeti.derivedTensorBraiding D).hom
    (α.app P) (α.app R) _

end Braiding

section Unit

variable [F.Monoidal]

variable (hF : ∀ (P : CochainComplex C ℤ) [P.IsKFlat],
    CochainComplex.IsKFlat ((F.mapHomologicalComplex (.up ℤ)).obj P))

/-- The comparison `leftDerivedTensorIso` is compatible with the left unitors and the comparison
`leftDerivedUnitIso` of units. -/
@[reassoc]
theorem leftDerivedTensorIso_left_unitality (X : DerivedCategory C) :
    ((TauCeti.derivedTensor D).map (leftDerivedUnitIso α hα).hom).app (LF.obj X) ≫
        ((leftDerivedTensorIso α hα hF).hom.app _).app X ≫
        LF.map ((TauCeti.derivedTensorLeftUnitor C).hom.app X) =
      (TauCeti.derivedTensorLeftUnitor D).hom.app (LF.obj X) := by
  let τ : LF ⋙ (TauCeti.derivedTensor D).obj ((DerivedCategory.singleFunctor D 0).obj (𝟙_ D)) ⟶
      LF :=
    whiskerLeft LF ((TauCeti.derivedTensor D).map (leftDerivedUnitIso α hα).hom) ≫
      (leftDerivedTensorIso α hα hF).hom.app _ ≫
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
  have hi : ((TauCeti.derivedTensor D).map (leftDerivedUnitIso α hα).hom).app
        (LF.obj (DerivedCategory.Q.obj K)) ≫
      ((TauCeti.derivedTensor D).map (α.app (𝟙_ (CochainComplex C ℤ)))).app _ =
      ((TauCeti.derivedTensor D).map (DerivedCategory.Q.map F.mapCochainUnitIso.hom)).app _ := by
    rw [← leftDerivedUnitIso_hom_comp α hα, Functor.map_comp]
    rfl
  dsimp [τ] at hu hl hε hi ⊢
  rw [← hu]
  simp only [TauCeti.derivedTensorLeftUnitor_hom_app_Q, LF.map_comp, Category.assoc, hl]
  simp only [CategoryTheory.Functor.map_id, Category.id_comp,
    MonoidalCategory.tensorHom_id] at hε
  refine congr(_ ≫ $(leftDerivedTensorIso_hom_app_app_comp_counit_assoc α hα hF (𝟙_ _) K
    (DerivedCategory.Q.map ((F.mapHomologicalComplex (.up ℤ)).map (λ_ K).hom)))).trans ?_
  dsimp
  rw [reassoc_of% hi, ← NatTrans.naturality_assoc, reassoc_of% hε, ← Functor.map_comp,
    ← Functor.map_comp, F.mapCochainTensorIso_left_unitality]
  rfl

/-- The comparison `leftDerivedTensorIso` is compatible with the right unitors and the comparison
`leftDerivedUnitIso` of units. -/
@[reassoc]
theorem leftDerivedTensorIso_right_unitality (X : DerivedCategory C) :
    ((TauCeti.derivedTensor D).obj (LF.obj X)).map (leftDerivedUnitIso α hα).hom ≫
        ((leftDerivedTensorIso α hα hF).hom.app X).app _ ≫
        LF.map ((TauCeti.derivedTensorRightUnitor C).hom.app X) =
      (TauCeti.derivedTensorRightUnitor D).hom.app (LF.obj X) := by
  let γ := (leftDerivedTensorIso α hα hF).hom
  let τ : LF ⋙ (TauCeti.derivedTensor D).flip.obj
      ((DerivedCategory.singleFunctor D 0).obj (𝟙_ D)) ⟶ LF :=
    whiskerLeft LF ((TauCeti.derivedTensor D).flip.map (leftDerivedUnitIso α hα).hom) ≫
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
        (leftDerivedUnitIso α hα).hom ≫ ((TauCeti.derivedTensor D).map (α.app K)).app
          (LF.obj (DerivedCategory.Q.obj (𝟙_ (CochainComplex C ℤ)))) ≫
      ((TauCeti.derivedTensor D).obj _).map (α.app (𝟙_ (CochainComplex C ℤ))) =
      ((TauCeti.derivedTensor D).map (α.app K)).app _ ≫
        ((TauCeti.derivedTensor D).obj _).map
          (DerivedCategory.Q.map F.mapCochainUnitIso.hom) := by
    rw [← leftDerivedUnitIso_hom_comp α hα, Functor.map_comp]
    exact NatTrans.naturality_assoc _ _ _
  dsimp [τ, γ] at hu hl hε hi ⊢
  rw [← hu]
  simp only [TauCeti.derivedTensorRightUnitor_hom_app_Q, LF.map_comp, Category.assoc, hl]
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
    MonoidalCategory.id_tensorHom] at hε
  refine congr(_ ≫ $(leftDerivedTensorIso_hom_app_app_comp_counit_assoc α hα hF K (𝟙_ _)
    (DerivedCategory.Q.map ((F.mapHomologicalComplex (.up ℤ)).map (ρ_ K).hom)))).trans ?_
  dsimp
  rw [reassoc_of% hi, reassoc_of% hε, ← Functor.map_comp,
    ← Functor.map_comp, F.mapCochainTensorIso_right_unitality]
  rfl

end Unit

end CategoryTheory.Functor
