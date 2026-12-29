/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Monoidal
public import TauCeti.Algebra.Homology.Monoidal.KFlat.MapDerivedTensor.LeftDerived
public import TauCeti.CategoryTheory.Monoidal.Subcategory
import TauCeti.CategoryTheory.Monoidal.Functor.Restriction
import TauCeti.CategoryTheory.Monoidal.Whiskering

/-!
# Left derived functors of monoidal functors are monoidal

Let `F : C ⥤ D` be an additive monoidal functor between braided abelian categories which commutes
with tensor products of unbounded cochain complexes, and let `LF : D(C) ⥤ D(D)` be a functor with a
natural transformation `α : LF K ⟶ F K` of complexes `K`, as for a left derived functor of `F`,
which is invertible on K-flat complexes. If `F` preserves K-flat complexes, then `LF` is a monoidal
functor (`CategoryTheory.Functor.leftDerivedMonoidal`), although `F` need not be exact, and `LF` is
braided if `F` is (`CategoryTheory.Functor.leftDerivedBraided`). The intended example is extension
of scalars along a ring homomorphism, which need not be flat.

The monoidal structures of `D(C)` and `D(D)` are localized from K-flat complexes, on which `LF` is
`F` by `α` (`CategoryTheory.Functor.leftDerivedKFlatNatIso`). So the monoidal structure of `F` on
K-flat complexes descends to `LF`. In particular the comparisons of `LF` are compatible with
associators, which are not visible from the derived tensor product as a bifunctor.

The unit comparison is `CategoryTheory.Functor.leftDerivedUnitIso`
(`CategoryTheory.Functor.leftDerivedMonoidal_ε`). Under the identification of the derived tensor
product with the tensor product of the derived category, the tensorator is the comparison
`LF X ⊗ᴸ LF Y ⟶ LF (X ⊗ᴸ Y)` of `CategoryTheory.Functor.leftDerivedTensorComparison`, which is
characterized by a universal property (`CategoryTheory.Functor.leftDerivedMonoidal_μ`).

The construction is compatible with identities and composites: comparisons of left derived functors
which are induced by monoidal comparisons of functors on K-flat complexes are monoidal
(`CategoryTheory.Functor.isMonoidal_leftDerivedMonoidal_toId`,
`CategoryTheory.Functor.isMonoidal_leftDerivedMonoidal_comp`).

## References

* [Stacks Project, Section 15.60](https://stacks.math.columbia.edu/tag/06XY), for derived tensor
  products of complexes of modules and K-flat complexes.
* The descent of a monoidal structure along a localization is Mathlib's
  `CategoryTheory.Localization.Monoidal.functorMonoidalOfComp`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomologicalComplex
  MonoidalCategory CochainComplex

universe w₁ w₂ w₃

namespace CategoryTheory.Functor

attribute [local instance] GradedObject.hasTensor₄ObjExt_of_hasGoodTensorTensor₂₃

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ X Y : GradedObject ℤ C, GradedObject.HasTensor X Y]
  {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D]
  [∀ X Y : GradedObject ℤ D, GradedObject.HasTensor X Y]

section MapKFlat

variable (F : C ⥤ D) [F.Additive] (hF : ∀ (P : CochainComplex C ℤ) [P.IsKFlat],
    CochainComplex.IsKFlat ((F.mapHomologicalComplex (.up ℤ)).obj P))

-- `@[expose]` is required: the statements on the components of `mapKFlatCompιIso` and
-- `leftDerivedKFlatNatIso` identify the underlying complex of `(F.mapKFlat hF).obj K` by unfolding.
/-- The functor between categories of K-flat complexes induced by an additive functor which
preserves K-flat complexes. It is not an abbreviation, so that its monoidal structure
`mapKFlatMonoidal` is found by instance resolution also in composites. -/
@[expose]
def mapKFlat : KFlat C ⥤ KFlat D :=
  (CochainComplex.kFlat D).lift (KFlat.ι C ⋙ F.mapHomologicalComplex (.up ℤ))
    fun K ↦ (CochainComplex.kFlat_iff _).2 (hF K.obj)

/-- The underlying complex of `(F.mapKFlat hF).obj K` is `F` applied to `K` in each degree. -/
@[simp]
lemma mapKFlat_obj_obj (K : KFlat C) :
    ((F.mapKFlat hF).obj K).obj = (F.mapHomologicalComplex (.up ℤ)).obj K.obj := rfl

/-- The underlying morphism of `(F.mapKFlat hF).map f` is `F` applied to `f` in each degree. -/
@[simp]
lemma mapKFlat_map_hom {K L : KFlat C} (f : K ⟶ L) :
    ((F.mapKFlat hF).map f).hom = (F.mapHomologicalComplex (.up ℤ)).map f.hom := rfl

/-- The underlying complexes of `F.mapKFlat hF` are obtained by applying `F` in each degree,
naturally. -/
def mapKFlatCompιIso :
    F.mapKFlat hF ⋙ KFlat.ι D ≅ KFlat.ι C ⋙ F.mapHomologicalComplex (.up ℤ) :=
  ObjectProperty.liftCompιIso ..

/-- The components of `mapKFlatCompιIso` are identities. -/
@[simp]
lemma mapKFlatCompιIso_hom_app (K : KFlat C) :
    (F.mapKFlatCompιIso hF).hom.app K = 𝟙 ((F.mapHomologicalComplex (.up ℤ)).obj K.obj) := (rfl)

/-- The components of the inverse of `mapKFlatCompιIso` are identities. -/
@[simp]
lemma mapKFlatCompιIso_inv_app (K : KFlat C) :
    (F.mapKFlatCompιIso hF).inv.app K = 𝟙 ((F.mapHomologicalComplex (.up ℤ)).obj K.obj) := (rfl)

variable [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [∀ X Y Z : GradedObject ℤ D, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) F]

section Monoidal

variable [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject ℤ D, GradedObject.HasGoodTensor₁₂Tensor X Y Z] [F.Monoidal]

/-- The functor between K-flat complexes induced by a monoidal functor is monoidal, with the
comparisons of the functor on complexes. -/
instance mapKFlatMonoidal : (F.mapKFlat hF).Monoidal :=
  ObjectProperty.monoidalLift ..

/-- The unit comparison of `mapKFlat` is that of the functor on complexes. -/
@[simp]
lemma mapKFlat_ε_hom :
    (LaxMonoidal.ε (F.mapKFlat hF)).hom = F.mapCochainUnitIso.hom :=
  ObjectProperty.lift_ι_comp_ε_hom ..

/-- The tensorator of `mapKFlat` is that of the functor on complexes. -/
@[simp]
lemma mapKFlat_μ_hom (K L : KFlat C) :
    (LaxMonoidal.μ (F.mapKFlat hF) K L).hom = (F.mapCochainTensorIso K.obj L.obj).hom :=
  ObjectProperty.lift_ι_comp_μ_hom ..

/-- The identification of the underlying complexes of `F.mapKFlat hF` is monoidal. -/
instance isMonoidal_mapKFlatCompιIso_hom :
    NatTrans.IsMonoidal (F.mapKFlatCompιIso hF).hom :=
  ObjectProperty.isMonoidal_liftCompιIso_hom ..

end Monoidal

/-- The functor between K-flat complexes induced by a braided functor is braided. -/
instance mapKFlatBraided [BraidedCategory C] [BraidedCategory D] [F.Braided] :
    (F.mapKFlat hF).Braided :=
  ObjectProperty.braidedLift ..

end MapKFlat

variable [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D]
  (LF : DerivedCategory C ⥤ DerivedCategory D) {F : C ⥤ D} [F.Additive]
  (α : DerivedCategory.Q ⋙ LF ⟶ F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
  (hα : ∀ (P : CochainComplex C ℤ) [P.IsKFlat], IsIso (α.app P))
  (hF : ∀ (P : CochainComplex C ℤ) [P.IsKFlat],
    CochainComplex.IsKFlat ((F.mapHomologicalComplex (.up ℤ)).obj P))

/-- On K-flat complexes, `LF` is computed by applying `F` in each degree, if `α : LF K ⟶ F K` is
invertible there. -/
def leftDerivedKFlatNatIso :
    KFlat.toDerivedCategory C ⋙ LF ≅ F.mapKFlat hF ⋙ KFlat.toDerivedCategory D :=
  -- `KFlat.toDerivedCategory` is `Q` on the underlying complexes, by definition.
  NatIso.ofComponents (fun K ↦ @asIso _ _ _ _ (α.app K.obj) (hα K.obj))
    fun f ↦ α.naturality f.hom

/-- The components of `leftDerivedKFlatNatIso` are those of `α`. -/
@[simp]
lemma leftDerivedKFlatNatIso_hom_app (K : KFlat C) :
    (LF.leftDerivedKFlatNatIso α hα hF).hom.app K = α.app K.obj := (rfl)

variable [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [∀ X Y Z : GradedObject ℤ D, GradedObject.HasGoodTensorTensor₂₃ X Y Z]

section Monoidal

variable [BraidedCategory C] [BraidedCategory D] [F.Monoidal]
  [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) F]
  [(KFlat.localizerMorphism C).IsLocalizedEquivalence]
  [(KFlat.localizerMorphism D).IsLocalizedEquivalence]

/-- **The left derived functor of a monoidal functor is monoidal.** The braidings of `C` and `D` are
only needed for the monoidal structures of the derived categories. Here `α : LF K ⟶ F K` is
invertible on K-flat complexes and `F` preserves them. The structure is the one for which the
identification of `LF` with `F` on K-flat complexes is monoidal
(`CategoryTheory.Functor.isMonoidal_leftDerivedKFlatNatIso_hom`). -/
@[implicit_reducible]
def leftDerivedMonoidal : LF.Monoidal :=
  letI : Localization.Lifting (KFlat.toDerivedCategory C) (KFlat.quasiIso C)
    (F.mapKFlat hF ⋙ KFlat.toDerivedCategory D) LF := ⟨LF.leftDerivedKFlatNatIso α hα hF⟩
  Localization.Monoidal.functorMonoidalOfComp (KFlat.toDerivedCategory C) (KFlat.quasiIso C) LF
    (F.mapKFlat hF ⋙ KFlat.toDerivedCategory D)

/-- For the monoidal structure `leftDerivedMonoidal`, the identification of `LF` with `F` on K-flat
complexes is monoidal. -/
theorem isMonoidal_leftDerivedKFlatNatIso_hom :
    letI := LF.leftDerivedMonoidal α hα hF
    NatTrans.IsMonoidal (LF.leftDerivedKFlatNatIso α hα hF).hom :=
  letI : Localization.Lifting (KFlat.toDerivedCategory C) (KFlat.quasiIso C)
    (F.mapKFlat hF ⋙ KFlat.toDerivedCategory D) LF := ⟨LF.leftDerivedKFlatNatIso α hα hF⟩
  Localization.Monoidal.lifting_isMonoidal (KFlat.toDerivedCategory C) (KFlat.quasiIso C) LF
    (F.mapKFlat hF ⋙ KFlat.toDerivedCategory D)

/-- The unit comparison of `leftDerivedMonoidal` is the comparison `leftDerivedUnitIso` of the units
in degree `0`. -/
theorem leftDerivedMonoidal_ε :
    letI := LF.leftDerivedMonoidal α hα hF
    LaxMonoidal.ε LF = (LF.leftDerivedUnitIso α (hα _)).hom := by
  let := LF.leftDerivedMonoidal α hα hF
  -- The units of both derived categories are the images of the unit complexes, by definition.
  have h : (LaxMonoidal.ε LF ≫ LF.map (𝟙 (𝟙_ (DerivedCategory C)))) ≫
      α.app (𝟙_ (CochainComplex C ℤ)) =
        𝟙 (𝟙_ (DerivedCategory D)) ≫ DerivedCategory.Q.map F.mapCochainUnitIso.hom := by
    have h := (LF.isMonoidal_leftDerivedKFlatNatIso_hom α hα hF).unit
    rw [LaxMonoidal.comp_ε, LaxMonoidal.comp_ε, KFlat.toDerivedCategory_map, mapKFlat_ε_hom,
      KFlat.toDerivedCategory_ε, KFlat.toDerivedCategory_ε] at h
    exact h
  have := hα (𝟙_ (CochainComplex C ℤ))
  rw [← cancel_mono (α.app (𝟙_ (CochainComplex C ℤ))), leftDerivedUnitIso_hom_comp_app]
  rwa [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] at h

end Monoidal

section Braided

variable [BraidedCategory C] [BraidedCategory D] [F.Braided]
  [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) F]
  [(KFlat.localizerMorphism C).IsLocalizedEquivalence]
  [(KFlat.localizerMorphism D).IsLocalizedEquivalence]

-- `@[expose]` is required so that the monoidal structure underlying `leftDerivedBraided` unfolds to
-- `leftDerivedMonoidal` in downstream modules, where the lemmas on the latter are applied.
/-- **The left derived functor of a braided monoidal functor is braided monoidal**, with the
monoidal structure `leftDerivedMonoidal`. -/
@[expose, implicit_reducible]
def leftDerivedBraided : LF.Braided where
  toMonoidal := LF.leftDerivedMonoidal α hα hF
  braided := by
    let : Localization.Lifting (KFlat.toDerivedCategory C) (KFlat.quasiIso C)
      (F.mapKFlat hF ⋙ KFlat.toDerivedCategory D) LF := ⟨LF.leftDerivedKFlatNatIso α hα hF⟩
    exact (Localization.Monoidal.functorBraidedOfComp (KFlat.toDerivedCategory C)
      (KFlat.quasiIso C) LF (F.mapKFlat hF ⋙ KFlat.toDerivedCategory D)).braided

/-- The monoidal structure underlying `leftDerivedBraided` is `leftDerivedMonoidal`. -/
@[simp]
theorem leftDerivedBraided_toMonoidal :
    (LF.leftDerivedBraided α hα hF).toMonoidal = LF.leftDerivedMonoidal α hα hF := (rfl)

end Braided

section Comparison

variable [BraidedCategory C] [BraidedCategory D] [F.Monoidal]
  [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) F]
  [(KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  [(KFlat.localizerMorphism D).IsLeftDerivabilityStructure]

/-- For all complexes `K` and `L`, the tensorator of `leftDerivedMonoidal` lies over the comparison
`F K ⊗ F L ≅ F (K ⊗ L)` of complexes. -/
@[reassoc]
theorem leftDerivedMonoidal_μ_comp (K L : CochainComplex C ℤ) :
    letI := LF.leftDerivedMonoidal α hα hF
    LaxMonoidal.μ LF (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L) ≫
        LF.map (LaxMonoidal.μ DerivedCategory.Q K L) ≫ α.app (K ⊗ L) =
      (α.app K ⊗ₘ α.app L) ≫
        LaxMonoidal.μ DerivedCategory.Q ((F.mapHomologicalComplex (.up ℤ)).obj K)
          ((F.mapHomologicalComplex (.up ℤ)).obj L) ≫
        DerivedCategory.Q.map (F.mapCochainTensorIso K L).hom := by
  let := LF.leftDerivedMonoidal α hα hF
  -- Both sides are natural in `K` and `L`, so K-flat resolutions reduce to K-flat complexes.
  obtain ⟨P, p, _, _⟩ := exists_quasiIso_isKFlat_of_hasLeftResolutions K
  obtain ⟨R, r, _, _⟩ := exists_quasiIso_isKFlat_of_hasLeftResolutions L
  have h := (LF.isMonoidal_leftDerivedKFlatNatIso_hom α hα hF).tensor
    ⟨P, (CochainComplex.kFlat_iff P).2 inferInstance⟩
    ⟨R, (CochainComplex.kFlat_iff R).2 inferInstance⟩
  rw [LaxMonoidal.comp_μ, LaxMonoidal.comp_μ, KFlat.toDerivedCategory_map, mapKFlat_μ_hom,
    Category.assoc, ← DerivedCategory.μ_Q_kFlat, ← DerivedCategory.μ_Q_kFlat] at h
  -- `KFlat.toDerivedCategory` is `Q` on the underlying complexes, by definition.
  replace h : LaxMonoidal.μ LF (DerivedCategory.Q.obj P) (DerivedCategory.Q.obj R) ≫
        LF.map (LaxMonoidal.μ DerivedCategory.Q P R) ≫ α.app (P ⊗ R) =
      (α.app P ⊗ₘ α.app R) ≫
        LaxMonoidal.μ DerivedCategory.Q ((F.mapHomologicalComplex (.up ℤ)).obj P)
          ((F.mapHomologicalComplex (.up ℤ)).obj R) ≫
        DerivedCategory.Q.map (F.mapCochainTensorIso P R).hom := h
  have hα' {X Y : CochainComplex C ℤ} (f : X ⟶ Y) : LF.map (DerivedCategory.Q.map f) ≫ α.app Y =
      α.app X ≫ DerivedCategory.Q.map ((F.mapHomologicalComplex (.up ℤ)).map f) := by
    simpa using α.naturality f
  rw [← cancel_epi (LF.map (DerivedCategory.Q.map p) ⊗ₘ LF.map (DerivedCategory.Q.map r)),
    LaxMonoidal.μ_natural_assoc, ← LF.map_comp_assoc, LaxMonoidal.μ_natural, LF.map_comp_assoc,
    hα', reassoc_of% h, tensorHom_comp_tensorHom_assoc, hα', hα', ← tensorHom_comp_tensorHom_assoc,
    LaxMonoidal.μ_natural_assoc, ← Functor.map_comp, ← Functor.map_comp,
    mapCochainTensorIso_hom_naturality]

/-- **The tensorator of the left derived functor is the comparison of derived tensor products.**
Under the identification `TauCeti.derivedTensorIsoCurriedTensor` of the derived tensor product with
the tensor product of the derived category, the tensorator of `leftDerivedMonoidal` is
`leftDerivedTensorComparison`. -/
@[reassoc]
theorem leftDerivedMonoidal_μ (X Y : DerivedCategory C) :
    letI := LF.leftDerivedMonoidal α hα hF
    ((TauCeti.derivedTensorIsoCurriedTensor D).hom.app (LF.obj X)).app (LF.obj Y) ≫
        LaxMonoidal.μ LF X Y =
      ((LF.leftDerivedTensorComparison α F.mapCochainTensorCurriedIso.hom hα).app X).app Y ≫
        LF.map (((TauCeti.derivedTensorIsoCurriedTensor C).hom.app X).app Y) := by
  let := LF.leftDerivedMonoidal α hα hF
  let W := whiskeringLeft₂ (C₁ := DerivedCategory C) (C₂ := DerivedCategory C)
    (D₁ := DerivedCategory D) (D₂ := DerivedCategory D) (DerivedCategory D)
  let τ₁ := ((W.obj LF).obj LF).map (TauCeti.derivedTensorIsoCurriedTensor D).hom ≫
    (Functor.curriedTensorPreIsoPost LF).hom
  let τ₂ := LF.leftDerivedTensorComparison α F.mapCochainTensorCurriedIso.hom hα ≫
    whiskerRight (TauCeti.derivedTensorIsoCurriedTensor C).hom ((whiskeringRight _ _ _).obj LF)
  suffices h : τ₁ = τ₂ from NatTrans.congr_app (NatTrans.congr_app h X) Y
  refine DerivedCategory.natTrans₂_ext_of_isKFlat fun P R _ _ ↦ ?_
  have := hα (P ⊗ R)
  have hf := LF.leftDerivedTensorComparison_fac_app_app α F.mapCochainTensorCurriedIso.hom hα P R
  rw [mapCochainTensorCurriedIso_hom_app_app] at hf
  rw [← cancel_mono (LF.map (LaxMonoidal.μ DerivedCategory.Q P R) ≫ α.app (P ⊗ R))]
  -- Both sides are the composite `LF P ⊗ᴸ LF R ⟶ F P ⊗ᴸ F R ⟶ F P ⊗ F R ⟶ F (P ⊗ R)`.
  trans ((TauCeti.derivedTensor D).map (α.app P)).app (LF.obj (DerivedCategory.Q.obj R)) ≫
    ((TauCeti.derivedTensor D).obj _).map (α.app R) ≫
    ((TauCeti.derivedTensorCounit D).app _).app _ ≫
    DerivedCategory.Q.map (F.mapCochainTensorIso P R).hom
  · dsimp [τ₁, W]
    -- The components of `curriedTensorPreIsoPost` are the tensorators, by definition.
    have hp : ((Functor.curriedTensorPreIsoPost LF).hom.app (DerivedCategory.Q.obj P)).app
        (DerivedCategory.Q.obj R) = LaxMonoidal.μ LF _ _ := rfl
    rw [Category.assoc, hp, LF.leftDerivedMonoidal_μ_comp α hα hF P R,
      TauCeti.derivedTensorIsoCurriedTensor_hom_app_app_comp_tensorHom_assoc]
    dsimp only [Functor.comp_obj]
    rw [TauCeti.derivedTensorIsoCurriedTensor_hom_app_app_comp_μ_Q_assoc]
  · dsimp [τ₂] at hf ⊢
    rw [Category.assoc, ← LF.map_comp_assoc,
      TauCeti.derivedTensorIsoCurriedTensor_hom_app_app_comp_μ_Q, hf]

end Comparison

variable [BraidedCategory C] [(KFlat.localizerMorphism C).IsLocalizedEquivalence]

section Id

variable (LI : DerivedCategory C ⥤ DerivedCategory C) {I : C ⥤ C} [I.Additive] [I.Monoidal]
  [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) I]
  (α : DerivedCategory.Q ⋙ LI ⟶ I.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
  (hα : ∀ (P : CochainComplex C ℤ) [P.IsKFlat], IsIso (α.app P))
  (hI : ∀ (P : CochainComplex C ℤ) [P.IsKFlat],
    CochainComplex.IsKFlat ((I.mapHomologicalComplex (.up ℤ)).obj P))

/-- Let `e : I ⟶ 𝟭 C` be a monoidal natural transformation, for instance an identification of `I`
with the identity. A natural transformation `LI ⟶ 𝟭` which lies over `e` on K-flat complexes is
monoidal, for the monoidal structure `leftDerivedMonoidal` on `LI`. -/
theorem isMonoidal_leftDerivedMonoidal_toId (e : I ⟶ 𝟭 C) [NatTrans.IsMonoidal e] (τ : LI ⟶ 𝟭 _)
    (hτ : ∀ (P : CochainComplex C ℤ) [P.IsKFlat], τ.app (DerivedCategory.Q.obj P) =
      α.app P ≫ DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex e (.up ℤ)).app P ≫
        (mapHomologicalComplexIdIso C (.up ℤ)).hom.app P)) :
    letI := LI.leftDerivedMonoidal α hα hI
    NatTrans.IsMonoidal τ := by
  let := LI.leftDerivedMonoidal α hα hI
  have : NatTrans.IsMonoidal (LI.leftDerivedKFlatNatIso α hα hI).hom :=
    LI.isMonoidal_leftDerivedKFlatNatIso_hom α hα hI
  -- On K-flat complexes, `τ` is induced by the monoidal transformation of complexes given by `e`.
  obtain ⟨c, _, hc⟩ := NatTrans.exists_isMonoidal_map_app_eq (I.mapKFlatCompιIso hI).hom
    ((rightUnitor (KFlat.ι C)).hom ≫ (leftUnitor _).inv)
    (NatTrans.mapHomologicalComplex e (.up ℤ) ≫ (mapHomologicalComplexIdIso C (.up ℤ)).hom)
  have := Localization.essSurj (KFlat.toDerivedCategory C) (KFlat.quasiIso C)
  refine NatTrans.isMonoidal_of_retractClosure_eq_top_of_app_comp_eq
    (KFlat.toDerivedCategory C).retractClosure_essImage_eq_top
    (LI.leftDerivedKFlatNatIso α hα hI).hom
    (rightUnitor _ ≪≫ (leftUnitor _).symm).hom c τ fun K ↦ ?_
  have hK : (c.app K).hom = (NatTrans.mapHomologicalComplex e (.up ℤ)).app K.obj ≫
      (mapHomologicalComplexIdIso C (.up ℤ)).hom.app K.obj := by
    simpa using hc K
  -- The values of `KFlat.toDerivedCategory` are those of `Q`, by definition.
  have hτK : τ.app ((KFlat.toDerivedCategory C).obj K) =
      (LI.leftDerivedKFlatNatIso α hα hI).hom.app K ≫
        (KFlat.toDerivedCategory C).map (c.app K) := by
    rw [leftDerivedKFlatNatIso_hom_app, KFlat.toDerivedCategory_map, hK]
    exact hτ K.obj
  simpa using hτK

end Id

section Comp

variable [BraidedCategory D] [(KFlat.localizerMorphism D).IsLocalizedEquivalence]
  {E : Type*} [Category* E] [Abelian E] [MonoidalCategory E] [MonoidalPreadditive E]
  [∀ X Y : GradedObject ℤ E, GradedObject.HasTensor X Y]
  [∀ X Y Z : GradedObject ℤ E, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [HasDerivedCategory.{w₃} E] [BraidedCategory E]
  [(KFlat.localizerMorphism E).IsLocalizedEquivalence]
  [F.Monoidal] [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) F]
  (LG : DerivedCategory D ⥤ DerivedCategory E) {G : D ⥤ E} [G.Additive] [G.Monoidal]
  [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) G]
  (β : DerivedCategory.Q ⋙ LG ⟶ G.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
  (hβ : ∀ (P : CochainComplex D ℤ) [P.IsKFlat], IsIso (β.app P))
  (hG : ∀ (P : CochainComplex D ℤ) [P.IsKFlat],
    CochainComplex.IsKFlat ((G.mapHomologicalComplex (.up ℤ)).obj P))
  (LH : DerivedCategory C ⥤ DerivedCategory E) {H : C ⥤ E} [H.Additive] [H.Monoidal]
  [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) H]
  (γ : DerivedCategory.Q ⋙ LH ⟶ H.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
  (hγ : ∀ (P : CochainComplex C ℤ) [P.IsKFlat], IsIso (γ.app P))
  (hH : ∀ (P : CochainComplex C ℤ) [P.IsKFlat],
    CochainComplex.IsKFlat ((H.mapHomologicalComplex (.up ℤ)).obj P))

/-- **Left derived functors of monoidal functors compose monoidally.** Let `e : F ⋙ G ≅ H` be a
monoidal isomorphism of monoidal functors, with `LF`, `LG` and `LH` as in `leftDerivedMonoidal`. A
natural transformation `LH ⟶ LF ⋙ LG` which lies over `e` on K-flat complexes is monoidal. -/
theorem isMonoidal_leftDerivedMonoidal_comp (e : F ⋙ G ≅ H) [NatTrans.IsMonoidal e.hom]
    (τ : LH ⟶ LF ⋙ LG)
    (hτ : ∀ (P : CochainComplex C ℤ) [P.IsKFlat], τ.app (DerivedCategory.Q.obj P) ≫
        LG.map (α.app P) ≫ β.app ((F.mapHomologicalComplex (.up ℤ)).obj P) =
      γ.app P ≫ DerivedCategory.Q.map ((mapHomologicalComplexCompIso e (.up ℤ)).inv.app P)) :
    letI := LF.leftDerivedMonoidal α hα hF
    letI := LG.leftDerivedMonoidal β hβ hG
    letI := LH.leftDerivedMonoidal γ hγ hH
    NatTrans.IsMonoidal τ := by
  let := LF.leftDerivedMonoidal α hα hF
  let := LG.leftDerivedMonoidal β hβ hG
  let := LH.leftDerivedMonoidal γ hγ hH
  have : NatTrans.IsMonoidal (LF.leftDerivedKFlatNatIso α hα hF).hom :=
    LF.isMonoidal_leftDerivedKFlatNatIso_hom α hα hF
  have : NatTrans.IsMonoidal (LG.leftDerivedKFlatNatIso β hβ hG).hom :=
    LG.isMonoidal_leftDerivedKFlatNatIso_hom β hβ hG
  have : NatTrans.IsMonoidal (LH.leftDerivedKFlatNatIso γ hγ hH).hom :=
    LH.isMonoidal_leftDerivedKFlatNatIso_hom γ hγ hH
  -- On K-flat complexes, `τ` is induced by the monoidal transformation of complexes given by `e`.
  have := CatCommSq.isMonoidal_vComp_iso_hom (F.mapKFlatCompιIso hF).symm
    (G.mapKFlatCompιIso hG).symm
  obtain ⟨c, _, hc⟩ := NatTrans.exists_isMonoidal_map_app_eq (H.mapKFlatCompιIso hH).hom
    (CatCommSq.vComp' ⟨(F.mapKFlatCompιIso hF).symm⟩ ⟨(G.mapKFlatCompιIso hG).symm⟩).iso.hom
    (mapHomologicalComplexCompIso e (.up ℤ)).inv
  have := CatCommSq.isMonoidal_vComp_iso_hom (LF.leftDerivedKFlatNatIso α hα hF)
    (LG.leftDerivedKFlatNatIso β hβ hG)
  have := Localization.essSurj (KFlat.toDerivedCategory C) (KFlat.quasiIso C)
  refine NatTrans.isMonoidal_of_retractClosure_eq_top_of_app_comp_eq
    (KFlat.toDerivedCategory C).retractClosure_essImage_eq_top
    (LH.leftDerivedKFlatNatIso γ hγ hH).hom
    (CatCommSq.vComp' ⟨LF.leftDerivedKFlatNatIso α hα hF⟩
      ⟨LG.leftDerivedKFlatNatIso β hβ hG⟩).iso.hom c τ
    fun K ↦ ?_
  have hK : (c.app K).hom = (mapHomologicalComplexCompIso e (.up ℤ)).inv.app K.obj := by
    simpa using hc K
  -- The values of `KFlat.toDerivedCategory` are those of `Q`, by definition.
  have hτK : τ.app ((KFlat.toDerivedCategory C).obj K) ≫
      LG.map ((LF.leftDerivedKFlatNatIso α hα hF).hom.app K) ≫
        (LG.leftDerivedKFlatNatIso β hβ hG).hom.app ((F.mapKFlat hF).obj K) =
      (LH.leftDerivedKFlatNatIso γ hγ hH).hom.app K ≫
        (KFlat.toDerivedCategory E).map (c.app K) := by
    rw [leftDerivedKFlatNatIso_hom_app, leftDerivedKFlatNatIso_hom_app,
      leftDerivedKFlatNatIso_hom_app, KFlat.toDerivedCategory_map, hK]
    exact hτ K.obj
  simpa using hτK

end Comp

end CategoryTheory.Functor
