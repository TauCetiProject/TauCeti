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

/-!
# Left derived functors of braided monoidal functors are braided monoidal

Let `F : C ⥤ D` be an additive braided monoidal functor between abelian categories which commutes
with tensor products of unbounded cochain complexes, and let `LF : D(C) ⥤ D(D)` be a functor with a
natural transformation `α : LF K ⟶ F K` of complexes `K`, as for a left derived functor of `F`,
which is invertible on K-flat complexes. If `F` preserves K-flat complexes, then `LF` is a braided
monoidal functor (`CategoryTheory.Functor.leftDerivedBraided`), although `F` need not be exact. The
intended example is extension of scalars along a ring homomorphism, which need not be flat.

The monoidal structures of `D(C)` and `D(D)` are localized from K-flat complexes, on which `LF` is
`F` by `α` (`CategoryTheory.Functor.leftDerivedKFlatIso`). So the braided structure of `F` on K-flat
complexes descends to `LF`. In particular the comparisons of `LF` are compatible with associators,
which are not visible from the derived tensor product as a bifunctor.

The unit comparison is `CategoryTheory.Functor.leftDerivedUnitIso`
(`CategoryTheory.Functor.leftDerivedBraided_ε`). Under the identification of the derived tensor
product with the tensor product of the derived category, the tensorator is the comparison
`LF X ⊗ᴸ LF Y ⟶ LF (X ⊗ᴸ Y)` of `CategoryTheory.Functor.leftDerivedTensorComparison`, which is
characterized by a universal property (`CategoryTheory.Functor.leftDerivedBraided_μ`).

The construction is compatible with identities and composites: comparisons of left derived functors
which are induced by monoidal comparisons of functors on K-flat complexes are monoidal
(`CategoryTheory.Functor.isMonoidal_leftDerivedBraided_toId`,
`CategoryTheory.Functor.isMonoidal_leftDerivedBraided_comp`).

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
    ((F.mapKFlat hF).obj K).obj = (F.mapHomologicalComplex (.up ℤ)).obj K.obj := (rfl)

/-- The underlying morphism of `(F.mapKFlat hF).map f` is `F` applied to `f` in each degree. -/
@[simp]
lemma mapKFlat_map_hom {K L : KFlat C} (f : K ⟶ L) :
    ((F.mapKFlat hF).map f).hom = (F.mapHomologicalComplex (.up ℤ)).map f.hom := (rfl)

variable [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [∀ X Y Z : GradedObject ℤ D, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [BraidedCategory C] [BraidedCategory D]
  [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) F]

/-- The functor between K-flat complexes induced by a monoidal functor is monoidal, with the
comparisons of the functor on complexes. -/
instance mapKFlatMonoidal [F.Monoidal] : (F.mapKFlat hF).Monoidal :=
  ObjectProperty.monoidalLift ..

/-- The functor between K-flat complexes induced by a braided functor is braided. -/
instance mapKFlatBraided [F.Braided] : (F.mapKFlat hF).Braided :=
  ObjectProperty.braidedLift ..

/-- The unit comparison of `mapKFlat` is that of the functor on complexes. -/
@[simp]
lemma mapKFlat_ε_hom [F.Monoidal] :
    (LaxMonoidal.ε (F.mapKFlat hF)).hom = F.mapCochainUnitIso.hom :=
  ObjectProperty.lift_ι_comp_ε_hom ..

/-- The tensorator of `mapKFlat` is that of the functor on complexes. -/
@[simp]
lemma mapKFlat_μ_hom [F.Monoidal] (K L : KFlat C) :
    (LaxMonoidal.μ (F.mapKFlat hF) K L).hom = (F.mapCochainTensorIso K.obj L.obj).hom :=
  ObjectProperty.lift_ι_comp_μ_hom ..

end MapKFlat

variable [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D]
  (LF : DerivedCategory C ⥤ DerivedCategory D) {F : C ⥤ D} [F.Additive]
  (α : DerivedCategory.Q ⋙ LF ⟶ F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
  (hα : ∀ (P : CochainComplex C ℤ) [P.IsKFlat], IsIso (α.app P))
  (hF : ∀ (P : CochainComplex C ℤ) [P.IsKFlat],
    CochainComplex.IsKFlat ((F.mapHomologicalComplex (.up ℤ)).obj P))

/-- On K-flat complexes, `LF` is computed by applying `F` in each degree, if `α : LF K ⟶ F K` is
invertible there. -/
def leftDerivedKFlatIso :
    KFlat.toDerivedCategory C ⋙ LF ≅ F.mapKFlat hF ⋙ KFlat.toDerivedCategory D :=
  NatIso.ofComponents (fun K ↦ @asIso _ _ _ _ (α.app K.obj) (hα K.obj))
    fun f ↦ α.naturality f.hom

/-- The components of `leftDerivedKFlatIso` are those of `α`. -/
@[simp]
lemma leftDerivedKFlatIso_hom_app (K : KFlat C) :
    (LF.leftDerivedKFlatIso α hα hF).hom.app K = α.app K.obj := (rfl)

variable [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [∀ X Y Z : GradedObject ℤ D, GradedObject.HasGoodTensorTensor₂₃ X Y Z]

section Braided

variable [BraidedCategory C] [BraidedCategory D] [F.Braided]
  [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) F]
  [(KFlat.localizerMorphism C).IsLocalizedEquivalence]
  [(KFlat.localizerMorphism D).IsLocalizedEquivalence]

/-- **The left derived functor of a braided monoidal functor is braided monoidal.** Here
`α : LF K ⟶ F K` is invertible on K-flat complexes and `F` preserves them. The structure is the one
for which the identification of `LF` with `F` on K-flat complexes is monoidal
(`CategoryTheory.Functor.isMonoidal_leftDerivedKFlatIso_hom`). -/
@[implicit_reducible]
def leftDerivedBraided : LF.Braided :=
  letI : Localization.Lifting (KFlat.toDerivedCategory C) (KFlat.quasiIso C)
    (F.mapKFlat hF ⋙ KFlat.toDerivedCategory D) LF := ⟨LF.leftDerivedKFlatIso α hα hF⟩
  Localization.Monoidal.functorBraidedOfComp (KFlat.toDerivedCategory C) (KFlat.quasiIso C) LF
    (F.mapKFlat hF ⋙ KFlat.toDerivedCategory D)

/-- For the braided structure `leftDerivedBraided`, the identification of `LF` with `F` on K-flat
complexes is monoidal. -/
theorem isMonoidal_leftDerivedKFlatIso_hom :
    letI := LF.leftDerivedBraided α hα hF
    NatTrans.IsMonoidal (LF.leftDerivedKFlatIso α hα hF).hom :=
  letI : Localization.Lifting (KFlat.toDerivedCategory C) (KFlat.quasiIso C)
    (F.mapKFlat hF ⋙ KFlat.toDerivedCategory D) LF := ⟨LF.leftDerivedKFlatIso α hα hF⟩
  Localization.Monoidal.lifting_isMonoidal (KFlat.toDerivedCategory C) (KFlat.quasiIso C) LF
    (F.mapKFlat hF ⋙ KFlat.toDerivedCategory D)

/-- The unit comparison of `leftDerivedBraided` is the comparison `leftDerivedUnitIso` of the units
in degree `0`. -/
theorem leftDerivedBraided_ε :
    letI := LF.leftDerivedBraided α hα hF
    LaxMonoidal.ε LF = (LF.leftDerivedUnitIso α (hα _)).hom := by
  let := LF.leftDerivedBraided α hα hF
  have h := (LF.isMonoidal_leftDerivedKFlatIso_hom α hα hF).unit
  have := hα (𝟙_ (CochainComplex C ℤ))
  rw [← cancel_mono (α.app (𝟙_ (CochainComplex C ℤ))), leftDerivedUnitIso_hom_comp_app]
  rw [LaxMonoidal.comp_ε, LaxMonoidal.comp_ε, KFlat.toDerivedCategory_map,
    mapKFlat_ε_hom] at h
  rw [KFlat.toDerivedCategory_ε, KFlat.toDerivedCategory_ε] at h
  exact congr($((Category.comp_id _).symm.trans
    congr(LaxMonoidal.ε LF ≫ $((LF.map_id _).symm))) ≫ _).trans (h.trans (Category.id_comp _))

/-- On K-flat complexes `K` and `L`, the tensorator of `leftDerivedBraided` lies over the comparison
`F K ⊗ F L ≅ F (K ⊗ L)` of complexes. -/
@[reassoc]
theorem leftDerivedBraided_μ_comp (K L : KFlat C) :
    letI := LF.leftDerivedBraided α hα hF
    LaxMonoidal.μ LF ((KFlat.toDerivedCategory C).obj K) ((KFlat.toDerivedCategory C).obj L) ≫
        LF.map (LaxMonoidal.μ (KFlat.toDerivedCategory C) K L) ≫ α.app (K.obj ⊗ L.obj) =
      (α.app K.obj ⊗ₘ α.app L.obj) ≫
        LaxMonoidal.μ (KFlat.toDerivedCategory D) ((F.mapKFlat hF).obj K)
          ((F.mapKFlat hF).obj L) ≫
        DerivedCategory.Q.map (F.mapCochainTensorIso K.obj L.obj).hom := by
  let := LF.leftDerivedBraided α hα hF
  have h := (LF.isMonoidal_leftDerivedKFlatIso_hom α hα hF).tensor K L
  rw [LaxMonoidal.comp_μ, LaxMonoidal.comp_μ, KFlat.toDerivedCategory_map,
    mapKFlat_μ_hom, Category.assoc] at h
  exact h

end Braided

section Comparison

variable [BraidedCategory C] [BraidedCategory D] [F.Braided]
  [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) F]
  [(KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  [(KFlat.localizerMorphism D).IsLeftDerivabilityStructure]

/-- **The tensorator of the left derived functor is the comparison of derived tensor products.**
Under the identification `TauCeti.derivedTensorIsoCurriedTensor` of the derived tensor product with
the tensor product of the derived category, the tensorator of `leftDerivedBraided` is
`leftDerivedTensorComparison`. -/
@[reassoc]
theorem leftDerivedBraided_μ (X Y : DerivedCategory C) :
    letI := LF.leftDerivedBraided α hα hF
    ((TauCeti.derivedTensorIsoCurriedTensor D).hom.app (LF.obj X)).app (LF.obj Y) ≫
        LaxMonoidal.μ LF X Y =
      ((LF.leftDerivedTensorComparison α F.mapCochainTensorCurriedIso.hom hα).app X).app Y ≫
        LF.map (((TauCeti.derivedTensorIsoCurriedTensor C).hom.app X).app Y) := by
  let := LF.leftDerivedBraided α hα hF
  let W := whiskeringLeft₂ (C₁ := DerivedCategory C) (C₂ := DerivedCategory C)
    (D₁ := DerivedCategory D) (D₂ := DerivedCategory D) (DerivedCategory D)
  let τ₁ := ((W.obj LF).obj LF).map (TauCeti.derivedTensorIsoCurriedTensor D).hom ≫
    (Functor.curriedTensorPreIsoPost LF).hom
  let τ₂ := LF.leftDerivedTensorComparison α F.mapCochainTensorCurriedIso.hom hα ≫
    whiskerRight (TauCeti.derivedTensorIsoCurriedTensor C).hom ((whiskeringRight _ _ _).obj LF)
  suffices h : τ₁ = τ₂ from NatTrans.congr_app (NatTrans.congr_app h X) Y
  refine DerivedCategory.natTrans₂_ext_of_isKFlat fun P R _ _ ↦ ?_
  have := hα (P ⊗ R)
  let P' : KFlat C := ⟨P, (CochainComplex.kFlat_iff P).2 inferInstance⟩
  let R' : KFlat C := ⟨R, (CochainComplex.kFlat_iff R).2 inferInstance⟩
  have hC := TauCeti.derivedTensorIsoCurriedTensor_hom_app_app P' R'
  have hD := TauCeti.derivedTensorIsoCurriedTensor_hom_app_app
    ((F.mapKFlat hF).obj P') ((F.mapKFlat hF).obj R')
  have hμ := LF.leftDerivedBraided_μ_comp α hα hF P' R'
  have hf := LF.leftDerivedTensorComparison_fac_app_app α F.mapCochainTensorCurriedIso.hom hα P R
  have hm : Mono (LF.map (LaxMonoidal.μ (KFlat.toDerivedCategory C) P' R') ≫ α.app (P ⊗ R)) :=
    @mono_comp _ _ _ _ _ _ inferInstance _ (@IsIso.mono_of_iso _ _ _ _ _ (hα (P ⊗ R)))
  refine hm.right_cancellation _ _ ?_
  -- Both sides are the composite `LF P ⊗ᴸ LF R ⟶ F P ⊗ᴸ F R ⟶ F P ⊗ F R ⟶ F (P ⊗ R)`.
  trans ((TauCeti.derivedTensor D).map (α.app P)).app (LF.obj (DerivedCategory.Q.obj R)) ≫
    ((TauCeti.derivedTensor D).obj _).map (α.app R) ≫
    ((TauCeti.derivedTensorCounit D).app _).app _ ≫
    DerivedCategory.Q.map (F.mapCochainTensorIso P R).hom
  · refine (Category.assoc _ _ _).trans (congr(_ ≫ $hμ).trans ?_)
    refine (TauCeti.derivedTensorIsoCurriedTensor_hom_app_app_comp_tensorHom_assoc
      (α.app P) (α.app R) _).trans ?_
    refine congr(_ ≫ _ ≫ $hD ≫ _).trans ?_
    refine congr(_ ≫ _ ≫ $(Category.assoc _ _ _)).trans ?_
    exact congr(_ ≫ _ ≫ _ ≫ $(Functor.Monoidal.δ_μ_assoc (F := KFlat.toDerivedCategory D)
      ((F.mapKFlat hF).obj P') ((F.mapKFlat hF).obj R') _))
  · rw [mapCochainTensorCurriedIso_hom_app_app] at hf
    refine Eq.trans hf.symm ?_
    symm
    refine (Category.assoc _ _ _).trans ?_
    refine congr(_ ≫ $(?_))
    refine (LF.map_comp_assoc _ _ _).symm.trans ?_
    refine congr(LF.map $(?_) ≫ _)
    refine congr($hC ≫ _).trans ((Category.assoc _ _ _).trans ?_)
    exact congr(_ ≫ $(Functor.Monoidal.δ_μ (F := KFlat.toDerivedCategory C) P' R')).trans
      (Category.comp_id _)

end Comparison

omit [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ X Y Z] in
variable (C) in
/-- Every object of the derived category is the image of a K-flat complex, if K-flat complexes have
the same localization as all complexes. -/
private lemma retractClosure_essImage_toDerivedCategory
    [(KFlat.localizerMorphism C).IsLocalizedEquivalence] :
    (KFlat.toDerivedCategory C).essImage.retractClosure = ⊤ := by
  have := Localization.essSurj (KFlat.toDerivedCategory C) (KFlat.quasiIso C)
  exact top_le_iff.1 fun Y _ ↦
    ObjectProperty.le_retractClosure _ _ (EssSurj.mem_essImage _ Y)

variable [BraidedCategory C] [(KFlat.localizerMorphism C).IsLocalizedEquivalence]

section Id

variable (LI : DerivedCategory C ⥤ DerivedCategory C) {I : C ⥤ C} [I.Additive] [I.Braided]
  [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) I]
  (α : DerivedCategory.Q ⋙ LI ⟶ I.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
  (hα : ∀ (P : CochainComplex C ℤ) [P.IsKFlat], IsIso (α.app P))
  (hI : ∀ (P : CochainComplex C ℤ) [P.IsKFlat],
    CochainComplex.IsKFlat ((I.mapHomologicalComplex (.up ℤ)).obj P))

/-- Let `e : I ⟶ 𝟭 C` be a monoidal natural transformation, for instance an identification of `I`
with the identity. A natural transformation `LI ⟶ 𝟭` which lies over `e` on K-flat complexes is
monoidal, for the braided structure `leftDerivedBraided` on `LI`. -/
theorem isMonoidal_leftDerivedBraided_toId (e : I ⟶ 𝟭 C) [NatTrans.IsMonoidal e] (τ : LI ⟶ 𝟭 _)
    (hτ : ∀ (P : CochainComplex C ℤ) [P.IsKFlat], τ.app (DerivedCategory.Q.obj P) =
      α.app P ≫ DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex e (.up ℤ)).app P ≫
        (mapHomologicalComplexIdIso C (.up ℤ)).hom.app P)) :
    letI := LI.leftDerivedBraided α hα hI
    NatTrans.IsMonoidal τ := by
  let := LI.leftDerivedBraided α hα hI
  have : NatTrans.IsMonoidal (LI.leftDerivedKFlatIso α hα hI).hom :=
    LI.isMonoidal_leftDerivedKFlatIso_hom α hα hI
  let c : I.mapKFlat hI ⟶ 𝟭 (KFlat C) :=
    { app K := ObjectProperty.homMk ((NatTrans.mapHomologicalComplex e (.up ℤ)).app K.obj ≫
        (mapHomologicalComplexIdIso C (.up ℤ)).hom.app K.obj)
      naturality _ _ f := ObjectProperty.hom_ext _ ((NatTrans.mapHomologicalComplex e (.up ℤ) ≫
        (mapHomologicalComplexIdIso C (.up ℤ)).hom).naturality f.hom) }
  have : NatTrans.IsMonoidal c :=
    let e' := NatTrans.mapHomologicalComplex e (.up ℤ) ≫ (mapHomologicalComplexIdIso C (.up ℤ)).hom
    { unit := ObjectProperty.hom_ext _ <| by
        have h := NatTrans.IsMonoidal.unit (τ := e')
        rw [mapHomologicalComplex_ε] at h
        rw [ObjectProperty.FullSubcategory.comp_hom, mapKFlat_ε_hom]
        exact h
      tensor K L := ObjectProperty.hom_ext _ <| by
        have h := NatTrans.IsMonoidal.tensor (τ := e') K.obj L.obj
        rw [mapHomologicalComplex_μ] at h
        rw [ObjectProperty.FullSubcategory.comp_hom, mapKFlat_μ_hom]
        exact h }
  exact NatTrans.isMonoidal_of_app_eq (retractClosure_essImage_toDerivedCategory C)
    (LI.leftDerivedKFlatIso α hα hI).hom c τ fun K ↦ hτ K.obj

end Id

section Comp

variable [BraidedCategory D] [(KFlat.localizerMorphism D).IsLocalizedEquivalence]
  {E : Type*} [Category* E] [Abelian E] [MonoidalCategory E] [MonoidalPreadditive E]
  [∀ X Y : GradedObject ℤ E, GradedObject.HasTensor X Y]
  [∀ X Y Z : GradedObject ℤ E, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [HasDerivedCategory.{w₃} E] [BraidedCategory E]
  [(KFlat.localizerMorphism E).IsLocalizedEquivalence]
  [F.Braided] [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) F]
  (LG : DerivedCategory D ⥤ DerivedCategory E) {G : D ⥤ E} [G.Additive] [G.Braided]
  [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) G]
  (β : DerivedCategory.Q ⋙ LG ⟶ G.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
  (hβ : ∀ (P : CochainComplex D ℤ) [P.IsKFlat], IsIso (β.app P))
  (hG : ∀ (P : CochainComplex D ℤ) [P.IsKFlat],
    CochainComplex.IsKFlat ((G.mapHomologicalComplex (.up ℤ)).obj P))
  (LH : DerivedCategory C ⥤ DerivedCategory E) {H : C ⥤ E} [H.Additive] [H.Braided]
  [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) H]
  (γ : DerivedCategory.Q ⋙ LH ⟶ H.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
  (hγ : ∀ (P : CochainComplex C ℤ) [P.IsKFlat], IsIso (γ.app P))
  (hH : ∀ (P : CochainComplex C ℤ) [P.IsKFlat],
    CochainComplex.IsKFlat ((H.mapHomologicalComplex (.up ℤ)).obj P))

/-- **Left derived functors of braided functors compose monoidally.** Let `e : F ⋙ G ≅ H` be a
monoidal isomorphism of braided functors, with `LF`, `LG` and `LH` as in `leftDerivedBraided`. A
natural transformation `LH ⟶ LF ⋙ LG` which lies over `e` on K-flat complexes is monoidal. -/
theorem isMonoidal_leftDerivedBraided_comp (e : F ⋙ G ≅ H) [NatTrans.IsMonoidal e.hom]
    (τ : LH ⟶ LF ⋙ LG)
    (hτ : ∀ (P : CochainComplex C ℤ) [P.IsKFlat], τ.app (DerivedCategory.Q.obj P) ≫
        LG.map (α.app P) ≫ β.app ((F.mapHomologicalComplex (.up ℤ)).obj P) =
      γ.app P ≫ DerivedCategory.Q.map ((mapHomologicalComplexCompIso e (.up ℤ)).inv.app P)) :
    letI := LF.leftDerivedBraided α hα hF
    letI := LG.leftDerivedBraided β hβ hG
    letI := LH.leftDerivedBraided γ hγ hH
    NatTrans.IsMonoidal τ := by
  let := LF.leftDerivedBraided α hα hF
  let := LG.leftDerivedBraided β hβ hG
  let := LH.leftDerivedBraided γ hγ hH
  have : NatTrans.IsMonoidal (LF.leftDerivedKFlatIso α hα hF).hom :=
    LF.isMonoidal_leftDerivedKFlatIso_hom α hα hF
  have : NatTrans.IsMonoidal (LG.leftDerivedKFlatIso β hβ hG).hom :=
    LG.isMonoidal_leftDerivedKFlatIso_hom β hβ hG
  have : NatTrans.IsMonoidal (LH.leftDerivedKFlatIso γ hγ hH).hom :=
    LH.isMonoidal_leftDerivedKFlatIso_hom γ hγ hH
  let e' := mapHomologicalComplexCompIso e (.up ℤ)
  let c : H.mapKFlat hH ⟶ F.mapKFlat hF ⋙ G.mapKFlat hG :=
    { app K := ObjectProperty.homMk (e'.inv.app K.obj)
      naturality _ _ f := ObjectProperty.hom_ext _ (e'.inv.naturality f.hom) }
  have : NatTrans.IsMonoidal c :=
    { unit := ObjectProperty.hom_ext _ <| by
        have h := NatTrans.IsMonoidal.unit (τ := e'.inv)
        rw [mapHomologicalComplex_ε, LaxMonoidal.comp_ε, mapHomologicalComplex_ε,
          mapHomologicalComplex_ε] at h
        rw [LaxMonoidal.comp_ε, ObjectProperty.FullSubcategory.comp_hom, mapKFlat_ε_hom,
          ObjectProperty.FullSubcategory.comp_hom, mapKFlat_ε_hom, mapKFlat_map_hom, mapKFlat_ε_hom]
        exact h
      tensor K L := ObjectProperty.hom_ext _ <| by
        have h := NatTrans.IsMonoidal.tensor (τ := e'.inv) K.obj L.obj
        rw [mapHomologicalComplex_μ, LaxMonoidal.comp_μ, mapHomologicalComplex_μ,
          mapHomologicalComplex_μ] at h
        rw [LaxMonoidal.comp_μ, ObjectProperty.FullSubcategory.comp_hom, mapKFlat_μ_hom,
          ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
          mapKFlat_μ_hom, mapKFlat_map_hom, mapKFlat_μ_hom]
        exact h }
  exact NatTrans.isMonoidal_of_app_comp_eq (retractClosure_essImage_toDerivedCategory C)
    (LF.leftDerivedKFlatIso α hα hF) (LG.leftDerivedKFlatIso β hβ hG)
    (LH.leftDerivedKFlatIso γ hγ hH).hom c τ fun K ↦ hτ K.obj

end Comp

end CategoryTheory.Functor
