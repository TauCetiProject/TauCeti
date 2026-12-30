/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Mathlib.CategoryTheory.Shift.ShiftedHom
public import Mathlib.CategoryTheory.Triangulated.TStructure.TExact
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms
import TauCeti.Algebra.Homology.DerivedCategory.TStructure

/-!
# Homology of the functor induced by an exact functor on derived categories

An exact functor `F : C₁ ⥤ C₂` between abelian categories induces a functor
`F.mapDerivedCategory : D(C₁) ⥤ D(C₂)`. Taking homology commutes with it: the homology in degree
`n` of `F.mapDerivedCategory.obj K` is `F` applied to the homology of `K`
(`CategoryTheory.Functor.mapDerivedCategoryCompHomologyFunctorIso`). This is the derived-category
form of `CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso`; it shows for instance
that derived restriction of module sheaves to an open subscheme preserves quasi-coherence of
homology sheaves. In particular `F.mapDerivedCategory.obj K` is zero exactly when `F` kills every
cohomology object of `K` (`CategoryTheory.Functor.isZero_mapDerivedCategory_obj_iff`), and for an
object `X` of `C₁` placed in one degree it is zero exactly when `F.obj X` is
(`CategoryTheory.Functor.isZero_mapDerivedCategory_singleFunctor_obj_iff`).

The derived essential image of a single object placed in degree `n` is detected by
membership of that object in the essential image of `F`. The same test applies to a
degreewise truncation via its cohomology object. These are the single-degree steps for
the pullbacks in Scholze, *Étale cohomology of diamonds*, Proposition 14.16.

Consequently `F.mapDerivedCategory` is `t`-exact for the canonical `t`-structures
`DerivedCategory.TStructure.t` (`CategoryTheory.Functor.tExact_mapDerivedCategory`): it sends
complexes with homology concentrated in degrees `≤ n` (or `≥ n`) to such complexes. When `F` is
moreover faithful, so that it reflects zero objects, the converse holds as well
(`CategoryTheory.Functor.isLE_mapDerivedCategory_obj_iff`,
`CategoryTheory.Functor.isGE_mapDerivedCategory_obj_iff`).

A natural transformation `τ : F ⟶ G` of exact functors induces Mathlib's
`CategoryTheory.NatTrans.mapDerivedCategory`. On homology it is `τ` applied to the homology
(`CategoryTheory.NatTrans.homologyFunctor_map_mapDerivedCategory_app`). So its component at `K` is
an isomorphism exactly when `τ` is an isomorphism at every homology object of `K`
(`CategoryTheory.NatTrans.isIso_mapDerivedCategory_app_iff`).

The induced functor restricts to the bounded below derived categories because it is
`t`-exact (`CategoryTheory.Functor.mapDerivedCategoryPlus`). Its inclusion into the original
derived category commutes with the original derived functor, and it is induced by the map of
the bounded below homotopy categories after localization. Taking homology commutes with it as well
(`CategoryTheory.Functor.mapDerivedCategoryPlusCompHomologyFunctorIso`).

If a family of exact functors between abelian categories jointly reflects isomorphisms,
the induced functors on unbounded derived categories do too
(`CategoryTheory.JointlyReflectIsomorphisms.mapDerivedCategory`).

## References

* Peter Scholze, Étale cohomology of diamonds, Proposition 17.3, p. 97, for the hyperdescent
  application of joint reflection.
* The Stacks Project, Tag 0DC7, for unbounded cohomological descent.
* Mathlib, `JointlyReflectIsomorphisms.isIso_iff` and `DerivedCategory.isIso_iff`.

The bounded below construction is adapted from Paul-Lez/HodgeConjecture, PR 184, commit
8e2c6e031559b77a70734c30de60f6df95fc7eba,
`HodgeConjecture/Mathlib/Algebra/Homology/DerivedCategory/ExactFunctorPlus.lean`.
-/

public section

open CategoryTheory Limits DerivedCategory

universe w₁ w₂

variable {C₁ : Type*} [Category* C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type*} [Category* C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]

namespace CategoryTheory.Functor

variable (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- An exact functor induces an additive map on morphisms into a shifted complex in the
derived category. The target uses the canonical identification with the image complex. -/
noncomputable def mapDerivedHom (Z : DerivedCategory C₁) (K : CochainComplex C₁ ℤ) (n : ℤ) :
    ShiftedHom Z (Q.obj K) n →+
      ShiftedHom (F.mapDerivedCategory.obj Z) (Q.obj ((F.mapHomologicalComplex _).obj K)) n where
  toFun x := (ShiftedHom.map x F.mapDerivedCategory) ≫
    (F.mapDerivedCategoryFactors.hom.app K)⟦n⟧'
  map_zero' := by simp
  map_add' x y := by simp [Preadditive.add_comp]

/-- The image of a derived morphism is obtained by shifting the localization comparison. -/
lemma mapDerivedHom_apply (Z : DerivedCategory C₁) (K : CochainComplex C₁ ℤ) (n : ℤ)
    (x : ShiftedHom Z (Q.obj K) n) :
    mapDerivedHom F Z K n x = (ShiftedHom.map x F.mapDerivedCategory) ≫
      (F.mapDerivedCategoryFactors.hom.app K)⟦n⟧' := by
  rw [mapDerivedHom]
  rfl

/-- The induced map on derived morphisms commutes with precomposition. -/
lemma mapDerivedHom_comp {W Z : DerivedCategory C₁} (g : W ⟶ Z)
    (K : CochainComplex C₁ ℤ) (n : ℤ) (x : ShiftedHom Z (Q.obj K) n) :
    mapDerivedHom F W K n (g ≫ x) = F.mapDerivedCategory.map g ≫ mapDerivedHom F Z K n x := by
  simp [mapDerivedHom_apply, ShiftedHom.map, Category.assoc]

/-- The induced map on derived morphisms commutes with postcomposition by a shifted map of
complexes. -/
lemma mapDerivedHom_comp_shift_map {Z : DerivedCategory C₁} {K L : CochainComplex C₁ ℤ}
    (n : ℤ) (x : ShiftedHom Z (Q.obj K) n) (f : K ⟶ L) :
    mapDerivedHom F Z L n (x ≫ (Q.map f)⟦n⟧') =
      mapDerivedHom F Z K n x ≫ (Q.map ((F.mapHomologicalComplex _).map f))⟦n⟧' := by
  have h : (F.mapDerivedCategory.map (Q.map f))⟦n⟧' ≫
      (F.mapDerivedCategoryFactors.hom.app L)⟦n⟧' =
      (F.mapDerivedCategoryFactors.hom.app K)⟦n⟧' ≫
      (Q.map ((F.mapHomologicalComplex _).map f))⟦n⟧' := by
    rw [← Functor.map_comp, F.mapDerivedCategoryFactors_hom_naturality, Functor.map_comp]
  simp only [mapDerivedHom_apply, ShiftedHom.map, Functor.map_comp, Category.assoc,
    Functor.commShiftIso_hom_naturality_assoc, h]

/-- Faithfulness of the induced derived functor implies injectivity on these morphisms. -/
lemma mapDerivedHom_injective [F.mapDerivedCategory.Faithful] (Z : DerivedCategory C₁)
    (K : CochainComplex C₁ ℤ) (n : ℤ) : Function.Injective (mapDerivedHom F Z K n) := by
  intro x y h
  apply F.mapDerivedCategory.map_injective
  apply (cancel_mono ((F.mapDerivedCategory.commShiftIso n).hom.app (Q.obj K) ≫
    (F.mapDerivedCategoryFactors.hom.app K)⟦n⟧')).1
  simpa only [mapDerivedHom_apply, ShiftedHom.map, Category.assoc] using h

/-- The homology of the functor induced by an exact functor `F` on derived categories is `F`
applied to homology. -/
noncomputable def mapDerivedCategoryCompHomologyFunctorIso (n : ℤ) :
    F.mapDerivedCategory ⋙ homologyFunctor C₂ n ≅ homologyFunctor C₁ n ⋙ F :=
  Localization.liftNatIso Q (HomologicalComplex.quasiIso C₁ (.up ℤ))
    (Q ⋙ F.mapDerivedCategory ⋙ homologyFunctor C₂ n) (Q ⋙ homologyFunctor C₁ n ⋙ F) _ _
    ((associator _ _ _).symm ≪≫ isoWhiskerRight F.mapDerivedCategoryFactors _ ≪≫
      associator _ _ _ ≪≫ isoWhiskerLeft _ (homologyFunctorFactors C₂ n) ≪≫
      F.mapHomologicalComplexCompHomologyFunctorIso _ n ≪≫
      isoWhiskerRight (homologyFunctorFactors C₁ n).symm F ≪≫ associator _ _ _)

/-- On a complex, `mapDerivedCategoryCompHomologyFunctorIso` is the comparison of homology of
complexes `CategoryTheory.ShortComplex.mapHomologyIso`, up to the identifications of homology in
the derived category with homology of complexes. -/
@[simp]
lemma mapDerivedCategoryCompHomologyFunctorIso_hom_app_Q_obj (n : ℤ) (K : CochainComplex C₁ ℤ) :
    (F.mapDerivedCategoryCompHomologyFunctorIso n).hom.app (Q.obj K) =
      (homologyFunctor C₂ n).map (F.mapDerivedCategoryFactors.hom.app K) ≫
        (homologyFunctorFactors C₂ n).hom.app _ ≫ ((K.sc n).mapHomologyIso F).hom ≫
          F.map ((homologyFunctorFactors C₁ n).inv.app K) := by
  simp [mapDerivedCategoryCompHomologyFunctorIso, Localization.liftNatTrans_app]

/-- The homology of `F.mapDerivedCategory.obj K` vanishes in every degree where that of `K`
does. -/
lemma isZero_homologyFunctor_obj_mapDerivedCategory_obj {K : DerivedCategory C₁} {i : ℤ}
    (h : IsZero ((homologyFunctor C₁ i).obj K)) :
    IsZero ((homologyFunctor C₂ i).obj (F.mapDerivedCategory.obj K)) :=
  (F.map_isZero h).of_iso ((F.mapDerivedCategoryCompHomologyFunctorIso i).app K)

/-- `F.mapDerivedCategory.obj K` is zero exactly when `F` kills every cohomology object of `K`. -/
lemma isZero_mapDerivedCategory_obj_iff (K : DerivedCategory C₁) :
    IsZero (F.mapDerivedCategory.obj K) ↔ ∀ n : ℤ, IsZero (F.obj ((homologyFunctor C₁ n).obj K)) :=
  (isZero_iff_forall_isZero_homologyFunctor_obj _).trans
    (forall_congr' fun n ↦ ((F.mapDerivedCategoryCompHomologyFunctorIso n).app K).isZero_iff)

/-- The image under `F.mapDerivedCategory` of an object `X` of `C₁` placed in degree `n` is zero
exactly when `F.obj X` is. -/
lemma isZero_mapDerivedCategory_singleFunctor_obj_iff (X : C₁) (n : ℤ) :
    IsZero (F.mapDerivedCategory.obj ((singleFunctor C₁ n).obj X)) ↔ IsZero (F.obj X) :=
  ((F.mapDerivedCategorySingleFunctor n).app X).isZero_iff.trans
    ⟨IsZero.of_full_of_faithful_of_isZero (singleFunctor C₂ n) _, (singleFunctor C₂ n).map_isZero⟩

/-- Every cohomology object of a complex in the derived essential image lies in the
essential image of the original functor. -/
theorem homology_mem_essImage_of_mem_mapDerivedCategory_essImage
    {X : DerivedCategory C₂} (h : F.mapDerivedCategory.essImage X) (n : ℤ) :
    F.essImage ((homologyFunctor C₂ n).obj X) := by
  obtain ⟨Y, ⟨e⟩⟩ := h
  exact ⟨(homologyFunctor C₁ n).obj Y,
    ⟨((F.mapDerivedCategoryCompHomologyFunctorIso n).app Y).symm ≪≫
      (homologyFunctor C₂ n).mapIso e⟩⟩

/-- A complex concentrated in a single degree belongs to the derived essential image
exactly when its coefficient object belongs to the original essential image. -/
@[simp]
theorem singleFunctor_mem_mapDerivedCategory_essImage_iff (A : C₂) (n : ℤ) :
    F.mapDerivedCategory.essImage ((singleFunctor C₂ n).obj A) ↔ F.essImage A := by
  constructor
  · intro h
    exact Functor.essImage.ofIso ((singleFunctorCompHomologyFunctorIso C₂ n).app A)
      (F.homology_mem_essImage_of_mem_mapDerivedCategory_essImage h n)
  · rintro ⟨B, ⟨e⟩⟩
    exact ⟨(singleFunctor C₁ n).obj B,
      ⟨(F.mapDerivedCategorySingleFunctor n).app B ≪≫ (singleFunctor C₂ n).mapIso e⟩⟩

/-- For the canonical t-structure, membership of the degree `n` truncation in the
derived essential image is tested by the degree `n` cohomology object placed in degree zero. -/
theorem truncGETruncLT_mem_mapDerivedCategory_essImage_iff (X : DerivedCategory C₂) (n : ℤ) :
    F.mapDerivedCategory.essImage
      ((TStructure.t.truncGE n).obj ((TStructure.t.truncLT (n + 1)).obj X)) ↔
      F.mapDerivedCategory.essImage ((singleFunctor C₂ 0).obj ((homologyFunctor C₂ n).obj X)) := by
  rw [F.mapDerivedCategory.essImage.prop_iff_of_iso (truncGETruncLTIsoSingleFunctor X n),
    F.singleFunctor_mem_mapDerivedCategory_essImage_iff,
    F.singleFunctor_mem_mapDerivedCategory_essImage_iff]

/-- The functor induced by an exact functor on derived categories is `t`-exact for the canonical
`t`-structures: it preserves the complexes whose homology vanishes in degrees `> n`, and those
whose homology vanishes in degrees `< n`. -/
instance tExact_mapDerivedCategory : F.mapDerivedCategory.TExact TStructure.t TStructure.t where
  rightTExact := .mk _ _ _ fun K _ ↦ (isLE_iff _ _).2 fun _ hi ↦
    F.isZero_homologyFunctor_obj_mapDerivedCategory_obj (K.isZero_of_isLE 0 _ hi)
  leftTExact := .mk _ _ _ fun K _ ↦ (isGE_iff _ _).2 fun _ hi ↦
    F.isZero_homologyFunctor_obj_mapDerivedCategory_obj (K.isZero_of_isGE 0 _ hi)

/-- An exact functor induces a functor between bounded below derived categories. -/
noncomputable abbrev mapDerivedCategoryPlus : DerivedCategory.Plus C₁ ⥤ DerivedCategory.Plus C₂ :=
  (DerivedCategory.TStructure.t (C := C₂)).plus.lift
    (DerivedCategory.Plus.ι ⋙ F.mapDerivedCategory) (by
      intro K
      obtain ⟨n, hK⟩ := K.property
      have : (DerivedCategory.Plus.ι.obj K).IsGE n := hK
      exact ⟨n, F.mapDerivedCategory.isGE_obj DerivedCategory.TStructure.t
        DerivedCategory.TStructure.t _ n⟩)

/-- After inclusion, the bounded below functor agrees with the original derived functor. -/
noncomputable def mapDerivedCategoryPlusCompι :
    F.mapDerivedCategoryPlus ⋙ DerivedCategory.Plus.ι ≅
      DerivedCategory.Plus.ι ⋙ F.mapDerivedCategory :=
  (DerivedCategory.TStructure.t (C := C₂)).plus.liftCompιIso _ _

/-- The inclusion comparison has identity forward components. -/
@[simp]
lemma mapDerivedCategoryPlusCompι_hom_app (K : DerivedCategory.Plus C₁) :
    F.mapDerivedCategoryPlusCompι.hom.app K = 𝟙 _ := by
  simp [mapDerivedCategoryPlusCompι, ObjectProperty.liftCompιIso]

/-- The inclusion comparison has identity inverse components. -/
@[simp]
lemma mapDerivedCategoryPlusCompι_inv_app (K : DerivedCategory.Plus C₁) :
    F.mapDerivedCategoryPlusCompι.inv.app K = 𝟙 _ := by
  simp [mapDerivedCategoryPlusCompι, ObjectProperty.liftCompιIso]

/-- The functor induced by an exact functor on bounded below derived categories
agrees with the map of bounded below homotopy categories after localization. -/
noncomputable def mapDerivedCategoryPlusFactorsh :
    DerivedCategory.Plus.Qh ⋙ F.mapDerivedCategoryPlus ≅
      F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh :=
  -- liftCompιIso, QhCompιIsoιCompQh and mapHomotopyCategoryPlusCompι are Iso.refl _,
  -- so the whiskered comparison has the required type definitionally.
  ((DerivedCategory.TStructure.t (C := C₂)).plus.fullyFaithfulι.whiskeringRight _).preimageIso
    (isoWhiskerLeft (HomotopyCategory.Plus.ι C₁) F.mapDerivedCategoryFactorsh)

/-- Inclusion sends the localization comparison to its unbounded counterpart. -/
lemma whiskerRight_mapDerivedCategoryPlusFactorsh_hom :
    whiskerRight F.mapDerivedCategoryPlusFactorsh.hom DerivedCategory.Plus.ι =
      whiskerLeft (HomotopyCategory.Plus.ι C₁) F.mapDerivedCategoryFactorsh.hom := by
  unfold mapDerivedCategoryPlusFactorsh
  rw [← Functor.whiskeringRight_obj_map, Functor.FullyFaithful.preimageIso,
    Functor.FullyFaithful.map_preimage]
  rfl

/-- Inclusion sends the inverse localization comparison to its unbounded counterpart. -/
lemma whiskerRight_mapDerivedCategoryPlusFactorsh_inv :
    whiskerRight F.mapDerivedCategoryPlusFactorsh.inv DerivedCategory.Plus.ι =
      whiskerLeft (HomotopyCategory.Plus.ι C₁) F.mapDerivedCategoryFactorsh.inv := by
  unfold mapDerivedCategoryPlusFactorsh
  rw [← Functor.whiskeringRight_obj_map, Functor.FullyFaithful.preimageIso,
    Functor.FullyFaithful.map_preimage]
  rfl

/-- The underlying hom component is the unbounded localization comparison. -/
@[simp]
lemma mapDerivedCategoryPlusFactorsh_hom_app_hom (K : HomotopyCategory.Plus C₁) :
    (F.mapDerivedCategoryPlusFactorsh.hom.app K).hom =
      F.mapDerivedCategoryFactorsh.hom.app ((HomotopyCategory.Plus.ι C₁).obj K) :=
  NatTrans.congr_app F.whiskerRight_mapDerivedCategoryPlusFactorsh_hom K

/-- The underlying inverse component is the inverse unbounded localization comparison. -/
@[simp]
lemma mapDerivedCategoryPlusFactorsh_inv_app_hom (K : HomotopyCategory.Plus C₁) :
    (F.mapDerivedCategoryPlusFactorsh.inv.app K).hom =
      F.mapDerivedCategoryFactorsh.inv.app ((HomotopyCategory.Plus.ι C₁).obj K) :=
  NatTrans.congr_app F.whiskerRight_mapDerivedCategoryPlusFactorsh_inv K

/-- An exact functor induces an additive functor on bounded below derived categories. -/
instance : F.mapDerivedCategoryPlus.Additive := by
  unfold mapDerivedCategoryPlus
  infer_instance

/-- The homology of the functor induced by an exact functor `F` on bounded below derived
categories is `F` applied to homology. -/
noncomputable def mapDerivedCategoryPlusCompHomologyFunctorIso (n : ℤ) :
    F.mapDerivedCategoryPlus ⋙ DerivedCategory.Plus.homologyFunctor C₂ n ≅
      DerivedCategory.Plus.homologyFunctor C₁ n ⋙ F :=
  (associator _ _ _).symm ≪≫ isoWhiskerRight F.mapDerivedCategoryPlusCompι _ ≪≫
    associator _ _ _ ≪≫ isoWhiskerLeft _ (F.mapDerivedCategoryCompHomologyFunctorIso n) ≪≫
    (associator _ _ _).symm

/-- The bounded below homology comparison is the unbounded one at the underlying object. -/
@[simp]
lemma mapDerivedCategoryPlusCompHomologyFunctorIso_hom_app (n : ℤ)
    (K : DerivedCategory.Plus C₁) :
    (F.mapDerivedCategoryPlusCompHomologyFunctorIso n).hom.app K =
      (F.mapDerivedCategoryCompHomologyFunctorIso n).hom.app (DerivedCategory.Plus.ι.obj K) := by
  simp [mapDerivedCategoryPlusCompHomologyFunctorIso, DerivedCategory.Plus.homologyFunctor]

/-- The inverse bounded below homology comparison is the unbounded one at the underlying
object. -/
@[simp]
lemma mapDerivedCategoryPlusCompHomologyFunctorIso_inv_app (n : ℤ)
    (K : DerivedCategory.Plus C₁) :
    (F.mapDerivedCategoryPlusCompHomologyFunctorIso n).inv.app K =
      (F.mapDerivedCategoryCompHomologyFunctorIso n).inv.app (DerivedCategory.Plus.ι.obj K) := by
  simp [mapDerivedCategoryPlusCompHomologyFunctorIso, DerivedCategory.Plus.homologyFunctor]

/-- The homology of `F.mapDerivedCategory.obj K` vanishes exactly where that of `K` does, for a
faithful exact functor `F`. -/
@[simp]
lemma isZero_homologyFunctor_obj_mapDerivedCategory_obj_iff [F.Faithful]
    (K : DerivedCategory C₁) (i : ℤ) :
    IsZero ((homologyFunctor C₂ i).obj (F.mapDerivedCategory.obj K)) ↔
      IsZero ((homologyFunctor C₁ i).obj K) := by
  refine ⟨fun h ↦ ?_, F.isZero_homologyFunctor_obj_mapDerivedCategory_obj⟩
  replace h := h.of_iso ((F.mapDerivedCategoryCompHomologyFunctorIso i).app K).symm
  exact F.isZero_of_isZero_obj h

/-- A faithful exact functor `F` preserves and reflects complexes whose homology vanishes in
degrees `> n`: `F.mapDerivedCategory.obj K` is `≤ n` for the canonical `t`-structure if and only if
`K` is. -/
@[simp]
lemma isLE_mapDerivedCategory_obj_iff [F.Faithful] (K : DerivedCategory C₁) (n : ℤ) :
    (F.mapDerivedCategory.obj K).IsLE n ↔ K.IsLE n := by
  simp only [isLE_iff, isZero_homologyFunctor_obj_mapDerivedCategory_obj_iff]

/-- A faithful exact functor `F` preserves and reflects complexes whose homology vanishes in
degrees `< n`: `F.mapDerivedCategory.obj K` is `≥ n` for the canonical `t`-structure if and only if
`K` is. -/
@[simp]
lemma isGE_mapDerivedCategory_obj_iff [F.Faithful] (K : DerivedCategory C₁) (n : ℤ) :
    (F.mapDerivedCategory.obj K).IsGE n ↔ K.IsGE n := by
  simp only [isGE_iff, isZero_homologyFunctor_obj_mapDerivedCategory_obj_iff]

end CategoryTheory.Functor

namespace CategoryTheory.NatTrans

variable {F G : C₁ ⥤ C₂} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- The comparison `CategoryTheory.Functor.mapDerivedCategoryCompHomologyFunctorIso` is natural in
the exact functor: on homology, the transformation of derived functors induced by `τ : F ⟶ G` is
`τ` applied to the homology. -/
@[reassoc]
lemma homologyFunctor_map_mapDerivedCategory_app (τ : F ⟶ G) (K : DerivedCategory C₁) (n : ℤ) :
    (homologyFunctor C₂ n).map ((NatTrans.mapDerivedCategory τ).app K) ≫
        (G.mapDerivedCategoryCompHomologyFunctorIso n).hom.app K =
      (F.mapDerivedCategoryCompHomologyFunctorIso n).hom.app K ≫
        τ.app ((homologyFunctor C₁ n).obj K) := by
  suffices h : Functor.whiskerRight (NatTrans.mapDerivedCategory τ) (homologyFunctor C₂ n) ≫
      (G.mapDerivedCategoryCompHomologyFunctorIso n).hom =
        (F.mapDerivedCategoryCompHomologyFunctorIso n).hom ≫
          Functor.whiskerLeft (homologyFunctor C₁ n) τ from NatTrans.congr_app h K
  refine Localization.natTrans_ext Q (HomologicalComplex.quasiIso C₁ (.up ℤ)) fun L ↦ ?_
  have hτ : HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app L) n ≫
      ((L.sc n).mapHomologyIso G).hom = ((L.sc n).mapHomologyIso F).hom ≫ τ.app (L.homology n) :=
    (Iso.inv_comp_eq _).mp (NatTrans.app_homology τ (L.sc n)).symm
  -- The homology functor on `Q.obj L` is only definitionally the source of the comparison `inv`.
  have hn : τ.app (L.homology n) ≫ G.map ((homologyFunctorFactors C₁ n).inv.app L) =
      F.map ((homologyFunctorFactors C₁ n).inv.app L) ≫
        τ.app ((homologyFunctor C₁ n).obj (Q.obj L)) := (τ.naturality _).symm
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.mapDerivedCategoryCompHomologyFunctorIso_hom_app_Q_obj, mapDerivedCategory_app_Q_obj,
    Functor.map_comp, Category.assoc]
  rw [Iso.inv_hom_id_app_map_assoc, homologyFunctorFactors_hom_naturality_assoc, reassoc_of% hτ, hn]

/-- The transformation of derived functors induced by `τ : F ⟶ G` is an isomorphism at `K` exactly
when `τ` is an isomorphism at every homology object of `K`. -/
lemma isIso_mapDerivedCategory_app_iff (τ : F ⟶ G) (K : DerivedCategory C₁) :
    IsIso ((NatTrans.mapDerivedCategory τ).app K) ↔
      ∀ n : ℤ, IsIso (τ.app ((homologyFunctor C₁ n).obj K)) := by
  rw [DerivedCategory.isIso_iff]
  refine forall_congr' fun n ↦ ?_
  rw [← isIso_comp_right_iff _ ((G.mapDerivedCategoryCompHomologyFunctorIso n).hom.app K),
    homologyFunctor_map_mapDerivedCategory_app, isIso_comp_left_iff]

/-- The transformation of derived functors induced by `τ : F ⟶ G` is an isomorphism at the object
represented by a complex `L` exactly when the map of complexes `F(L) ⟶ G(L)` given by `τ` in each
degree is a quasi-isomorphism. -/
lemma isIso_mapDerivedCategory_app_Q_obj_iff (τ : F ⟶ G) (L : CochainComplex C₁ ℤ) :
    IsIso ((NatTrans.mapDerivedCategory τ).app (Q.obj L)) ↔
      QuasiIso ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app L) := by
  rw [mapDerivedCategory_app_Q_obj, isIso_comp_left_iff, isIso_comp_right_iff,
    isIso_Q_map_iff_quasiIso]

end CategoryTheory.NatTrans

namespace CategoryTheory.JointlyReflectIsomorphisms

variable {I : Type*} {D : I → Type*} [∀ i, Category* (D i)] [∀ i, Abelian (D i)]
  [∀ i, HasDerivedCategory.{w₂} (D i)] {F : ∀ i, C₁ ⥤ D i}
  [∀ i, (F i).Additive] [∀ i, PreservesFiniteLimits (F i)] [∀ i, PreservesFiniteColimits (F i)]

/-- If a family of exact functors between abelian categories jointly reflects isomorphisms,
so does the family of induced functors on unbounded derived categories. -/
lemma mapDerivedCategory (h : JointlyReflectIsomorphisms F) :
    JointlyReflectIsomorphisms (fun i ↦ (F i).mapDerivedCategory) where
  isIso f := by
    refine (DerivedCategory.isIso_iff C₁ f).mpr fun n ↦ (h.isIso_iff _).mpr fun i ↦ ?_
    exact (NatIso.isIso_map_iff ((F i).mapDerivedCategoryCompHomologyFunctorIso n) f).mp
      ((DerivedCategory.isIso_iff (D i) ((F i).mapDerivedCategory.map f)).mp inferInstance n)

end CategoryTheory.JointlyReflectIsomorphisms
