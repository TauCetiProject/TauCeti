/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor
public import TauCeti.Algebra.Homology.Monoidal.KFlat.Shift
public import TauCeti.Algebra.Homology.Monoidal.Summand

/-!
# Shifts and derived tensor products

Let `C` be an abelian monoidal category with a derived tensor product `⊗ᴸ` on its unbounded derived
category. This file constructs, for every integer `n`, the isomorphisms
`X⟦n⟧ ⊗ᴸ Y ≅ (X ⊗ᴸ Y)⟦n⟧` and `X ⊗ᴸ Y⟦n⟧ ≅ (X ⊗ᴸ Y)⟦n⟧`, natural in both variables.

They are derived from the isomorphisms `K⟦n⟧ ⊗ L ≅ (K ⊗ L)⟦n⟧` and `K ⊗ L⟦n⟧ ≅ (K ⊗ L)⟦n⟧` of total
tensor products of cochain complexes, which are the isomorphisms of
`Mathlib.Algebra.Homology.BifunctorShift`. The first is the identity on the summands
`K.X p ⊗ L.X q`, and the second is multiplication by `(-1) ^ (p * n)` in first degree `p`.

The file also proves that these isomorphisms are compatible with the unit of `⊗ᴸ` on the side which
is not shifted, and that the first is the identity for `n = 0`. These are the properties used for
the unit laws of cup products.

## Main declarations

* `CochainComplex.tensorShiftLeftIso`, `CochainComplex.tensorShiftRightIso`: the isomorphisms on
  cochain complexes.
* `TauCeti.derivedTensorShiftLeftIso`, `TauCeti.derivedTensorShiftRightIso`: the isomorphisms on the
  derived category, computed on complexes by
  `TauCeti.derivedTensorShiftLeftIso_hom_app_app_comp_counit` and
  `TauCeti.derivedTensorShiftRightIso_hom_app_app_comp_counit`.
* `TauCeti.derivedTensorShiftLeftIso_hom_app_comp_rightUnitor`,
  `TauCeti.derivedTensorShiftRightIso_hom_app_comp_leftUnitor`: compatibility with the unitors.

## References

* The Stacks Project, More on Algebra, Section 15.60, Tags 06Y2 and 064M.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomologicalComplex
open scoped MonoidalCategory

universe w

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

namespace CochainComplex

/-- The isomorphism `K⟦n⟧ ⊗ L ≅ (K ⊗ L)⟦n⟧`, which involves no signs. -/
def tensorShiftLeftIso (K L : CochainComplex C ℤ) (n : ℤ) : K⟦n⟧ ⊗ L ≅ (K ⊗ L)⟦n⟧ :=
  mapBifunctorShift₁Iso K L (MonoidalCategory.curriedTensor C) n

/-- The isomorphism `K ⊗ L⟦n⟧ ≅ (K ⊗ L)⟦n⟧`, which is multiplication by `(-1) ^ (p * n)` on the
summand `K.X p ⊗ L.X q`. -/
def tensorShiftRightIso (K L : CochainComplex C ℤ) (n : ℤ) : K ⊗ L⟦n⟧ ≅ (K ⊗ L)⟦n⟧ :=
  mapBifunctorShift₂Iso K L (MonoidalCategory.curriedTensor C) n

/-- On the summand `K.X m₁ ⊗ L.X q`, the comparison `K⟦n⟧ ⊗ L ≅ (K ⊗ L)⟦n⟧` is the inclusion. -/
@[reassoc]
lemma ι_tensorShiftLeftIso_hom_f (K L : CochainComplex C ℤ) (n p q i m₁ m : ℤ) (h : p + q = i)
    (hm₁ : m₁ = p + n) (hm : m = i + n) :
    ιTensorObj (K⟦n⟧) L p q i h ≫ (tensorShiftLeftIso K L n).hom.f i =
      (shiftFunctorObjXIso K n p m₁ hm₁).hom ▷ L.X q ≫
        ιTensorObj K L m₁ q m (by lia) ≫ (shiftFunctorObjXIso (K ⊗ L) n i m hm).inv :=
  ι_mapBifunctorShift₁Iso_hom_f K L (MonoidalCategory.curriedTensor C) n p q i h m₁ m hm₁ hm

/-- On the summand `K.X p ⊗ L.X m₂`, the comparison `K ⊗ L⟦n⟧ ≅ (K ⊗ L)⟦n⟧` is `(-1) ^ (p * n)`
times the inclusion. -/
@[reassoc]
lemma ι_tensorShiftRightIso_hom_f (K L : CochainComplex C ℤ) (n p q i m₂ m : ℤ) (h : p + q = i)
    (hm₂ : m₂ = q + n) (hm : m = i + n) :
    ιTensorObj K (L⟦n⟧) p q i h ≫ (tensorShiftRightIso K L n).hom.f i =
      (p * n).negOnePow • K.X p ◁ (shiftFunctorObjXIso L n q m₂ hm₂).hom ≫
        ιTensorObj K L p m₂ m (by lia) ≫ (shiftFunctorObjXIso (K ⊗ L) n i m hm).inv :=
  ι_mapBifunctorShift₂Iso_hom_f K L (MonoidalCategory.curriedTensor C) n p q i h m₂ m hm₂ hm

/-- The comparison `K⟦n⟧ ⊗ L ≅ (K ⊗ L)⟦n⟧` is natural in both complexes. -/
@[reassoc]
lemma tensorShiftLeftIso_hom_naturality {K K' L L' : CochainComplex C ℤ} (f : K ⟶ K')
    (g : L ⟶ L') (n : ℤ) :
    (f⟦n⟧' ⊗ₘ g) ≫ (tensorShiftLeftIso K' L' n).hom =
      (tensorShiftLeftIso K L n).hom ≫ (f ⊗ₘ g)⟦n⟧' := by
  ext i
  refine mapBifunctor.hom_ext fun p q h ↦ ?_
  simp [tensorHom_eq_mapBifunctorMap,
    ι_mapBifunctorShift₁Iso_hom_f _ _ _ _ _ _ _ _ (p + n) (i + n) rfl rfl, tensorShiftLeftIso,
    ι_mapBifunctorShift₁Iso_hom_f_assoc _ _ _ _ _ _ _ _ (p + n) (i + n) rfl rfl]

/-- The comparison `K ⊗ L⟦n⟧ ≅ (K ⊗ L)⟦n⟧` is natural in both complexes. -/
@[reassoc]
lemma tensorShiftRightIso_hom_naturality {K K' L L' : CochainComplex C ℤ} (f : K ⟶ K')
    (g : L ⟶ L') (n : ℤ) :
    (f ⊗ₘ g⟦n⟧') ≫ (tensorShiftRightIso K' L' n).hom =
      (tensorShiftRightIso K L n).hom ≫ (f ⊗ₘ g)⟦n⟧' := by
  ext i
  refine mapBifunctor.hom_ext fun p q h ↦ ?_
  simp [tensorHom_eq_mapBifunctorMap,
    ι_mapBifunctorShift₂Iso_hom_f _ _ _ _ _ _ _ _ (q + n) (i + n) rfl rfl, tensorShiftRightIso,
    ι_mapBifunctorShift₂Iso_hom_f_assoc _ _ _ _ _ _ _ _ (q + n) (i + n) rfl rfl]

/-- The comparison `K⟦n⟧ ⊗ 𝟙 ≅ (K ⊗ 𝟙)⟦n⟧` is compatible with the right unitors. -/
@[reassoc]
lemma tensorShiftLeftIso_hom_comp_rightUnitor (K : CochainComplex C ℤ) (n : ℤ) :
    (tensorShiftLeftIso K (𝟙_ (CochainComplex C ℤ)) n).hom ≫ (ρ_ K).hom⟦n⟧' = (ρ_ (K⟦n⟧)).hom := by
  ext i
  refine mapBifunctor.hom_ext fun p q h ↦ ?_
  by_cases hq : q = 0
  · subst hq
    obtain rfl : p = i := (add_zero p).symm.trans h
    refine Eq.trans ?_ (ι_rightUnitor_hom_f (K⟦n⟧) p).symm
    rw [comp_f]
    refine (ι_tensorShiftLeftIso_hom_f_assoc K (𝟙_ (CochainComplex C ℤ)) n p 0 p (p + n) (p + n)
      (add_zero p) rfl rfl _).trans ?_
    simp only [shiftFunctorObjXIso, XIsoOfEq_rfl, Iso.refl_hom, Iso.refl_inv]
    refine ((congrArg (· ≫ _) (MonoidalCategory.id_whiskerRight _ _)).trans
      (Category.id_comp _)).trans ?_
    exact (congrArg _ (Category.id_comp _)).trans (ι_rightUnitor_hom_f K (p + n))
  · exact ((MonoidalCategory.tensorLeft (K.X (p + n))).map_isZero
      (isZero_single_obj_X _ _ _ _ hq)).eq_of_src _ _

/-- The comparison `𝟙 ⊗ L⟦n⟧ ≅ (𝟙 ⊗ L)⟦n⟧` is compatible with the left unitors: the summand
`𝟙 ⊗ L` lies in first degree `0`, where the comparison has no sign. -/
@[reassoc]
lemma tensorShiftRightIso_hom_comp_leftUnitor (L : CochainComplex C ℤ) (n : ℤ) :
    (tensorShiftRightIso (𝟙_ (CochainComplex C ℤ)) L n).hom ≫ (λ_ L).hom⟦n⟧' =
      (λ_ (L⟦n⟧)).hom := by
  ext i
  refine mapBifunctor.hom_ext fun p q h ↦ ?_
  by_cases hp : p = 0
  · subst hp
    obtain rfl : q = i := (zero_add q).symm.trans h
    refine Eq.trans ?_ (ι_leftUnitor_hom_f (L⟦n⟧) q).symm
    rw [comp_f]
    refine (ι_tensorShiftRightIso_hom_f_assoc (𝟙_ (CochainComplex C ℤ)) L n 0 q q (q + n) (q + n)
      (zero_add q) rfl rfl _).trans ?_
    simp only [shiftFunctorObjXIso, XIsoOfEq_rfl, Iso.refl_hom, Iso.refl_inv, zero_mul,
      Int.negOnePow_zero, one_smul, Category.assoc]
    refine ((congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _)).trans
      (Category.id_comp _)).trans ?_
    exact (congrArg _ (Category.id_comp _)).trans (ι_leftUnitor_hom_f L (q + n))
  · exact ((MonoidalCategory.tensorRight (L.X (q + n))).map_isZero
      (isZero_single_obj_X _ _ _ _ hp)).eq_of_src _ _

variable [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).obj X₁)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]

/-- For the shift by `0`, the comparison `K⟦0⟧ ⊗ L ≅ (K ⊗ L)⟦0⟧` is the identity of `K ⊗ L`. -/
lemma tensorShiftLeftIso_zero_hom (K L : CochainComplex C ℤ) :
    (tensorShiftLeftIso K L 0).hom =
      (shiftFunctorZero (CochainComplex C ℤ) ℤ).hom.app K ▷ L ≫
        (shiftFunctorZero (CochainComplex C ℤ) ℤ).inv.app (K ⊗ L) := by
  let F := (MonoidalCategory.curriedTensor C).map₂CochainComplex
  have h := NatTrans.congr_app (congr_arg Iso.hom ((F.flip.obj L).commShiftIso_zero ℤ)) K
  rw [← MonoidalCategory.tensorHom_id, tensorHom_eq_mapBifunctorMap]
  exact h.trans (Functor.CommShift.isoZero_hom_app (F.flip.obj L) ℤ K)

end CochainComplex

variable [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).obj X₁)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [BraidedCategory C]
  [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  [HasDerivedCategory.{w} C]

namespace TauCeti

open DerivedCategory

section Counits

/-- The counit exhibiting `(K, L) ↦ (K ⊗ᴸ L)⟦n⟧` as a left derived bifunctor. -/
private def shiftCounit (n : ℤ) :
    (((whiskeringLeft₂ (DerivedCategory C)).obj Q).obj Q).obj
      (derivedTensor C ⋙ (whiskeringRight _ _ _).obj (shiftFunctor (DerivedCategory C) n)) ⟶
        MonoidalCategory.curriedTensor (CochainComplex C ℤ) ⋙
          (whiskeringRight _ _ _).obj (Q ⋙ shiftFunctor (DerivedCategory C) n) :=
  whiskerRight (derivedTensorCounit C) ((whiskeringRight _ _ _).obj (shiftFunctor _ n))

private lemma shiftCounit_app_app (n : ℤ) (K L : CochainComplex C ℤ) :
    ((shiftCounit n).app K).app L = (((derivedTensorCounit C).app K).app L)⟦n⟧' := by
  simp [shiftCounit]

private instance isLeftDerivedFunctor₂_shiftCounit (n : ℤ) :
    (derivedTensor C ⋙ (whiskeringRight _ _ _).obj
      (shiftFunctor (DerivedCategory C) n)).IsLeftDerivedFunctor₂ (shiftCounit n)
        (quasiIso C (.up ℤ)) (quasiIso C (.up ℤ)) :=
  isLeftDerivedFunctor₂_comp_of_isLeftDerivedFunctor₂_tensor Q
    (Localization.inverts _ _) (derivedTensorCounit C) (shiftFunctor _ n)

/-- The counit `K⟦n⟧ ⊗ᴸ L ⟶ (K ⊗ L)⟦n⟧` on complexes. -/
private def shiftLeftCounit (n : ℤ) :
    (((whiskeringLeft₂ (DerivedCategory C)).obj Q).obj Q).obj
      (shiftFunctor (DerivedCategory C) n ⋙ derivedTensor C) ⟶
        MonoidalCategory.curriedTensor (CochainComplex C ℤ) ⋙
          (whiskeringRight _ _ _).obj (Q ⋙ shiftFunctor (DerivedCategory C) n) where
  app K :=
    { app L := ((derivedTensor C).map ((Q.commShiftIso n).inv.app K)).app (Q.obj L) ≫
        ((derivedTensorCounit C).app (K⟦n⟧)).app L ≫
          Q.map (CochainComplex.tensorShiftLeftIso K L n).hom ≫ (Q.commShiftIso n).hom.app (K ⊗ L)
      naturality L L' g := by
        have h₁ := (Q.commShiftIso n).hom.naturality (K ◁ g)
        have h₂ := derivedTensorCounit_naturality (𝟙 (K⟦n⟧)) g
        have h₃ := CochainComplex.tensorShiftLeftIso_hom_naturality (𝟙 K) g n
        simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
          MonoidalCategory.id_tensorHom] at h₂ h₃
        dsimp at h₁ ⊢
        rw [NatTrans.naturality_assoc, reassoc_of% h₂, ← Functor.map_comp_assoc, h₃,
          Functor.map_comp_assoc, h₁]
        simp only [Category.assoc] }
  naturality K K' f := by
    ext L
    have h₀ := (Q.commShiftIso n).inv.naturality f
    have h₁ := (Q.commShiftIso n).hom.naturality (f ▷ L)
    have h₂ := derivedTensorCounit_naturality (f⟦n⟧') (𝟙 L)
    have h₃ := CochainComplex.tensorShiftLeftIso_hom_naturality f (𝟙 L) n
    simp only [CategoryTheory.Functor.map_id, Category.id_comp,
      MonoidalCategory.tensorHom_id] at h₂ h₃
    dsimp at h₀ h₁ ⊢
    rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, h₀, Functor.map_comp,
      NatTrans.comp_app_assoc, reassoc_of% h₂, ← Functor.map_comp_assoc, h₃,
      Functor.map_comp_assoc, h₁]
    simp only [Category.assoc]

/-- The counit `K ⊗ᴸ L⟦n⟧ ⟶ (K ⊗ L)⟦n⟧` on complexes. -/
private def shiftRightCounit (n : ℤ) :
    (((whiskeringLeft₂ (DerivedCategory C)).obj Q).obj Q).obj
      (derivedTensor C ⋙ (whiskeringLeft _ _ _).obj (shiftFunctor (DerivedCategory C) n)) ⟶
        MonoidalCategory.curriedTensor (CochainComplex C ℤ) ⋙
          (whiskeringRight _ _ _).obj (Q ⋙ shiftFunctor (DerivedCategory C) n) where
  app K :=
    { app L := ((derivedTensor C).obj (Q.obj K)).map ((Q.commShiftIso n).inv.app L) ≫
        ((derivedTensorCounit C).app K).app (L⟦n⟧) ≫
          Q.map (CochainComplex.tensorShiftRightIso K L n).hom ≫ (Q.commShiftIso n).hom.app (K ⊗ L)
      naturality L L' g := by
        have h₀ := (Q.commShiftIso n).inv.naturality g
        have h₁ := (Q.commShiftIso n).hom.naturality (K ◁ g)
        have h₂ := derivedTensorCounit_naturality (𝟙 K) (g⟦n⟧')
        have h₃ := CochainComplex.tensorShiftRightIso_hom_naturality (𝟙 K) g n
        simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
          MonoidalCategory.id_tensorHom] at h₂ h₃
        dsimp at h₀ h₁ ⊢
        rw [← Functor.map_comp_assoc, h₀, Functor.map_comp_assoc, reassoc_of% h₂,
          ← Functor.map_comp_assoc, h₃, Functor.map_comp_assoc, h₁]
        simp only [Category.assoc] }
  naturality K K' f := by
    ext L
    have h₁ := (Q.commShiftIso n).hom.naturality (f ▷ L)
    have h₂ := derivedTensorCounit_naturality f (𝟙 (L⟦n⟧))
    have h₃ := CochainComplex.tensorShiftRightIso_hom_naturality f (𝟙 L) n
    simp only [CategoryTheory.Functor.map_id, Category.id_comp,
      MonoidalCategory.tensorHom_id] at h₂ h₃
    dsimp at h₁ ⊢
    rw [← NatTrans.naturality_assoc, reassoc_of% h₂, ← Functor.map_comp_assoc, h₃,
      Functor.map_comp_assoc, h₁]
    simp only [Category.assoc]

end Counits

/-- A transformation into `(X, Y) ↦ (X ⊗ᴸ Y)⟦n⟧` obtained from a counit that is invertible on
K-flat first factors is an isomorphism. -/
private lemma isIso_leftDerived₂Lift (n : ℤ)
    (G : DerivedCategory C ⥤ DerivedCategory C ⥤ DerivedCategory C)
    (β : (((whiskeringLeft₂ (DerivedCategory C)).obj Q).obj Q).obj G ⟶
      MonoidalCategory.curriedTensor (CochainComplex C ℤ) ⋙
        (whiskeringRight _ _ _).obj (Q ⋙ shiftFunctor (DerivedCategory C) n))
    (hβ : ∀ (K L : CochainComplex C ℤ) [K.IsKFlat], IsIso ((β.app K).app L)) :
    IsIso (leftDerived₂Lift _ (shiftCounit n) (quasiIso C (.up ℤ)) (quasiIso C (.up ℤ)) G β) := by
  let Φ := CochainComplex.KFlat.localizerMorphism C
  rw [Φ.isIso_iff_of_hasLeftResolutions Q]
  intro K
  rw [CochainComplex.KFlat.localizerMorphism_functor, ObjectProperty.ι_obj]
  rw [Φ.isIso_iff_of_hasLeftResolutions Q]
  intro L
  rw [CochainComplex.KFlat.localizerMorphism_functor, ObjectProperty.ι_obj]
  have h := leftDerived₂_fac_app_app _ (shiftCounit n) (quasiIso C (.up ℤ)) (quasiIso C (.up ℤ))
    G β K.obj L.obj
  rw [shiftCounit_app_app] at h
  have := hβ K.obj L.obj
  have : IsIso ((((derivedTensorCounit C).app K.obj).app L.obj)⟦n⟧') := inferInstance
  rw [← isIso_comp_right_iff _ ((((derivedTensorCounit C).app K.obj).app L.obj)⟦n⟧'), h]
  infer_instance

/-- Transformations into `(X, Y) ↦ (X ⊗ᴸ Y)⟦n⟧` are determined by their values on complexes. -/
private lemma shift_hom_ext {n : ℤ}
    {G : DerivedCategory C ⥤ DerivedCategory C ⥤ DerivedCategory C}
    {τ₁ τ₂ : G ⟶ derivedTensor C ⋙
      (whiskeringRight _ _ _).obj (shiftFunctor (DerivedCategory C) n)}
    (h : ∀ K L : CochainComplex C ℤ,
      (τ₁.app (Q.obj K)).app (Q.obj L) ≫ (((derivedTensorCounit C).app K).app L)⟦n⟧' =
        (τ₂.app (Q.obj K)).app (Q.obj L) ≫ (((derivedTensorCounit C).app K).app L)⟦n⟧') :
    τ₁ = τ₂ := by
  refine leftDerived₂_ext (LF := derivedTensor C ⋙ (whiskeringRight _ _ _).obj
    (shiftFunctor (DerivedCategory C) n)) (L₁ := Q) (L₂ := Q) (α := shiftCounit n)
    (W₁ := quasiIso C (.up ℤ)) (W₂ := quasiIso C (.up ℤ)) ?_
  ext K L
  have := h K L
  rw [← shiftCounit_app_app] at this
  exact this

private instance isIso_leftDerived₂Lift_shiftLeftCounit (n : ℤ) :
    IsIso (leftDerived₂Lift _ (shiftCounit (C := C) n)
      (quasiIso C (.up ℤ)) (quasiIso C (.up ℤ)) _ (shiftLeftCounit n)) :=
  isIso_leftDerived₂Lift n _ _ fun K L _ ↦ by
    dsimp [shiftLeftCounit]
    infer_instance

private instance isIso_leftDerived₂Lift_shiftRightCounit (n : ℤ) :
    IsIso (leftDerived₂Lift _ (shiftCounit (C := C) n)
      (quasiIso C (.up ℤ)) (quasiIso C (.up ℤ)) _ (shiftRightCounit n)) :=
  isIso_leftDerived₂Lift n _ _ fun K L _ ↦ by
    dsimp [shiftRightCounit]
    infer_instance

variable (C) in
/-- **Shifting the first factor of a derived tensor product.** The isomorphism
`X⟦n⟧ ⊗ᴸ Y ≅ (X ⊗ᴸ Y)⟦n⟧`, natural in `X` and `Y`. On complexes it is
`CochainComplex.tensorShiftLeftIso`, which involves no signs. -/
def derivedTensorShiftLeftIso (n : ℤ) :
    shiftFunctor (DerivedCategory C) n ⋙ derivedTensor C ≅
      derivedTensor C ⋙ (whiskeringRight _ _ _).obj (shiftFunctor (DerivedCategory C) n) :=
  asIso (leftDerived₂Lift _ (shiftCounit n) (quasiIso C (.up ℤ)) (quasiIso C (.up ℤ)) _
    (shiftLeftCounit n))

variable (C) in
/-- **Shifting the second factor of a derived tensor product.** The isomorphism
`X ⊗ᴸ Y⟦n⟧ ≅ (X ⊗ᴸ Y)⟦n⟧`, natural in `X` and `Y`. On complexes it is
`CochainComplex.tensorShiftRightIso`, which involves the sign `(-1) ^ (p * n)` in first degree
`p`. -/
def derivedTensorShiftRightIso (n : ℤ) :
    derivedTensor C ⋙ (whiskeringLeft _ _ _).obj (shiftFunctor (DerivedCategory C) n) ≅
      derivedTensor C ⋙ (whiskeringRight _ _ _).obj (shiftFunctor (DerivedCategory C) n) :=
  asIso (leftDerived₂Lift _ (shiftCounit n) (quasiIso C (.up ℤ)) (quasiIso C (.up ℤ)) _
    (shiftRightCounit n))

/-- On complexes, the isomorphism `X⟦n⟧ ⊗ᴸ Y ≅ (X ⊗ᴸ Y)⟦n⟧` is computed by
`CochainComplex.tensorShiftLeftIso`. -/
@[reassoc]
theorem derivedTensorShiftLeftIso_hom_app_app_comp_counit (K L : CochainComplex C ℤ) (n : ℤ) :
    ((derivedTensorShiftLeftIso C n).hom.app (Q.obj K)).app (Q.obj L) ≫
        (((derivedTensorCounit C).app K).app L)⟦n⟧' =
      ((derivedTensor C).map ((Q.commShiftIso n).inv.app K)).app (Q.obj L) ≫
        ((derivedTensorCounit C).app (K⟦n⟧)).app L ≫
          Q.map (CochainComplex.tensorShiftLeftIso K L n).hom ≫
            (Q.commShiftIso n).hom.app (K ⊗ L) := by
  rw [← shiftCounit_app_app]
  exact leftDerived₂_fac_app_app _ _ _ _ _ _ _ _

/-- On complexes, the isomorphism `X ⊗ᴸ Y⟦n⟧ ≅ (X ⊗ᴸ Y)⟦n⟧` is computed by
`CochainComplex.tensorShiftRightIso`. -/
@[reassoc]
theorem derivedTensorShiftRightIso_hom_app_app_comp_counit (K L : CochainComplex C ℤ) (n : ℤ) :
    ((derivedTensorShiftRightIso C n).hom.app (Q.obj K)).app (Q.obj L) ≫
        (((derivedTensorCounit C).app K).app L)⟦n⟧' =
      ((derivedTensor C).obj (Q.obj K)).map ((Q.commShiftIso n).inv.app L) ≫
        ((derivedTensorCounit C).app K).app (L⟦n⟧) ≫
          Q.map (CochainComplex.tensorShiftRightIso K L n).hom ≫
            (Q.commShiftIso n).hom.app (K ⊗ L) := by
  rw [← shiftCounit_app_app]
  exact leftDerived₂_fac_app_app _ _ _ _ _ _ _ _

/-- For the shift by `0`, the isomorphism `X⟦0⟧ ⊗ᴸ Y ≅ (X ⊗ᴸ Y)⟦0⟧` is the identity of `X ⊗ᴸ Y`, up
to the identification of the shift by `0` with the identity functor. -/
theorem derivedTensorShiftLeftIso_zero_hom_app_app (X Y : DerivedCategory C) :
    ((derivedTensorShiftLeftIso C 0).hom.app X).app Y =
      ((derivedTensor C).map ((shiftFunctorZero (DerivedCategory C) ℤ).hom.app X)).app Y ≫
        (shiftFunctorZero (DerivedCategory C) ℤ).inv.app (((derivedTensor C).obj X).obj Y) := by
  have h : (derivedTensorShiftLeftIso C 0).hom =
      whiskerRight (shiftFunctorZero (DerivedCategory C) ℤ).hom (derivedTensor C) ≫
        whiskerLeft (derivedTensor C)
          ((whiskeringRight _ _ _).map (shiftFunctorZero (DerivedCategory C) ℤ).inv) := by
    refine shift_hom_ext fun K L ↦ ?_
    have h₁ := (shiftFunctorZero (DerivedCategory C) ℤ).inv.naturality
      (((derivedTensorCounit C).app K).app L)
    have h₂ := derivedTensorCounit_naturality
      ((shiftFunctorZero (CochainComplex C ℤ) ℤ).hom.app K) (𝟙 L)
    simp only [CategoryTheory.Functor.map_id, Category.id_comp,
      MonoidalCategory.tensorHom_id] at h₂
    dsimp at h₁ ⊢
    rw [derivedTensorShiftLeftIso_hom_app_app_comp_counit, Category.assoc, ← h₁,
      CochainComplex.tensorShiftLeftIso_zero_hom, Functor.map_comp_assoc, ← reassoc_of% h₂,
      ← NatTrans.comp_app_assoc, ← Functor.map_comp]
    simp [Q.commShiftIso_zero ℤ, ← Functor.map_comp, ← Functor.map_comp_assoc]
  rw [h]
  rfl

/-- The isomorphism `X⟦n⟧ ⊗ᴸ 𝟙 ≅ (X ⊗ᴸ 𝟙)⟦n⟧` is compatible with the derived right unitor. -/
@[reassoc]
theorem derivedTensorShiftLeftIso_hom_app_comp_rightUnitor (X : DerivedCategory C) (n : ℤ) :
    ((derivedTensorShiftLeftIso C n).hom.app X).app ((singleFunctor C 0).obj (𝟙_ C)) ≫
        ((derivedTensorRightUnitor C).hom.app X)⟦n⟧' =
      (derivedTensorRightUnitor C).hom.app (X⟦n⟧) := by
  let U := (singleFunctor C 0).obj (𝟙_ C)
  let τ₁ : shiftFunctor (DerivedCategory C) n ⋙ (derivedTensor C).flip.obj U ⟶
      shiftFunctor (DerivedCategory C) n :=
    ((flipFunctor _ _ _).map (derivedTensorShiftLeftIso C n).hom).app U ≫
      whiskerRight (derivedTensorRightUnitor C).hom (shiftFunctor (DerivedCategory C) n)
  let τ₂ : shiftFunctor (DerivedCategory C) n ⋙ (derivedTensor C).flip.obj U ⟶
      shiftFunctor (DerivedCategory C) n :=
    whiskerLeft (shiftFunctor (DerivedCategory C) n) (derivedTensorRightUnitor C).hom
  suffices h : τ₁ = τ₂ from congr_app h X
  refine Localization.natTrans_ext Q (quasiIso C (.up ℤ)) fun K ↦ ?_
  have h₁ := (derivedTensorRightUnitor C).hom.naturality ((Q.commShiftIso n).inv.app K)
  have h₂ := derivedTensorShiftLeftIso_hom_app_app_comp_counit K (𝟙_ (CochainComplex C ℤ)) n
  have h₃ := (Q.commShiftIso n).hom.naturality (ρ_ K).hom
  have h₄ := CochainComplex.tensorShiftLeftIso_hom_comp_rightUnitor K n
  dsimp at h₁ h₃
  rw [← cancel_mono ((Q.commShiftIso n).inv.app K)]
  refine Eq.trans ?_ h₁
  rw [derivedTensorRightUnitor_hom_app_Q, ← h₄, Functor.map_comp]
  dsimp [τ₁]
  rw [derivedTensorRightUnitor_hom_app_Q, Functor.map_comp]
  refine (congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) h₂))).trans ?_
  simp only [Category.assoc, ← reassoc_of% h₃, Iso.hom_inv_id_app]
  exact congrArg _ (congrArg _ (congrArg _ (Category.comp_id _)))

/-- The isomorphism `𝟙 ⊗ᴸ Y⟦n⟧ ≅ (𝟙 ⊗ᴸ Y)⟦n⟧` is compatible with the derived left unitor. -/
@[reassoc]
theorem derivedTensorShiftRightIso_hom_app_comp_leftUnitor (Y : DerivedCategory C) (n : ℤ) :
    ((derivedTensorShiftRightIso C n).hom.app ((singleFunctor C 0).obj (𝟙_ C))).app Y ≫
        ((derivedTensorLeftUnitor C).hom.app Y)⟦n⟧' =
      (derivedTensorLeftUnitor C).hom.app (Y⟦n⟧) := by
  let U := (singleFunctor C 0).obj (𝟙_ C)
  let τ₁ : shiftFunctor (DerivedCategory C) n ⋙ (derivedTensor C).obj U ⟶
      shiftFunctor (DerivedCategory C) n :=
    (derivedTensorShiftRightIso C n).hom.app U ≫
      whiskerRight (derivedTensorLeftUnitor C).hom (shiftFunctor (DerivedCategory C) n)
  let τ₂ : shiftFunctor (DerivedCategory C) n ⋙ (derivedTensor C).obj U ⟶
      shiftFunctor (DerivedCategory C) n :=
    whiskerLeft (shiftFunctor (DerivedCategory C) n) (derivedTensorLeftUnitor C).hom
  suffices h : τ₁ = τ₂ from congr_app h Y
  refine Localization.natTrans_ext Q (quasiIso C (.up ℤ)) fun L ↦ ?_
  have h₁ := (derivedTensorLeftUnitor C).hom.naturality ((Q.commShiftIso n).inv.app L)
  have h₂ := derivedTensorShiftRightIso_hom_app_app_comp_counit (𝟙_ (CochainComplex C ℤ)) L n
  have h₃ := (Q.commShiftIso n).hom.naturality (λ_ L).hom
  have h₄ := CochainComplex.tensorShiftRightIso_hom_comp_leftUnitor L n
  dsimp at h₁ h₃
  rw [← cancel_mono ((Q.commShiftIso n).inv.app L)]
  refine Eq.trans ?_ h₁
  rw [derivedTensorLeftUnitor_hom_app_Q, ← h₄, Functor.map_comp]
  dsimp [τ₁]
  rw [derivedTensorLeftUnitor_hom_app_Q, Functor.map_comp]
  refine (congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) h₂))).trans ?_
  simp only [Category.assoc, ← reassoc_of% h₃, Iso.hom_inv_id_app]
  exact congrArg _ (congrArg _ (congrArg _ (Category.comp_id _)))

end TauCeti
