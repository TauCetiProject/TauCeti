/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor
public import TauCeti.Algebra.Homology.Monoidal.Linear

/-!
# The derived tensor product is linear in each variable

The derived tensor product `TauCeti.derivedTensor C` on the unbounded derived category of an
abelian monoidal category `C` is additive in each variable, and `R`-linear in each variable when
the tensor product of `C` is `R`-linear. Tensoring with a K-flat complex is computed on complexes,
where the statement is `HomologicalComplex.monoidalPreadditive` and
`HomologicalComplex.monoidalLinear`, and additivity and linearity descend along the localization
functor from the homotopy category.

## Main declarations

* `TauCeti.additive_derivedTensor_obj`, `TauCeti.additive_derivedTensor_flip_obj`: additivity in
  each variable.
* `TauCeti.linear_derivedTensor_obj`, `TauCeti.linear_derivedTensor_flip_obj`: linearity in each
  variable.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomologicalComplex DerivedCategory
open scoped MonoidalCategory

universe w

namespace TauCeti

section Descent

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]
  (G : DerivedCategory C ⥤ DerivedCategory C)

/-- Additivity of a functor on the derived category is tested on complexes. -/
private lemma additive_of_Q_comp [(Q ⋙ G).Additive] : G.Additive := by
  have : (HomotopyCategory.quotient C (.up ℤ) ⋙ Qh ⋙ G).Additive :=
    additive_of_iso (isoWhiskerRight (quotientCompQhIso C) G).symm
  have : (Qh ⋙ G).Additive := additive_of_full_essSurj_comp (HomotopyCategory.quotient C (.up ℤ)) _
  exact (Localization.functor_additive_iff Qh (HomotopyCategory.subcategoryAcyclic C).trW G).2 this

/-- Linearity of a functor on the derived category is tested on complexes. -/
private lemma linear_of_Q_comp (R : Type*) [Ring R] [Linear R C]
    [(Q ⋙ G).Linear R] : G.Linear R := by
  have : (HomotopyCategory.quotient C (.up ℤ) ⋙ Qh ⋙ G).Linear R :=
    linear_of_iso R (isoWhiskerRight (quotientCompQhIso C) G).symm
  have : (Qh ⋙ G).Linear R := linear_of_full_essSurj_comp (HomotopyCategory.quotient C (.up ℤ)) _
  exact (Localization.functor_linear_iff Qh (HomotopyCategory.quasiIso C (.up ℤ)) R (Qh ⋙ G) G).1
    this

end Descent

/-- Every object of the derived category is the image of a K-flat complex. -/
private lemma exists_isKFlat_iso {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [∀ K L : CochainComplex C ℤ, HasTensor K L]
    [(CochainComplex.KFlat.localizerMorphism C).HasLeftResolutions] [HasDerivedCategory.{w} C]
    (X : DerivedCategory C) :
    ∃ (P : CochainComplex C ℤ), P.IsKFlat ∧ Nonempty (Q.obj P ≅ X) := by
  obtain ⟨P, π, hπ, hP⟩ :=
    CochainComplex.exists_quasiIso_isKFlat_of_hasLeftResolutions (Q.objPreimage X)
  exact ⟨P, hP, ⟨asIso (Q.map π) ≪≫ Q.objObjPreimageIso X⟩⟩

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [BraidedCategory C]
  [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  [HasDerivedCategory.{w} C]

/-- For a K-flat complex `P`, the functor `P ⊗ᴸ -` is computed on complexes. -/
private def objKFlatIso (P : CochainComplex C ℤ) [P.IsKFlat] :
    Q ⋙ (derivedTensor C).obj (Q.obj P) ≅ MonoidalCategory.tensorLeft P ⋙ Q :=
  NatIso.ofComponents (fun L ↦ asIso (((derivedTensorCounit C).app P).app L)) fun g ↦
    ((derivedTensorCounit C).app P).naturality g

/-- For a K-flat complex `P`, the functor `- ⊗ᴸ P` is computed on complexes. -/
private def flipObjKFlatIso (P : CochainComplex C ℤ) [P.IsKFlat] :
    Q ⋙ (derivedTensor C).flip.obj (Q.obj P) ≅ MonoidalCategory.tensorRight P ⋙ Q :=
  NatIso.ofComponents (fun K ↦ asIso (((derivedTensorCounit C).app K).app P)) fun f ↦
    NatTrans.congr_app ((derivedTensorCounit C).naturality f) P

/-- The derived tensor product is additive in the second variable. -/
instance additive_derivedTensor_obj (X : DerivedCategory C) :
    ((derivedTensor C).obj X).Additive := by
  obtain ⟨P, _, ⟨e⟩⟩ := exists_isKFlat_iso X
  have : (Q ⋙ (derivedTensor C).obj (Q.obj P)).Additive := additive_of_iso (objKFlatIso P).symm
  have := additive_of_Q_comp ((derivedTensor C).obj (Q.obj P))
  exact additive_of_iso ((derivedTensor C).mapIso e)

/-- The derived tensor product is additive in the first variable. -/
instance additive_derivedTensor_flip_obj (Y : DerivedCategory C) :
    ((derivedTensor C).flip.obj Y).Additive := by
  obtain ⟨P, _, ⟨e⟩⟩ := exists_isKFlat_iso Y
  have : (Q ⋙ (derivedTensor C).flip.obj (Q.obj P)).Additive :=
    additive_of_iso (flipObjKFlatIso P).symm
  have := additive_of_Q_comp ((derivedTensor C).flip.obj (Q.obj P))
  exact additive_of_iso ((derivedTensor C).flip.mapIso e)

variable (R : Type*) [Ring R] [Linear R C] [MonoidalLinear R C]

/-- The derived tensor product is `R`-linear in the second variable when the tensor product of `C`
is `R`-linear. -/
instance linear_derivedTensor_obj (X : DerivedCategory C) :
    ((derivedTensor C).obj X).Linear R := by
  obtain ⟨P, _, ⟨e⟩⟩ := exists_isKFlat_iso X
  have : (Q ⋙ (derivedTensor C).obj (Q.obj P)).Linear R := linear_of_iso R (objKFlatIso P).symm
  have := linear_of_Q_comp ((derivedTensor C).obj (Q.obj P)) R
  exact linear_of_iso R ((derivedTensor C).mapIso e)

/-- The derived tensor product is `R`-linear in the first variable when the tensor product of `C`
is `R`-linear. -/
instance linear_derivedTensor_flip_obj (Y : DerivedCategory C) :
    ((derivedTensor C).flip.obj Y).Linear R := by
  obtain ⟨P, _, ⟨e⟩⟩ := exists_isKFlat_iso Y
  have : (Q ⋙ (derivedTensor C).flip.obj (Q.obj P)).Linear R :=
    linear_of_iso R (flipObjKFlatIso P).symm
  have := linear_of_Q_comp ((derivedTensor C).flip.obj (Q.obj P)) R
  exact linear_of_iso R ((derivedTensor C).flip.mapIso e)

/-- The derived tensor product is additive in morphisms of the first variable. -/
lemma derivedTensor_map_add_app {X X' : DerivedCategory C} (f g : X ⟶ X')
    (Y : DerivedCategory C) :
    ((derivedTensor C).map (f + g)).app Y =
      ((derivedTensor C).map f).app Y + ((derivedTensor C).map g).app Y :=
  ((derivedTensor C).flip.obj Y).map_add

/-- The derived tensor product is `R`-linear in morphisms of the first variable. -/
lemma derivedTensor_map_smul_app {X X' : DerivedCategory C} (r : R) (f : X ⟶ X')
    (Y : DerivedCategory C) :
    ((derivedTensor C).map (r • f)).app Y = r • ((derivedTensor C).map f).app Y :=
  ((derivedTensor C).flip.obj Y).map_smul r f

end TauCeti
