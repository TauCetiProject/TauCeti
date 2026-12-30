/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Creates
public import Mathlib.CategoryTheory.Monoidal.Comon_

/-!
# Colimits of comonoid objects

The forgetful functor from comonoid objects of a monoidal category `C` to `C` creates all colimits:
a colimit in `C` of the underlying objects of a diagram of comonoids has a unique comonoid structure
for which the coprojections are morphisms of comonoids. No compatibility of the tensor product with
colimits is needed, because the comultiplication maps out of the colimit.

This is dual to `Mathlib/CategoryTheory/Monoidal/Internal/Limits.lean`, whose organization it
follows. The case of filtered colimits is the one used in the reconstruction of a coalgebra from its
finite pieces.

## Main definitions and results

* `CategoryTheory.Comon.forgetCreatesColimit`, `CategoryTheory.Comon.forgetCreatesColimitsOfShape`,
  `CategoryTheory.Comon.forgetCreatesColimitsOfSize`: the forgetful functor creates colimits.
* The instance `HasColimitsOfShape J (Comon C)`, if `C` has colimits of shape `J`.
-/

public section

open CategoryTheory Limits MonoidalCategory ComonObj

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Comon

variable {J : Type u₂} [Category.{v₂} J] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  (F : J ⥤ Comon C) (c : Cocone (F ⋙ Comon.forget C)) (hc : IsColimit c)

variable {F c} in
/-- A coprojection of a cocone on the underlying objects, with the underlying object of the
comonoid `F.obj j` as its source. -/
private abbrev coproj (c : Cocone (F ⋙ Comon.forget C)) (j : J) : (F.obj j).X ⟶ c.pt :=
  c.ι.app j

private theorem map_coproj {i j : J} (f : i ⟶ j) : (F.map f).hom ≫ coproj c j = coproj c i :=
  c.w f

/-- The counits of a diagram of comonoids, as a cocone on the underlying objects. -/
private def counitCocone : Cocone (F ⋙ Comon.forget C) where
  pt := 𝟙_ C
  ι :=
    { app j := ε[(F.obj j).X]
      naturality _ _ f :=
        (IsComonHom.hom_counit (F.map f).hom).trans (Category.comp_id _).symm }

/-- The comultiplications of a diagram of comonoids, followed by the coprojections of a cocone. -/
private def comulCocone : Cocone (F ⋙ Comon.forget C) where
  pt := c.pt ⊗ c.pt
  ι :=
    { app j := Δ[(F.obj j).X] ≫ (coproj c j ⊗ₘ coproj c j)
      naturality i j f := by
        have h : (F.map f).hom ≫ Δ ≫ (coproj c j ⊗ₘ coproj c j) =
            Δ ≫ (coproj c i ⊗ₘ coproj c i) := by
          rw [IsComonHom.hom_comul_assoc, tensorHom_comp_tensorHom, map_coproj]
        exact h.trans (Category.comp_id _).symm }

variable {F c}

/-- The counit of the colimit of a diagram of comonoids. -/
private def counitDesc : c.pt ⟶ 𝟙_ C := hc.desc (counitCocone F)

/-- The comultiplication of the colimit of a diagram of comonoids. -/
private def comulDesc : c.pt ⟶ c.pt ⊗ c.pt := hc.desc (comulCocone F c)

@[reassoc]
private theorem coproj_counitDesc (j : J) : coproj c j ≫ counitDesc hc = ε[(F.obj j).X] :=
  hc.fac (counitCocone F) j

@[reassoc]
private theorem coproj_comulDesc (j : J) :
    coproj c j ≫ comulDesc hc = Δ[(F.obj j).X] ≫ (coproj c j ⊗ₘ coproj c j) :=
  hc.fac (comulCocone F c) j

include hc in
/-- Morphisms out of the colimit agree when their composites with the coprojections do. -/
private theorem coproj_hom_ext {X : C} {f g : c.pt ⟶ X}
    (h : ∀ j, coproj c j ≫ f = coproj c j ≫ g) : f = g :=
  hc.hom_ext h

variable (F c)

/-- The comonoid structure on a colimit of the underlying objects of a diagram of comonoids. -/
private abbrev colimitComon : Comon C where
  X := c.pt
  comon :=
    { counit := counitDesc hc
      comul := comulDesc hc
      counit_comul := coproj_hom_ext hc fun j => by
        rw [coproj_comulDesc_assoc, tensorHom_comp_whiskerRight, coproj_counitDesc,
          counit_comul_hom]
      comul_counit := coproj_hom_ext hc fun j => by
        rw [coproj_comulDesc_assoc, tensorHom_comp_whiskerLeft, coproj_counitDesc,
          comul_counit_hom]
      comul_assoc := coproj_hom_ext hc fun j => by
        rw [coproj_comulDesc_assoc, coproj_comulDesc_assoc, tensorHom_comp_whiskerLeft,
          tensorHom_comp_whiskerRight_assoc, coproj_comulDesc, ← whiskerLeft_comp_tensorHom,
          ← whiskerRight_comp_tensorHom, Category.assoc, associator_naturality, comul_assoc_assoc] }

/-- The cocone of comonoids on a colimit cocone of the underlying objects. -/
private abbrev colimitCocone : Cocone F where
  pt := colimitComon F c hc
  ι :=
    { app j := .mk' (coproj c j) (coproj_counitDesc hc j) (coproj_comulDesc hc j)
      naturality i j f := by ext; exact c.ι.naturality f }

/-- The morphism of comonoids out of the colimit defined by a cocone of comonoids. -/
private def colimitDesc (s : Cocone F) : colimitComon F c hc ⟶ s.pt :=
  let d : c.pt ⟶ s.pt.X := hc.desc ((Comon.forget C).mapCocone s)
  have hd (j : J) : coproj c j ≫ d = (s.ι.app j).hom :=
    hc.fac ((Comon.forget C).mapCocone s) j
  .mk' d
    (coproj_hom_ext hc fun j => by
      rw [reassoc_of% hd j, IsComonHom.hom_counit]
      exact (coproj_counitDesc hc j).symm)
    (coproj_hom_ext hc fun j => by
      rw [reassoc_of% hd j, IsComonHom.hom_comul, ← hd j, ← tensorHom_comp_tensorHom]
      exact (coproj_comulDesc_assoc hc j _).symm)

/-- The cocone of comonoids on a colimit cocone of the underlying objects is a colimit cocone. -/
private def colimitCoconeIsColimit : IsColimit (colimitCocone F c hc) where
  desc := colimitDesc F c hc
  fac s j := by ext; exact hc.fac ((Comon.forget C).mapCocone s) j
  uniq s m w := by
    ext
    exact hc.hom_ext fun j => congr($(w j).hom).trans (hc.fac ((Comon.forget C).mapCocone s) j).symm

/-- The forgetful functor from comonoids creates colimits. -/
@[no_expose]
instance forgetCreatesColimit : CreatesColimit F (Comon.forget C) :=
  createsColimitOfReflectsIso fun c hc =>
    { liftedCocone := colimitCocone F c hc
      validLift := Cocone.ext (Iso.refl _) fun _ => Category.comp_id _
      makesColimit := colimitCoconeIsColimit F c hc }

/-- The forgetful functor from comonoids creates colimits of any shape. -/
instance forgetCreatesColimitsOfShape : CreatesColimitsOfShape J (Comon.forget C) := ⟨inferInstance⟩

/-- The forgetful functor from comonoids creates colimits of any size. -/
instance forgetCreatesColimitsOfSize : CreatesColimitsOfSize.{w} (Comon.forget C) := ⟨inferInstance⟩

instance [HasColimitsOfShape J C] : HasColimitsOfShape J (Comon C) :=
  hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (Comon.forget C)

end CategoryTheory.Comon
