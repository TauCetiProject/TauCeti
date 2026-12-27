/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Localization.Adjunction
public import TauCeti.CategoryTheory.Localization.Monoidal.Functor
import TauCeti.CategoryTheory.Monoidal.Functor

/-!
# Uniqueness of monoidal structures through a localization

Let `L : C ⥤ D` be a monoidal localization functor for `W`, and let `F : D ⥤ E` lift a monoidal
functor `G : C ⥤ E` along `L`. Mathlib's
`CategoryTheory.Localization.Monoidal.functorMonoidalOfComp` equips `F` with a strong monoidal
structure for which the lifting isomorphism `L ⋙ F ≅ G` is monoidal. This file proves that it is
the only such structure, even among lax monoidal structures
(`CategoryTheory.Localization.Monoidal.eq_functorMonoidalOfComp_toLaxMonoidal` and
`CategoryTheory.Localization.Monoidal.eq_functorMonoidalOfComp`), and likewise for the braided
structure of `CategoryTheory.Localization.Monoidal.functorBraidedOfComp`.

The main application is to reflective subcategories. Let `R : C ⥤ D` be fully faithful, with left
adjoints `L` and `L'`, and suppose that `L` and `L'` are strong monoidal for two monoidal structures
`m` and `m'` on `C`. Then the identity functor of `C` carries exactly one strong monoidal structure
from `m` to `m'` for which the canonical isomorphism from `L` to `L'` is monoidal
(`CategoryTheory.Monoidal.Reflective.idMonoidal` and
`CategoryTheory.Monoidal.Reflective.eq_idMonoidal`), and it is the only such lax monoidal
structure (`CategoryTheory.Monoidal.Reflective.eq_idMonoidal_toLaxMonoidal`). It is braided when
`L` and `L'` are (`CategoryTheory.Monoidal.Reflective.idBraided` and
`CategoryTheory.Monoidal.Reflective.eq_idBraided`). Since the identity functor is an equivalence,
the two monoidal structures `m` and `m'` are therefore monoidally equivalent through the identity
functor, with this compatible monoidal structure on it.
-/

public section

open CategoryTheory MonoidalCategory Functor LaxMonoidal OplaxMonoidal

namespace CategoryTheory.Localization.Monoidal

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  (L : C ⥤ D) (W : MorphismProperty C) [L.Monoidal]
  (F : D ⥤ E) (G : C ⥤ E)

/-- If the lifting isomorphism `L ⋙ F ≅ G` is monoidal for a lax monoidal structure on `F`, then
the tensor comparisons of `F` at objects in the image of `L` are determined by those of `G` and
`L`. -/
theorem μ_eq_of_isMonoidal [G.LaxMonoidal] [Lifting L W G F] [hF : F.LaxMonoidal]
    (he : (Lifting.iso L W G F).hom.IsMonoidal) (X Y : C) :
    μ F (L.obj X) (L.obj Y) =
      ((Lifting.iso L W G F).hom.app X ⊗ₘ (Lifting.iso L W G F).hom.app Y) ≫ μ G X Y ≫
        (Lifting.iso L W G F).inv.app (X ⊗ Y) ≫ F.map (δ L X Y) := by
  rw [← reassoc_of% he.tensor X Y]
  simp

variable [G.Monoidal] [Lifting L W G F] [L.IsLocalization W] [W.ContainsIdentities]

/-- **Uniqueness of the lifted monoidal structure among lax structures**: the underlying lax
monoidal structure of `functorMonoidalOfComp L W F G` is the only lax monoidal structure on `F`
for which the lifting isomorphism `L ⋙ F ≅ G` is monoidal. -/
theorem eq_functorMonoidalOfComp_toLaxMonoidal [h : F.LaxMonoidal]
    (he : (Lifting.iso L W G F).hom.IsMonoidal) :
    h = (functorMonoidalOfComp L W F G).toLaxMonoidal := by
  have := Localization.essSurj L W
  exact LaxMonoidal.ext_of_essSurj L fun X Y ↦
    (μ_eq_of_isMonoidal L W F G he X Y).trans (functorMonoidalOfComp_μ L W F G X Y).symm

/-- **Uniqueness of the lifted monoidal structure**: `functorMonoidalOfComp L W F G` is the only
strong monoidal structure on `F` for which the lifting isomorphism `L ⋙ F ≅ G` is monoidal. -/
theorem eq_functorMonoidalOfComp [h : F.Monoidal] (he : (Lifting.iso L W G F).hom.IsMonoidal) :
    h = functorMonoidalOfComp L W F G :=
  Functor.Monoidal.toLaxMonoidal_injective F (eq_functorMonoidalOfComp_toLaxMonoidal L W F G he)

omit [L.Monoidal] [G.Monoidal] in
/-- **Uniqueness of the lifted braided structure**: `functorBraidedOfComp L W F G` is the only
braided monoidal structure on `F` for which the lifting isomorphism `L ⋙ F ≅ G` is monoidal. -/
theorem eq_functorBraidedOfComp [BraidedCategory C] [BraidedCategory D] [BraidedCategory E]
    [L.Braided] [G.Braided] [h : F.Braided] (he : (Lifting.iso L W G F).hom.IsMonoidal) :
    h = functorBraidedOfComp L W F G :=
  Functor.Braided.toMonoidal_injective F (eq_functorMonoidalOfComp L W F G he)

end CategoryTheory.Localization.Monoidal

namespace CategoryTheory.Monoidal.Reflective

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory D]
  {R : C ⥤ D} [R.Full] [R.Faithful] {L L' : D ⥤ C}

/-- The identity functor lifts `L'` along the localization functor `L`, through the canonical
isomorphism between two left adjoints of `R`. -/
private abbrev lifting (adj : L ⊣ R) (adj' : L' ⊣ R) :
    Localization.Lifting L ((MorphismProperty.isomorphisms C).inverseImage L) L' (𝟭 C) :=
  ⟨L.rightUnitor ≪≫ adj.leftAdjointUniq adj'⟩

/-- Let `L` and `L'` be left adjoints of a fully faithful functor `R : C ⥤ D`, strong monoidal for
monoidal structures `m` and `m'` on `C`. Then the identity functor of `C` is strong monoidal from
`m` to `m'`. Its tensor comparison `μ : X ⊗' Y ⟶ X ⊗ Y`, where `⊗` and `⊗'` are the tensor
products of `m` and `m'`, is obtained from the tensor comparisons of `L` and `L'`. -/
@[instance_reducible]
noncomputable def idMonoidal (adj : L ⊣ R) (adj' : L' ⊣ R) (m m' : MonoidalCategory C)
    [hL : @Functor.Monoidal D _ _ C _ m L] [hL' : @Functor.Monoidal D _ _ C _ m' L'] :
    @Functor.Monoidal C _ m C _ m' (𝟭 C) :=
  letI := adj.isLocalization
  letI := lifting adj adj'
  @Localization.Monoidal.functorMonoidalOfComp D C C _ _ _ _ m m' L
    ((MorphismProperty.isomorphisms C).inverseImage L) _ hL (𝟭 C) L' hL' _ _

/-- The unit comparison of `idMonoidal`, from the unit of `m'` to the unit of `m`, is the unit
comparison of `L'`, followed by the canonical isomorphism `L' ≅ L` at the unit of `D` and the
inverse of the unit comparison of `L`. -/
@[reassoc]
theorem idMonoidal_ε (adj : L ⊣ R) (adj' : L' ⊣ R) (m m' : MonoidalCategory C)
    [hL : @Functor.Monoidal D _ _ C _ m L] [hL' : @Functor.Monoidal D _ _ C _ m' L'] :
    @ε C _ m C _ m' (𝟭 C) (idMonoidal adj adj' m m').toLaxMonoidal =
      @ε D _ _ C _ m' L' hL'.toLaxMonoidal ≫
        (L.rightUnitor ≪≫ adj.leftAdjointUniq adj').inv.app (𝟙_ D) ≫
          @η D _ _ C _ m L hL.toOplaxMonoidal :=
  letI := adj.isLocalization
  letI := lifting adj adj'
  @Localization.Monoidal.functorMonoidalOfComp_ε D C C _ _ _ _ m m' L
    ((MorphismProperty.isomorphisms C).inverseImage L) _ hL (𝟭 C) L' hL' _ _

/-- The tensor comparison of `idMonoidal` at objects `L.obj X` and `L.obj Y` is obtained from the
tensor comparison of `L'` and the inverse of the tensor comparison of `L`, through the canonical
isomorphism `L ≅ L'`. -/
@[reassoc]
theorem idMonoidal_μ (adj : L ⊣ R) (adj' : L' ⊣ R) (m m' : MonoidalCategory C)
    [hL : @Functor.Monoidal D _ _ C _ m L] [hL' : @Functor.Monoidal D _ _ C _ m' L'] (X Y : D) :
    @μ C _ m C _ m' (𝟭 C) (idMonoidal adj adj' m m').toLaxMonoidal (L.obj X) (L.obj Y) =
      @tensorHom C _ m'.toMonoidalCategoryStruct _ _ _ _
          ((L.rightUnitor ≪≫ adj.leftAdjointUniq adj').hom.app X)
          ((L.rightUnitor ≪≫ adj.leftAdjointUniq adj').hom.app Y) ≫
        @μ D _ _ C _ m' L' hL'.toLaxMonoidal X Y ≫
          (L.rightUnitor ≪≫ adj.leftAdjointUniq adj').inv.app (X ⊗ Y) ≫
            @δ D _ _ C _ m L hL.toOplaxMonoidal X Y :=
  letI := adj.isLocalization
  letI := lifting adj adj'
  @Localization.Monoidal.functorMonoidalOfComp_μ D C C _ _ _ _ m m' L
    ((MorphismProperty.isomorphisms C).inverseImage L) _ hL (𝟭 C) L' hL' _ _ X Y

/-- For the strong monoidal structure `idMonoidal` on the identity functor, the canonical
isomorphism `L ⋙ 𝟭 C ≅ L'` between the two left adjoints of `R` is monoidal. -/
theorem isMonoidal_leftAdjointUniq_hom (adj : L ⊣ R) (adj' : L' ⊣ R) (m m' : MonoidalCategory C)
    [hL : @Functor.Monoidal D _ _ C _ m L] [hL' : @Functor.Monoidal D _ _ C _ m' L'] :
    @NatTrans.IsMonoidal D _ _ C _ m' (L ⋙ 𝟭 C) L'
      (L.rightUnitor ≪≫ adj.leftAdjointUniq adj').hom
      (@LaxMonoidal.comp D _ _ C _ m C _ m' L (𝟭 C) hL.toLaxMonoidal
        (idMonoidal adj adj' m m').toLaxMonoidal) hL'.toLaxMonoidal :=
  letI := adj.isLocalization
  letI := lifting adj adj'
  @Localization.Monoidal.lifting_isMonoidal D C C _ _ _ _ m m' L
    ((MorphismProperty.isomorphisms C).inverseImage L) _ hL (𝟭 C) L' hL' _ _

/-- **Uniqueness of lax monoidal structures on a reflective subcategory**: the underlying lax
monoidal structure of `idMonoidal` is the only lax monoidal structure on the identity functor, from
`m` to `m'`, for which the canonical isomorphism `L ⋙ 𝟭 C ≅ L'` is monoidal. -/
theorem eq_idMonoidal_toLaxMonoidal (adj : L ⊣ R) (adj' : L' ⊣ R) (m m' : MonoidalCategory C)
    [hL : @Functor.Monoidal D _ _ C _ m L] [hL' : @Functor.Monoidal D _ _ C _ m' L']
    (h : @Functor.LaxMonoidal C _ m C _ m' (𝟭 C))
    (he : @NatTrans.IsMonoidal D _ _ C _ m' (L ⋙ 𝟭 C) L'
      (L.rightUnitor ≪≫ adj.leftAdjointUniq adj').hom
      (@LaxMonoidal.comp D _ _ C _ m C _ m' L (𝟭 C) hL.toLaxMonoidal h) hL'.toLaxMonoidal) :
    h = (idMonoidal adj adj' m m').toLaxMonoidal :=
  letI := adj.isLocalization
  letI := lifting adj adj'
  @Localization.Monoidal.eq_functorMonoidalOfComp_toLaxMonoidal D C C _ _ _ _ m m' L
    ((MorphismProperty.isomorphisms C).inverseImage L) hL (𝟭 C) L' hL' _ _ _ h he

/-- **Uniqueness of monoidal structures on a reflective subcategory**: `idMonoidal` is the only
strong monoidal structure on the identity functor, from `m` to `m'`, for which the canonical
isomorphism `L ⋙ 𝟭 C ≅ L'` is monoidal. -/
theorem eq_idMonoidal (adj : L ⊣ R) (adj' : L' ⊣ R) (m m' : MonoidalCategory C)
    [hL : @Functor.Monoidal D _ _ C _ m L] [hL' : @Functor.Monoidal D _ _ C _ m' L']
    (h : @Functor.Monoidal C _ m C _ m' (𝟭 C))
    (he : @NatTrans.IsMonoidal D _ _ C _ m' (L ⋙ 𝟭 C) L'
      (L.rightUnitor ≪≫ adj.leftAdjointUniq adj').hom
      (@LaxMonoidal.comp D _ _ C _ m C _ m' L (𝟭 C) hL.toLaxMonoidal h.toLaxMonoidal)
      hL'.toLaxMonoidal) :
    h = idMonoidal adj adj' m m' :=
  @Functor.Monoidal.toLaxMonoidal_injective C _ m C _ m' (𝟭 C) _ _
    (eq_idMonoidal_toLaxMonoidal adj adj' m m' h.toLaxMonoidal he)

/-- If moreover `L` and `L'` are braided for braidings `b` of `m` and `b'` of `m'`, then the
strong monoidal structure `idMonoidal` on the identity functor is braided. -/
@[instance_reducible]
noncomputable def idBraided [BraidedCategory D] (adj : L ⊣ R) (adj' : L' ⊣ R)
    (m m' : MonoidalCategory C) (b : @BraidedCategory C _ m) (b' : @BraidedCategory C _ m')
    [hL : @Functor.Braided D _ _ _ C _ m b L] [hL' : @Functor.Braided D _ _ _ C _ m' b' L'] :
    @Functor.Braided C _ m b C _ m' b' (𝟭 C) :=
  letI := adj.isLocalization
  letI := lifting adj adj'
  @Localization.Monoidal.functorBraidedOfComp D C C _ _ _ _ m m' _ b b' L
    ((MorphismProperty.isomorphisms C).inverseImage L) _ hL (𝟭 C) L' hL' _ _

/-- The underlying strong monoidal structure of `idBraided` is `idMonoidal`. -/
theorem idBraided_toMonoidal [BraidedCategory D] (adj : L ⊣ R) (adj' : L' ⊣ R)
    (m m' : MonoidalCategory C) (b : @BraidedCategory C _ m) (b' : @BraidedCategory C _ m')
    [hL : @Functor.Braided D _ _ _ C _ m b L] [hL' : @Functor.Braided D _ _ _ C _ m' b' L'] :
    (idBraided adj adj' m m' b b').toMonoidal =
      @idMonoidal C D _ _ _ R _ _ L L' adj adj' m m' hL.toMonoidal hL'.toMonoidal :=
  (rfl)

/-- For the braided monoidal structure `idBraided` on the identity functor, the canonical
isomorphism `L ⋙ 𝟭 C ≅ L'` between the two left adjoints of `R` is monoidal. -/
theorem isMonoidal_leftAdjointUniq_hom_idBraided [BraidedCategory D] (adj : L ⊣ R)
    (adj' : L' ⊣ R) (m m' : MonoidalCategory C) (b : @BraidedCategory C _ m)
    (b' : @BraidedCategory C _ m') [hL : @Functor.Braided D _ _ _ C _ m b L]
    [hL' : @Functor.Braided D _ _ _ C _ m' b' L'] :
    @NatTrans.IsMonoidal D _ _ C _ m' (L ⋙ 𝟭 C) L'
      (L.rightUnitor ≪≫ adj.leftAdjointUniq adj').hom
      (@LaxMonoidal.comp D _ _ C _ m C _ m' L (𝟭 C) hL.toLaxMonoidal
        (idBraided adj adj' m m' b b').toLaxMonoidal) hL'.toLaxMonoidal :=
  isMonoidal_leftAdjointUniq_hom adj adj' m m'

/-- **Uniqueness of braided structures on a reflective subcategory**: `idBraided` is the only
braided monoidal structure on the identity functor, from `m` to `m'`, for which the canonical
isomorphism `L ⋙ 𝟭 C ≅ L'` is monoidal. -/
theorem eq_idBraided [BraidedCategory D] (adj : L ⊣ R) (adj' : L' ⊣ R)
    (m m' : MonoidalCategory C) (b : @BraidedCategory C _ m) (b' : @BraidedCategory C _ m')
    [hL : @Functor.Braided D _ _ _ C _ m b L] [hL' : @Functor.Braided D _ _ _ C _ m' b' L']
    (h : @Functor.Braided C _ m b C _ m' b' (𝟭 C))
    (he : @NatTrans.IsMonoidal D _ _ C _ m' (L ⋙ 𝟭 C) L'
      (L.rightUnitor ≪≫ adj.leftAdjointUniq adj').hom
      (@LaxMonoidal.comp D _ _ C _ m C _ m' L (𝟭 C) hL.toLaxMonoidal h.toLaxMonoidal)
      hL'.toLaxMonoidal) :
    h = idBraided adj adj' m m' b b' :=
  letI := adj.isLocalization
  letI := lifting adj adj'
  @Localization.Monoidal.eq_functorBraidedOfComp D C C _ _ _ _ m m' L
    ((MorphismProperty.isomorphisms C).inverseImage L) (𝟭 C) L' _ _ _ _ b b' hL hL' h he

end CategoryTheory.Monoidal.Reflective
