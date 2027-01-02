/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import TauCeti.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Tensor products of morphisms between values of monoidal functors

Let `F : C ⥤ E` and `G : D ⥤ E` be monoidal functors. Morphisms `s : F K ⟶ G K'` and
`f : F A ⟶ G A'` have a tensor product `F (K ⊗ A) ⟶ G (K' ⊗ A')`, namely `s ⊗ₘ f` conjugated by the
tensor comparisons of `F` and `G`. This is `CategoryTheory.Functor.tensorObjHom`. The file proves
that it is functorial, associative and unital, and that it is compatible with braidings, with
monoidal natural transformations and with a further monoidal functor.

For isomorphisms `s` and `f` it is an isomorphism, `CategoryTheory.Functor.tensorObjIso`. This is
the structure isomorphism of a tensor product in the categorical pullback of `F` and `G`
(`TauCeti/CategoryTheory/Limits/Shapes/Pullback/Categorical/Monoidal.lean`). Here `s` and `f` are
arbitrary morphisms, `F` need only be oplax monoidal and `G` lax monoidal for the definition.

If `s` runs through the components of a monoidal natural transformation `θ : H ⋙ F ⟶ K ⋙ G`, then
`f ↦ tensorObjHom F G (θ.app X) f` is compatible with tensor products and the unit in `X`
(`tensorObjHom_app_tensor` and `tensorObjHom_app_unit`). The last section states this for the
identity functor in place of `G`, where `θ : H ⋙ F ⟶ K`.
-/

public section

namespace CategoryTheory.Functor

open MonoidalCategory LaxMonoidal OplaxMonoidal

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [MonoidalCategory C]
  [MonoidalCategory D] [MonoidalCategory E]

section Defs

variable (F : C ⥤ E) (G : D ⥤ E) [F.OplaxMonoidal] [G.LaxMonoidal]

/-- The tensor product `F (K ⊗ A) ⟶ F K ⊗ F A ⟶ G K' ⊗ G A' ⟶ G (K' ⊗ A')` of two morphisms
`s : F K ⟶ G K'` and `f : F A ⟶ G A'`. -/
def tensorObjHom {K A : C} {K' A' : D} (s : F.obj K ⟶ G.obj K') (f : F.obj A ⟶ G.obj A') :
    F.obj (K ⊗ A) ⟶ G.obj (K' ⊗ A') :=
  δ F K A ≫ (s ⊗ₘ f) ≫ μ G K' A'

variable {F G}

theorem tensorObjHom_def {K A : C} {K' A' : D} (s : F.obj K ⟶ G.obj K') (f : F.obj A ⟶ G.obj A') :
    tensorObjHom F G s f = δ F K A ≫ (s ⊗ₘ f) ≫ μ G K' A' :=
  (rfl)

/-- For composites `P ⋙ F` and `Q ⋙ G`, `tensorObjHom` is that of `F` and `G`, conjugated by the
tensor comparisons of `P` and `Q`. -/
theorem tensorObjHom_comp_comp {C' D' : Type*} [Category* C'] [Category* D'] [MonoidalCategory C']
    [MonoidalCategory D'] (P : C' ⥤ C) (Q : D' ⥤ D) [P.OplaxMonoidal] [Q.LaxMonoidal]
    {K A : C'} {K' A' : D'} (s : F.obj (P.obj K) ⟶ G.obj (Q.obj K'))
    (f : F.obj (P.obj A) ⟶ G.obj (Q.obj A')) :
    tensorObjHom (P ⋙ F) (Q ⋙ G) s f =
      F.map (δ P K A) ≫ tensorObjHom F G s f ≫ G.map (μ Q K' A') := by
  simp [tensorObjHom]

/-- `tensorObjHom` is compatible with monoidal functors. -/
theorem map_tensorObjHom {E' : Type*} [Category* E'] [MonoidalCategory E'] (H : E ⥤ E')
    [H.Monoidal] {K A : C} {K' A' : D} (s : F.obj K ⟶ G.obj K') (f : F.obj A ⟶ G.obj A') :
    H.map (tensorObjHom F G s f) = tensorObjHom (F ⋙ H) (G ⋙ H) (H.map s) (H.map f) := by
  simp [tensorObjHom]

/-- `tensorObjHom` is natural in the source. -/
@[reassoc]
theorem map_tensorHom_comp_tensorObjHom {K L A B : C} {K' A' : D} (u : K ⟶ L) (a : A ⟶ B)
    (s : F.obj L ⟶ G.obj K') (f : F.obj B ⟶ G.obj A') :
    F.map (u ⊗ₘ a) ≫ tensorObjHom F G s f = tensorObjHom F G (F.map u ≫ s) (F.map a ≫ f) := by
  rw [tensorObjHom, tensorObjHom, ← δ_natural_assoc, tensorHom_comp_tensorHom_assoc]

/-- Naturality of `tensorObjHom` in the source, for a morphism of the first factor. -/
@[reassoc]
theorem map_whiskerRight_comp_tensorObjHom {K L A : C} {K' A' : D} (u : K ⟶ L)
    (s : F.obj L ⟶ G.obj K') (f : F.obj A ⟶ G.obj A') :
    F.map (u ▷ A) ≫ tensorObjHom F G s f = tensorObjHom F G (F.map u ≫ s) f := by
  rw [← tensorHom_id, map_tensorHom_comp_tensorObjHom, F.map_id, Category.id_comp]

/-- `tensorObjHom` is natural in the target. -/
@[reassoc]
theorem tensorObjHom_comp_map_tensorHom {K A : C} {K' L' A' B' : D} (s : F.obj K ⟶ G.obj K')
    (f : F.obj A ⟶ G.obj A') (u : K' ⟶ L') (a : A' ⟶ B') :
    tensorObjHom F G s f ≫ G.map (u ⊗ₘ a) = tensorObjHom F G (s ≫ G.map u) (f ≫ G.map a) := by
  simp only [tensorObjHom, Category.assoc, ← μ_natural, tensorHom_comp_tensorHom_assoc]

/-- `tensorObjHom` is natural in the second morphism. -/
theorem tensorObjHom_comp_map_whiskerLeft {K A B : C} {K' A' B' : D} (s : F.obj K ⟶ G.obj K')
    {f : F.obj A ⟶ G.obj A'} {g : F.obj B ⟶ G.obj B'} {a : A ⟶ B} {a' : A' ⟶ B'}
    (h : f ≫ G.map a' = F.map a ≫ g) :
    tensorObjHom F G s f ≫ G.map (K' ◁ a') = F.map (K ◁ a) ≫ tensorObjHom F G s g := by
  rw [← id_tensorHom, ← id_tensorHom, map_tensorHom_comp_tensorObjHom,
    tensorObjHom_comp_map_tensorHom, G.map_id, F.map_id, Category.comp_id, Category.id_comp, h]

/-- Tensoring `f` with the components of a natural transformation is natural in the component. -/
theorem tensorObjHom_app_comp_map_whiskerRight {B : Type*} [Category* B]
    {H : B ⥤ C} {K : B ⥤ D} (θ : H ⋙ F ⟶ K ⋙ G) {X Y : B} (u : X ⟶ Y) {A : C} {A' : D}
    (f : F.obj A ⟶ G.obj A') :
    tensorObjHom F G (θ.app X) f ≫ G.map (K.map u ▷ A') =
      F.map (H.map u ▷ A) ≫ tensorObjHom F G (θ.app Y) f := by
  have h := θ.naturality u
  dsimp only [Functor.comp_map] at h
  rw [← tensorHom_id, ← tensorHom_id, map_tensorHom_comp_tensorObjHom,
    tensorObjHom_comp_map_tensorHom, G.map_id, F.map_id, Category.comp_id, Category.id_comp, h]

/-- `tensorObjHom` is associative, up to the associators. -/
@[reassoc]
theorem tensorObjHom_tensorObjHom_comp_map_associator {K L A : C} {K' L' A' : D}
    (s : F.obj K ⟶ G.obj K') (t : F.obj L ⟶ G.obj L') (f : F.obj A ⟶ G.obj A') :
    tensorObjHom F G (tensorObjHom F G s t) f ≫ G.map (α_ K' L' A').hom =
      F.map (α_ K L A).hom ≫ tensorObjHom F G s (tensorObjHom F G t f) := by
  have hF : tensorObjHom F G s (tensorObjHom F G t f) = δ F K (L ⊗ A) ≫ F.obj K ◁ δ F L A ≫
      (s ⊗ₘ t ⊗ₘ f) ≫ G.obj K' ◁ μ G L' A' ≫ μ G K' (L' ⊗ A') := by
    simp only [tensorObjHom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp,
      Category.comp_id]
  have hG : tensorObjHom F G (tensorObjHom F G s t) f = δ F (K ⊗ L) A ≫ δ F K L ▷ F.obj A ≫
      ((s ⊗ₘ t) ⊗ₘ f) ≫ μ G K' L' ▷ G.obj A' ≫ μ G (K' ⊗ L') A' := by
    simp only [tensorObjHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp,
      Category.comp_id]
  rw [hF, hG]
  simp

/-- Tensoring with the comparison `F 𝟙 ⟶ 𝟙 ⟶ G 𝟙` does nothing, up to the left unitors. -/
@[reassoc]
theorem tensorObjHom_η_comp_ε_comp_map_leftUnitor {A : C} {A' : D} (f : F.obj A ⟶ G.obj A') :
    tensorObjHom F G (η F ≫ ε G) f ≫ G.map (λ_ A').hom = F.map (λ_ A).hom ≫ f := by
  rw [← left_unitality_hom_assoc, ← leftUnitor_naturality, tensorObjHom, tensorHom_def',
    comp_whiskerRight]
  simp only [Category.assoc, ← whisker_exchange_assoc, LaxMonoidal.left_unitality G]

/-- Tensoring on the right with the comparison `F 𝟙 ⟶ 𝟙 ⟶ G 𝟙` does nothing, up to the right
unitors. -/
@[reassoc]
theorem tensorObjHom_η_comp_ε_right_comp_map_rightUnitor {A : C} {A' : D}
    (f : F.obj A ⟶ G.obj A') :
    tensorObjHom F G f (η F ≫ ε G) ≫ G.map (ρ_ A').hom = F.map (ρ_ A).hom ≫ f := by
  rw [← right_unitality_hom_assoc, ← rightUnitor_naturality, tensorObjHom, tensorHom_def,
    MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc, ← LaxMonoidal.right_unitality, whisker_exchange_assoc]

end Defs

/-- `tensorObjHom` is compatible with the braidings. -/
@[reassoc]
theorem tensorObjHom_comp_map_braiding [BraidedCategory C] [BraidedCategory D] [BraidedCategory E]
    {F : C ⥤ E} {G : D ⥤ E} [F.Braided] [G.LaxBraided] {K A : C} {K' A' : D}
    (s : F.obj K ⟶ G.obj K') (f : F.obj A ⟶ G.obj A') :
    tensorObjHom F G s f ≫ G.map (β_ K' A').hom =
      F.map (β_ K A).hom ≫ tensorObjHom F G f s := by
  simp [tensorObjHom, Functor.map_braiding, LaxBraided.braided]

section Comp

variable {F : C ⥤ E} {G : D ⥤ E} [F.OplaxMonoidal] [G.Monoidal]

/-- `tensorObjHom` is compatible with composition. -/
@[reassoc (attr := simp)]
theorem tensorObjHom_comp_tensorObjHom {C' : Type*} [Category* C'] [MonoidalCategory C']
    {H : C' ⥤ E} [H.LaxMonoidal] {K A : C} {K' A' : D} {K'' A'' : C'}
    (s : F.obj K ⟶ G.obj K') (f : F.obj A ⟶ G.obj A')
    (s' : G.obj K' ⟶ H.obj K'') (f' : G.obj A' ⟶ H.obj A'') :
    tensorObjHom F G s f ≫ tensorObjHom G H s' f' = tensorObjHom F H (s ≫ s') (f ≫ f') := by
  simp [tensorObjHom]

/-- The tensor product of the values `G u` and `G a` is the value `G (u ⊗ a)`. -/
@[simp]
theorem tensorObjHom_map_map {K L A B : D} (u : K ⟶ L) (a : A ⟶ B) :
    tensorObjHom G G (G.map u) (G.map a) = G.map (u ⊗ₘ a) := by
  simp [tensorObjHom]

/-- The tensor product of two identity morphisms is the identity. -/
@[simp]
theorem tensorObjHom_id_id (K A : D) : tensorObjHom G G (𝟙 (G.obj K)) (𝟙 (G.obj A)) = 𝟙 _ := by
  simp [tensorObjHom]

/-- `tensorObjHom` is compatible with monoidal natural transformations. -/
theorem app_comp_tensorObjHom_comp_app {F F' : C ⥤ E} {G G' : D ⥤ E} [F.Monoidal] [F'.Monoidal]
    [G.LaxMonoidal] [G'.LaxMonoidal] (σ : F' ⟶ F) (τ : G ⟶ G') [NatTrans.IsMonoidal σ]
    [NatTrans.IsMonoidal τ] {K A : C} {K' A' : D} (s : F.obj K ⟶ G.obj K')
    (f : F.obj A ⟶ G.obj A') :
    σ.app (K ⊗ A) ≫ tensorObjHom F G s f ≫ τ.app (K' ⊗ A') =
      tensorObjHom F' G' (σ.app K ≫ s ≫ τ.app K') (σ.app A ≫ f ≫ τ.app A') := by
  simp only [tensorObjHom, Category.assoc, NatTrans.IsMonoidal.tensor,
    ← NatTrans.IsMonoidal.δ_comp_tensorHom_app_assoc, tensorHom_comp_tensorHom_assoc]

/-- `tensorObjHom` is compatible with a monoidal natural transformation of the first functor. -/
@[reassoc]
theorem app_comp_tensorObjHom {F F' : C ⥤ E} {G : D ⥤ E} [F.Monoidal] [F'.Monoidal]
    [G.LaxMonoidal] (σ : F' ⟶ F) [NatTrans.IsMonoidal σ] {K A : C} {K' A' : D}
    (s : F.obj K ⟶ G.obj K') (f : F.obj A ⟶ G.obj A') :
    σ.app (K ⊗ A) ≫ tensorObjHom F G s f = tensorObjHom F' G (σ.app K ≫ s) (σ.app A ≫ f) := by
  simpa using app_comp_tensorObjHom_comp_app σ (𝟙 G) s f

end Comp

section Iso

variable (F : C ⥤ E) (G : D ⥤ E) [F.Monoidal] [G.Monoidal] {K A : C} {K' A' : D}

/-- The tensor product `F (K ⊗ A) ≅ G (K' ⊗ A')` of two isomorphisms `s : F K ≅ G K'` and
`f : F A ≅ G A'`. This is `tensorObjHom` for isomorphisms. -/
def tensorObjIso (s : F.obj K ≅ G.obj K') (f : F.obj A ≅ G.obj A') :
    F.obj (K ⊗ A) ≅ G.obj (K' ⊗ A') where
  hom := tensorObjHom F G s.hom f.hom
  inv := tensorObjHom G F s.inv f.inv
  hom_inv_id := by simp only [tensorObjHom_comp_tensorObjHom, Iso.hom_inv_id, tensorObjHom_id_id]
  inv_hom_id := by simp only [tensorObjHom_comp_tensorObjHom, Iso.inv_hom_id, tensorObjHom_id_id]

variable {F G}

@[simp]
theorem tensorObjIso_hom (s : F.obj K ≅ G.obj K') (f : F.obj A ≅ G.obj A') :
    (tensorObjIso F G s f).hom = tensorObjHom F G s.hom f.hom :=
  (rfl)

@[simp]
theorem tensorObjIso_inv (s : F.obj K ≅ G.obj K') (f : F.obj A ≅ G.obj A') :
    (tensorObjIso F G s f).inv = tensorObjHom G F s.inv f.inv :=
  (rfl)

/-- `tensorObjIso` is the tensor product of isomorphisms, conjugated by the tensor comparisons. -/
theorem tensorObjIso_def (s : F.obj K ≅ G.obj K') (f : F.obj A ≅ G.obj A') :
    tensorObjIso F G s f =
      (Monoidal.μIso F K A).symm ≪≫ tensorIso s f ≪≫ Monoidal.μIso G K' A' := by
  ext
  simp [tensorObjHom_def]

instance (s : F.obj K ⟶ G.obj K') (f : F.obj A ⟶ G.obj A') [IsIso s] [IsIso f] :
    IsIso (tensorObjHom F G s f) :=
  (tensorObjIso F G (asIso s) (asIso f)).isIso_hom

end Iso

section NatTrans

variable {B : Type*} [Category* B] [MonoidalCategory B] {H : B ⥤ C} {K : B ⥤ D} {F : C ⥤ E}
  {G : D ⥤ E} [H.Monoidal] [K.Monoidal] [F.Monoidal] [G.LaxMonoidal] (θ : H ⋙ F ⟶ K ⋙ G)
  [NatTrans.IsMonoidal θ]

/-- The component at a tensor product of a monoidal natural transformation `θ : H ⋙ F ⟶ K ⋙ G` is
the tensor product of its components, up to the tensor comparisons of `H` and `K`. -/
@[reassoc]
theorem map_δ_comp_tensorObjHom_app (X Y : B) :
    F.map (δ H X Y) ≫ tensorObjHom F G (θ.app X) (θ.app Y) =
      θ.app (X ⊗ Y) ≫ G.map (δ K X Y) := by
  have h := NatTrans.IsMonoidal.tensor (τ := θ) X Y
  rw [comp_μ, comp_μ, Category.assoc] at h
  have h' : (θ.app X ⊗ₘ θ.app Y) ≫ μ G _ _ =
      μ F _ _ ≫ F.map (μ H X Y) ≫ θ.app (X ⊗ Y) ≫ G.map (δ K X Y) := by
    rw [reassoc_of% h, ← G.map_comp, Monoidal.μ_δ, G.map_id, Category.comp_id]
  rw [tensorObjHom, h', Monoidal.δ_μ_assoc, ← F.map_comp_assoc, Monoidal.δ_μ, F.map_id,
    Category.id_comp]

/-- The component at the unit of a monoidal natural transformation `θ : H ⋙ F ⟶ K ⋙ G` is the
comparison `F 𝟙 ⟶ 𝟙 ⟶ G 𝟙`, up to the unit comparisons of `H` and `K`. -/
@[reassoc]
theorem map_η_comp_η_comp_ε : F.map (η H) ≫ η F ≫ ε G = θ.app (𝟙_ B) ≫ G.map (η K) := by
  have h := NatTrans.IsMonoidal.unit (τ := θ)
  rw [comp_ε, comp_ε, Category.assoc] at h
  have h' : ε G = ε F ≫ F.map (ε H) ≫ θ.app (𝟙_ B) ≫ G.map (η K) := by
    rw [reassoc_of% h, ← G.map_comp, Monoidal.ε_η, G.map_id, Category.comp_id]
  rw [h', Monoidal.η_ε_assoc, ← F.map_comp_assoc, Monoidal.η_ε, F.map_id, Category.id_comp]

/-- Tensoring `f` with the component at `X ⊗ Y` of a monoidal natural transformation is tensoring it
with the component at `Y` and then with that at `X`. -/
theorem tensorObjHom_app_tensor (X Y : B) {A : C} {A' : D} (f : F.obj A ⟶ G.obj A') :
    tensorObjHom F G (θ.app (X ⊗ Y)) f ≫ G.map (δ K X Y ▷ A' ≫ (α_ _ _ A').hom) =
      F.map (δ H X Y ▷ A ≫ (α_ _ _ A).hom) ≫
        tensorObjHom F G (θ.app X) (tensorObjHom F G (θ.app Y) f) := by
  rw [G.map_comp, F.map_comp, Category.assoc, ← tensorObjHom_tensorObjHom_comp_map_associator,
    ← tensorHom_id, ← tensorHom_id, map_tensorHom_comp_tensorObjHom_assoc,
    map_δ_comp_tensorObjHom_app, tensorObjHom_comp_map_tensorHom_assoc, G.map_id, F.map_id,
    Category.comp_id, Category.id_comp]

/-- Tensoring `f` with the component at the unit of a monoidal natural transformation does
nothing. -/
theorem tensorObjHom_app_unit {A : C} {A' : D} (f : F.obj A ⟶ G.obj A') :
    tensorObjHom F G (θ.app (𝟙_ B)) f ≫ G.map (η K ▷ A' ≫ (λ_ A').hom) =
      F.map (η H ▷ A ≫ (λ_ A).hom) ≫ f := by
  rw [G.map_comp, F.map_comp, Category.assoc, ← tensorObjHom_η_comp_ε_comp_map_leftUnitor,
    ← tensorHom_id, ← tensorHom_id, map_tensorHom_comp_tensorObjHom_assoc,
    map_η_comp_η_comp_ε θ, tensorObjHom_comp_map_tensorHom_assoc, G.map_id, F.map_id,
    Category.comp_id, Category.id_comp]

end NatTrans

section Id

/-! For the identity functor in place of `G`, a natural transformation `θ : H ⋙ F ⟶ K` and a
morphism `f : F A ⟶ A'` have tensor products `F (H X ⊗ A) ⟶ K X ⊗ A'`. After the formulas for
`tensorObjHom` when one of the functors is the identity, its naturality in the target, and three
lemmas on successive tensor products, the lemmas of this section are the previous ones in this
case. -/

/-- If the second functor is the identity, `tensorObjHom` involves only the tensor comparison of the
first. -/
theorem tensorObjHom_id_right {F : C ⥤ D} [F.OplaxMonoidal] {K A : C} {K' A' : D} (s : F.obj K ⟶ K')
    (f : F.obj A ⟶ A') : tensorObjHom F (𝟭 D) s f = δ F K A ≫ (s ⊗ₘ f) := by
  simp [tensorObjHom_def]

/-- If the first functor is the identity, `tensorObjHom` involves only the tensor comparison of the
second. -/
theorem tensorObjHom_id_left {G : C ⥤ D} [G.LaxMonoidal] {K A : D} {K' A' : C} (s : K ⟶ G.obj K')
    (f : A ⟶ G.obj A') : tensorObjHom (𝟭 D) G s f = (s ⊗ₘ f) ≫ μ G K' A' := by
  simp [tensorObjHom_def]

/-- If the second functor is the identity, `tensorObjHom` is natural in the target of the second
morphism. -/
@[reassoc]
theorem tensorObjHom_id_comp_whiskerLeft {F : C ⥤ D} [F.OplaxMonoidal] {K A : C} {K' A' B' : D}
    (s : F.obj K ⟶ K') (f : F.obj A ⟶ A') (b : A' ⟶ B') :
    tensorObjHom F (𝟭 D) s f ≫ K' ◁ b = tensorObjHom F (𝟭 D) s (f ≫ b) := by
  rw [tensorObjHom_id_right, tensorObjHom_id_right, Category.assoc, tensorHom_comp_whiskerLeft]

/-- If the second functor is the identity, `tensorObjHom` is natural in the target of the first
morphism. -/
@[reassoc]
theorem tensorObjHom_id_comp_whiskerRight {F : C ⥤ D} [F.OplaxMonoidal] {K A : C} {K' L' A' : D}
    (s : F.obj K ⟶ K') (f : F.obj A ⟶ A') (u : K' ⟶ L') :
    tensorObjHom F (𝟭 D) s f ≫ u ▷ A' = tensorObjHom F (𝟭 D) (s ≫ u) f := by
  rw [tensorObjHom_id_right, tensorObjHom_id_right, Category.assoc, tensorHom_comp_whiskerRight]

/-- Tensoring in two steps, along `F` and then along `H`, is tensoring along `F ⋙ H`. -/
@[reassoc]
theorem map_tensorObjHom_id_comp_tensorObjHom_id {F : C ⥤ D} {H : D ⥤ E} [F.OplaxMonoidal]
    [H.OplaxMonoidal] {K A : C} {K' A' : D} {K'' A'' : E} (s : F.obj K ⟶ K') (f : F.obj A ⟶ A')
    (s' : H.obj K' ⟶ K'') (f' : H.obj A' ⟶ A'') :
    H.map (tensorObjHom F (𝟭 D) s f) ≫ tensorObjHom H (𝟭 E) s' f' =
      tensorObjHom (F ⋙ H) (𝟭 E) (H.map s ≫ s') (H.map f ≫ f') := by
  simp only [tensorObjHom_id_right, Functor.map_comp, comp_δ, Category.assoc,
    ← OplaxMonoidal.δ_natural_assoc, tensorHom_comp_tensorHom]

/-- Tensoring `f` with the product `F (K ⊗ L) ⟶ 𝟙 ⊗ 𝟙 ≅ 𝟙` of two morphisms `s : F K ⟶ 𝟙` and
`t : F L ⟶ 𝟙` is tensoring it with `t` and then with `s`. Here the target `𝟙 ⊗ A'` is identified
with `A'` in every step. -/
@[reassoc]
theorem tensorObjHom_id_comp_leftUnitor_hom_comp_leftUnitor_hom {F : C ⥤ D} [F.OplaxMonoidal]
    {K L A : C} {A' : D} (s : F.obj K ⟶ 𝟙_ D) (t : F.obj L ⟶ 𝟙_ D) (f : F.obj A ⟶ A') :
    tensorObjHom F (𝟭 D) (tensorObjHom F (𝟭 D) s t ≫ (λ_ (𝟙_ D)).hom) f ≫ (λ_ A').hom =
      F.map (α_ K L A).hom ≫
        tensorObjHom F (𝟭 D) s (tensorObjHom F (𝟭 D) t f ≫ (λ_ A').hom) ≫ (λ_ A').hom := by
  have h := tensorObjHom_tensorObjHom_comp_map_associator (F := F) (G := 𝟭 D) s t f
  rw [Functor.id_map] at h
  rw [← tensorObjHom_id_comp_whiskerLeft, ← tensorObjHom_id_comp_whiskerRight, Category.assoc,
    Category.assoc, ← reassoc_of% h, unitors_equal, triangle_assoc]

/-- Tensoring in two steps, along `F` with `s : F K ⟶ 𝟙` and then along `H`, with the targets
`𝟙 ⊗ A'` identified with `A'`. -/
@[reassoc]
theorem map_tensorObjHom_id_comp_leftUnitor_hom_comp {F : C ⥤ D} {H : D ⥤ E} [F.OplaxMonoidal]
    [H.OplaxMonoidal] {K A : C} {A' : D} {A'' : E} (s : F.obj K ⟶ 𝟙_ D) (f : F.obj A ⟶ A')
    (f' : H.obj A' ⟶ A'') :
    H.map (tensorObjHom F (𝟭 D) s f ≫ (λ_ A').hom) ≫ f' =
      tensorObjHom (F ⋙ H) (𝟭 E) (H.map s ≫ η H) (H.map f ≫ f') ≫ (λ_ A'').hom := by
  rw [← map_tensorObjHom_id_comp_tensorObjHom_id, Functor.map_comp, ← left_unitality_hom,
    tensorObjHom_id_right (F := H), tensorHom_def]
  simp only [Category.assoc, leftUnitor_naturality]

variable {B : Type*} [Category* B] {H : B ⥤ C} {F : C ⥤ D} {K : B ⥤ D} (θ : H ⋙ F ⟶ K) {A : C}
  {A' : D} (f : F.obj A ⟶ A')
  [MonoidalCategory B] [H.Monoidal] [K.Monoidal] [F.Monoidal] [NatTrans.IsMonoidal θ]

/-- Tensoring `f : F A ⟶ A'` with `θ` at `X ⊗ Y` is tensoring it with `θ` at `Y` and then at
`X`. -/
theorem tensorObjHom_id_app_tensor (X Y : B) :
    tensorObjHom F (𝟭 D) (θ.app (X ⊗ Y)) f ≫ δ K X Y ▷ A' ≫ (α_ _ _ A').hom =
      F.map (δ H X Y ▷ A ≫ (α_ _ _ A).hom) ≫
        tensorObjHom F (𝟭 D) (θ.app X) (tensorObjHom F (𝟭 D) (θ.app Y) f) := by
  have := tensorObjHom_app_tensor (G := 𝟭 D) (K := K) (θ ≫ K.rightUnitor.inv) X Y f
  simpa using this

/-- Tensoring `f : F A ⟶ A'` with `θ` at the unit does nothing. -/
theorem tensorObjHom_id_app_unit :
    tensorObjHom F (𝟭 D) (θ.app (𝟙_ B)) f ≫ η K ▷ A' ≫ (λ_ A').hom =
      F.map (η H ▷ A ≫ (λ_ A).hom) ≫ f := by
  have := tensorObjHom_app_unit (G := 𝟭 D) (K := K) (θ ≫ K.rightUnitor.inv) f
  simpa using this

end Id

end CategoryTheory.Functor
