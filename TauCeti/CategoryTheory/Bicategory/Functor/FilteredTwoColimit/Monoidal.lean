/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete.PushHom.Monoidal

/-!
# Tensor bifunctor on a filtered 2-colimit

Let a monoidal pseudofunctor on a filtered or empty category take values in monoidal
categories with strong monoidal transition functors. The functor `tensor` tensors
arbitrary pairs in its 2-colimit. It takes each object pair to a common stage.

For two arrows whose sources share a stage and whose targets share a stage, `tensorHom`
computes the tensor between the images of the corresponding stage tensors.
The theorem `homMk_δ_comp_tensorHom_comp_μ_eq_of_eq` gives independence of representatives
and `tensorHom_homMk` gives the formula at any common stage of representation.

Two arrows from objects of the 2-colimit to the images of objects `X` and `Y` of one stage have a
tensor product `tensorToStage` with values in the image of `X ⊗ Y`.

## References

* The construction follows the common refinement argument of
  `TauCeti.CategoryTheory.FilteredTwoColimit.exists_homMk₂` and the descent of addition
  in `TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit.Linear`.
-/

public section

universe v' u' v u

namespace TauCeti.CategoryTheory.FilteredTwoColimit

open _root_.CategoryTheory Bicategory Pseudofunctor MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {J : Type u} [Category.{v} J] {F : LocallyDiscrete J ⥤ᵖ Cat.{v', u'}}
  [∀ X, MonoidalCategory (F.obj X)]
  [∀ {X Y : LocallyDiscrete J} (f : X ⟶ Y), (F.map f).toFunctor.Monoidal] [F.IsMonoidal]
  [IsFilteredOrEmpty J] {i j k l : J}
  {X X' : F.obj (.mk i)} {Y Y' : F.obj (.mk j)}
  {a : i ⟶ k} {b : j ⟶ k}
  {φ : (F.map a.toLoc).toFunctor.obj X ⟶ (F.map b.toLoc).toFunctor.obj Y}
  {ψ : (F.map a.toLoc).toFunctor.obj X' ⟶ (F.map b.toLoc).toFunctor.obj Y'}

/-- Refining both representatives along one transition preserves their tensor in the colimit. -/
@[simp]
theorem homMk_δ_comp_tensorHom_pushHom_comp_μ (c : k ⟶ l) (ac : i ⟶ l) (bc : j ⟶ l)
    (ha : a ≫ c = ac) (hb : b ≫ c = bc) :
    homMk (X := ⟨i, X ⊗ X'⟩) (Y := ⟨j, Y ⊗ Y'⟩) ac bc
      (δ (F.map ac.toLoc).toFunctor X X' ≫
        (pushHom φ c ac bc ha hb ⊗ₘ pushHom ψ c ac bc ha hb) ≫
          μ (F.map bc.toLoc).toFunctor Y Y') =
    homMk a b (δ (F.map a.toLoc).toFunctor X X' ≫ (φ ⊗ₘ ψ) ≫
      μ (F.map b.toLoc).toFunctor Y Y') := by
  rw [← pushHom_δ_comp_tensorHom_comp_μ, homMk_pushHom]

/-- Two cospans representing the same pair of arrows give equal tensors in the colimit. -/
theorem homMk_δ_comp_tensorHom_comp_μ_eq_of_eq {a' : i ⟶ l} {b' : j ⟶ l}
    {φ' : (F.map a'.toLoc).toFunctor.obj X ⟶ (F.map b'.toLoc).toFunctor.obj Y}
    {ψ' : (F.map a'.toLoc).toFunctor.obj X' ⟶ (F.map b'.toLoc).toFunctor.obj Y'}
    (hφ : homMk (X := ⟨i, X⟩) (Y := ⟨j, Y⟩) a b φ = homMk a' b' φ')
    (hψ : homMk (X := ⟨i, X'⟩) (Y := ⟨j, Y'⟩) a b ψ = homMk a' b' ψ') :
    homMk (X := ⟨i, X ⊗ X'⟩) (Y := ⟨j, Y ⊗ Y'⟩) a b
      (δ (F.map a.toLoc).toFunctor X X' ≫ (φ ⊗ₘ ψ) ≫ μ (F.map b.toLoc).toFunctor Y Y') =
    homMk a' b' (δ (F.map a'.toLoc).toFunctor X X' ≫ (φ' ⊗ₘ ψ') ≫
      μ (F.map b'.toLoc).toFunctor Y Y') := by
  -- As in the proof of sum_exists in FilteredTwoColimit.Linear, refine the first equality.
  obtain ⟨m, c, d, ac, bc, ha, hb, ha', hb', e⟩ := homMk_eq_homMk_iff.mp hφ
  rw [← homMk_δ_comp_tensorHom_pushHom_comp_μ c ac bc ha hb,
    ← homMk_δ_comp_tensorHom_pushHom_comp_μ d ac bc ha' hb', e]
  rw [← homMk_pushHom (X := ⟨i, X'⟩) (Y := ⟨j, Y'⟩) (a := a) (b := b) ψ c ac bc ha hb,
    ← homMk_pushHom (X := ⟨i, X'⟩) (Y := ⟨j, Y'⟩) (a := a') (b := b') ψ' d ac bc ha' hb'] at hψ
  simp only [homMk_eq_ιCompIso_comp, cancel_epi, cancel_mono] at hψ ⊢
  obtain ⟨n, u, hu⟩ := ι_map_eq_ι_map_iff.mp hψ
  exact ι_map_eq_ι_map_iff.mpr ⟨n, u, by
    simp only [Functor.map_comp, Functor.Monoidal.map_tensor, hu]⟩

/-- The representative formula gives one value on every common cospan for the pair. -/
private theorem tensorHom_exists
    (f : (ι F i).obj X ⟶ (ι F j).obj Y) (g : (ι F i).obj X' ⟶ (ι F j).obj Y') :
    ∃ h : (ι F i).obj (X ⊗ X') ⟶ (ι F j).obj (Y ⊗ Y'),
      ∀ ⦃k : J⦄ (a : i ⟶ k) (b : j ⟶ k)
        (φ : (F.map a.toLoc).toFunctor.obj X ⟶ (F.map b.toLoc).toFunctor.obj Y)
        (ψ : (F.map a.toLoc).toFunctor.obj X' ⟶ (F.map b.toLoc).toFunctor.obj Y'),
        homMk a b φ = f → homMk a b ψ = g →
          homMk a b (δ (F.map a.toLoc).toFunctor X X' ≫ (φ ⊗ₘ ψ) ≫
            μ (F.map b.toLoc).toFunctor Y Y') = h := by
  obtain ⟨k, a, b, φ, ψ, rfl, rfl⟩ := exists_homMk_pair f g
  refine ⟨homMk a b (δ (F.map a.toLoc).toFunctor X X' ≫ (φ ⊗ₘ ψ) ≫
    μ (F.map b.toLoc).toFunctor Y Y'), ?_⟩
  intro l c d u v hu hv
  exact homMk_δ_comp_tensorHom_comp_μ_eq_of_eq hu hv

/-- Tensor two colimit arrows whose sources share a stage and whose targets share a stage. -/
noncomputable def tensorHom
    (f : (ι F i).obj X ⟶ (ι F j).obj Y) (g : (ι F i).obj X' ⟶ (ι F j).obj Y') :
    (ι F i).obj (X ⊗ X') ⟶ (ι F j).obj (Y ⊗ Y') :=
  (tensorHom_exists f g).choose

/-- Compute the tensor of arrows represented over the same cospan. -/
@[simp]
theorem tensorHom_homMk (a : i ⟶ k) (b : j ⟶ k)
    (φ : (F.map a.toLoc).toFunctor.obj X ⟶ (F.map b.toLoc).toFunctor.obj Y)
    (ψ : (F.map a.toLoc).toFunctor.obj X' ⟶ (F.map b.toLoc).toFunctor.obj Y') :
    tensorHom (F := F) (X := X) (X' := X') (Y := Y) (Y' := Y')
      (homMk a b φ) (homMk a b ψ) =
    homMk a b (δ (F.map a.toLoc).toFunctor X X' ≫ (φ ⊗ₘ ψ) ≫
      μ (F.map b.toLoc).toFunctor Y Y') :=
  ((tensorHom_exists _ _).choose_spec a b φ ψ rfl rfl).symm

/-- On arrows from a single stage the tensor is the image of their tensor at that stage. -/
@[simp]
theorem tensorHom_ι_map {U V : F.obj (.mk i)} (f : X ⟶ U) (g : X' ⟶ V) :
    tensorHom ((ι F i).map f) ((ι F i).map g) = (ι F i).map (f ⊗ₘ g) := by
  rw [ι_map_eq_homMk f (𝟙 i), ι_map_eq_homMk g (𝟙 i), tensorHom_homMk,
    ι_map_eq_homMk (f ⊗ₘ g) (𝟙 i), Functor.Monoidal.map_tensor]

/-- The tensor of two identity arrows from one stage is an identity. -/
@[simp]
theorem tensorHom_id (X X' : F.obj (.mk i)) :
    tensorHom (𝟙 ((ι F i).obj X)) (𝟙 ((ι F i).obj X')) = 𝟙 ((ι F i).obj (X ⊗ X')) := by
  rw [← (ι F i).map_id X, ← (ι F i).map_id X', tensorHom_ι_map, id_tensorHom_id,
    (ι F i).map_id]

/-- Tensoring pairs of arrows respects composition across three stages. -/
@[reassoc (attr := simp)]
theorem tensorHom_comp_tensorHom {Z Z' : F.obj (.mk l)}
    (f : (ι F i).obj X ⟶ (ι F j).obj Y) (g : (ι F i).obj X' ⟶ (ι F j).obj Y')
    (h : (ι F j).obj Y ⟶ (ι F l).obj Z) (u : (ι F j).obj Y' ⟶ (ι F l).obj Z') :
    tensorHom f g ≫ tensorHom h u = tensorHom (f ≫ h) (g ≫ u) := by
  obtain ⟨k, a, b, φ, ψ, rfl, rfl⟩ := exists_homMk_pair f g
  obtain ⟨n, b', c, χ, ξ, rfl, rfl⟩ := exists_homMk_pair h u
  obtain ⟨m, d, e, hb⟩ := IsFiltered.span b b'
  rw [← homMk_pushHom (X := (ι F i).obj X) (Y := (ι F j).obj Y) (a := a) (b := b)
      φ d _ _ rfl rfl,
    ← homMk_pushHom (X := (ι F i).obj X') (Y := (ι F j).obj Y') (a := a) (b := b)
      ψ d _ _ rfl rfl,
    ← homMk_pushHom (X := (ι F j).obj Y) (Y := (ι F l).obj Z) (a := b') (b := c)
      χ e _ _ hb.symm rfl,
    ← homMk_pushHom (X := (ι F j).obj Y') (Y := (ι F l).obj Z') (a := b') (b := c)
      ξ e _ _ hb.symm rfl]
  simp only [tensorHom_homMk, homMk_comp_homMk, Category.assoc, Functor.Monoidal.μ_δ_assoc,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc]

/-- The tensor of two isomorphisms between stages is an isomorphism. -/
instance isIso_tensorHom (f : (ι F i).obj X ⟶ (ι F j).obj Y) (g : (ι F i).obj X' ⟶ (ι F j).obj Y')
    [IsIso f] [IsIso g] : IsIso (tensorHom f g) :=
  ⟨tensorHom (inv f) (inv g), by simp, by simp⟩

open IsFiltered

variable (F) in
/-- The tensor bifunctor on the filtered 2-colimit of a monoidal pseudofunctor.
Each object pair is transported to the chosen common stage of its two components. -/
-- The map formula has endpoints given by the object formula of this functor.
@[expose, simps obj map]
noncomputable def tensor :
    FilteredTwoColimit F × FilteredTwoColimit F ⥤ FilteredTwoColimit F where
  obj P := (ι F (IsFiltered.max P.1.stage P.2.stage)).obj
    ((F.map (leftToMax P.1.stage P.2.stage).toLoc).toFunctor.obj P.1.obj ⊗
      (F.map (rightToMax P.1.stage P.2.stage).toLoc).toFunctor.obj P.2.obj)
  map {P Q} f := tensorHom
    ((ιCompIso (F := F) (leftToMax P.1.stage P.2.stage)).hom.app P.1.obj ≫ f.1 ≫
      (ιCompIso (F := F) (leftToMax Q.1.stage Q.2.stage)).inv.app Q.1.obj)
    ((ιCompIso (F := F) (rightToMax P.1.stage P.2.stage)).hom.app P.2.obj ≫ f.2 ≫
      (ιCompIso (F := F) (rightToMax Q.1.stage Q.2.stage)).inv.app Q.2.obj)
  map_id P := by
    obtain ⟨A, B⟩ := P
    rw [prod_id']
    -- The components of the product identity use A and B. Matching the comparison
    -- maps needs the definition of (ι F A.stage).obj A.obj and its counterpart for B.
    erw [Category.id_comp, Category.id_comp, Iso.hom_inv_id_app, Iso.hom_inv_id_app,
      tensorHom_id]
  map_comp {P Q R} f g := by
    obtain ⟨A, B⟩ := P
    obtain ⟨C, D⟩ := Q
    obtain ⟨E, G⟩ := R
    rw [prod_comp]
    simp only [tensorHom_comp_tensorHom, Category.assoc,
      Iso.inv_hom_id_app_assoc]

variable {A A' B B' : FilteredTwoColimit F}

/-- The tensor of two arrows from objects of the 2-colimit to the images of two objects of one
stage. Its target is the image of the tensor product at that stage. -/
noncomputable def tensorToStage {X Y : F.obj (.mk k)}
    (f : A ⟶ (ι F k).obj X) (g : B ⟶ (ι F k).obj Y) :
    (tensor F).obj (A, B) ⟶ (ι F k).obj (X ⊗ Y) :=
  tensorHom ((ιCompIso (F := F) (leftToMax A.stage B.stage)).hom.app A.obj ≫ f)
    ((ιCompIso (F := F) (rightToMax A.stage B.stage)).hom.app B.obj ≫ g)

/-- The tensor of two arrows to one stage, computed by the tensor of arrows between stages. -/
theorem tensorToStage_def {X Y : F.obj (.mk k)} (f : A ⟶ (ι F k).obj X) (g : B ⟶ (ι F k).obj Y) :
    tensorToStage f g =
      tensorHom ((ιCompIso (F := F) (leftToMax A.stage B.stage)).hom.app A.obj ≫ f)
        ((ιCompIso (F := F) (rightToMax A.stage B.stage)).hom.app B.obj ≫ g) :=
  (rfl)

-- Not a simp lemma: `tensor_map` rewrites the left-hand side first.
/-- Precomposition with a value of the tensor bifunctor acts on each factor. -/
@[reassoc]
theorem tensor_map_comp_tensorToStage {X Y : F.obj (.mk k)} (p : A ⟶ A') (q : B ⟶ B')
    (f : A' ⟶ (ι F k).obj X) (g : B' ⟶ (ι F k).obj Y) :
    (tensor F).map (Prod.mkHom p q) ≫ tensorToStage f g = tensorToStage (p ≫ f) (q ≫ g) := by
  rw [tensor_map, tensorToStage_def, tensorToStage_def]
  -- The objects `(tensor F).obj (A, B)` are images of tensor products by definition only.
  refine (tensorHom_comp_tensorHom _ _ _ _).trans ?_
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]

/-- Postcomposition with the tensor of two arrows between stages acts on each factor. -/
@[reassoc (attr := simp)]
theorem tensorToStage_comp_tensorHom {X Y : F.obj (.mk i)} {X' Y' : F.obj (.mk j)}
    (f : A ⟶ (ι F i).obj X) (g : B ⟶ (ι F i).obj Y)
    (u : (ι F i).obj X ⟶ (ι F j).obj X') (v : (ι F i).obj Y ⟶ (ι F j).obj Y') :
    tensorToStage f g ≫ tensorHom u v = tensorToStage (f ≫ u) (g ≫ v) := by
  rw [tensorToStage_def, tensorToStage_def]
  -- The source `(tensor F).obj (A, B)` is the image of a tensor product by definition only.
  refine (tensorHom_comp_tensorHom _ _ _ _).trans ?_
  simp only [Category.assoc]

/-- Postcomposition with the image of a tensor of two arrows of one stage acts on each factor. -/
@[reassoc (attr := simp)]
theorem tensorToStage_comp_ι_map_tensorHom {X Y X' Y' : F.obj (.mk k)}
    (f : A ⟶ (ι F k).obj X) (g : B ⟶ (ι F k).obj Y) (u : X ⟶ X') (v : Y ⟶ Y') :
    tensorToStage f g ≫ (ι F k).map (u ⊗ₘ v) =
      tensorToStage (f ≫ (ι F k).map u) (g ≫ (ι F k).map v) := by
  rw [← tensorHom_ι_map, tensorToStage_comp_tensorHom]

/-- Postcomposition with the image of a right whiskering of one stage acts on the first factor. -/
@[reassoc (attr := simp)]
theorem tensorToStage_comp_ι_map_whiskerRight {X X' Y : F.obj (.mk k)}
    (f : A ⟶ (ι F k).obj X) (g : B ⟶ (ι F k).obj Y) (u : X ⟶ X') :
    tensorToStage f g ≫ (ι F k).map (u ▷ Y) = tensorToStage (f ≫ (ι F k).map u) g := by
  simp [← MonoidalCategory.tensorHom_id]

/-- Postcomposition with the image of a left whiskering of one stage acts on the second factor. -/
@[reassoc (attr := simp)]
theorem tensorToStage_comp_ι_map_whiskerLeft {X Y Y' : F.obj (.mk k)}
    (f : A ⟶ (ι F k).obj X) (g : B ⟶ (ι F k).obj Y) (v : Y ⟶ Y') :
    tensorToStage f g ≫ (ι F k).map (X ◁ v) = tensorToStage f (g ≫ (ι F k).map v) := by
  simp [← MonoidalCategory.id_tensorHom]

/-- The tensor of two isomorphisms to the images of objects of one stage is an isomorphism. -/
instance isIso_tensorToStage {X Y : F.obj (.mk k)}
    (f : A ⟶ (ι F k).obj X) (g : B ⟶ (ι F k).obj Y) [IsIso f] [IsIso g] :
    IsIso (tensorToStage f g) := by
  -- The source of `f` is `(ι F A.stage).obj A.obj` by definition only, and likewise for `g`.
  have hf : IsIso ((ιCompIso (F := F) (leftToMax A.stage B.stage)).hom.app A.obj ≫ f) :=
    IsIso.comp_isIso' inferInstance ‹IsIso f›
  have hg : IsIso ((ιCompIso (F := F) (rightToMax A.stage B.stage)).hom.app B.obj ≫ g) :=
    IsIso.comp_isIso' inferInstance ‹IsIso g›
  rw [tensorToStage_def]
  exact isIso_tensorHom _ _

end TauCeti.CategoryTheory.FilteredTwoColimit
