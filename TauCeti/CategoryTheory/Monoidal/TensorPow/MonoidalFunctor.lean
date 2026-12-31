/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic

/-!
# Strong monoidal functors preserve tensor powers

A strong monoidal functor `F : C ⥤ D` carries the tensor powers `TauCeti.tensorPow X n` of an
object `X` of `C` to the tensor powers of `F.obj X`, by the isomorphism
`F.mapTensorPowIso X n : F.obj (tensorPow X n) ≅ tensorPow (F.obj X) n` built from the unit and
tensor comparisons of `F`. This comparison is natural in `X`, is the identity for the identity
functor, is compatible with composition of strong monoidal functors, and commutes with monoidal
natural transformations.

## Main declarations

* `CategoryTheory.Functor.mapTensorPowIso`: the comparison `F (X^{⊗n}) ≅ (F X)^{⊗n}`, and
  `CategoryTheory.Functor.mapTensorTensorPowIso`: `F (X ⊗ Y^{⊗n}) ≅ F X ⊗ (F Y)^{⊗n}`;
* `CategoryTheory.Functor.mapTensorPowIso_hom_naturality`: its naturality in `X`, and
  `CategoryTheory.Functor.mapTensorPowIso_naturality`: the same for isomorphisms;
* `CategoryTheory.Functor.μ_comp_map_tensorPowAddIso_hom_comp_mapTensorPowIso_hom`: its
  compatibility with `X^{⊗m} ⊗ X^{⊗n} ≅ X^{⊗(n + m)}`;
* `CategoryTheory.Functor.mapTensorPowIso_one_trans_rightUnitor` and
  `CategoryTheory.Functor.mapTensorPowIso_unit_trans_tensorPowUnitIso`: its compatibility with
  `X^{⊗1} ≅ X` and with `(𝟙_ C)^{⊗n} ≅ 𝟙_ C`;
* `CategoryTheory.Functor.mapTensorPowIso_id` and `CategoryTheory.Functor.mapTensorPowIso_comp`:
  the comparisons for the identity functor and for a composite;
* `CategoryTheory.NatTrans.app_tensorPow_comp_mapTensorPowIso_hom`: compatibility with a monoidal
  natural transformation, and `CategoryTheory.NatIso.app_tensorPow_trans_mapTensorPowIso`: the
  same for a monoidal natural isomorphism;
* `CategoryTheory.NatIso.tensorPowMapIso_app_trans_mapIso`: a monoidal natural isomorphism `F ≅ G`
  identifies the isomorphisms `(F X)^{⊗n} ≅ F Y` and `(G X)^{⊗n} ≅ G Y` induced by `X^{⊗n} ≅ Y`.
-/

public section

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]

namespace Functor

variable (F : C ⥤ D) [F.Monoidal]

/-- A strong monoidal functor carries tensor powers to tensor powers:
`F (X^{⊗0}) ≅ 𝟙_ D` is the inverse unit comparison, and `F (X ⊗ X^{⊗n}) ≅ F X ⊗ (F X)^{⊗n}` is
the inverse tensor comparison followed by the comparison for `X^{⊗n}`. -/
def mapTensorPowIso (X : C) :
    (n : ℕ) → F.obj (TauCeti.tensorPow X n) ≅ TauCeti.tensorPow (F.obj X) n
  | 0 => (Monoidal.εIso F).symm
  | n + 1 => (Monoidal.μIso F X (TauCeti.tensorPow X n)).symm ≪≫
      whiskerLeftIso (F.obj X) (mapTensorPowIso X n)

/-- The comparison for the zeroth tensor power is the inverse unit comparison. -/
@[simp]
theorem mapTensorPowIso_zero (X : C) : F.mapTensorPowIso X 0 = (Monoidal.εIso F).symm :=
  (rfl)

/-- The comparison for `X^{⊗(n + 1)} = X ⊗ X^{⊗n}` is the inverse tensor comparison followed by
the comparison for `X^{⊗n}` on the right factor. -/
theorem mapTensorPowIso_succ (X : C) (n : ℕ) :
    F.mapTensorPowIso X (n + 1) = (Monoidal.μIso F X (TauCeti.tensorPow X n)).symm ≪≫
      whiskerLeftIso (F.obj X) (F.mapTensorPowIso X n) :=
  (rfl)

/-- The forward comparison for `X^{⊗(n + 1)}` is `δ` followed by the comparison for `X^{⊗n}`. -/
theorem mapTensorPowIso_succ_hom (X : C) (n : ℕ) :
    (F.mapTensorPowIso X (n + 1)).hom =
      δ F X (TauCeti.tensorPow X n) ≫ F.obj X ◁ (F.mapTensorPowIso X n).hom :=
  (rfl)

/-- The inverse comparison for `X^{⊗(n + 1)}` is the inverse comparison for `X^{⊗n}` followed by
`μ`. -/
theorem mapTensorPowIso_succ_inv (X : C) (n : ℕ) :
    (F.mapTensorPowIso X (n + 1)).inv =
      F.obj X ◁ (F.mapTensorPowIso X n).inv ≫ μ F X (TauCeti.tensorPow X n) :=
  (rfl)

/-- The comparison `F (X ⊗ Y^{⊗n}) ≅ F X ⊗ (F Y)^{⊗n}`: the inverse tensor comparison followed by
the comparison for `Y^{⊗n}` on the right factor. -/
def mapTensorTensorPowIso (X Y : C) (n : ℕ) :
    F.obj (X ⊗ TauCeti.tensorPow Y n) ≅ F.obj X ⊗ TauCeti.tensorPow (F.obj Y) n :=
  (Monoidal.μIso F X (TauCeti.tensorPow Y n)).symm ≪≫ whiskerLeftIso _ (F.mapTensorPowIso Y n)

/-- The forward comparison for `X ⊗ Y^{⊗n}` is `δ` followed by the comparison for `Y^{⊗n}`. -/
theorem mapTensorTensorPowIso_hom (X Y : C) (n : ℕ) :
    (F.mapTensorTensorPowIso X Y n).hom =
      δ F X (TauCeti.tensorPow Y n) ≫ F.obj X ◁ (F.mapTensorPowIso Y n).hom :=
  (rfl)

/-- The inverse comparison for `X ⊗ Y^{⊗n}` is the inverse comparison for `Y^{⊗n}` followed by
`μ`. -/
theorem mapTensorTensorPowIso_inv (X Y : C) (n : ℕ) :
    (F.mapTensorTensorPowIso X Y n).inv =
      F.obj X ◁ (F.mapTensorPowIso Y n).inv ≫ μ F X (TauCeti.tensorPow Y n) :=
  (rfl)

/-- **The comparison is compatible with the block decomposition of tensor powers.** The comparisons
for `X^{⊗m}` and `X^{⊗n}` followed by the block decomposition for `F X` agree with `μ`, the image of
the block decomposition for `X`, and the comparison for `X^{⊗(n + m)}`. -/
@[reassoc]
theorem μ_comp_map_tensorPowAddIso_hom_comp_mapTensorPowIso_hom (X : C) (m n : ℕ) :
    μ F (TauCeti.tensorPow X m) (TauCeti.tensorPow X n) ≫
        F.map (TauCeti.tensorPowAddIso X m n).hom ≫ (F.mapTensorPowIso X (n + m)).hom =
      ((F.mapTensorPowIso X m).hom ⊗ₘ (F.mapTensorPowIso X n).hom) ≫
        (TauCeti.tensorPowAddIso (F.obj X) m n).hom := by
  induction m with
  | zero =>
    have h : μ F (𝟙_ C) (TauCeti.tensorPow X n) ≫ F.map (λ_ (TauCeti.tensorPow X n)).hom =
        η F ▷ F.obj (TauCeti.tensorPow X n) ≫ (λ_ (F.obj (TauCeti.tensorPow X n))).hom := by
      rw [LaxMonoidal.left_unitality F, ← comp_whiskerRight_assoc, Monoidal.η_ε, id_whiskerRight,
        Category.id_comp]
    rw [TauCeti.tensorPowAddIso_zero, TauCeti.tensorPowAddIso_zero, mapTensorPowIso_zero,
      Iso.symm_hom, Monoidal.εIso_inv, tensorHom_def, Category.assoc]
    -- `X^{⊗0}` is the unit object by definition.
    exact ((reassoc_of% h) (F.mapTensorPowIso X n).hom).trans
      (congrArg _ (leftUnitor_naturality _).symm)
  | succ m ih =>
    have h : μ F (X ⊗ TauCeti.tensorPow X m) (TauCeti.tensorPow X n) ≫
          F.map (α_ X (TauCeti.tensorPow X m) (TauCeti.tensorPow X n)).hom ≫ δ F _ _ =
        δ F X (TauCeti.tensorPow X m) ▷ F.obj (TauCeti.tensorPow X n) ≫ (α_ _ _ _).hom ≫
          F.obj X ◁ μ F (TauCeti.tensorPow X m) (TauCeti.tensorPow X n) := by
      rw [Functor.Monoidal.map_associator (F := F)]
      simp only [Category.assoc, Monoidal.μ_δ, Monoidal.μ_δ_assoc, Category.comp_id]
    -- `X^{⊗(m + 1)}` is `X ⊗ X^{⊗m}` by definition, and the recursive formulas are typed with it.
    rw [TauCeti.tensorPowAddIso_succ_hom, TauCeti.tensorPowAddIso_succ_hom, F.map_comp,
      mapTensorPowIso_succ_hom F X m]
    -- In the same way `X^{⊗(n + (m + 1))}` is `X ⊗ X^{⊗(n + m)}`.
    refine (congrArg (fun t => _ ≫ _ ≫ t) (mapTensorPowIso_succ_hom F X (n + m))).trans ?_
    rw [Category.assoc, ← OplaxMonoidal.δ_natural_right_assoc, reassoc_of% h,
      ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, ih,
      MonoidalCategory.whiskerLeft_comp]
    simp [tensorHom_def]

/-- The inverse comparison is natural in the object. -/
@[reassoc]
theorem mapTensorPowIso_inv_naturality {X Y : C} (f : X ⟶ Y) (n : ℕ) :
    TauCeti.tensorPowMap (F.map f) n ≫ (F.mapTensorPowIso Y n).inv =
      (F.mapTensorPowIso X n).inv ≫ F.map (TauCeti.tensorPowMap f n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [mapTensorPowIso_succ_inv, TauCeti.tensorPowMap_succ, ← μ_natural, ← id_tensorHom,
      ih]

/-- **Naturality** of the comparison `F (X^{⊗n}) ≅ (F X)^{⊗n}` in `X`. -/
@[reassoc]
theorem mapTensorPowIso_hom_naturality {X Y : C} (f : X ⟶ Y) (n : ℕ) :
    F.map (TauCeti.tensorPowMap f n) ≫ (F.mapTensorPowIso Y n).hom =
      (F.mapTensorPowIso X n).hom ≫ TauCeti.tensorPowMap (F.map f) n := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv,
    mapTensorPowIso_inv_naturality]

/-- Naturality of the comparison `F (X^{⊗n}) ≅ (F X)^{⊗n}` along an isomorphism, as an equality
of isomorphisms. -/
@[reassoc]
theorem mapTensorPowIso_naturality {X Y : C} (e : X ≅ Y) (n : ℕ) :
    F.mapIso (TauCeti.tensorPowMapIso e n) ≪≫ F.mapTensorPowIso Y n =
      F.mapTensorPowIso X n ≪≫ TauCeti.tensorPowMapIso (F.mapIso e) n :=
  Iso.ext (by simpa using F.mapTensorPowIso_hom_naturality e.hom n)

/-- Naturality of the inverse comparison `(F X)^{⊗n} ≅ F (X^{⊗n})` along an isomorphism, as an
equality of isomorphisms. -/
@[reassoc]
theorem mapTensorPowIso_symm_naturality {X Y : C} (e : X ≅ Y) (n : ℕ) :
    TauCeti.tensorPowMapIso (F.mapIso e) n ≪≫ (F.mapTensorPowIso Y n).symm =
      (F.mapTensorPowIso X n).symm ≪≫ F.mapIso (TauCeti.tensorPowMapIso e n) :=
  Iso.ext (by simpa using F.mapTensorPowIso_inv_naturality e.hom n)

/-- The comparison for the first tensor power `X^{⊗1} = X ⊗ 𝟙_ C` is compatible with the right
unitors `X^{⊗1} ≅ X` and `(F X)^{⊗1} ≅ F X`. -/
theorem mapTensorPowIso_one_trans_rightUnitor (X : C) :
    F.mapTensorPowIso X 1 ≪≫ ρ_ (F.obj X) = F.mapIso (ρ_ X) := by
  ext
  simp [mapTensorPowIso_succ_hom]

/-- The comparison for the tensor powers of the unit is compatible with the trivializations
`TauCeti.tensorPowUnitIso`, after identifying `F (𝟙_ C)` with `𝟙_ D` by the unit comparison. -/
theorem mapTensorPowIso_unit_trans_tensorPowUnitIso (n : ℕ) :
    F.mapTensorPowIso (𝟙_ C) n ≪≫ TauCeti.tensorPowMapIso (Monoidal.εIso F).symm n ≪≫
        TauCeti.tensorPowUnitIso n =
      F.mapIso (TauCeti.tensorPowUnitIso n) ≪≫ (Monoidal.εIso F).symm := by
  ext
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Iso.trans_hom, mapIso_hom, TauCeti.tensorPowMapIso_hom, Iso.symm_hom,
      Monoidal.εIso_inv] at ih
    simp [mapTensorPowIso_succ_hom, TauCeti.tensorPowMap_succ, TauCeti.tensorPowUnitIso_succ_hom,
      tensorHom_def, whisker_exchange_assoc, ih]

/-- For the identity functor, the comparison of tensor powers is the identity. -/
@[simp]
theorem mapTensorPowIso_id (X : C) (n : ℕ) :
    (𝟭 C).mapTensorPowIso X n = Iso.refl (TauCeti.tensorPow X n) := by
  ext
  induction n with
  | zero => simp
  | succ n ih => simp [mapTensorPowIso_succ_hom, ih]

/-- For a composite of strong monoidal functors, the comparison of tensor powers is the image of
the comparison for the first functor followed by the comparison for the second. -/
theorem mapTensorPowIso_comp (G : D ⥤ E) [G.Monoidal] (X : C) (n : ℕ) :
    (F ⋙ G).mapTensorPowIso X n =
      G.mapIso (F.mapTensorPowIso X n) ≪≫ G.mapTensorPowIso (F.obj X) n := by
  ext
  induction n with
  | zero => simp
  | succ n ih =>
    simp [mapTensorPowIso_succ_hom, ih, comp_δ, δ_natural_right_assoc]

end Functor

namespace NatTrans

variable {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (τ : F ⟶ G) [τ.IsMonoidal]

/-- A monoidal natural transformation commutes with the inverse comparisons of tensor powers. -/
@[reassoc]
theorem mapTensorPowIso_inv_comp_app_tensorPow (X : C) (n : ℕ) :
    (F.mapTensorPowIso X n).inv ≫ τ.app (TauCeti.tensorPow X n) =
      TauCeti.tensorPowMap (τ.app X) n ≫ (G.mapTensorPowIso X n).inv := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [Functor.mapTensorPowIso_succ_inv, TauCeti.tensorPowMap_succ, IsMonoidal.tensor,
      ← id_tensorHom, ih]

/-- A monoidal natural transformation `τ : F ⟶ G` commutes with the comparisons
`F (X^{⊗n}) ≅ (F X)^{⊗n}` and `G (X^{⊗n}) ≅ (G X)^{⊗n}`: on tensor powers it acts as the tensor
power of its component at `X`. -/
@[reassoc]
theorem app_tensorPow_comp_mapTensorPowIso_hom (X : C) (n : ℕ) :
    τ.app (TauCeti.tensorPow X n) ≫ (G.mapTensorPowIso X n).hom =
      (F.mapTensorPowIso X n).hom ≫ TauCeti.tensorPowMap (τ.app X) n := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv,
    mapTensorPowIso_inv_comp_app_tensorPow]

end NatTrans

/-- A monoidal natural isomorphism commutes with the comparisons of tensor powers, as an equality
of isomorphisms. -/
@[reassoc]
theorem NatIso.app_tensorPow_trans_mapTensorPowIso {F G : C ⥤ D} [F.Monoidal] [G.Monoidal]
    (τ : F ≅ G) [τ.hom.IsMonoidal] (X : C) (n : ℕ) :
    τ.app (TauCeti.tensorPow X n) ≪≫ G.mapTensorPowIso X n =
      F.mapTensorPowIso X n ≪≫ TauCeti.tensorPowMapIso (τ.app X) n :=
  Iso.ext (by simpa using NatTrans.app_tensorPow_comp_mapTensorPowIso_hom τ.hom X n)

/-- For a monoidal natural isomorphism `τ : F ≅ G` and an isomorphism `φ : X^{⊗n} ≅ Y`, the
isomorphisms `(F X)^{⊗n} ≅ F (X^{⊗n}) ≅ F Y` and `(G X)^{⊗n} ≅ G (X^{⊗n}) ≅ G Y` induced by `φ`
correspond to each other under `τ`. -/
theorem NatIso.tensorPowMapIso_app_trans_mapIso {F G : C ⥤ D} [F.Monoidal] [G.Monoidal]
    (τ : F ≅ G) [τ.hom.IsMonoidal] {X Y : C} {n : ℕ} (φ : TauCeti.tensorPow X n ≅ Y) :
    TauCeti.tensorPowMapIso (τ.app X) n ≪≫ (G.mapTensorPowIso X n).symm ≪≫ G.mapIso φ =
      (F.mapTensorPowIso X n).symm ≪≫ F.mapIso φ ≪≫ τ.app Y := by
  ext
  simp [← NatTrans.mapTensorPowIso_inv_comp_app_tensorPow_assoc]

end CategoryTheory
