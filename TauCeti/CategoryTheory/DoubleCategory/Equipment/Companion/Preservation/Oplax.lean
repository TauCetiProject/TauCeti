/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Comp
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Oplax

/-!
# Preservation of companions and conjoints by normal oplax double functors

A normal oplax double functor `F : OplaxDoubleFunctor D E` (`[F.IsNormal]`) carries a companion
`C : Companion f` of a tight arrow `f : a ⟶ b` to a companion `F.mapCompanion C` of `F.map f`,
whose unit and counit are obtained by composing `F.mapCell C.unit` and `F.mapCell C.counit` with
`(F.mapUnitIso a).inv` and `F.mapUnit b`. Dually, `F` carries a conjoint `C : Conjoint f` to a
conjoint `F.mapConjoint C` of `F.map f`. Moreover, `F.mapComp` on a pair of companions (or
conjoints) coincides with the canonical `uniqueUpToIso` comparison and is therefore invertible.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  §6 (paragraph after Example 6.4).
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂ u₃ v₃ w₃ x₃

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

section GlobularHelpers

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]

private theorem hcomp_vcomp_globular_left_right
    {a b c a' b' c' : D} {m₀ m₁ : Loose a b} {n : Loose b c} {p : Loose a' b'}
    {m₂ m₃ : Loose b' c'} {f₁ f₁' : a ⟶ a'} {f₂ : b ⟶ b'} {f₃ f₃' : c ⟶ c'}
    (α : Globular m₀ m₁) (u : Cell m₁ p f₁ f₂) (v : Cell n m₂ f₂ f₃) (β : Globular m₂ m₃)
    (hf₁ : 𝟙 a ≫ f₁ = f₁') (hf₃ : f₃ ≫ 𝟙 c' = f₃') :
    hcomp (vcomp α u hf₁ (Category.id_comp f₂)) (vcomp v β (Category.comp_id f₂) hf₃) =
      vcomp
        (vcomp (Globular.whiskerRight α n) (hcomp u v) hf₁ (Category.id_comp f₃))
        (Globular.whiskerLeft p β) (Category.comp_id f₁') hf₃ := by
  have ih1 :
      vcomp (hcomp α (cellId n)) (hcomp u v) hf₁ (Category.id_comp f₃) =
        hcomp (vcomp α u hf₁ (Category.id_comp f₂))
          (vcomp (cellId n) v (Category.id_comp f₂) (Category.id_comp f₃)) :=
    (PseudoDoubleCategory.interchange _ _ _ _ _ _ _).symm
  have ih2 :
      vcomp
        (hcomp (vcomp α u hf₁ (Category.id_comp f₂))
          (vcomp (cellId n) v (Category.id_comp f₂) (Category.id_comp f₃)))
        (hcomp (cellId p) β) (Category.comp_id f₁') hf₃ =
      hcomp
        (vcomp (vcomp α u hf₁ (Category.id_comp f₂)) (cellId p)
          (Category.comp_id f₁') (Category.comp_id f₂))
        (vcomp (vcomp (cellId n) v (Category.id_comp f₂) (Category.id_comp f₃)) β
          (Category.comp_id f₂) hf₃) :=
    (PseudoDoubleCategory.interchange _ _ _ _ _ _ _).symm
  symm
  rw [Globular.whiskerRight_def, Globular.whiskerLeft_def, ih1, ih2,
    PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id]

private theorem hcomp_vcomp_globular_right_left
    {a b c a' b' c' : D} {n : Loose a b} {m₀ m₁ : Loose b c} {m₂ m₃ : Loose a' b'}
    {p : Loose b' c'} {f₁ f₁' : a ⟶ a'} {f₂ : b ⟶ b'} {f₃ f₃' : c ⟶ c'}
    (v : Cell n m₂ f₁ f₂) (β : Globular m₂ m₃) (α : Globular m₀ m₁) (u : Cell m₁ p f₂ f₃)
    (hf₁ : f₁ ≫ 𝟙 a' = f₁') (hf₃ : 𝟙 c ≫ f₃ = f₃') :
    hcomp (vcomp v β hf₁ (Category.comp_id f₂)) (vcomp α u (Category.id_comp f₂) hf₃) =
      vcomp
        (vcomp (Globular.whiskerLeft n α) (hcomp v u) (Category.id_comp f₁) hf₃)
        (Globular.whiskerRight β p) hf₁ (Category.comp_id f₃') := by
  have ih1 :
      vcomp (hcomp (cellId n) α) (hcomp v u) (Category.id_comp f₁) hf₃ =
        hcomp (vcomp (cellId n) v (Category.id_comp f₁) (Category.id_comp f₂))
          (vcomp α u (Category.id_comp f₂) hf₃) :=
    (PseudoDoubleCategory.interchange _ _ _ _ _ _ _).symm
  have ih2 :
      vcomp
        (hcomp (vcomp (cellId n) v (Category.id_comp f₁) (Category.id_comp f₂))
          (vcomp α u (Category.id_comp f₂) hf₃))
        (hcomp β (cellId p)) hf₁ (Category.comp_id f₃') =
      hcomp
        (vcomp (vcomp (cellId n) v (Category.id_comp f₁) (Category.id_comp f₂)) β
          hf₁ (Category.comp_id f₂))
        (vcomp (vcomp α u (Category.id_comp f₂) hf₃) (cellId p)
          (Category.comp_id f₂) (Category.comp_id f₃')) :=
    (PseudoDoubleCategory.interchange _ _ _ _ _ _ _).symm
  symm
  rw [Globular.whiskerLeft_def, Globular.whiskerRight_def, ih1, ih2,
    PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id]

private theorem vcomp_eq_of_globular {a b : D} {m n₁ n₂ p : Loose a b}
    (α₁ : Globular m n₁) (β₁ : Globular n₁ p) (α₂ : Globular m n₂) (β₂ : Globular n₂ p)
    (h : Globular.comp α₁ β₁ = Globular.comp α₂ β₂)
    {f : a ⟶ a} {g : b ⟶ b} (hf : 𝟙 a ≫ 𝟙 a = f) (hg : 𝟙 b ≫ 𝟙 b = g) :
    vcomp α₁ β₁ hf hg = vcomp α₂ β₂ hf hg := by
  obtain rfl : f = 𝟙 a := hf.symm.trans (Category.id_comp _)
  obtain rfl : g = 𝟙 b := hg.symm.trans (Category.id_comp _)
  simpa only [Globular.comp_def] using h

private theorem vcomp_right4_heq_left4
    {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : D}
    {m₀ : Loose a₀ b₀} {m₁ : Loose a₁ b₁} {m₂ : Loose a₂ b₂} {m₃ : Loose a₃ b₃} {m₄ : Loose a₄ b₄}
    {f₁ : a₀ ⟶ a₁} {g₁ : b₀ ⟶ b₁} {f₂ : a₁ ⟶ a₂} {g₂ : b₁ ⟶ b₂}
    {f₃ : a₂ ⟶ a₃} {g₃ : b₂ ⟶ b₃} {f₄ : a₃ ⟶ a₄} {g₄ : b₃ ⟶ b₄}
    {f₃₄ : a₂ ⟶ a₄} {g₃₄ : b₂ ⟶ b₄} {f₂₃₄ : a₁ ⟶ a₄} {g₂₃₄ : b₁ ⟶ b₄}
    {f₁₂₃₄ f₁₂₃₄' : a₀ ⟶ a₄} {g₁₂₃₄ g₁₂₃₄' : b₀ ⟶ b₄}
    {f₁₂ : a₀ ⟶ a₂} {g₁₂ : b₀ ⟶ b₂} {f₁₂₃ : a₀ ⟶ a₃} {g₁₂₃ : b₀ ⟶ b₃}
    (c₁ : Cell m₀ m₁ f₁ g₁) (c₂ : Cell m₁ m₂ f₂ g₂) (c₃ : Cell m₂ m₃ f₃ g₃)
    (c₄ : Cell m₃ m₄ f₄ g₄)
    (hf₃₄ : f₃ ≫ f₄ = f₃₄) (hg₃₄ : g₃ ≫ g₄ = g₃₄)
    (hf₂₃₄ : f₂ ≫ f₃₄ = f₂₃₄) (hg₂₃₄ : g₂ ≫ g₃₄ = g₂₃₄)
    (hf₁₂₃₄ : f₁ ≫ f₂₃₄ = f₁₂₃₄) (hg₁₂₃₄ : g₁ ≫ g₂₃₄ = g₁₂₃₄)
    (hf₁₂ : f₁ ≫ f₂ = f₁₂) (hg₁₂ : g₁ ≫ g₂ = g₁₂)
    (hf₁₂₃ : f₁₂ ≫ f₃ = f₁₂₃) (hg₁₂₃ : g₁₂ ≫ g₃ = g₁₂₃)
    (hf₁₂₃₄' : f₁₂₃ ≫ f₄ = f₁₂₃₄') (hg₁₂₃₄' : g₁₂₃ ≫ g₄ = g₁₂₃₄') :
    vcomp c₁ (vcomp c₂ (vcomp c₃ c₄ hf₃₄ hg₃₄) hf₂₃₄ hg₂₃₄) hf₁₂₃₄ hg₁₂₃₄ ≍
      vcomp (vcomp (vcomp c₁ c₂ hf₁₂ hg₁₂) c₃ hf₁₂₃ hg₁₂₃) c₄ hf₁₂₃₄' hg₁₂₃₄' := by
  subst hf₃₄ hg₃₄ hf₂₃₄ hg₂₃₄ hf₁₂ hg₁₂ hf₁₂₃ hg₁₂₃
  have hL :
      vcomp c₁ (vcomp c₂ (vcomp c₃ c₄ rfl rfl) rfl rfl) hf₁₂₃₄ hg₁₂₃₄ ≍
        vcomp c₁ (vcomp c₂ (vcomp c₃ c₄ rfl rfl) rfl rfl) rfl rfl :=
    PseudoDoubleCategory.vcomp_heq_vcomp _ _ hf₁₂₃₄ hg₁₂₃₄ rfl rfl
  have h1 :
      vcomp (vcomp c₁ c₂ rfl rfl) (vcomp c₃ c₄ rfl rfl) rfl rfl ≍
        vcomp c₁ (vcomp c₂ (vcomp c₃ c₄ rfl rfl) rfl rfl) rfl rfl :=
    (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl
      (Category.assoc _ _ _) (Category.assoc _ _ _)).trans
      (heq_of_eq (PseudoDoubleCategory.vcomp_assoc c₁ c₂ (vcomp c₃ c₄ rfl rfl)
        rfl rfl rfl rfl (Category.assoc _ _ _) (Category.assoc _ _ _) rfl rfl))
  have h2 :
      vcomp (vcomp (vcomp c₁ c₂ rfl rfl) c₃ rfl rfl) c₄ rfl rfl ≍
        vcomp (vcomp c₁ c₂ rfl rfl) (vcomp c₃ c₄ rfl rfl) rfl rfl :=
    (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl
      (Category.assoc _ _ _) (Category.assoc _ _ _)).trans
      (heq_of_eq (PseudoDoubleCategory.vcomp_assoc (vcomp c₁ c₂ rfl rfl) c₃ c₄
        rfl rfl rfl rfl (Category.assoc _ _ _) (Category.assoc _ _ _) rfl rfl))
  have hR :
      vcomp (vcomp (vcomp c₁ c₂ rfl rfl) c₃ rfl rfl) c₄ rfl rfl ≍
        vcomp (vcomp (vcomp c₁ c₂ rfl rfl) c₃ rfl rfl) c₄ hf₁₂₃₄' hg₁₂₃₄' :=
    PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl hf₁₂₃₄' hg₁₂₃₄'
  exact hL.trans (h1.symm.trans (h2.symm.trans hR))

private theorem vcomp_globular_right_eq {a b : D} {m n p q : Loose a b}
    (α : Globular m n) (β : Globular n p) (γ : Globular p q) (δ : Globular m q)
    (h : Globular.comp α (Globular.comp β γ) = δ)
    {f₁₂ f : a ⟶ a} {g₁₂ g : b ⟶ b}
    (hf₁ : 𝟙 a ≫ 𝟙 a = f₁₂) (hg₁ : 𝟙 b ≫ 𝟙 b = g₁₂)
    (hf₂ : f₁₂ ≫ 𝟙 a = f) (hg₂ : g₁₂ ≫ 𝟙 b = g) :
    vcomp (vcomp α β hf₁ hg₁) γ hf₂ hg₂ =
      δ.cast (by rw [← hf₂, ← hf₁, Category.id_comp, Category.id_comp])
        (by rw [← hg₂, ← hg₁, Category.id_comp, Category.id_comp]) := by
  obtain rfl : f₁₂ = 𝟙 a := hf₁.symm.trans (Category.id_comp _)
  obtain rfl : g₁₂ = 𝟙 b := hg₁.symm.trans (Category.id_comp _)
  obtain rfl : f = 𝟙 a := hf₂.symm.trans (Category.id_comp _)
  obtain rfl : g = 𝟙 b := hg₂.symm.trans (Category.id_comp _)
  simp only [Cell.cast_rfl]
  rw [PseudoDoubleCategory.vcomp_assoc α β γ _ _ (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b)]
  simpa only [Globular.comp_def] using h

end GlobularHelpers

/-! ### Normal lax double functors -/

namespace OplaxDoubleFunctor

section Helpers

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]

private theorem leftUnitorInv_vcomp_whiskerRight_mapUnitIso_inv
    (F : OplaxDoubleFunctor D E) [F.IsNormal] {a b : D} (m : Loose a b) :
    Globular.comp (leftUnitorInv (F.mapLoose m))
        (Globular.whiskerRight (F.mapUnitIso a).inv (F.mapLoose m)) =
      Globular.comp (F.mapGlobular (leftUnitorInv m)) (F.mapComp (looseId a) m) := by
  have h1 := congrArg (Globular.comp · (leftUnitorInv (F.mapLoose m))) (F.mapUnit_left m)
  rw [Globular.comp_assoc, Globular.comp_assoc, ← leftUnitorIso_hom, ← leftUnitorIso_inv,
    Globular.comp_def (leftUnitorIso (F.mapLoose m)).hom, CellIso.hom_inv_id, ← Globular.id_def,
    Globular.comp_id] at h1
  have h2 := congrArg (Globular.comp (F.mapGlobular (leftUnitorInv m))) h1.symm
  rw [← Globular.comp_assoc, ← F.mapGlobular_comp, ← leftUnitorIso_inv m, ← leftUnitorIso_hom m,
    Globular.comp_def (leftUnitorIso m).inv, CellIso.inv_hom_id, ← Globular.id_def,
    F.mapGlobular_id, Globular.id_comp] at h2
  have h3 := congrArg (Globular.comp · (Globular.whiskerRight (F.mapUnitIso a).inv (F.mapLoose m)))
    h2
  rw [Globular.comp_assoc, Globular.comp_assoc, ← Globular.comp_whiskerRight,
    ← F.mapUnitIso_hom a, Globular.comp_def (F.mapUnitIso a).hom, CellIso.hom_inv_id,
    ← Globular.id_def, Globular.id_whiskerRight, Globular.comp_id] at h3
  simpa only [leftUnitorIso_inv] using h3

private theorem rightUnitorInv_vcomp_whiskerLeft_mapUnitIso_inv
    (F : OplaxDoubleFunctor D E) [F.IsNormal] {a b : D} (m : Loose a b) :
    Globular.comp (rightUnitorInv (F.mapLoose m))
        (Globular.whiskerLeft (F.mapLoose m) (F.mapUnitIso b).inv) =
      Globular.comp (F.mapGlobular (rightUnitorInv m)) (F.mapComp m (looseId b)) := by
  have h1 := congrArg (Globular.comp · (rightUnitorInv (F.mapLoose m))) (F.mapUnit_right m)
  rw [Globular.comp_assoc, Globular.comp_assoc, ← rightUnitorIso_hom, ← rightUnitorIso_inv,
    Globular.comp_def (rightUnitorIso (F.mapLoose m)).hom, CellIso.hom_inv_id, ← Globular.id_def,
    Globular.comp_id] at h1
  have h2 := congrArg (Globular.comp (F.mapGlobular (rightUnitorInv m))) h1.symm
  rw [← Globular.comp_assoc, ← F.mapGlobular_comp, ← rightUnitorIso_inv m,
    ← rightUnitorIso_hom m, Globular.comp_def (rightUnitorIso m).inv, CellIso.inv_hom_id,
    ← Globular.id_def, F.mapGlobular_id, Globular.id_comp] at h2
  have h3 := congrArg (Globular.comp · (Globular.whiskerLeft (F.mapLoose m) (F.mapUnitIso b).inv))
    h2
  rw [Globular.comp_assoc, Globular.comp_assoc, ← Globular.whiskerLeft_comp,
    ← F.mapUnitIso_hom b, Globular.comp_def (F.mapUnitIso b).hom, CellIso.hom_inv_id,
    ← Globular.id_def, Globular.whiskerLeft_id, Globular.comp_id] at h3
  simpa only [rightUnitorIso_inv] using h3

end Helpers

section Companion

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]

private theorem mapCompanion_unit_vcomp_counit (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    vcomp
      (vcomp (F.mapUnitIso a).inv (F.mapCell C.unit)
        ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _))
      (vcomp (F.mapCell C.counit) (F.mapUnit b)
        (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b)))
      (Category.id_comp _) (Category.comp_id _) = unitCell (F.map f) := by
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a).inv (F.mapCell C.unit) _
      (f₂₃ := F.map f) (g₂₃ := F.map f),
    ← PseudoDoubleCategory.vcomp_assoc (F.mapCell C.unit) (F.mapCell C.counit) (F.mapUnit b)
      (f₁₂ := F.map f) (g₁₂ := F.map f),
    ← F.mapCell_vcomp C.unit C.counit (Category.id_comp f) (Category.comp_id f),
    C.unit_vcomp_counit, F.mapUnit_naturality f,
    ← PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a).inv (F.mapUnit a) (unitCell (F.map f))
      (f₁₂ := 𝟙 (F.obj a)) (g₁₂ := 𝟙 (F.obj a)),
    ← F.mapUnitIso_hom a, (F.mapUnitIso a).inv_hom_id, PseudoDoubleCategory.id_vcomp]

private theorem mapCompanion_hcomp_w2 (F : OplaxDoubleFunctor D E)
    {a b : D} (m : Loose a b) {f₁₂ f : F.obj a ⟶ F.obj a} {g₁₂ g : F.obj b ⟶ F.obj b}
    (hf₁ : 𝟙 (F.obj a) ≫ 𝟙 (F.obj a) = f₁₂) (hg₁ : 𝟙 (F.obj b) ≫ 𝟙 (F.obj b) = g₁₂)
    (hf₂ : f₁₂ ≫ 𝟙 (F.obj a) = f) (hg₂ : g₁₂ ≫ 𝟙 (F.obj b) = g) :
    vcomp (vcomp (F.mapComp m (looseId b))
        (Globular.whiskerLeft (F.mapLoose m) (F.mapUnit b)) hf₁ hg₁)
      (rightUnitor (F.mapLoose m)) hf₂ hg₂ =
    (F.mapGlobular (rightUnitor m)).cast
      (by rw [← hf₂, ← hf₁, Category.id_comp, Category.id_comp])
      (by rw [← hg₂, ← hg₁, Category.id_comp, Category.id_comp]) :=
  vcomp_globular_right_eq _ _ _ _ (F.mapUnit_right m) hf₁ hg₁ hf₂ hg₂

private theorem mapCompanion_hcomp_w1 (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} (m : Loose a b) {f'' : F.obj a ⟶ F.obj a} {g'' : F.obj b ⟶ F.obj b}
    (hf : 𝟙 (F.obj a) ≫ 𝟙 (F.obj a) = f'') (hg : 𝟙 (F.obj b) ≫ 𝟙 (F.obj b) = g'') :
    vcomp (leftUnitorInv (F.mapLoose m))
      (Globular.whiskerRight ((F.mapUnitIso a).inv : Globular _ _) (F.mapLoose m)) hf hg =
    vcomp (F.mapGlobular (leftUnitorInv m)) (F.mapComp (looseId a) m) hf hg :=
  vcomp_eq_of_globular _ _ _ _ (leftUnitorInv_vcomp_whiskerRight_mapUnitIso_inv F m) hf hg

private theorem mapCompanion_hcomp_unit_counit (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    vcomp (vcomp (leftUnitorInv (F.mapLoose C.loose))
        (hcomp
          (vcomp (F.mapUnitIso a).inv (F.mapCell C.unit)
            ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _))
          (vcomp (F.mapCell C.counit) (F.mapUnit b)
            (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b))))
        (Category.id_comp _) (Category.id_comp _))
      (rightUnitor (F.mapLoose C.loose)) (Category.id_comp _) (Category.id_comp _) =
      cellId (F.mapLoose C.loose) := by
  rw [hcomp_vcomp_globular_left_right (F.mapUnitIso a).inv (F.mapCell C.unit) (F.mapCell C.counit)
      (F.mapUnit b) ((Category.id_comp _).trans (F.map_id a))
      ((Category.comp_id _).trans (F.map_id b)),
    PseudoDoubleCategory.vcomp_assoc, PseudoDoubleCategory.vcomp_assoc,
    PseudoDoubleCategory.vcomp_assoc,
    ← PseudoDoubleCategory.vcomp_assoc (leftUnitorInv (F.mapLoose C.loose))
      (Globular.whiskerRight (F.mapUnitIso a).inv (F.mapLoose C.loose)),
    mapCompanion_hcomp_w1,
    PseudoDoubleCategory.vcomp_assoc (F.mapGlobular (leftUnitorInv C.loose))
      (F.mapComp (looseId a) C.loose),
    ← PseudoDoubleCategory.vcomp_assoc (F.mapComp (looseId a) C.loose)
      (hcomp (F.mapCell C.unit) (F.mapCell C.counit))
      (f₁₂ := F.map (𝟙 a)) (g₁₂ := F.map (𝟙 b)),
    ← F.mapComp_naturality C.unit C.counit,
    PseudoDoubleCategory.vcomp_assoc (F.mapCell (hcomp C.unit C.counit))
      (F.mapComp C.loose (looseId b)),
    ← PseudoDoubleCategory.vcomp_assoc (F.mapComp C.loose (looseId b))
      (Globular.whiskerLeft (F.mapLoose C.loose) (F.mapUnit b))
      (rightUnitor (F.mapLoose C.loose)),
    mapCompanion_hcomp_w2 F C.loose, PseudoDoubleCategory.vcomp_cast_right,
    ← PseudoDoubleCategory.vcomp_assoc (F.mapGlobular (leftUnitorInv C.loose))
      (F.mapCell (hcomp C.unit C.counit)) (F.mapGlobular (rightUnitor C.loose))
      (Category.id_comp _) (Category.id_comp _) _ _
      (by rw [F.map_id, Category.id_comp]) (by rw [F.map_id, Category.id_comp]) _ _,
    PrelaxDoubleFunctor.mapGlobular_vcomp,
    PrelaxDoubleFunctor.mapGlobular_def, PseudoDoubleCategory.vcomp_cast_right,
    ← F.cast_mapCell_vcomp _ _ (Category.comp_id _) (Category.comp_id _)
      (F.map_id _) (F.map_id _),
    C.leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor, F.mapCell_id,
    Cell.cast_cast, Cell.cast_rfl]

/-- A normal oplax double functor preserves companions of tight arrows. -/
-- Body exposed so consumers can compute `unit`/`counit` types from `(F.mapCompanion C).loose`.
@[expose] noncomputable def mapCompanion (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) : Companion (F.map f) where
  loose := F.mapLoose C.loose
  counit := vcomp (F.mapCell C.counit) (F.mapUnit b)
    (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b))
  unit := vcomp (F.mapUnitIso a).inv (F.mapCell C.unit)
    ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _)
  unit_vcomp_counit := by exact mapCompanion_unit_vcomp_counit F C
  leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor := by
    exact mapCompanion_hcomp_unit_counit F C

@[simp]
theorem mapCompanion_loose (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).loose = F.mapLoose C.loose :=
  rfl

@[simp]
theorem mapCompanion_unit (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).unit =
      vcomp (F.mapUnitIso a).inv (F.mapCell C.unit)
        ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _) :=
  (rfl)

@[simp]
theorem mapCompanion_counit (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).counit =
      vcomp (F.mapCell C.counit) (F.mapUnit b)
        (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b)) :=
  (rfl)

@[simp]
theorem mapCompanion_cast (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f g : a ⟶ b} (C : Companion f) (h : f = g) :
    F.mapCompanion (C.cast h) = (F.mapCompanion C).cast (congrArg F.map h) := by
  subst h
  simp

/-- Preserving companions sends canonical comparisons to canonical comparisons. -/
@[simp]
theorem mapCompanion_uniqueUpToIso_hom (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C₁ C₂ : Companion f) :
    F.mapGlobular (C₁.uniqueUpToIso C₂).hom =
      ((F.mapCompanion C₁).uniqueUpToIso (F.mapCompanion C₂)).hom := by
  refine Companion.eq_uniqueUpToIso_hom_of_unit (F.mapCompanion C₁) (F.mapCompanion C₂) _ ?_
  dsimp only [mapCompanion]
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a).inv (F.mapCell C₁.unit)
      (F.mapGlobular (C₁.uniqueUpToIso C₂).hom) (f₂₃ := F.map (𝟙 a)) (g₂₃ := F.map f),
    PrelaxDoubleFunctor.vcomp_mapGlobular,
    Companion.unit_vcomp_uniqueUpToIso_hom]

/-- The canonical comparison between `F.mapCompanion (Companion.id a)` and `Companion.id (F.obj a)`
is `F.mapUnit a`. -/
@[simp]
theorem mapCompanion_id_uniqueUpToIso_hom (F : OplaxDoubleFunctor D E) [F.IsNormal] (a : D) :
    ((F.mapCompanion (Companion.id a)).uniqueUpToIso
        ((Companion.id (F.obj a)).cast (F.map_id a).symm)).hom =
      F.mapUnit a := by
  refine (Companion.eq_uniqueUpToIso_hom_of_unit (F.mapCompanion (Companion.id a))
    ((Companion.id (F.obj a)).cast (F.map_id a).symm) (F.mapUnit a) ?_).symm
  dsimp only [mapCompanion, Companion.id, Companion.cast]
  rw [F.mapCell_id, PseudoDoubleCategory.vcomp_cast_right,
    PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a).inv (cellId (F.mapLoose (looseId a)))
      (F.mapUnit a) (f₂₃ := 𝟙 (F.obj a)) (g₂₃ := 𝟙 (F.obj a)),
    PseudoDoubleCategory.id_vcomp, ← F.mapUnitIso_hom a, Cell.eq_cast_iff_heq]
  exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ _ _
    (Category.comp_id _) (Category.comp_id _)).trans (heq_of_eq (F.mapUnitIso a).inv_hom_id)

private theorem mapCompanion_comp_interchange (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (C₁ : Companion f) (C₂ : Companion g)
    {f'' : F.obj a ⟶ F.obj a} {g'' : F.obj b ⟶ F.obj c}
    (hf : 𝟙 (F.obj a) ≫ F.map (𝟙 a) = f'') (hg : 𝟙 (F.obj b) ≫ F.map g = g'') :
    vcomp
      (hcomp (cellId (F.mapLoose C₁.loose)) (F.mapUnitIso b).inv)
      (hcomp ((cellId (F.mapLoose C₁.loose)).cast (F.map_id a).symm (F.map_id b).symm)
        (F.mapCell C₂.unit)) hf hg =
    (hcomp (cellId (F.mapLoose C₁.loose))
      (vcomp (F.mapUnitIso b).inv (F.mapCell C₂.unit)
        ((Category.id_comp _).trans (F.map_id b)) (Category.id_comp _))).cast
      (by rw [← hf, Category.id_comp, F.map_id]) (by rw [← hg, Category.id_comp]) := by
  obtain rfl : f'' = 𝟙 (F.obj a) := by rw [← hf, Category.id_comp, F.map_id]
  obtain rfl : g'' = F.map g := by rw [← hg, Category.id_comp]
  simp only [Cell.cast_rfl]
  have h2 :
      vcomp (cellId (F.mapLoose C₁.loose))
        ((cellId (F.mapLoose C₁.loose)).cast (F.map_id a).symm (F.map_id b).symm)
        ((Category.id_comp _).trans (F.map_id a)) ((Category.id_comp _).trans (F.map_id b)) =
      cellId (F.mapLoose C₁.loose) := by
    rw [PseudoDoubleCategory.vcomp_cast_right, PseudoDoubleCategory.id_vcomp]
  calc
    vcomp
        (hcomp (cellId (F.mapLoose C₁.loose)) (F.mapUnitIso b).inv)
        (hcomp ((cellId (F.mapLoose C₁.loose)).cast (F.map_id a).symm (F.map_id b).symm)
          (F.mapCell C₂.unit))
        ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _)
      = hcomp
          (vcomp (cellId (F.mapLoose C₁.loose))
            ((cellId (F.mapLoose C₁.loose)).cast (F.map_id a).symm (F.map_id b).symm)
            ((Category.id_comp _).trans (F.map_id a))
            ((Category.id_comp _).trans (F.map_id b)))
          (vcomp (F.mapUnitIso b).inv (F.mapCell C₂.unit)
            ((Category.id_comp _).trans (F.map_id b)) (Category.id_comp _)) := by
          rw [PseudoDoubleCategory.interchange]
    _ = _ := by rw [h2]

/-- Under a normal oplax double functor, the composition comparison `F.mapComp` on two companions
is the canonical comparison isomorphism between `F.mapCompanion (C₁.comp C₂)` and
`(F.mapCompanion C₁).comp (F.mapCompanion C₂)`. -/
theorem mapCompanion_comp_uniqueUpToIso_hom (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (C₁ : Companion f) (C₂ : Companion g) :
    ((F.mapCompanion (C₁.comp C₂)).uniqueUpToIso
        (((F.mapCompanion C₁).comp (F.mapCompanion C₂)).cast (F.map_comp f g).symm)).hom =
      F.mapComp C₁.loose C₂.loose := by
  refine (Companion.eq_uniqueUpToIso_hom_of_unit (F.mapCompanion (C₁.comp C₂))
    (((F.mapCompanion C₁).comp (F.mapCompanion C₂)).cast (F.map_comp f g).symm)
    (F.mapComp C₁.loose C₂.loose) ?_).symm
  dsimp only [mapCompanion, Companion.comp, Companion.cast]
  have hW {f'' : F.obj a ⟶ F.obj a} {g'' : F.obj b ⟶ F.obj b}
      (hf : 𝟙 (F.obj a) ≫ 𝟙 (F.obj a) = f'') (hg : 𝟙 (F.obj b) ≫ 𝟙 (F.obj b) = g'') :
      vcomp (rightUnitorInv (F.mapLoose C₁.loose))
        (Globular.whiskerLeft (F.mapLoose C₁.loose) ((F.mapUnitIso b).inv : Globular _ _)) hf hg =
      vcomp (F.mapGlobular (rightUnitorInv C₁.loose)) (F.mapComp C₁.loose (looseId b)) hf hg :=
    vcomp_eq_of_globular _ _ _ _ (rightUnitorInv_vcomp_whiskerLeft_mapUnitIso_inv F C₁.loose) hf hg
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a).inv,
    F.mapCell_vcomp, F.mapCell_vcomp,
    PseudoDoubleCategory.vcomp_assoc (F.mapCell C₁.unit)
      (f₂₃ := F.map (𝟙 a)) (g₂₃ := F.map g),
    PseudoDoubleCategory.vcomp_assoc (F.mapCell C₁.unit)
      (f₂₃ := F.map (𝟙 a)) (g₂₃ := F.map g),
    PseudoDoubleCategory.vcomp_assoc (F.mapCell (rightUnitorInv C₁.loose))
      (f₂₃ := F.map (𝟙 a)) (g₂₃ := F.map g),
    F.mapComp_naturality (cellId C₁.loose) C₂.unit,
    ← PseudoDoubleCategory.vcomp_assoc (F.mapCell (rightUnitorInv C₁.loose)) (F.mapComp _ _) _
      (Category.comp_id _) (Category.comp_id _)
      (Category.id_comp _) (Category.id_comp _)
      (by simp only [F.map_id, Category.comp_id])
      (by simp only [F.map_id, Category.id_comp]),
    F.mapCell_globular (rightUnitorInv C₁.loose), PseudoDoubleCategory.vcomp_cast_left]
  rw [← hW]
  rw [PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (F.mapLoose C₁.loose))
      (Globular.whiskerLeft (F.mapLoose C₁.loose) (F.mapUnitIso b).inv) _
      ((Category.id_comp _).trans (F.map_id a).symm)
      ((Category.id_comp _).trans (F.map_id b).symm)
      ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _)
      (by simp only [F.map_id, Category.comp_id])
      (by simp only [F.map_id, Category.id_comp]),
    F.mapCell_id, Globular.whiskerLeft_def, mapCompanion_comp_interchange F C₁ C₂,
    PseudoDoubleCategory.vcomp_cast_right]
  rw [Cell.eq_cast_iff_heq]
  exact vcomp_right4_heq_left4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The composition comparison `F.mapComp` of a normal oplax double functor is invertible on any
pair of companions. -/
instance isIsoCell_mapComp_of_companion (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (C₁ : Companion f) (C₂ : Companion g) :
    IsIsoCell (F.mapComp C₁.loose C₂.loose) := by
  rw [← mapCompanion_comp_uniqueUpToIso_hom F C₁ C₂]
  exact CellIso.isIsoCell _

@[simp]
theorem id_mapCompanion {a b : D} {f : a ⟶ b} (C : Companion f) :
    (OplaxDoubleFunctor.id D).mapCompanion C = C := by
  refine Companion.ext_of_counit rfl (heq_of_eq ?_)
  dsimp only [mapCompanion]
  simp only [id_mapUnit]
  exact PseudoDoubleCategory.vcomp_id _

@[simp]
theorem comp_mapCompanion (F : OplaxDoubleFunctor D E) (G : OplaxDoubleFunctor E K)
    [F.IsNormal] [G.IsNormal] {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.comp G).mapCompanion C = G.mapCompanion (F.mapCompanion C) := by
  refine Companion.ext_of_counit rfl (heq_of_eq ?_)
  dsimp only [mapCompanion]
  rw [comp_mapUnit]
  dsimp only [OplaxDoubleFunctor.comp, PrelaxDoubleFunctor.comp, Functor.comp]
  simp only [Globular.comp_def, PrelaxDoubleFunctor.mapGlobular_def, G.mapCell_vcomp,
    PseudoDoubleCategory.vcomp_cast_left]
  exact (PseudoDoubleCategory.vcomp_assoc (G.mapCell (F.mapCell C.counit))
    (G.mapCell (F.mapUnit b)) (G.mapUnit (F.obj b))
    (f₁₂ := G.map (F.map f)) (g₁₂ := G.map (𝟙 (F.obj b)))
    (by rw [← G.map_comp, Category.comp_id])
    (by rw [← G.map_comp, Category.comp_id, F.map_id]) _ _ _ _ _ _).symm

end Companion

section Conjoint

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]

private theorem mapConjoint_unit_vcomp_counit (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    vcomp
      (vcomp (F.mapUnitIso a).inv (F.mapCell C.unit)
        (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a)))
      (vcomp (F.mapCell C.counit) (F.mapUnit b)
        ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _))
      (Category.comp_id _) (Category.id_comp _) = unitCell (F.map f) := by
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a).inv (F.mapCell C.unit) _
      (f₂₃ := F.map f) (g₂₃ := F.map f),
    ← PseudoDoubleCategory.vcomp_assoc (F.mapCell C.unit) (F.mapCell C.counit) (F.mapUnit b)
      (f₁₂ := F.map f) (g₁₂ := F.map f),
    ← F.mapCell_vcomp C.unit C.counit (Category.comp_id f) (Category.id_comp f),
    C.unit_vcomp_counit, F.mapUnit_naturality f,
    ← PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a).inv (F.mapUnit a) (unitCell (F.map f))
      (f₁₂ := 𝟙 (F.obj a)) (g₁₂ := 𝟙 (F.obj a)),
    ← F.mapUnitIso_hom a, (F.mapUnitIso a).inv_hom_id, PseudoDoubleCategory.id_vcomp]

private theorem mapConjoint_hcomp_w2 (F : OplaxDoubleFunctor D E)
    {a b : D} (m : Loose b a) {f₁₂ f : F.obj b ⟶ F.obj b} {g₁₂ g : F.obj a ⟶ F.obj a}
    (hf₁ : 𝟙 (F.obj b) ≫ 𝟙 (F.obj b) = f₁₂) (hg₁ : 𝟙 (F.obj a) ≫ 𝟙 (F.obj a) = g₁₂)
    (hf₂ : f₁₂ ≫ 𝟙 (F.obj b) = f) (hg₂ : g₁₂ ≫ 𝟙 (F.obj a) = g) :
    vcomp (vcomp (F.mapComp (looseId b) m)
        (Globular.whiskerRight (F.mapUnit b) (F.mapLoose m)) hf₁ hg₁)
      (leftUnitor (F.mapLoose m)) hf₂ hg₂ =
    (F.mapGlobular (leftUnitor m)).cast
      (by rw [← hf₂, ← hf₁, Category.id_comp, Category.id_comp])
      (by rw [← hg₂, ← hg₁, Category.id_comp, Category.id_comp]) :=
  vcomp_globular_right_eq _ _ _ _ (F.mapUnit_left m) hf₁ hg₁ hf₂ hg₂

private theorem mapConjoint_hcomp_w1 (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} (m : Loose b a) {f'' : F.obj b ⟶ F.obj b} {g'' : F.obj a ⟶ F.obj a}
    (hf : 𝟙 (F.obj b) ≫ 𝟙 (F.obj b) = f'') (hg : 𝟙 (F.obj a) ≫ 𝟙 (F.obj a) = g'') :
    vcomp (rightUnitorInv (F.mapLoose m))
      (Globular.whiskerLeft (F.mapLoose m) ((F.mapUnitIso a).inv : Globular _ _)) hf hg =
    vcomp (F.mapGlobular (rightUnitorInv m)) (F.mapComp m (looseId a)) hf hg :=
  vcomp_eq_of_globular _ _ _ _ (rightUnitorInv_vcomp_whiskerLeft_mapUnitIso_inv F m) hf hg

private theorem mapConjoint_hcomp_counit_unit (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    vcomp (vcomp (rightUnitorInv (F.mapLoose C.loose))
        (hcomp
          (vcomp (F.mapCell C.counit) (F.mapUnit b)
            ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _))
          (vcomp (F.mapUnitIso a).inv (F.mapCell C.unit)
            (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a))))
        (Category.id_comp _) (Category.id_comp _))
      (leftUnitor (F.mapLoose C.loose)) (Category.id_comp _) (Category.id_comp _) =
      cellId (F.mapLoose C.loose) := by
  rw [hcomp_vcomp_globular_right_left (F.mapCell C.counit) (F.mapUnit b) (F.mapUnitIso a).inv
      (F.mapCell C.unit) ((Category.comp_id _).trans (F.map_id b))
      ((Category.id_comp _).trans (F.map_id a)),
    PseudoDoubleCategory.vcomp_assoc, PseudoDoubleCategory.vcomp_assoc,
    PseudoDoubleCategory.vcomp_assoc,
    ← PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (F.mapLoose C.loose))
      (Globular.whiskerLeft (F.mapLoose C.loose) (F.mapUnitIso a).inv),
    mapConjoint_hcomp_w1,
    PseudoDoubleCategory.vcomp_assoc (F.mapGlobular (rightUnitorInv C.loose))
      (F.mapComp C.loose (looseId a)),
    ← PseudoDoubleCategory.vcomp_assoc (F.mapComp C.loose (looseId a))
      (hcomp (F.mapCell C.counit) (F.mapCell C.unit))
      (f₁₂ := F.map (𝟙 b)) (g₁₂ := F.map (𝟙 a)),
    ← F.mapComp_naturality C.counit C.unit,
    PseudoDoubleCategory.vcomp_assoc (F.mapCell (hcomp C.counit C.unit))
      (F.mapComp (looseId b) C.loose),
    ← PseudoDoubleCategory.vcomp_assoc (F.mapComp (looseId b) C.loose)
      (Globular.whiskerRight (F.mapUnit b) (F.mapLoose C.loose))
      (leftUnitor (F.mapLoose C.loose)),
    mapConjoint_hcomp_w2 F C.loose, PseudoDoubleCategory.vcomp_cast_right,
    ← PseudoDoubleCategory.vcomp_assoc (F.mapGlobular (rightUnitorInv C.loose))
      (F.mapCell (hcomp C.counit C.unit)) (F.mapGlobular (leftUnitor C.loose))
      (Category.id_comp _) (Category.id_comp _) _ _
      (by rw [F.map_id, Category.id_comp]) (by rw [F.map_id, Category.id_comp]) _ _,
    PrelaxDoubleFunctor.mapGlobular_vcomp,
    PrelaxDoubleFunctor.mapGlobular_def, PseudoDoubleCategory.vcomp_cast_right,
    ← F.cast_mapCell_vcomp _ _ (Category.comp_id _) (Category.comp_id _)
      (F.map_id _) (F.map_id _),
    C.rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor, F.mapCell_id,
    Cell.cast_cast, Cell.cast_rfl]

/-- A normal oplax double functor preserves conjoints of tight arrows. -/
-- Body exposed so consumers can compute `unit`/`counit` types from `(F.mapConjoint C).loose`.
@[expose] noncomputable def mapConjoint (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Conjoint f) : Conjoint (F.map f) where
  loose := F.mapLoose C.loose
  counit := vcomp (F.mapCell C.counit) (F.mapUnit b)
    ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _)
  unit := vcomp (F.mapUnitIso a).inv (F.mapCell C.unit)
    (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a))
  unit_vcomp_counit := by exact mapConjoint_unit_vcomp_counit F C
  rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor := by
    exact mapConjoint_hcomp_counit_unit F C

@[simp]
theorem mapConjoint_loose (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    (F.mapConjoint C).loose = F.mapLoose C.loose :=
  rfl

@[simp]
theorem mapConjoint_unit (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    (F.mapConjoint C).unit =
      vcomp (F.mapUnitIso a).inv (F.mapCell C.unit)
        (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a)) :=
  (rfl)

@[simp]
theorem mapConjoint_counit (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    (F.mapConjoint C).counit =
      vcomp (F.mapCell C.counit) (F.mapUnit b)
        ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _) :=
  (rfl)

@[simp]
theorem mapConjoint_cast (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f g : a ⟶ b} (C : Conjoint f) (h : f = g) :
    F.mapConjoint (C.cast h) = (F.mapConjoint C).cast (congrArg F.map h) := by
  subst h
  simp

/-- Preserving conjoints sends canonical comparisons to canonical comparisons. -/
@[simp]
theorem mapConjoint_uniqueUpToIso_hom (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C₁ C₂ : Conjoint f) :
    F.mapGlobular (C₁.uniqueUpToIso C₂).hom =
      ((F.mapConjoint C₁).uniqueUpToIso (F.mapConjoint C₂)).hom := by
  refine Conjoint.eq_uniqueUpToIso_hom_of_unit (F.mapConjoint C₁) (F.mapConjoint C₂) _ ?_
  dsimp only [mapConjoint]
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a).inv (F.mapCell C₁.unit)
      (F.mapGlobular (C₁.uniqueUpToIso C₂).hom) (f₂₃ := F.map f) (g₂₃ := F.map (𝟙 a)),
    PrelaxDoubleFunctor.vcomp_mapGlobular,
    Conjoint.unit_vcomp_uniqueUpToIso_hom]

/-- The canonical comparison between `F.mapConjoint (Conjoint.id a)` and `Conjoint.id (F.obj a)`
is `F.mapUnit a`. -/
@[simp]
theorem mapConjoint_id_uniqueUpToIso_hom (F : OplaxDoubleFunctor D E) [F.IsNormal] (a : D) :
    ((F.mapConjoint (Conjoint.id a)).uniqueUpToIso
        ((Conjoint.id (F.obj a)).cast (F.map_id a).symm)).hom =
      F.mapUnit a := by
  refine (Conjoint.eq_uniqueUpToIso_hom_of_unit (F.mapConjoint (Conjoint.id a))
    ((Conjoint.id (F.obj a)).cast (F.map_id a).symm) (F.mapUnit a) ?_).symm
  dsimp only [mapConjoint, Conjoint.id, Conjoint.cast]
  rw [F.mapCell_id, PseudoDoubleCategory.vcomp_cast_right,
    PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a).inv (cellId (F.mapLoose (looseId a)))
      (F.mapUnit a) (f₂₃ := 𝟙 (F.obj a)) (g₂₃ := 𝟙 (F.obj a)),
    PseudoDoubleCategory.id_vcomp, ← F.mapUnitIso_hom a, Cell.eq_cast_iff_heq]
  exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ _ _
    (Category.comp_id _) (Category.comp_id _)).trans (heq_of_eq (F.mapUnitIso a).inv_hom_id)

private theorem mapConjoint_comp_interchange (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (C₁ : Conjoint f) (C₂ : Conjoint g)
    {f'' : F.obj b ⟶ F.obj c} {g'' : F.obj a ⟶ F.obj a}
    (hf : 𝟙 (F.obj b) ≫ F.map g = f'') (hg : 𝟙 (F.obj a) ≫ F.map (𝟙 a) = g'') :
    vcomp
      (hcomp (F.mapUnitIso b).inv (cellId (F.mapLoose C₁.loose)))
      (hcomp (F.mapCell C₂.unit)
        ((cellId (F.mapLoose C₁.loose)).cast (F.map_id b).symm (F.map_id a).symm)) hf hg =
    (hcomp
      (vcomp (F.mapUnitIso b).inv (F.mapCell C₂.unit)
        (Category.id_comp _) ((Category.id_comp _).trans (F.map_id b)))
      (cellId (F.mapLoose C₁.loose))).cast
      (by rw [← hf, Category.id_comp]) (by rw [← hg, Category.id_comp, F.map_id]) := by
  obtain rfl : f'' = F.map g := by rw [← hf, Category.id_comp]
  obtain rfl : g'' = 𝟙 (F.obj a) := by rw [← hg, Category.id_comp, F.map_id]
  simp only [Cell.cast_rfl]
  have h2 :
      vcomp (cellId (F.mapLoose C₁.loose))
        ((cellId (F.mapLoose C₁.loose)).cast (F.map_id b).symm (F.map_id a).symm)
        ((Category.id_comp _).trans (F.map_id b)) ((Category.id_comp _).trans (F.map_id a)) =
      cellId (F.mapLoose C₁.loose) := by
    rw [PseudoDoubleCategory.vcomp_cast_right, PseudoDoubleCategory.id_vcomp]
  calc
    vcomp
        (hcomp (F.mapUnitIso b).inv (cellId (F.mapLoose C₁.loose)))
        (hcomp (F.mapCell C₂.unit)
          ((cellId (F.mapLoose C₁.loose)).cast (F.map_id b).symm (F.map_id a).symm))
        (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a))
      = hcomp
          (vcomp (F.mapUnitIso b).inv (F.mapCell C₂.unit)
            (Category.id_comp _) ((Category.id_comp _).trans (F.map_id b)))
          (vcomp (cellId (F.mapLoose C₁.loose))
            ((cellId (F.mapLoose C₁.loose)).cast (F.map_id b).symm (F.map_id a).symm)
            ((Category.id_comp _).trans (F.map_id b))
            ((Category.id_comp _).trans (F.map_id a))) := by
          rw [PseudoDoubleCategory.interchange]
    _ = _ := by rw [h2]

/-- Under a normal oplax double functor, the composition comparison `F.mapComp` on two conjoints
is the canonical comparison isomorphism between `F.mapConjoint (C₁.comp C₂)` and
`(F.mapConjoint C₁).comp (F.mapConjoint C₂)`. -/
theorem mapConjoint_comp_uniqueUpToIso_hom (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (C₁ : Conjoint f) (C₂ : Conjoint g) :
    ((F.mapConjoint (C₁.comp C₂)).uniqueUpToIso
        (((F.mapConjoint C₁).comp (F.mapConjoint C₂)).cast (F.map_comp f g).symm)).hom =
      F.mapComp C₂.loose C₁.loose := by
  refine (Conjoint.eq_uniqueUpToIso_hom_of_unit (F.mapConjoint (C₁.comp C₂))
    (((F.mapConjoint C₁).comp (F.mapConjoint C₂)).cast (F.map_comp f g).symm)
    (F.mapComp C₂.loose C₁.loose) ?_).symm
  dsimp only [mapConjoint, Conjoint.comp, Conjoint.cast]
  have hW {f'' : F.obj b ⟶ F.obj b} {g'' : F.obj a ⟶ F.obj a}
      (hf : 𝟙 (F.obj b) ≫ 𝟙 (F.obj b) = f'') (hg : 𝟙 (F.obj a) ≫ 𝟙 (F.obj a) = g'') :
      vcomp (leftUnitorInv (F.mapLoose C₁.loose))
        (Globular.whiskerRight ((F.mapUnitIso b).inv : Globular _ _) (F.mapLoose C₁.loose)) hf hg =
      vcomp (F.mapGlobular (leftUnitorInv C₁.loose)) (F.mapComp (looseId b) C₁.loose) hf hg :=
    vcomp_eq_of_globular _ _ _ _ (leftUnitorInv_vcomp_whiskerRight_mapUnitIso_inv F C₁.loose) hf hg
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a).inv,
    F.mapCell_vcomp, F.mapCell_vcomp,
    PseudoDoubleCategory.vcomp_assoc (F.mapCell C₁.unit)
      (f₂₃ := F.map g) (g₂₃ := F.map (𝟙 a)),
    PseudoDoubleCategory.vcomp_assoc (F.mapCell C₁.unit)
      (f₂₃ := F.map g) (g₂₃ := F.map (𝟙 a)),
    PseudoDoubleCategory.vcomp_assoc (F.mapCell (leftUnitorInv C₁.loose))
      (f₂₃ := F.map g) (g₂₃ := F.map (𝟙 a)),
    F.mapComp_naturality C₂.unit (cellId C₁.loose),
    ← PseudoDoubleCategory.vcomp_assoc (F.mapCell (leftUnitorInv C₁.loose)) (F.mapComp _ _) _
      (Category.comp_id _) (Category.comp_id _)
      (Category.id_comp _) (Category.id_comp _)
      (by simp only [F.map_id, Category.id_comp])
      (by simp only [F.map_id, Category.comp_id]),
    F.mapCell_globular (leftUnitorInv C₁.loose), PseudoDoubleCategory.vcomp_cast_left]
  rw [← hW]
  rw [PseudoDoubleCategory.vcomp_assoc (leftUnitorInv (F.mapLoose C₁.loose))
      (Globular.whiskerRight (F.mapUnitIso b).inv (F.mapLoose C₁.loose)) _
      ((Category.id_comp _).trans (F.map_id b).symm)
      ((Category.id_comp _).trans (F.map_id a).symm)
      (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a))
      (by simp only [F.map_id, Category.id_comp])
      (by simp only [F.map_id, Category.comp_id]),
    F.mapCell_id, Globular.whiskerRight_def, mapConjoint_comp_interchange F C₁ C₂,
    PseudoDoubleCategory.vcomp_cast_right]
  rw [Cell.eq_cast_iff_heq]
  exact vcomp_right4_heq_left4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The composition comparison `F.mapComp` of a normal oplax double functor is invertible on any
pair of conjoints. -/
instance isIsoCell_mapComp_of_conjoint (F : OplaxDoubleFunctor D E) [F.IsNormal]
    {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (C₁ : Conjoint f) (C₂ : Conjoint g) :
    IsIsoCell (F.mapComp C₂.loose C₁.loose) := by
  rw [← mapConjoint_comp_uniqueUpToIso_hom F C₁ C₂]
  exact CellIso.isIsoCell _

@[simp]
theorem id_mapConjoint {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    (OplaxDoubleFunctor.id D).mapConjoint C = C := by
  refine Conjoint.ext_of_counit rfl (heq_of_eq ?_)
  dsimp only [mapConjoint]
  simp only [id_mapUnit]
  exact PseudoDoubleCategory.vcomp_id _

@[simp]
theorem comp_mapConjoint (F : OplaxDoubleFunctor D E) (G : OplaxDoubleFunctor E K)
    [F.IsNormal] [G.IsNormal] {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    (F.comp G).mapConjoint C = G.mapConjoint (F.mapConjoint C) := by
  refine Conjoint.ext_of_counit rfl (heq_of_eq ?_)
  dsimp only [mapConjoint]
  rw [comp_mapUnit]
  dsimp only [OplaxDoubleFunctor.comp, PrelaxDoubleFunctor.comp, Functor.comp]
  simp only [Globular.comp_def, PrelaxDoubleFunctor.mapGlobular_def, G.mapCell_vcomp,
    PseudoDoubleCategory.vcomp_cast_left]
  exact (PseudoDoubleCategory.vcomp_assoc (G.mapCell (F.mapCell C.counit))
    (G.mapCell (F.mapUnit b)) (G.mapUnit (F.obj b))
    (f₁₂ := G.map (𝟙 (F.obj b))) (g₁₂ := G.map (F.map f))
    (by rw [← G.map_comp, Category.comp_id, F.map_id])
    (by rw [← G.map_comp, Category.comp_id]) _ _ _ _ _ _).symm

end Conjoint

end OplaxDoubleFunctor

end TauCeti
