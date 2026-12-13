/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Comp
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Lax

/-!
# Preservation of companions and conjoints by normal lax double functors

A normal lax double functor `F : LaxDoubleFunctor D E` (`[F.IsNormal]`) carries a companion
`C : Companion f` of a tight arrow `f : a ⟶ b` to a companion `F.mapCompanion C` of `F.map f`,
whose unit and counit are obtained by composing `F.mapCell C.unit` and `F.mapCell C.counit` with
`F.mapUnit a` and `(F.mapUnitIso b).inv`. Dually, `F` carries a conjoint `C : Conjoint f` to a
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

private theorem vcomp_globular_left_eq {a b : D} {m n p q : Loose a b}
    (α : Globular m n) (β : Globular n p) (γ : Globular p q) (δ : Globular m q)
    (h : Globular.comp α (Globular.comp β γ) = δ)
    {f₁₂ f : a ⟶ a} {g₁₂ g : b ⟶ b}
    (hf₁ : 𝟙 a ≫ 𝟙 a = f₁₂) (hg₁ : 𝟙 b ≫ 𝟙 b = g₁₂)
    (hf₂ : 𝟙 a ≫ f₁₂ = f) (hg₂ : 𝟙 b ≫ g₁₂ = g) :
    vcomp α (vcomp β γ hf₁ hg₁) hf₂ hg₂ =
      δ.cast (by rw [← hf₂, ← hf₁, Category.id_comp, Category.id_comp])
        (by rw [← hg₂, ← hg₁, Category.id_comp, Category.id_comp]) := by
  obtain rfl : f₁₂ = 𝟙 a := hf₁.symm.trans (Category.id_comp _)
  obtain rfl : g₁₂ = 𝟙 b := hg₁.symm.trans (Category.id_comp _)
  obtain rfl : f = 𝟙 a := hf₂.symm.trans (Category.id_comp _)
  obtain rfl : g = 𝟙 b := hg₂.symm.trans (Category.id_comp _)
  simp only [Cell.cast_rfl]
  simpa only [Globular.comp_def] using h

end GlobularHelpers

/-! ### Normal lax double functors -/

namespace LaxDoubleFunctor

section Helpers

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]

private theorem leftUnitorInv_vcomp_whiskerRight_mapUnit_vcomp_mapComp
    (F : LaxDoubleFunctor D E) {a b : D} (m : Loose a b) :
    Globular.comp (leftUnitorInv (F.mapLoose m))
        (Globular.comp (Globular.whiskerRight (F.mapUnit a) (F.mapLoose m))
          (F.mapComp (looseId a) m)) =
      F.mapGlobular (leftUnitorInv m) := by
  rw [Globular.comp_def, ← leftUnitorIso_inv (F.mapLoose m), CellIso.inv_vcomp_eq_iff,
    ← leftUnitorIso_inv m, ← PrelaxDoubleFunctor.mapGlobularIso_inv, CellIso.eq_vcomp_inv_iff]
  simpa only [PrelaxDoubleFunctor.mapGlobularIso_hom, leftUnitorIso_hom,
    ← Globular.comp_def, Globular.comp_assoc] using F.mapUnit_left m

private theorem whiskerLeft_mapUnitIso_inv_vcomp_rightUnitor
    (F : LaxDoubleFunctor D E) [F.IsNormal] {a b : D} (m : Loose a b) :
    Globular.comp (Globular.whiskerLeft (F.mapLoose m) (F.mapUnitIso b).inv)
        (rightUnitor (F.mapLoose m)) =
      Globular.comp (F.mapComp m (looseId b)) (F.mapGlobular (rightUnitor m)) := by
  have h := congrArg (Globular.comp (Globular.whiskerLeft (F.mapLoose m) (F.mapUnitIso b).inv))
    (F.mapUnit_right m)
  rw [← Globular.comp_assoc, ← Globular.whiskerLeft_comp, ← F.mapUnitIso_hom b,
    Globular.comp_def (F.mapUnitIso b).inv, CellIso.inv_hom_id, ← Globular.id_def,
    Globular.whiskerLeft_id, Globular.id_comp] at h
  exact h.symm

private theorem rightUnitorInv_vcomp_whiskerLeft_mapUnit_vcomp_mapComp
    (F : LaxDoubleFunctor D E) {a b : D} (m : Loose a b) :
    Globular.comp (rightUnitorInv (F.mapLoose m))
        (Globular.comp (Globular.whiskerLeft (F.mapLoose m) (F.mapUnit b))
          (F.mapComp m (looseId b))) =
      F.mapGlobular (rightUnitorInv m) := by
  rw [Globular.comp_def, ← rightUnitorIso_inv (F.mapLoose m), CellIso.inv_vcomp_eq_iff,
    ← rightUnitorIso_inv m, ← PrelaxDoubleFunctor.mapGlobularIso_inv, CellIso.eq_vcomp_inv_iff]
  simpa only [PrelaxDoubleFunctor.mapGlobularIso_hom, rightUnitorIso_hom,
    ← Globular.comp_def, Globular.comp_assoc] using F.mapUnit_right m

private theorem whiskerRight_mapUnitIso_inv_vcomp_leftUnitor
    (F : LaxDoubleFunctor D E) [F.IsNormal] {a b : D} (m : Loose a b) :
    Globular.comp (Globular.whiskerRight (F.mapUnitIso a).inv (F.mapLoose m))
        (leftUnitor (F.mapLoose m)) =
      Globular.comp (F.mapComp (looseId a) m) (F.mapGlobular (leftUnitor m)) := by
  have h := congrArg (Globular.comp (Globular.whiskerRight (F.mapUnitIso a).inv (F.mapLoose m)))
    (F.mapUnit_left m)
  rw [← Globular.comp_assoc, ← Globular.comp_whiskerRight, ← F.mapUnitIso_hom a,
    Globular.comp_def (F.mapUnitIso a).inv, CellIso.inv_hom_id, ← Globular.id_def,
    Globular.id_whiskerRight, Globular.id_comp] at h
  exact h.symm

end Helpers

section Companion

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]

private theorem mapCompanion_unit_vcomp_counit (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    vcomp
      (vcomp (F.mapUnit a) (F.mapCell C.unit)
        ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _))
      (vcomp (F.mapCell C.counit) (F.mapUnitIso b).inv
        (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b)))
      (Category.id_comp _) (Category.comp_id _) = unitCell (F.map f) := by
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (F.mapCell C.unit) _
      (f₂₃ := F.map f) (g₂₃ := F.map f),
    ← PseudoDoubleCategory.vcomp_assoc (F.mapCell C.unit) (F.mapCell C.counit)
      (F.mapUnitIso b).inv (f₁₂ := F.map f) (g₁₂ := F.map f),
    ← F.mapCell_vcomp C.unit C.counit (Category.id_comp f) (Category.comp_id f),
    C.unit_vcomp_counit,
    ← PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (F.mapCell (unitCell f))
      (F.mapUnitIso b).inv (f₁₂ := F.map f) (g₁₂ := F.map f),
    ← F.mapUnit_naturality f,
    PseudoDoubleCategory.vcomp_assoc (unitCell (F.map f)) (F.mapUnit b) (F.mapUnitIso b).inv
      (f₂₃ := 𝟙 (F.obj b)) (g₂₃ := 𝟙 (F.obj b)),
    ← F.mapUnitIso_hom b, (F.mapUnitIso b).hom_inv_id, PseudoDoubleCategory.vcomp_id]

private theorem mapCompanion_hcomp_w2 (F : LaxDoubleFunctor D E)
    {a b : D} (m : Loose a b) {f₁₂ f : F.obj a ⟶ F.obj a} {g₁₂ g : F.obj b ⟶ F.obj b}
    (hf₁ : 𝟙 (F.obj a) ≫ 𝟙 (F.obj a) = f₁₂) (hg₁ : 𝟙 (F.obj b) ≫ 𝟙 (F.obj b) = g₁₂)
    (hf₂ : 𝟙 (F.obj a) ≫ f₁₂ = f) (hg₂ : 𝟙 (F.obj b) ≫ g₁₂ = g) :
    vcomp (leftUnitorInv (F.mapLoose m))
      (vcomp (Globular.whiskerRight (F.mapUnit a) (F.mapLoose m))
        (F.mapComp (looseId a) m) hf₁ hg₁) hf₂ hg₂ =
    (F.mapGlobular (leftUnitorInv m)).cast
      (by rw [← hf₂, ← hf₁, Category.id_comp, Category.id_comp])
      (by rw [← hg₂, ← hg₁, Category.id_comp, Category.id_comp]) :=
  vcomp_globular_left_eq _ _ _ _
    (by simpa only [Globular.comp_def] using
      leftUnitorInv_vcomp_whiskerRight_mapUnit_vcomp_mapComp F m)
    hf₁ hg₁ hf₂ hg₂

private theorem mapCompanion_hcomp_unit_counit (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    vcomp (vcomp (leftUnitorInv (F.mapLoose C.loose))
        (hcomp
          (vcomp (F.mapUnit a) (F.mapCell C.unit)
            ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _))
          (vcomp (F.mapCell C.counit) (F.mapUnitIso b).inv
            (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b))))
        (Category.id_comp _) (Category.id_comp _))
      (rightUnitor (F.mapLoose C.loose)) (Category.id_comp _) (Category.id_comp _) =
      cellId (F.mapLoose C.loose) := by
  have hW1 {f'' : F.obj a ⟶ F.obj a} {g'' : F.obj b ⟶ F.obj b}
      (hf : 𝟙 (F.obj a) ≫ 𝟙 (F.obj a) = f'') (hg : 𝟙 (F.obj b) ≫ 𝟙 (F.obj b) = g'') :
      vcomp (Globular.whiskerLeft (F.mapLoose C.loose) ((F.mapUnitIso b).inv : Globular _ _))
        (rightUnitor (F.mapLoose C.loose)) hf hg =
      vcomp (F.mapComp C.loose (looseId b)) (F.mapGlobular (rightUnitor C.loose)) hf hg :=
    vcomp_eq_of_globular _ _ _ _ (whiskerLeft_mapUnitIso_inv_vcomp_rightUnitor F C.loose) hf hg
  rw [hcomp_vcomp_globular_left_right (F.mapUnit a) (F.mapCell C.unit) (F.mapCell C.counit)
      (F.mapUnitIso b).inv ((Category.id_comp _).trans (F.map_id a))
      ((Category.comp_id _).trans (F.map_id b)),
    PseudoDoubleCategory.vcomp_assoc, PseudoDoubleCategory.vcomp_assoc,
    PseudoDoubleCategory.vcomp_assoc, hW1,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (F.mapCell C.unit) (F.mapCell C.counit))
      (F.mapComp C.loose (looseId b)) (F.mapGlobular (rightUnitor C.loose))
      (f₁₂ := F.map (𝟙 a)) (g₁₂ := F.map (𝟙 b)),
    F.mapComp_naturality C.unit C.counit,
    PseudoDoubleCategory.vcomp_assoc (F.mapComp (looseId a) C.loose)
      (F.mapCell (hcomp C.unit C.counit)) (F.mapGlobular (rightUnitor C.loose)),
    ← PseudoDoubleCategory.vcomp_assoc (Globular.whiskerRight (F.mapUnit a) (F.mapLoose C.loose))
      (F.mapComp (looseId a) C.loose),
    ← PseudoDoubleCategory.vcomp_assoc (leftUnitorInv (F.mapLoose C.loose))
      (vcomp (Globular.whiskerRight (F.mapUnit a) (F.mapLoose C.loose))
        (F.mapComp (looseId a) C.loose) _ _),
    mapCompanion_hcomp_w2 F C.loose, PseudoDoubleCategory.vcomp_cast_left,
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

/-- A normal lax double functor preserves companions of tight arrows. -/
-- Body exposed so consumers can compute `unit`/`counit` types from `(F.mapCompanion C).loose`.
@[expose] noncomputable def mapCompanion (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) : Companion (F.map f) where
  loose := F.mapLoose C.loose
  counit := vcomp (F.mapCell C.counit) (F.mapUnitIso b).inv
    (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b))
  unit := vcomp (F.mapUnit a) (F.mapCell C.unit)
    ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _)
  unit_vcomp_counit := by exact mapCompanion_unit_vcomp_counit F C
  leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor := by
    exact mapCompanion_hcomp_unit_counit F C

@[simp]
theorem mapCompanion_loose (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).loose = F.mapLoose C.loose :=
  rfl

@[simp]
theorem mapCompanion_unit (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).unit =
      vcomp (F.mapUnit a) (F.mapCell C.unit)
        ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _) :=
  (rfl)

@[simp]
theorem mapCompanion_counit (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).counit =
      vcomp (F.mapCell C.counit) (F.mapUnitIso b).inv
        (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b)) :=
  (rfl)

@[simp]
theorem mapCompanion_cast (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f g : a ⟶ b} (C : Companion f) (h : f = g) :
    F.mapCompanion (C.cast h) = (F.mapCompanion C).cast (congrArg F.map h) := by
  subst h
  simp

/-- Preserving companions sends canonical comparisons to canonical comparisons. -/
@[simp]
theorem mapCompanion_uniqueUpToIso_hom (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C₁ C₂ : Companion f) :
    F.mapGlobular (C₁.uniqueUpToIso C₂).hom =
      ((F.mapCompanion C₁).uniqueUpToIso (F.mapCompanion C₂)).hom := by
  refine Companion.eq_uniqueUpToIso_hom_of_unit (F.mapCompanion C₁) (F.mapCompanion C₂) _ ?_
  dsimp only [mapCompanion]
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (F.mapCell C₁.unit)
      (F.mapGlobular (C₁.uniqueUpToIso C₂).hom) (f₂₃ := F.map (𝟙 a)) (g₂₃ := F.map f),
    PrelaxDoubleFunctor.vcomp_mapGlobular, Companion.unit_vcomp_uniqueUpToIso_hom]

/-- The canonical comparison between `F.mapCompanion (Companion.id a)` and `Companion.id (F.obj a)`
is `(F.mapUnitIso a).inv`. -/
@[simp]
theorem mapCompanion_id_uniqueUpToIso_hom (F : LaxDoubleFunctor D E) [F.IsNormal] (a : D) :
    ((F.mapCompanion (Companion.id a)).uniqueUpToIso
        ((Companion.id (F.obj a)).cast (F.map_id a).symm)).hom =
      (F.mapUnitIso a).inv := by
  refine (Companion.eq_uniqueUpToIso_hom_of_unit (F.mapCompanion (Companion.id a))
    ((Companion.id (F.obj a)).cast (F.map_id a).symm) (F.mapUnitIso a).inv ?_).symm
  dsimp only [mapCompanion, Companion.id, Companion.cast]
  rw [F.mapCell_id, PseudoDoubleCategory.vcomp_cast_right,
    PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (cellId (F.mapLoose (looseId a)))
      (F.mapUnitIso a).inv (f₂₃ := 𝟙 (F.obj a)) (g₂₃ := 𝟙 (F.obj a)),
    PseudoDoubleCategory.id_vcomp, ← F.mapUnitIso_hom a, Cell.eq_cast_iff_heq]
  exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ _ _
    (Category.comp_id _) (Category.comp_id _)).trans (heq_of_eq (F.mapUnitIso a).hom_inv_id)

private theorem mapCompanion_comp_interchange (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (C₁ : Companion f) (C₂ : Companion g)
    {f'' : F.obj a ⟶ F.obj b} {g'' : F.obj c ⟶ F.obj c}
    (hf : F.map f ≫ 𝟙 (F.obj b) = f'') (hg : F.map (𝟙 c) ≫ 𝟙 (F.obj c) = g'') :
    vcomp
      (hcomp (F.mapCell C₁.counit)
        ((cellId (F.mapLoose C₂.loose)).cast (F.map_id b).symm (F.map_id c).symm))
      (hcomp (F.mapUnitIso b).inv (cellId (F.mapLoose C₂.loose))) hf hg =
    (hcomp
      (vcomp (F.mapCell C₁.counit) (F.mapUnitIso b).inv
        (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b)))
      (cellId (F.mapLoose C₂.loose))).cast
      (by rw [← hf, Category.comp_id]) (by rw [← hg, Category.comp_id, F.map_id]) := by
  obtain rfl : f'' = F.map f := by rw [← hf, Category.comp_id]
  obtain rfl : g'' = 𝟙 (F.obj c) := by rw [← hg, Category.comp_id, F.map_id]
  simp only [Cell.cast_rfl]
  have h2 :
      vcomp ((cellId (F.mapLoose C₂.loose)).cast (F.map_id b).symm (F.map_id c).symm)
        (cellId (F.mapLoose C₂.loose))
        ((Category.comp_id _).trans (F.map_id b)) ((Category.comp_id _).trans (F.map_id c)) =
      cellId (F.mapLoose C₂.loose) := by
    rw [PseudoDoubleCategory.vcomp_cast_left, PseudoDoubleCategory.vcomp_id]
  calc
    vcomp
        (hcomp (F.mapCell C₁.counit)
          ((cellId (F.mapLoose C₂.loose)).cast (F.map_id b).symm (F.map_id c).symm))
        (hcomp (F.mapUnitIso b).inv (cellId (F.mapLoose C₂.loose)))
        (Category.comp_id _) ((Category.comp_id _).trans (F.map_id c))
      = hcomp
          (vcomp (F.mapCell C₁.counit) (F.mapUnitIso b).inv
            (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b)))
          (vcomp ((cellId (F.mapLoose C₂.loose)).cast (F.map_id b).symm (F.map_id c).symm)
            (cellId (F.mapLoose C₂.loose))
            ((Category.comp_id _).trans (F.map_id b))
            ((Category.comp_id _).trans (F.map_id c))) := by
          rw [PseudoDoubleCategory.interchange]
    _ = _ := by rw [h2]

/-- Under a normal lax double functor, the composition comparison `F.mapComp` on two companions
is the canonical comparison isomorphism between `(F.mapCompanion C₁).comp (F.mapCompanion C₂)` and
`F.mapCompanion (C₁.comp C₂)`. -/
theorem mapCompanion_comp_uniqueUpToIso_hom (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (C₁ : Companion f) (C₂ : Companion g) :
    ((((F.mapCompanion C₁).comp (F.mapCompanion C₂)).cast (F.map_comp f g).symm).uniqueUpToIso
        (F.mapCompanion (C₁.comp C₂))).hom =
      F.mapComp C₁.loose C₂.loose := by
  refine (Companion.eq_uniqueUpToIso_hom_of_counit
    (((F.mapCompanion C₁).comp (F.mapCompanion C₂)).cast (F.map_comp f g).symm)
    (F.mapCompanion (C₁.comp C₂)) (F.mapComp C₁.loose C₂.loose) ?_).symm
  dsimp only [mapCompanion, Companion.comp, Companion.cast]
  have hW {f'' : F.obj b ⟶ F.obj b} {g'' : F.obj c ⟶ F.obj c}
      (hf : 𝟙 (F.obj b) ≫ 𝟙 (F.obj b) = f'') (hg : 𝟙 (F.obj c) ≫ 𝟙 (F.obj c) = g'') :
      vcomp (Globular.whiskerRight ((F.mapUnitIso b).inv : Globular _ _) (F.mapLoose C₂.loose))
        (leftUnitor (F.mapLoose C₂.loose)) hf hg =
      vcomp (F.mapComp (looseId b) C₂.loose) (F.mapGlobular (leftUnitor C₂.loose)) hf hg :=
    vcomp_eq_of_globular _ _ _ _ (whiskerRight_mapUnitIso_inv_vcomp_leftUnitor F C₂.loose) hf hg
  rw [← PseudoDoubleCategory.vcomp_assoc (F.mapComp C₁.loose C₂.loose) _ (F.mapUnitIso c).inv
      (f₁₂ := F.map (f ≫ g)) (g₁₂ := F.map (𝟙 c)),
    F.mapCell_vcomp, F.mapCell_vcomp,
    ← PseudoDoubleCategory.vcomp_assoc (F.mapComp C₁.loose C₂.loose)
      (vcomp (F.mapCell (hcomp C₁.counit (cellId C₂.loose)))
        (F.mapCell (leftUnitor C₂.loose)) _ _)
      (F.mapCell C₂.counit) (f₁₂ := F.map f) (g₁₂ := F.map (𝟙 c)),
    ← PseudoDoubleCategory.vcomp_assoc (F.mapComp C₁.loose C₂.loose)
      (F.mapCell (hcomp C₁.counit (cellId C₂.loose)))
      (F.mapCell (leftUnitor C₂.loose)) (f₁₂ := F.map f) (g₁₂ := F.map (𝟙 c)),
    ← F.mapComp_naturality C₁.counit (cellId C₂.loose),
    PseudoDoubleCategory.vcomp_assoc (hcomp (F.mapCell C₁.counit) (F.mapCell (cellId C₂.loose)))
      (F.mapComp (looseId b) C₂.loose) (F.mapCell (leftUnitor C₂.loose))
      (f₂₃ := F.map (𝟙 b)) (g₂₃ := F.map (𝟙 c)),
    F.mapCell_globular (leftUnitor C₂.loose), PseudoDoubleCategory.vcomp_cast_right]
  rw [← hW]
  rw [← PseudoDoubleCategory.vcomp_assoc (hcomp (F.mapCell C₁.counit) (F.mapCell (cellId C₂.loose)))
      (Globular.whiskerRight (F.mapUnitIso b).inv (F.mapLoose C₂.loose))
      (leftUnitor (F.mapLoose C₂.loose))
      (Category.comp_id _) ((Category.comp_id _).trans (F.map_id c)) _ _
      (Category.comp_id _) (by rw [F.map_id, Category.comp_id]) _ _,
    F.mapCell_id, Globular.whiskerRight_def, mapCompanion_comp_interchange F C₁ C₂,
    PseudoDoubleCategory.vcomp_cast_left,
    PseudoDoubleCategory.vcomp_assoc _ (F.mapCell C₂.counit) (F.mapUnitIso c).inv
      (f₂₃ := F.map g) (g₂₃ := 𝟙 (F.obj c))]
  rw [Cell.eq_cast_iff_heq]
  exact PseudoDoubleCategory.vcomp_heq_of_heq (D := E) rfl rfl rfl rfl (F.map_id c) rfl rfl
    (PseudoDoubleCategory.vcomp_heq_vcomp _ _ _ _ _ _) HEq.rfl _ _ _ _

/-- The composition comparison `F.mapComp` of a normal lax double functor is invertible on any
pair of companions. -/
instance isIsoCell_mapComp_of_companion (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (C₁ : Companion f) (C₂ : Companion g) :
    IsIsoCell (F.mapComp C₁.loose C₂.loose) := by
  rw [← mapCompanion_comp_uniqueUpToIso_hom F C₁ C₂]
  exact CellIso.isIsoCell _

@[simp]
theorem id_mapCompanion {a b : D} {f : a ⟶ b} (C : Companion f) :
    (LaxDoubleFunctor.id D).mapCompanion C = C := by
  refine Companion.ext_of_unit rfl (heq_of_eq ?_)
  dsimp only [mapCompanion, LaxDoubleFunctor.id, PrelaxDoubleFunctor.id, Functor.id]
  simp

@[simp]
theorem comp_mapCompanion (F : LaxDoubleFunctor D E) (G : LaxDoubleFunctor E K)
    [F.IsNormal] [G.IsNormal] {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.comp G).mapCompanion C = G.mapCompanion (F.mapCompanion C) := by
  refine Companion.ext_of_unit rfl (heq_of_eq ?_)
  dsimp only [mapCompanion]
  rw [comp_mapUnit]
  dsimp only [LaxDoubleFunctor.comp, PrelaxDoubleFunctor.comp, Functor.comp]
  simp only [Globular.comp_def, PrelaxDoubleFunctor.mapGlobular_def, G.mapCell_vcomp,
    PseudoDoubleCategory.vcomp_cast_right]
  exact PseudoDoubleCategory.vcomp_assoc (G.mapUnit (F.obj a)) (G.mapCell (F.mapUnit a))
    (G.mapCell (F.mapCell C.unit)) _ _ (f₂₃ := G.map (𝟙 (F.obj a))) (g₂₃ := G.map (F.map f))
    (by rw [← G.map_comp, Category.id_comp, F.map_id])
    (by rw [← G.map_comp, Category.id_comp]) _ _ _ _

end Companion

section Conjoint

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]

private theorem mapConjoint_unit_vcomp_counit (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    vcomp
      (vcomp (F.mapUnit a) (F.mapCell C.unit)
        (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a)))
      (vcomp (F.mapCell C.counit) (F.mapUnitIso b).inv
        ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _))
      (Category.comp_id _) (Category.id_comp _) = unitCell (F.map f) := by
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (F.mapCell C.unit) _
      (f₂₃ := F.map f) (g₂₃ := F.map f),
    ← PseudoDoubleCategory.vcomp_assoc (F.mapCell C.unit) (F.mapCell C.counit)
      (F.mapUnitIso b).inv (f₁₂ := F.map f) (g₁₂ := F.map f),
    ← F.mapCell_vcomp C.unit C.counit (Category.comp_id f) (Category.id_comp f),
    C.unit_vcomp_counit,
    ← PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (F.mapCell (unitCell f))
      (F.mapUnitIso b).inv (f₁₂ := F.map f) (g₁₂ := F.map f),
    ← F.mapUnit_naturality f,
    PseudoDoubleCategory.vcomp_assoc (unitCell (F.map f)) (F.mapUnit b) (F.mapUnitIso b).inv
      (f₂₃ := 𝟙 (F.obj b)) (g₂₃ := 𝟙 (F.obj b)),
    ← F.mapUnitIso_hom b, (F.mapUnitIso b).hom_inv_id, PseudoDoubleCategory.vcomp_id]

private theorem mapConjoint_hcomp_w2 (F : LaxDoubleFunctor D E)
    {a b : D} (m : Loose b a) {f₁₂ f : F.obj b ⟶ F.obj b} {g₁₂ g : F.obj a ⟶ F.obj a}
    (hf₁ : 𝟙 (F.obj b) ≫ 𝟙 (F.obj b) = f₁₂) (hg₁ : 𝟙 (F.obj a) ≫ 𝟙 (F.obj a) = g₁₂)
    (hf₂ : 𝟙 (F.obj b) ≫ f₁₂ = f) (hg₂ : 𝟙 (F.obj a) ≫ g₁₂ = g) :
    vcomp (rightUnitorInv (F.mapLoose m))
      (vcomp (Globular.whiskerLeft (F.mapLoose m) (F.mapUnit a))
        (F.mapComp m (looseId a)) hf₁ hg₁) hf₂ hg₂ =
    (F.mapGlobular (rightUnitorInv m)).cast
      (by rw [← hf₂, ← hf₁, Category.id_comp, Category.id_comp])
      (by rw [← hg₂, ← hg₁, Category.id_comp, Category.id_comp]) :=
  vcomp_globular_left_eq _ _ _ _
    (by simpa only [Globular.comp_def] using
      rightUnitorInv_vcomp_whiskerLeft_mapUnit_vcomp_mapComp F m)
    hf₁ hg₁ hf₂ hg₂

private theorem mapConjoint_hcomp_counit_unit (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    vcomp (vcomp (rightUnitorInv (F.mapLoose C.loose))
        (hcomp
          (vcomp (F.mapCell C.counit) (F.mapUnitIso b).inv
            ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _))
          (vcomp (F.mapUnit a) (F.mapCell C.unit)
            (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a))))
        (Category.id_comp _) (Category.id_comp _))
      (leftUnitor (F.mapLoose C.loose)) (Category.id_comp _) (Category.id_comp _) =
      cellId (F.mapLoose C.loose) := by
  have hW1 {f'' : F.obj b ⟶ F.obj b} {g'' : F.obj a ⟶ F.obj a}
      (hf : 𝟙 (F.obj b) ≫ 𝟙 (F.obj b) = f'') (hg : 𝟙 (F.obj a) ≫ 𝟙 (F.obj a) = g'') :
      vcomp (Globular.whiskerRight ((F.mapUnitIso b).inv : Globular _ _) (F.mapLoose C.loose))
        (leftUnitor (F.mapLoose C.loose)) hf hg =
      vcomp (F.mapComp (looseId b) C.loose) (F.mapGlobular (leftUnitor C.loose)) hf hg :=
    vcomp_eq_of_globular _ _ _ _ (whiskerRight_mapUnitIso_inv_vcomp_leftUnitor F C.loose) hf hg
  rw [hcomp_vcomp_globular_right_left (F.mapCell C.counit) (F.mapUnitIso b).inv (F.mapUnit a)
      (F.mapCell C.unit) ((Category.comp_id _).trans (F.map_id b))
      ((Category.id_comp _).trans (F.map_id a)),
    PseudoDoubleCategory.vcomp_assoc, PseudoDoubleCategory.vcomp_assoc,
    PseudoDoubleCategory.vcomp_assoc, hW1,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (F.mapCell C.counit) (F.mapCell C.unit))
      (F.mapComp (looseId b) C.loose) (F.mapGlobular (leftUnitor C.loose))
      (f₁₂ := F.map (𝟙 b)) (g₁₂ := F.map (𝟙 a)),
    F.mapComp_naturality C.counit C.unit,
    PseudoDoubleCategory.vcomp_assoc (F.mapComp C.loose (looseId a))
      (F.mapCell (hcomp C.counit C.unit)) (F.mapGlobular (leftUnitor C.loose)),
    ← PseudoDoubleCategory.vcomp_assoc (Globular.whiskerLeft (F.mapLoose C.loose) (F.mapUnit a))
      (F.mapComp C.loose (looseId a)),
    ← PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (F.mapLoose C.loose))
      (vcomp (Globular.whiskerLeft (F.mapLoose C.loose) (F.mapUnit a))
        (F.mapComp C.loose (looseId a)) _ _),
    mapConjoint_hcomp_w2 F C.loose, PseudoDoubleCategory.vcomp_cast_left,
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

/-- A normal lax double functor preserves conjoints of tight arrows. -/
-- Body exposed so consumers can compute `unit`/`counit` types from `(F.mapConjoint C).loose`.
@[expose] noncomputable def mapConjoint (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Conjoint f) : Conjoint (F.map f) where
  loose := F.mapLoose C.loose
  counit := vcomp (F.mapCell C.counit) (F.mapUnitIso b).inv
    ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _)
  unit := vcomp (F.mapUnit a) (F.mapCell C.unit)
    (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a))
  unit_vcomp_counit := by exact mapConjoint_unit_vcomp_counit F C
  rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor := by
    exact mapConjoint_hcomp_counit_unit F C

@[simp]
theorem mapConjoint_loose (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    (F.mapConjoint C).loose = F.mapLoose C.loose :=
  rfl

@[simp]
theorem mapConjoint_unit (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    (F.mapConjoint C).unit =
      vcomp (F.mapUnit a) (F.mapCell C.unit)
        (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a)) :=
  (rfl)

@[simp]
theorem mapConjoint_counit (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    (F.mapConjoint C).counit =
      vcomp (F.mapCell C.counit) (F.mapUnitIso b).inv
        ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _) :=
  (rfl)

@[simp]
theorem mapConjoint_cast (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f g : a ⟶ b} (C : Conjoint f) (h : f = g) :
    F.mapConjoint (C.cast h) = (F.mapConjoint C).cast (congrArg F.map h) := by
  subst h
  simp

/-- Preserving conjoints sends canonical comparisons to canonical comparisons. -/
@[simp]
theorem mapConjoint_uniqueUpToIso_hom (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b : D} {f : a ⟶ b} (C₁ C₂ : Conjoint f) :
    F.mapGlobular (C₁.uniqueUpToIso C₂).hom =
      ((F.mapConjoint C₁).uniqueUpToIso (F.mapConjoint C₂)).hom := by
  refine Conjoint.eq_uniqueUpToIso_hom_of_unit (F.mapConjoint C₁) (F.mapConjoint C₂) _ ?_
  dsimp only [mapConjoint]
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (F.mapCell C₁.unit)
      (F.mapGlobular (C₁.uniqueUpToIso C₂).hom) (f₂₃ := F.map f) (g₂₃ := F.map (𝟙 a)),
    PrelaxDoubleFunctor.vcomp_mapGlobular,
    Conjoint.unit_vcomp_uniqueUpToIso_hom]

/-- The canonical comparison between `F.mapConjoint (Conjoint.id a)` and `Conjoint.id (F.obj a)`
is `(F.mapUnitIso a).inv`. -/
@[simp]
theorem mapConjoint_id_uniqueUpToIso_hom (F : LaxDoubleFunctor D E) [F.IsNormal] (a : D) :
    ((F.mapConjoint (Conjoint.id a)).uniqueUpToIso
        ((Conjoint.id (F.obj a)).cast (F.map_id a).symm)).hom =
      (F.mapUnitIso a).inv := by
  refine (Conjoint.eq_uniqueUpToIso_hom_of_unit (F.mapConjoint (Conjoint.id a))
    ((Conjoint.id (F.obj a)).cast (F.map_id a).symm) (F.mapUnitIso a).inv ?_).symm
  dsimp only [mapConjoint, Conjoint.id, Conjoint.cast]
  rw [F.mapCell_id, PseudoDoubleCategory.vcomp_cast_right,
    PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (cellId (F.mapLoose (looseId a)))
      (F.mapUnitIso a).inv (f₂₃ := 𝟙 (F.obj a)) (g₂₃ := 𝟙 (F.obj a)),
    PseudoDoubleCategory.id_vcomp, ← F.mapUnitIso_hom a, Cell.eq_cast_iff_heq]
  exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ _ _
    (Category.comp_id _) (Category.comp_id _)).trans (heq_of_eq (F.mapUnitIso a).hom_inv_id)

private theorem mapConjoint_comp_interchange (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (C₁ : Conjoint f) (C₂ : Conjoint g)
    {f'' : F.obj c ⟶ F.obj c} {g'' : F.obj a ⟶ F.obj b}
    (hf : F.map (𝟙 c) ≫ 𝟙 (F.obj c) = f'') (hg : F.map f ≫ 𝟙 (F.obj b) = g'') :
    vcomp
      (hcomp ((cellId (F.mapLoose C₂.loose)).cast (F.map_id c).symm (F.map_id b).symm)
        (F.mapCell C₁.counit))
      (hcomp (cellId (F.mapLoose C₂.loose)) (F.mapUnitIso b).inv) hf hg =
    (hcomp (cellId (F.mapLoose C₂.loose))
      (vcomp (F.mapCell C₁.counit) (F.mapUnitIso b).inv
        ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _))).cast
      (by rw [← hf, Category.comp_id, F.map_id]) (by rw [← hg, Category.comp_id]) := by
  obtain rfl : f'' = 𝟙 (F.obj c) := by rw [← hf, Category.comp_id, F.map_id]
  obtain rfl : g'' = F.map f := by rw [← hg, Category.comp_id]
  simp only [Cell.cast_rfl]
  have h2 :
      vcomp ((cellId (F.mapLoose C₂.loose)).cast (F.map_id c).symm (F.map_id b).symm)
        (cellId (F.mapLoose C₂.loose))
        ((Category.comp_id _).trans (F.map_id c)) ((Category.comp_id _).trans (F.map_id b)) =
      cellId (F.mapLoose C₂.loose) := by
    rw [PseudoDoubleCategory.vcomp_cast_left, PseudoDoubleCategory.vcomp_id]
  calc
    vcomp
        (hcomp ((cellId (F.mapLoose C₂.loose)).cast (F.map_id c).symm (F.map_id b).symm)
          (F.mapCell C₁.counit))
        (hcomp (cellId (F.mapLoose C₂.loose)) (F.mapUnitIso b).inv)
        ((Category.comp_id _).trans (F.map_id c)) (Category.comp_id _)
      = hcomp
          (vcomp ((cellId (F.mapLoose C₂.loose)).cast (F.map_id c).symm (F.map_id b).symm)
            (cellId (F.mapLoose C₂.loose))
            ((Category.comp_id _).trans (F.map_id c))
            ((Category.comp_id _).trans (F.map_id b)))
          (vcomp (F.mapCell C₁.counit) (F.mapUnitIso b).inv
            ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _)) := by
          rw [PseudoDoubleCategory.interchange]
    _ = _ := by rw [h2]

/-- Under a normal lax double functor, the composition comparison `F.mapComp` on two conjoints
is the canonical comparison isomorphism between `(F.mapConjoint C₁).comp (F.mapConjoint C₂)` and
`F.mapConjoint (C₁.comp C₂)`. -/
theorem mapConjoint_comp_uniqueUpToIso_hom (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (C₁ : Conjoint f) (C₂ : Conjoint g) :
    ((((F.mapConjoint C₁).comp (F.mapConjoint C₂)).cast (F.map_comp f g).symm).uniqueUpToIso
        (F.mapConjoint (C₁.comp C₂))).hom =
      F.mapComp C₂.loose C₁.loose := by
  refine (Conjoint.eq_uniqueUpToIso_hom_of_counit
    (((F.mapConjoint C₁).comp (F.mapConjoint C₂)).cast (F.map_comp f g).symm)
    (F.mapConjoint (C₁.comp C₂)) (F.mapComp C₂.loose C₁.loose) ?_).symm
  dsimp only [mapConjoint, Conjoint.comp, Conjoint.cast]
  have hW {f'' : F.obj c ⟶ F.obj c} {g'' : F.obj b ⟶ F.obj b}
      (hf : 𝟙 (F.obj c) ≫ 𝟙 (F.obj c) = f'') (hg : 𝟙 (F.obj b) ≫ 𝟙 (F.obj b) = g'') :
      vcomp (Globular.whiskerLeft (F.mapLoose C₂.loose) ((F.mapUnitIso b).inv : Globular _ _))
        (rightUnitor (F.mapLoose C₂.loose)) hf hg =
      vcomp (F.mapComp C₂.loose (looseId b)) (F.mapGlobular (rightUnitor C₂.loose)) hf hg :=
    vcomp_eq_of_globular _ _ _ _ (whiskerLeft_mapUnitIso_inv_vcomp_rightUnitor F C₂.loose) hf hg
  rw [← PseudoDoubleCategory.vcomp_assoc (F.mapComp C₂.loose C₁.loose) _ (F.mapUnitIso c).inv
      (f₁₂ := F.map (𝟙 c)) (g₁₂ := F.map (f ≫ g)),
    F.mapCell_vcomp, F.mapCell_vcomp,
    ← PseudoDoubleCategory.vcomp_assoc (F.mapComp C₂.loose C₁.loose)
      (vcomp (F.mapCell (hcomp (cellId C₂.loose) C₁.counit))
        (F.mapCell (rightUnitor C₂.loose)) _ _)
      (F.mapCell C₂.counit) (f₁₂ := F.map (𝟙 c)) (g₁₂ := F.map f),
    ← PseudoDoubleCategory.vcomp_assoc (F.mapComp C₂.loose C₁.loose)
      (F.mapCell (hcomp (cellId C₂.loose) C₁.counit))
      (F.mapCell (rightUnitor C₂.loose)) (f₁₂ := F.map (𝟙 c)) (g₁₂ := F.map f),
    ← F.mapComp_naturality (cellId C₂.loose) C₁.counit,
    PseudoDoubleCategory.vcomp_assoc (hcomp (F.mapCell (cellId C₂.loose)) (F.mapCell C₁.counit))
      (F.mapComp C₂.loose (looseId b)) (F.mapCell (rightUnitor C₂.loose))
      (f₂₃ := F.map (𝟙 c)) (g₂₃ := F.map (𝟙 b)),
    F.mapCell_globular (rightUnitor C₂.loose), PseudoDoubleCategory.vcomp_cast_right]
  rw [← hW]
  rw [← PseudoDoubleCategory.vcomp_assoc (hcomp (F.mapCell (cellId C₂.loose)) (F.mapCell C₁.counit))
      (Globular.whiskerLeft (F.mapLoose C₂.loose) (F.mapUnitIso b).inv)
      (rightUnitor (F.mapLoose C₂.loose))
      ((Category.comp_id _).trans (F.map_id c)) (Category.comp_id _) _ _
      (by rw [F.map_id, Category.comp_id]) (Category.comp_id _) _ _,
    F.mapCell_id, Globular.whiskerLeft_def, mapConjoint_comp_interchange F C₁ C₂,
    PseudoDoubleCategory.vcomp_cast_left,
    PseudoDoubleCategory.vcomp_assoc _ (F.mapCell C₂.counit) (F.mapUnitIso c).inv
      (f₂₃ := 𝟙 (F.obj c)) (g₂₃ := F.map g)]
  rw [Cell.eq_cast_iff_heq]
  exact PseudoDoubleCategory.vcomp_heq_of_heq (D := E) rfl rfl rfl (F.map_id c) rfl rfl rfl
    (PseudoDoubleCategory.vcomp_heq_vcomp _ _ _ _ _ _) HEq.rfl _ _ _ _

/-- The composition comparison `F.mapComp` of a normal lax double functor is invertible on any
pair of conjoints. -/
instance isIsoCell_mapComp_of_conjoint (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (C₁ : Conjoint f) (C₂ : Conjoint g) :
    IsIsoCell (F.mapComp C₂.loose C₁.loose) := by
  rw [← mapConjoint_comp_uniqueUpToIso_hom F C₁ C₂]
  exact CellIso.isIsoCell _

@[simp]
theorem id_mapConjoint {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    (LaxDoubleFunctor.id D).mapConjoint C = C := by
  refine Conjoint.ext_of_unit rfl (heq_of_eq ?_)
  dsimp only [mapConjoint]
  simp only [id_mapUnit]
  exact PseudoDoubleCategory.id_vcomp _

@[simp]
theorem comp_mapConjoint (F : LaxDoubleFunctor D E) (G : LaxDoubleFunctor E K)
    [F.IsNormal] [G.IsNormal] {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    (F.comp G).mapConjoint C = G.mapConjoint (F.mapConjoint C) := by
  refine Conjoint.ext_of_unit rfl (heq_of_eq ?_)
  dsimp only [mapConjoint]
  rw [comp_mapUnit]
  dsimp only [LaxDoubleFunctor.comp, PrelaxDoubleFunctor.comp, Functor.comp]
  simp only [Globular.comp_def, PrelaxDoubleFunctor.mapGlobular_def, G.mapCell_vcomp,
    PseudoDoubleCategory.vcomp_cast_right]
  exact PseudoDoubleCategory.vcomp_assoc (G.mapUnit (F.obj a)) (G.mapCell (F.mapUnit a))
    (G.mapCell (F.mapCell C.unit)) _ _ (f₂₃ := G.map (F.map f)) (g₂₃ := G.map (𝟙 (F.obj a)))
    (by rw [← G.map_comp, Category.id_comp])
    (by rw [← G.map_comp, Category.id_comp, F.map_id]) _ _ _ _

end Conjoint

end LaxDoubleFunctor

end TauCeti
