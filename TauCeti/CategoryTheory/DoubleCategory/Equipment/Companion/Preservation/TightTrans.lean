/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Preservation.Lax
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Preservation.Oplax
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Sliding.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.TightTrans.Lax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.TightTrans.Oplax

/-!
# Tight transformations on preserved companions and conjoints

Any lax or oplax tight transformation `τ : F ⟶ G` between normal double functors commutes with the
unit and counit cells of preserved companions and conjoints (`mapCompanion_unit_vcomp_appLoose`,
`appLoose_vcomp_mapCompanion_counit`, and their `Conjoint` counterparts), and is uniquely
determined on `C.loose` by either of those compatibility equations. Consequently, under the
sliding bijections `slideCompanionEquiv` and `slideConjointEquiv`, the loose component cell
`τ.appLoose C.loose` corresponds to the canonical isomorphism comparing the composites of the
preserved companions (resp. conjoints) with chosen companions (resp. conjoints) of the tight
components `τ.app a` and `τ.app b`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  §6 (paragraph after Example 6.4).
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

section TightTransHelpers

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]

private theorem vcomp_assoc'
    {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : D}
    {m₀ : Loose a₀ b₀} {m₁ : Loose a₁ b₁} {m₂ : Loose a₂ b₂} {m₃ : Loose a₃ b₃}
    {f₁ : a₀ ⟶ a₁} {g₁ : b₀ ⟶ b₁} {f₂ : a₁ ⟶ a₂} {g₂ : b₁ ⟶ b₂} {f₃ : a₂ ⟶ a₃} {g₃ : b₂ ⟶ b₃}
    {f₁₂ : a₀ ⟶ a₂} {g₁₂ : b₀ ⟶ b₂} {f₂₃ : a₁ ⟶ a₃} {g₂₃ : b₁ ⟶ b₃}
    {f₁₃ : a₀ ⟶ a₃} {g₁₃ : b₀ ⟶ b₃}
    (α : Cell m₀ m₁ f₁ g₁) (β : Cell m₁ m₂ f₂ g₂) (γ : Cell m₂ m₃ f₃ g₃)
    (hf₁₂ : f₁ ≫ f₂ = f₁₂) (hg₁₂ : g₁ ≫ g₂ = g₁₂)
    (hf₂₃ : f₂ ≫ f₃ = f₂₃) (hg₂₃ : g₂ ≫ g₃ = g₂₃)
    (hf₁₃ : f₁₂ ≫ f₃ = f₁₃) (hg₁₃ : g₁₂ ≫ g₃ = g₁₃) :
    vcomp (vcomp α β hf₁₂ hg₁₂) γ hf₁₃ hg₁₃ =
      vcomp α (vcomp β γ hf₂₃ hg₂₃)
        (by rw [← hf₂₃, ← Category.assoc, hf₁₂, hf₁₃])
        (by rw [← hg₂₃, ← Category.assoc, hg₁₂, hg₁₃]) :=
  PseudoDoubleCategory.vcomp_assoc α β γ hf₁₂ hg₁₂ hf₂₃ hg₂₃ hf₁₃ hg₁₃ _ _

private theorem slideCompanionEquiv_eq_uniqueUpToIso_of_counit
    {a b c d : D} {f : a ⟶ c} {g : b ⟶ d} {u : a ⟶ b} {v : c ⟶ d}
    (F₁ : Companion f) (F₂ : Companion g) (Ta : Companion u) (Tb : Companion v)
    (hsq : f ≫ v = u ≫ g) (α : Cell F₁.loose F₂.loose u v)
    (hα : vcomp α F₂.counit rfl (Category.comp_id v) =
      vcomp F₁.counit (unitCell v) hsq (Category.id_comp v)) :
    slideCompanionEquiv Ta Tb α =
      (((F₁.comp Tb).cast hsq).uniqueUpToIso (Ta.comp F₂)).hom := by
  refine Companion.eq_uniqueUpToIso_hom_of_counit ((F₁.comp Tb).cast hsq) (Ta.comp F₂) _ ?_
  dsimp only [Companion.cast, Companion.comp]
  rw [PseudoDoubleCategory.cast_vcomp,
    ← PseudoDoubleCategory.vcomp_assoc (slideCompanionEquiv Ta Tb α)
      (vcomp (hcomp Ta.counit (cellId F₂.loose)) (leftUnitor F₂.loose)
        (Category.comp_id u) (Category.comp_id (𝟙 d))) F₂.counit
      (f₁₂ := u) (g₁₂ := 𝟙 d),
    ← Restriction.ofCompanionLeft_cell Ta F₂.loose,
    slideCompanionEquiv_vcomp_ofCompanionLeft_cell,
    vcomp_assoc' (hcomp α Tb.counit) (rightUnitor F₂.loose) F₂.counit
      (Category.comp_id _) (Category.comp_id _)
      (Category.id_comp g) (Category.id_comp (𝟙 d)) _ _,
    ← PseudoDoubleCategory.rightUnitor_naturality F₂.counit,
    PseudoDoubleCategory.unitCell_id d,
    ← vcomp_assoc' (hcomp α Tb.counit)
      (hcomp F₂.counit (cellId (looseId d))) (rightUnitor (looseId d))
      rfl (Category.comp_id (𝟙 d)) (Category.comp_id g) (Category.comp_id (𝟙 d))
      (Category.comp_id _) (Category.comp_id _),
    ← PseudoDoubleCategory.interchange (hf := rfl) (hg := Category.comp_id v)
      (hh := Category.id_comp (𝟙 d)),
    PseudoDoubleCategory.vcomp_id, hα]
  nth_rw 1 [← PseudoDoubleCategory.id_vcomp Tb.counit]
  rw [PseudoDoubleCategory.interchange (hf := hsq) (hg := Category.id_comp v)
      (hh := Category.id_comp (𝟙 d)),
    vcomp_assoc' (hcomp F₁.counit (cellId Tb.loose))
      (hcomp (unitCell v) Tb.counit) (rightUnitor (looseId d))
      hsq (Category.comp_id (𝟙 d)) (Category.comp_id v) (Category.comp_id (𝟙 d)) _ _,
    ← leftUnitor_looseId_eq_rightUnitor_looseId,
    PseudoDoubleCategory.leftUnitor_naturality Tb.counit,
    ← vcomp_assoc' (hcomp F₁.counit (cellId Tb.loose))
      (leftUnitor Tb.loose) Tb.counit
      (Category.comp_id f) (Category.comp_id (𝟙 d))
      (Category.id_comp v) (Category.id_comp (𝟙 d)) _ _]

private theorem slideConjointEquiv_eq_uniqueUpToIso_of_counit
    {a b c d : D} {f : a ⟶ c} {g : b ⟶ d} {u : a ⟶ b} {v : c ⟶ d}
    (F₁ : Conjoint f) (F₂ : Conjoint g) (Ta : Conjoint u) (Tb : Conjoint v)
    (hsq : f ≫ v = u ≫ g) (α : Cell F₁.loose F₂.loose v u)
    (hα : vcomp α F₂.counit (Category.comp_id v) rfl =
      vcomp F₁.counit (unitCell v) (Category.id_comp v) hsq) :
    slideConjointEquiv Tb Ta α =
      (((F₁.comp Tb).cast hsq).uniqueUpToIso (Ta.comp F₂)).hom := by
  refine Conjoint.eq_uniqueUpToIso_hom_of_counit ((F₁.comp Tb).cast hsq) (Ta.comp F₂) _ ?_
  dsimp only [Conjoint.cast, Conjoint.comp]
  rw [PseudoDoubleCategory.cast_vcomp,
    ← PseudoDoubleCategory.vcomp_assoc (slideConjointEquiv Tb Ta α)
      (vcomp (hcomp (cellId F₂.loose) Ta.counit) (rightUnitor F₂.loose)
        (Category.comp_id (𝟙 d)) (Category.comp_id u)) F₂.counit
      (f₁₂ := 𝟙 d) (g₁₂ := u),
    ← Restriction.ofConjointRight_cell F₂.loose Ta,
    slideConjointEquiv_vcomp_ofConjointRight_cell,
    vcomp_assoc' (hcomp Tb.counit α) (leftUnitor F₂.loose) F₂.counit
      (Category.comp_id _) (Category.comp_id _)
      (Category.id_comp (𝟙 d)) (Category.id_comp g) _ _,
    ← PseudoDoubleCategory.leftUnitor_naturality F₂.counit,
    PseudoDoubleCategory.unitCell_id d,
    ← vcomp_assoc' (hcomp Tb.counit α)
      (hcomp (cellId (looseId d)) F₂.counit) (leftUnitor (looseId d))
      (Category.comp_id (𝟙 d)) rfl (Category.comp_id (𝟙 d)) (Category.comp_id g)
      (Category.comp_id _) (Category.comp_id _),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp (𝟙 d))
      (hg := Category.comp_id v) (hh := rfl),
    PseudoDoubleCategory.vcomp_id, hα]
  nth_rw 1 [← PseudoDoubleCategory.id_vcomp Tb.counit]
  rw [PseudoDoubleCategory.interchange (hf := Category.id_comp (𝟙 d))
      (hg := Category.id_comp v) (hh := hsq),
    vcomp_assoc' (hcomp (cellId Tb.loose) F₁.counit)
      (hcomp Tb.counit (unitCell v)) (leftUnitor (looseId d))
      (Category.comp_id (𝟙 d)) hsq (Category.comp_id (𝟙 d)) (Category.comp_id v) _ _,
    leftUnitor_looseId_eq_rightUnitor_looseId,
    PseudoDoubleCategory.rightUnitor_naturality Tb.counit,
    ← vcomp_assoc' (hcomp (cellId Tb.loose) F₁.counit)
      (rightUnitor Tb.loose) Tb.counit
      (Category.comp_id (𝟙 d)) (Category.comp_id f)
      (Category.id_comp (𝟙 d)) (Category.id_comp v) _ _]

end TightTransHelpers

namespace LaxTightTrans

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

theorem appLoose_looseId_vcomp_mapUnitIso_inv {F G : LaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : LaxTightTrans F G) (a : D) :
    vcomp (τ.appLoose (looseId a)) (G.mapUnitIso a).inv (Category.comp_id _) (Category.comp_id _) =
      vcomp (F.mapUnitIso a).inv (unitCell (τ.app a)) (Category.id_comp _) (Category.id_comp _) :=
  GlobularIso.inv_naturality (F.mapUnitIso a) (G.mapUnitIso a) _ _ (by simp)

/-- A lax tight transformation commutes with the units of companions preserved by normal lax
double functors. -/
theorem mapCompanion_unit_vcomp_appLoose {F G : LaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : LaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    vcomp (F.mapCompanion C).unit (τ.appLoose C.loose)
        (Category.id_comp (τ.app a)) (τ.naturality f) =
      vcomp (unitCell (τ.app a)) (G.mapCompanion C).unit (Category.comp_id (τ.app a)) rfl := by
  dsimp only [LaxDoubleFunctor.mapCompanion]
  rw [vcomp_assoc' (F.mapUnit a) (F.mapCell C.unit) (τ.appLoose C.loose)
      ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _)
      (τ.naturality (𝟙 a)) (τ.naturality f) (Category.id_comp _) (τ.naturality f),
    τ.naturality_cell C.unit,
    ← vcomp_assoc' (F.mapUnit a) (τ.appLoose (looseId a)) (G.mapCell C.unit)
      (Category.id_comp _) (Category.id_comp _) rfl rfl
      (by simp only [G.map_id, Category.comp_id]) rfl,
    τ.mapUnit_compat a,
    vcomp_assoc' (unitCell (τ.app a)) (G.mapUnit a) (G.mapCell C.unit)
      (Category.comp_id _) (Category.comp_id _)
      ((Category.id_comp _).trans (G.map_id a)) (Category.id_comp _)
      (by simp only [G.map_id, Category.comp_id]) rfl]

/-- A lax tight transformation commutes with the counits of companions preserved by normal lax
double functors. -/
theorem appLoose_vcomp_mapCompanion_counit {F G : LaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : LaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    vcomp (τ.appLoose C.loose) (G.mapCompanion C).counit rfl (Category.comp_id (τ.app b)) =
      vcomp (F.mapCompanion C).counit (unitCell (τ.app b))
        (τ.naturality f) (Category.id_comp (τ.app b)) := by
  dsimp only [LaxDoubleFunctor.mapCompanion]
  rw [← vcomp_assoc' (τ.appLoose C.loose) (G.mapCell C.counit) (G.mapUnitIso b).inv
      rfl rfl (Category.comp_id _) ((Category.comp_id _).trans (G.map_id b))
      (by simp only [Iso.refl_inv, Category.comp_id])
      (by simp only [Iso.refl_inv, G.map_id, Category.comp_id]),
    ← τ.naturality_cell C.counit,
    vcomp_assoc' (F.mapCell C.counit) (τ.appLoose (looseId b)) (G.mapUnitIso b).inv
      (τ.naturality f) (τ.naturality (𝟙 b)) (Category.comp_id _) (Category.comp_id _)
      (by simp only [Iso.refl_inv, Category.comp_id])
      (by simp only [Iso.refl_inv, G.map_id, Category.comp_id]),
    τ.appLoose_looseId_vcomp_mapUnitIso_inv b,
    ← vcomp_assoc' (F.mapCell C.counit) (F.mapUnitIso b).inv (unitCell (τ.app b))
      (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b))
      (Category.id_comp _) (Category.id_comp _)
      (τ.naturality f) (Category.id_comp (τ.app b))]

/-- Pasting `τ.appLoose C.loose` between `(F.mapCompanion C).unit` and `(G.mapCompanion C).counit`
yields `unitCell (τ.app a ≫ G.map f)`. -/
theorem mapCompanion_unit_vcomp_appLoose_vcomp_counit {F G : LaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : LaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    vcomp (vcomp (F.mapCompanion C).unit (τ.appLoose C.loose)
        (Category.id_comp (τ.app a)) (τ.naturality f))
      (G.mapCompanion C).counit rfl (Category.comp_id _) =
      unitCell (τ.app a ≫ G.map f) := by
  calc
    vcomp (vcomp (F.mapCompanion C).unit (τ.appLoose C.loose)
        (Category.id_comp (τ.app a)) (τ.naturality f))
      (G.mapCompanion C).counit rfl (Category.comp_id _)
      = vcomp (F.mapCompanion C).unit
          (vcomp (τ.appLoose C.loose) (G.mapCompanion C).counit rfl (Category.comp_id (τ.app b)))
          (Category.id_comp _) (τ.naturality f) :=
        vcomp_assoc' _ _ _ _ _ _ _ _ _
    _ = vcomp (F.mapCompanion C).unit
          (vcomp (F.mapCompanion C).counit (unitCell (τ.app b))
            (τ.naturality f) (Category.id_comp (τ.app b)))
          (Category.id_comp _) (τ.naturality f) :=
        congrArg (vcomp (F.mapCompanion C).unit · _ _) (τ.appLoose_vcomp_mapCompanion_counit C)
    _ = vcomp (vcomp (F.mapCompanion C).unit (F.mapCompanion C).counit
            (Category.id_comp _) (Category.comp_id _))
          (unitCell (τ.app b)) (τ.naturality f) (τ.naturality f) :=
        (vcomp_assoc' (F.mapCompanion C).unit (F.mapCompanion C).counit (unitCell (τ.app b))
          (Category.id_comp _) (Category.comp_id _)
          (τ.naturality f) (Category.id_comp (τ.app b))
          (τ.naturality f) (τ.naturality f)).symm
    _ = unitCell (τ.app a ≫ G.map f) := by
        rw [(F.mapCompanion C).unit_vcomp_counit,
          PseudoDoubleCategory.unitCell_comp (F.map f) (τ.app b) (τ.naturality f)]

/-- Under `slideCompanionEquiv`, the loose component `τ.appLoose C.loose` of a lax tight
transformation corresponds to the canonical isomorphism comparing `(F.mapCompanion C).comp Tb`
with `Ta.comp (G.mapCompanion C)`. -/
theorem slideCompanionEquiv_appLoose {F G : LaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : LaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Companion f)
    (Ta : Companion (τ.app a)) (Tb : Companion (τ.app b)) :
    slideCompanionEquiv Ta Tb (τ.appLoose C.loose) =
      ((((F.mapCompanion C).comp Tb).cast (τ.naturality f)).uniqueUpToIso
        (Ta.comp (G.mapCompanion C))).hom :=
  slideCompanionEquiv_eq_uniqueUpToIso_of_counit (F.mapCompanion C) (G.mapCompanion C) Ta Tb
    (τ.naturality f) (τ.appLoose C.loose) (τ.appLoose_vcomp_mapCompanion_counit C)

/-- The slid loose component `slideCompanionEquiv Ta Tb (τ.appLoose C.loose)` is invertible. -/
instance isIsoCell_slideCompanionEquiv_appLoose {F G : LaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : LaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Companion f)
    (Ta : Companion (τ.app a)) (Tb : Companion (τ.app b)) :
    IsIsoCell (slideCompanionEquiv Ta Tb (τ.appLoose C.loose)) := by
  rw [τ.slideCompanionEquiv_appLoose C Ta Tb]
  exact CellIso.isIsoCell _

/-- The loose component `τ.appLoose C.loose` on a companion is uniquely determined by commuting
with the unit cell of `F.mapCompanion C`. -/
theorem eq_appLoose_of_mapCompanion_unit {F G : LaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : LaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Companion f)
    (β : Cell (F.mapCompanion C).loose (G.mapCompanion C).loose (τ.app a) (τ.app b))
    (hβ : vcomp (F.mapCompanion C).unit β (Category.id_comp (τ.app a)) (τ.naturality f) =
      vcomp (unitCell (τ.app a)) (G.mapCompanion C).unit (Category.comp_id (τ.app a)) rfl) :
    β = τ.appLoose C.loose :=
  IsOpcartesianCell.vcomp_ext (F.mapCompanion C).unit
    (Category.id_comp (τ.app a)) (τ.naturality f)
    (hβ.trans (τ.mapCompanion_unit_vcomp_appLoose C).symm)

/-- The loose component `τ.appLoose C.loose` on a companion is uniquely determined by commuting
with the counit cell of `G.mapCompanion C`. -/
theorem eq_appLoose_of_mapCompanion_counit {F G : LaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : LaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Companion f)
    (β : Cell (F.mapCompanion C).loose (G.mapCompanion C).loose (τ.app a) (τ.app b))
    (hβ : vcomp β (G.mapCompanion C).counit rfl (Category.comp_id (τ.app b)) =
      vcomp (F.mapCompanion C).counit (unitCell (τ.app b))
        (τ.naturality f) (Category.id_comp (τ.app b))) :
    β = τ.appLoose C.loose :=
  IsCartesianCell.vcomp_ext (G.mapCompanion C).counit rfl (Category.comp_id (τ.app b))
    (hβ.trans (τ.appLoose_vcomp_mapCompanion_counit C).symm)

/-- A lax tight transformation commutes with the units of conjoints preserved by normal lax
double functors. -/
theorem mapConjoint_unit_vcomp_appLoose {F G : LaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : LaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    vcomp (F.mapConjoint C).unit (τ.appLoose C.loose)
        (τ.naturality f) (Category.id_comp (τ.app a)) =
      vcomp (unitCell (τ.app a)) (G.mapConjoint C).unit rfl (Category.comp_id (τ.app a)) := by
  dsimp only [LaxDoubleFunctor.mapConjoint]
  rw [vcomp_assoc' (F.mapUnit a) (F.mapCell C.unit) (τ.appLoose C.loose)
      (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a))
      (τ.naturality f) (τ.naturality (𝟙 a)) (τ.naturality f) (Category.id_comp _),
    τ.naturality_cell C.unit,
    ← vcomp_assoc' (F.mapUnit a) (τ.appLoose (looseId a)) (G.mapCell C.unit)
      (Category.id_comp _) (Category.id_comp _) rfl rfl
      rfl (by simp only [G.map_id, Category.comp_id]),
    τ.mapUnit_compat a,
    vcomp_assoc' (unitCell (τ.app a)) (G.mapUnit a) (G.mapCell C.unit)
      (Category.comp_id _) (Category.comp_id _)
      (Category.id_comp _) ((Category.id_comp _).trans (G.map_id a))
      rfl (by simp only [G.map_id, Category.comp_id])]

/-- A lax tight transformation commutes with the counits of conjoints preserved by normal lax
double functors. -/
theorem appLoose_vcomp_mapConjoint_counit {F G : LaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : LaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    vcomp (τ.appLoose C.loose) (G.mapConjoint C).counit (Category.comp_id (τ.app b)) rfl =
      vcomp (F.mapConjoint C).counit (unitCell (τ.app b))
        (Category.id_comp (τ.app b)) (τ.naturality f) := by
  dsimp only [LaxDoubleFunctor.mapConjoint]
  rw [← vcomp_assoc' (τ.appLoose C.loose) (G.mapCell C.counit) (G.mapUnitIso b).inv
      rfl rfl ((Category.comp_id _).trans (G.map_id b)) (Category.comp_id _)
      (by simp only [Iso.refl_inv, G.map_id, Category.comp_id])
      (by simp only [Iso.refl_inv, Category.comp_id]),
    ← τ.naturality_cell C.counit,
    vcomp_assoc' (F.mapCell C.counit) (τ.appLoose (looseId b)) (G.mapUnitIso b).inv
      (τ.naturality (𝟙 b)) (τ.naturality f) (Category.comp_id _) (Category.comp_id _)
      (by simp only [Iso.refl_inv, G.map_id, Category.comp_id])
      (by simp only [Iso.refl_inv, Category.comp_id]),
    τ.appLoose_looseId_vcomp_mapUnitIso_inv b,
    ← vcomp_assoc' (F.mapCell C.counit) (F.mapUnitIso b).inv (unitCell (τ.app b))
      ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _)
      (Category.id_comp _) (Category.id_comp _)
      (Category.id_comp (τ.app b)) (τ.naturality f)]

/-- Pasting `τ.appLoose C.loose` between `(F.mapConjoint C).unit` and `(G.mapConjoint C).counit`
yields `unitCell (τ.app a ≫ G.map f)`. -/
theorem mapConjoint_unit_vcomp_appLoose_vcomp_counit {F G : LaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : LaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    vcomp (vcomp (F.mapConjoint C).unit (τ.appLoose C.loose)
        (τ.naturality f) (Category.id_comp (τ.app a)))
      (G.mapConjoint C).counit (Category.comp_id _) rfl =
      unitCell (τ.app a ≫ G.map f) := by
  calc
    vcomp (vcomp (F.mapConjoint C).unit (τ.appLoose C.loose)
        (τ.naturality f) (Category.id_comp (τ.app a)))
      (G.mapConjoint C).counit (Category.comp_id _) rfl
      = vcomp (F.mapConjoint C).unit
          (vcomp (τ.appLoose C.loose) (G.mapConjoint C).counit (Category.comp_id (τ.app b)) rfl)
          (τ.naturality f) (Category.id_comp _) :=
        vcomp_assoc' _ _ _ _ _ _ _ _ _
    _ = vcomp (F.mapConjoint C).unit
          (vcomp (F.mapConjoint C).counit (unitCell (τ.app b))
            (Category.id_comp (τ.app b)) (τ.naturality f))
          (τ.naturality f) (Category.id_comp _) :=
        congrArg (vcomp (F.mapConjoint C).unit · _ _) (τ.appLoose_vcomp_mapConjoint_counit C)
    _ = vcomp (vcomp (F.mapConjoint C).unit (F.mapConjoint C).counit
            (Category.comp_id _) (Category.id_comp _))
          (unitCell (τ.app b)) (τ.naturality f) (τ.naturality f) :=
        (vcomp_assoc' (F.mapConjoint C).unit (F.mapConjoint C).counit (unitCell (τ.app b))
          (Category.comp_id _) (Category.id_comp _)
          (Category.id_comp (τ.app b)) (τ.naturality f)
          (τ.naturality f) (τ.naturality f)).symm
    _ = unitCell (τ.app a ≫ G.map f) := by
        rw [(F.mapConjoint C).unit_vcomp_counit,
          PseudoDoubleCategory.unitCell_comp (F.map f) (τ.app b) (τ.naturality f)]

/-- Under `slideConjointEquiv`, the loose component `τ.appLoose C.loose` of a lax tight
transformation corresponds to the canonical isomorphism comparing `(F.mapConjoint C).comp Tb`
with `Ta.comp (G.mapConjoint C)`. -/
theorem slideConjointEquiv_appLoose {F G : LaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : LaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Conjoint f)
    (Ta : Conjoint (τ.app a)) (Tb : Conjoint (τ.app b)) :
    slideConjointEquiv Tb Ta (τ.appLoose C.loose) =
      ((((F.mapConjoint C).comp Tb).cast (τ.naturality f)).uniqueUpToIso
        (Ta.comp (G.mapConjoint C))).hom :=
  slideConjointEquiv_eq_uniqueUpToIso_of_counit (F.mapConjoint C) (G.mapConjoint C) Ta Tb
    (τ.naturality f) (τ.appLoose C.loose) (τ.appLoose_vcomp_mapConjoint_counit C)

/-- The slid loose component `slideConjointEquiv Tb Ta (τ.appLoose C.loose)` is invertible. -/
instance isIsoCell_slideConjointEquiv_appLoose {F G : LaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : LaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Conjoint f)
    (Ta : Conjoint (τ.app a)) (Tb : Conjoint (τ.app b)) :
    IsIsoCell (slideConjointEquiv Tb Ta (τ.appLoose C.loose)) := by
  rw [τ.slideConjointEquiv_appLoose C Ta Tb]
  exact CellIso.isIsoCell _

/-- The loose component `τ.appLoose C.loose` on a conjoint is uniquely determined by commuting
with the unit cell of `F.mapConjoint C`. -/
theorem eq_appLoose_of_mapConjoint_unit {F G : LaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : LaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Conjoint f)
    (β : Cell (F.mapConjoint C).loose (G.mapConjoint C).loose (τ.app b) (τ.app a))
    (hβ : vcomp (F.mapConjoint C).unit β (τ.naturality f) (Category.id_comp (τ.app a)) =
      vcomp (unitCell (τ.app a)) (G.mapConjoint C).unit rfl (Category.comp_id (τ.app a))) :
    β = τ.appLoose C.loose :=
  IsOpcartesianCell.vcomp_ext (F.mapConjoint C).unit
    (τ.naturality f) (Category.id_comp (τ.app a))
    (hβ.trans (τ.mapConjoint_unit_vcomp_appLoose C).symm)

/-- The loose component `τ.appLoose C.loose` on a conjoint is uniquely determined by commuting
with the counit cell of `G.mapConjoint C`. -/
theorem eq_appLoose_of_mapConjoint_counit {F G : LaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : LaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Conjoint f)
    (β : Cell (F.mapConjoint C).loose (G.mapConjoint C).loose (τ.app b) (τ.app a))
    (hβ : vcomp β (G.mapConjoint C).counit (Category.comp_id (τ.app b)) rfl =
      vcomp (F.mapConjoint C).counit (unitCell (τ.app b))
        (Category.id_comp (τ.app b)) (τ.naturality f)) :
    β = τ.appLoose C.loose :=
  IsCartesianCell.vcomp_ext (G.mapConjoint C).counit (Category.comp_id (τ.app b)) rfl
    (hβ.trans (τ.appLoose_vcomp_mapConjoint_counit C).symm)

end LaxTightTrans

namespace OplaxTightTrans

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

theorem mapUnitIso_inv_vcomp_appLoose_looseId {F G : OplaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : OplaxTightTrans F G) (a : D) :
    vcomp (F.mapUnitIso a).inv (τ.appLoose (looseId a)) (Category.id_comp _) (Category.id_comp _) =
      vcomp (unitCell (τ.app a)) (G.mapUnitIso a).inv (Category.comp_id _) (Category.comp_id _) :=
  (GlobularIso.inv_naturality (F.mapUnitIso a) (G.mapUnitIso a) _ _ (by simp)).symm

/-- An oplax tight transformation commutes with the units of companions preserved by normal oplax
double functors. -/
theorem mapCompanion_unit_vcomp_appLoose {F G : OplaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : OplaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    vcomp (F.mapCompanion C).unit (τ.appLoose C.loose)
        (Category.id_comp (τ.app a)) (τ.naturality f) =
      vcomp (unitCell (τ.app a)) (G.mapCompanion C).unit (Category.comp_id (τ.app a)) rfl := by
  dsimp only [OplaxDoubleFunctor.mapCompanion]
  rw [vcomp_assoc' (F.mapUnitIso a).inv (F.mapCell C.unit) (τ.appLoose C.loose)
      ((Category.id_comp _).trans (F.map_id a)) (Category.id_comp _)
      (τ.naturality (𝟙 a)) (τ.naturality f) (Category.id_comp _) (τ.naturality f),
    τ.naturality_cell C.unit,
    ← vcomp_assoc' (F.mapUnitIso a).inv (τ.appLoose (looseId a)) (G.mapCell C.unit)
      (Category.id_comp _) (Category.id_comp _) rfl rfl
      (by simp only [G.map_id, Category.comp_id]) rfl,
    τ.mapUnitIso_inv_vcomp_appLoose_looseId a,
    vcomp_assoc' (unitCell (τ.app a)) (G.mapUnitIso a).inv (G.mapCell C.unit)
      (Category.comp_id _) (Category.comp_id _)
      ((Category.id_comp _).trans (G.map_id a)) (Category.id_comp _)
      (by simp only [G.map_id, Category.comp_id]) rfl]

/-- An oplax tight transformation commutes with the counits of companions preserved by normal oplax
double functors. -/
theorem appLoose_vcomp_mapCompanion_counit {F G : OplaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : OplaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    vcomp (τ.appLoose C.loose) (G.mapCompanion C).counit rfl (Category.comp_id (τ.app b)) =
      vcomp (F.mapCompanion C).counit (unitCell (τ.app b))
        (τ.naturality f) (Category.id_comp (τ.app b)) := by
  dsimp only [OplaxDoubleFunctor.mapCompanion]
  rw [← vcomp_assoc' (τ.appLoose C.loose) (G.mapCell C.counit) (G.mapUnit b)
      rfl rfl (Category.comp_id _) ((Category.comp_id _).trans (G.map_id b))
      (Category.comp_id _) (by simp only [G.map_id, Category.comp_id]),
    ← τ.naturality_cell C.counit,
    vcomp_assoc' (F.mapCell C.counit) (τ.appLoose (looseId b)) (G.mapUnit b)
      (τ.naturality f) (τ.naturality (𝟙 b)) (Category.comp_id _) (Category.comp_id _)
      (Category.comp_id _) (by simp only [G.map_id, Category.comp_id]),
    τ.mapUnit_compat b,
    ← vcomp_assoc' (F.mapCell C.counit) (F.mapUnit b) (unitCell (τ.app b))
      (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b))
      (Category.id_comp _) (Category.id_comp _)
      (τ.naturality f) (Category.id_comp (τ.app b))]

/-- Pasting `τ.appLoose C.loose` between `(F.mapCompanion C).unit` and `(G.mapCompanion C).counit`
yields `unitCell (τ.app a ≫ G.map f)`. -/
theorem mapCompanion_unit_vcomp_appLoose_vcomp_counit {F G : OplaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : OplaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    vcomp (vcomp (F.mapCompanion C).unit (τ.appLoose C.loose)
        (Category.id_comp (τ.app a)) (τ.naturality f))
      (G.mapCompanion C).counit rfl (Category.comp_id _) =
      unitCell (τ.app a ≫ G.map f) := by
  calc
    vcomp (vcomp (F.mapCompanion C).unit (τ.appLoose C.loose)
        (Category.id_comp (τ.app a)) (τ.naturality f))
      (G.mapCompanion C).counit rfl (Category.comp_id _)
      = vcomp (F.mapCompanion C).unit
          (vcomp (τ.appLoose C.loose) (G.mapCompanion C).counit rfl (Category.comp_id (τ.app b)))
          (Category.id_comp _) (τ.naturality f) :=
        vcomp_assoc' _ _ _ _ _ _ _ _ _
    _ = vcomp (F.mapCompanion C).unit
          (vcomp (F.mapCompanion C).counit (unitCell (τ.app b))
            (τ.naturality f) (Category.id_comp (τ.app b)))
          (Category.id_comp _) (τ.naturality f) :=
        congrArg (vcomp (F.mapCompanion C).unit · _ _) (τ.appLoose_vcomp_mapCompanion_counit C)
    _ = vcomp (vcomp (F.mapCompanion C).unit (F.mapCompanion C).counit
            (Category.id_comp _) (Category.comp_id _))
          (unitCell (τ.app b)) (τ.naturality f) (τ.naturality f) :=
        (vcomp_assoc' (F.mapCompanion C).unit (F.mapCompanion C).counit (unitCell (τ.app b))
          (Category.id_comp _) (Category.comp_id _)
          (τ.naturality f) (Category.id_comp (τ.app b))
          (τ.naturality f) (τ.naturality f)).symm
    _ = unitCell (τ.app a ≫ G.map f) := by
        rw [(F.mapCompanion C).unit_vcomp_counit,
          PseudoDoubleCategory.unitCell_comp (F.map f) (τ.app b) (τ.naturality f)]

/-- Under `slideCompanionEquiv`, the loose component `τ.appLoose C.loose` of an oplax tight
transformation corresponds to the canonical isomorphism comparing `(F.mapCompanion C).comp Tb`
with `Ta.comp (G.mapCompanion C)`. -/
theorem slideCompanionEquiv_appLoose {F G : OplaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : OplaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Companion f)
    (Ta : Companion (τ.app a)) (Tb : Companion (τ.app b)) :
    slideCompanionEquiv Ta Tb (τ.appLoose C.loose) =
      ((((F.mapCompanion C).comp Tb).cast (τ.naturality f)).uniqueUpToIso
        (Ta.comp (G.mapCompanion C))).hom :=
  slideCompanionEquiv_eq_uniqueUpToIso_of_counit (F.mapCompanion C) (G.mapCompanion C) Ta Tb
    (τ.naturality f) (τ.appLoose C.loose) (τ.appLoose_vcomp_mapCompanion_counit C)

/-- The slid loose component `slideCompanionEquiv Ta Tb (τ.appLoose C.loose)` is invertible. -/
instance isIsoCell_slideCompanionEquiv_appLoose {F G : OplaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : OplaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Companion f)
    (Ta : Companion (τ.app a)) (Tb : Companion (τ.app b)) :
    IsIsoCell (slideCompanionEquiv Ta Tb (τ.appLoose C.loose)) := by
  rw [τ.slideCompanionEquiv_appLoose C Ta Tb]
  exact CellIso.isIsoCell _

/-- The loose component `τ.appLoose C.loose` on a companion is uniquely determined by commuting
with the unit cell of `F.mapCompanion C`. -/
theorem eq_appLoose_of_mapCompanion_unit {F G : OplaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : OplaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Companion f)
    (β : Cell (F.mapCompanion C).loose (G.mapCompanion C).loose (τ.app a) (τ.app b))
    (hβ : vcomp (F.mapCompanion C).unit β (Category.id_comp (τ.app a)) (τ.naturality f) =
      vcomp (unitCell (τ.app a)) (G.mapCompanion C).unit (Category.comp_id (τ.app a)) rfl) :
    β = τ.appLoose C.loose :=
  IsOpcartesianCell.vcomp_ext (F.mapCompanion C).unit
    (Category.id_comp (τ.app a)) (τ.naturality f)
    (hβ.trans (τ.mapCompanion_unit_vcomp_appLoose C).symm)

/-- The loose component `τ.appLoose C.loose` on a companion is uniquely determined by commuting
with the counit cell of `G.mapCompanion C`. -/
theorem eq_appLoose_of_mapCompanion_counit {F G : OplaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : OplaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Companion f)
    (β : Cell (F.mapCompanion C).loose (G.mapCompanion C).loose (τ.app a) (τ.app b))
    (hβ : vcomp β (G.mapCompanion C).counit rfl (Category.comp_id (τ.app b)) =
      vcomp (F.mapCompanion C).counit (unitCell (τ.app b))
        (τ.naturality f) (Category.id_comp (τ.app b))) :
    β = τ.appLoose C.loose :=
  IsCartesianCell.vcomp_ext (G.mapCompanion C).counit rfl (Category.comp_id (τ.app b))
    (hβ.trans (τ.appLoose_vcomp_mapCompanion_counit C).symm)

/-- An oplax tight transformation commutes with the units of conjoints preserved by normal oplax
double functors. -/
theorem mapConjoint_unit_vcomp_appLoose {F G : OplaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : OplaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    vcomp (F.mapConjoint C).unit (τ.appLoose C.loose)
        (τ.naturality f) (Category.id_comp (τ.app a)) =
      vcomp (unitCell (τ.app a)) (G.mapConjoint C).unit rfl (Category.comp_id (τ.app a)) := by
  dsimp only [OplaxDoubleFunctor.mapConjoint]
  rw [vcomp_assoc' (F.mapUnitIso a).inv (F.mapCell C.unit) (τ.appLoose C.loose)
      (Category.id_comp _) ((Category.id_comp _).trans (F.map_id a))
      (τ.naturality f) (τ.naturality (𝟙 a)) (τ.naturality f) (Category.id_comp _),
    τ.naturality_cell C.unit,
    ← vcomp_assoc' (F.mapUnitIso a).inv (τ.appLoose (looseId a)) (G.mapCell C.unit)
      (Category.id_comp _) (Category.id_comp _) rfl rfl
      rfl (by simp only [G.map_id, Category.comp_id]),
    τ.mapUnitIso_inv_vcomp_appLoose_looseId a,
    vcomp_assoc' (unitCell (τ.app a)) (G.mapUnitIso a).inv (G.mapCell C.unit)
      (Category.comp_id _) (Category.comp_id _)
      (Category.id_comp _) ((Category.id_comp _).trans (G.map_id a))
      rfl (by simp only [G.map_id, Category.comp_id])]

/-- An oplax tight transformation commutes with the counits of conjoints preserved by normal oplax
double functors. -/
theorem appLoose_vcomp_mapConjoint_counit {F G : OplaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : OplaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    vcomp (τ.appLoose C.loose) (G.mapConjoint C).counit (Category.comp_id (τ.app b)) rfl =
      vcomp (F.mapConjoint C).counit (unitCell (τ.app b))
        (Category.id_comp (τ.app b)) (τ.naturality f) := by
  dsimp only [OplaxDoubleFunctor.mapConjoint]
  rw [← vcomp_assoc' (τ.appLoose C.loose) (G.mapCell C.counit) (G.mapUnit b)
      rfl rfl ((Category.comp_id _).trans (G.map_id b)) (Category.comp_id _)
      (by simp only [G.map_id, Category.comp_id]) (Category.comp_id _),
    ← τ.naturality_cell C.counit,
    vcomp_assoc' (F.mapCell C.counit) (τ.appLoose (looseId b)) (G.mapUnit b)
      (τ.naturality (𝟙 b)) (τ.naturality f) (Category.comp_id _) (Category.comp_id _)
      (by simp only [G.map_id, Category.comp_id]) (Category.comp_id _),
    τ.mapUnit_compat b,
    ← vcomp_assoc' (F.mapCell C.counit) (F.mapUnit b) (unitCell (τ.app b))
      ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _)
      (Category.id_comp _) (Category.id_comp _)
      (Category.id_comp (τ.app b)) (τ.naturality f)]

/-- Pasting `τ.appLoose C.loose` between `(F.mapConjoint C).unit` and `(G.mapConjoint C).counit`
yields `unitCell (τ.app a ≫ G.map f)`. -/
theorem mapConjoint_unit_vcomp_appLoose_vcomp_counit {F G : OplaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : OplaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    vcomp (vcomp (F.mapConjoint C).unit (τ.appLoose C.loose)
        (τ.naturality f) (Category.id_comp (τ.app a)))
      (G.mapConjoint C).counit (Category.comp_id _) rfl =
      unitCell (τ.app a ≫ G.map f) := by
  calc
    vcomp (vcomp (F.mapConjoint C).unit (τ.appLoose C.loose)
        (τ.naturality f) (Category.id_comp (τ.app a)))
      (G.mapConjoint C).counit (Category.comp_id _) rfl
      = vcomp (F.mapConjoint C).unit
          (vcomp (τ.appLoose C.loose) (G.mapConjoint C).counit (Category.comp_id (τ.app b)) rfl)
          (τ.naturality f) (Category.id_comp _) :=
        vcomp_assoc' _ _ _ _ _ _ _ _ _
    _ = vcomp (F.mapConjoint C).unit
          (vcomp (F.mapConjoint C).counit (unitCell (τ.app b))
            (Category.id_comp (τ.app b)) (τ.naturality f))
          (τ.naturality f) (Category.id_comp _) :=
        congrArg (vcomp (F.mapConjoint C).unit · _ _) (τ.appLoose_vcomp_mapConjoint_counit C)
    _ = vcomp (vcomp (F.mapConjoint C).unit (F.mapConjoint C).counit
            (Category.comp_id _) (Category.id_comp _))
          (unitCell (τ.app b)) (τ.naturality f) (τ.naturality f) :=
        (vcomp_assoc' (F.mapConjoint C).unit (F.mapConjoint C).counit (unitCell (τ.app b))
          (Category.comp_id _) (Category.id_comp _)
          (Category.id_comp (τ.app b)) (τ.naturality f)
          (τ.naturality f) (τ.naturality f)).symm
    _ = unitCell (τ.app a ≫ G.map f) := by
        rw [(F.mapConjoint C).unit_vcomp_counit,
          PseudoDoubleCategory.unitCell_comp (F.map f) (τ.app b) (τ.naturality f)]

/-- Under `slideConjointEquiv`, the loose component `τ.appLoose C.loose` of an oplax tight
transformation corresponds to the canonical isomorphism comparing `(F.mapConjoint C).comp Tb`
with `Ta.comp (G.mapConjoint C)`. -/
theorem slideConjointEquiv_appLoose {F G : OplaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : OplaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Conjoint f)
    (Ta : Conjoint (τ.app a)) (Tb : Conjoint (τ.app b)) :
    slideConjointEquiv Tb Ta (τ.appLoose C.loose) =
      ((((F.mapConjoint C).comp Tb).cast (τ.naturality f)).uniqueUpToIso
        (Ta.comp (G.mapConjoint C))).hom :=
  slideConjointEquiv_eq_uniqueUpToIso_of_counit (F.mapConjoint C) (G.mapConjoint C) Ta Tb
    (τ.naturality f) (τ.appLoose C.loose) (τ.appLoose_vcomp_mapConjoint_counit C)

/-- The slid loose component `slideConjointEquiv Tb Ta (τ.appLoose C.loose)` is invertible. -/
instance isIsoCell_slideConjointEquiv_appLoose {F G : OplaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : OplaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Conjoint f)
    (Ta : Conjoint (τ.app a)) (Tb : Conjoint (τ.app b)) :
    IsIsoCell (slideConjointEquiv Tb Ta (τ.appLoose C.loose)) := by
  rw [τ.slideConjointEquiv_appLoose C Ta Tb]
  exact CellIso.isIsoCell _

/-- The loose component `τ.appLoose C.loose` on a conjoint is uniquely determined by commuting
with the unit cell of `F.mapConjoint C`. -/
theorem eq_appLoose_of_mapConjoint_unit {F G : OplaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : OplaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Conjoint f)
    (β : Cell (F.mapConjoint C).loose (G.mapConjoint C).loose (τ.app b) (τ.app a))
    (hβ : vcomp (F.mapConjoint C).unit β (τ.naturality f) (Category.id_comp (τ.app a)) =
      vcomp (unitCell (τ.app a)) (G.mapConjoint C).unit rfl (Category.comp_id (τ.app a))) :
    β = τ.appLoose C.loose :=
  IsOpcartesianCell.vcomp_ext (F.mapConjoint C).unit
    (τ.naturality f) (Category.id_comp (τ.app a))
    (hβ.trans (τ.mapConjoint_unit_vcomp_appLoose C).symm)

/-- The loose component `τ.appLoose C.loose` on a conjoint is uniquely determined by commuting
with the counit cell of `G.mapConjoint C`. -/
theorem eq_appLoose_of_mapConjoint_counit {F G : OplaxDoubleFunctor D E}
    [F.IsNormal] [G.IsNormal] (τ : OplaxTightTrans F G)
    {a b : D} {f : a ⟶ b} (C : Conjoint f)
    (β : Cell (F.mapConjoint C).loose (G.mapConjoint C).loose (τ.app b) (τ.app a))
    (hβ : vcomp β (G.mapConjoint C).counit (Category.comp_id (τ.app b)) rfl =
      vcomp (F.mapConjoint C).counit (unitCell (τ.app b))
        (Category.id_comp (τ.app b)) (τ.naturality f)) :
    β = τ.appLoose C.loose :=
  IsCartesianCell.vcomp_ext (G.mapConjoint C).counit (Category.comp_id (τ.app b)) rfl
    (hβ.trans (τ.appLoose_vcomp_mapConjoint_counit C).symm)

end OplaxTightTrans

end TauCeti
