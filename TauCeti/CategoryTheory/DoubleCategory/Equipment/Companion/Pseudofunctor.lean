/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Comp
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Functoriality and pseudofunctors for companions and conjoints

This file establishes the compatibility of canonical isomorphisms `uniqueUpToIso` between
companions and conjoints with composition, identities, unitors, and associators, and packages
chosen companions and conjoints into pseudofunctors from `LocallyDiscrete D` (respectively
`LocallyDiscrete Dᵒᵖ`) into `LooseBicat D`.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct CategoryTheory.Bicategory

section

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

namespace Companion

/-! ### Functoriality of canonical isomorphisms for companions -/

/-- Moving a `cast` from the second argument of `uniqueUpToIso` to the first. -/
theorem uniqueUpToIso_cast_right {a b : D} {f g : a ⟶ b} (h : f = g)
    (F₁ : Companion f) (F₂ : Companion g) :
    F₁.uniqueUpToIso (F₂.cast h.symm) = (F₁.cast h).uniqueUpToIso F₂ := by
  subst h
  rw [uniqueUpToIso_cast_self_right, uniqueUpToIso_cast_self_left]

/-- Transitivity of `uniqueUpToIso` absorbs an intervening `cast`. -/
@[simp]
theorem uniqueUpToIso_trans_cast_right {a b : D} {f g : a ⟶ b} (h : f = g)
    (F₁ F₂ : Companion f) (F₃ : Companion g) :
    (F₁.uniqueUpToIso F₂).trans ((F₂.cast h).uniqueUpToIso F₃) =
      (F₁.cast h).uniqueUpToIso F₃ := by
  subst h
  simp

/-- Canonical isomorphism between composites of companions is the horizontal composite of
canonical isomorphisms. -/
@[simp]
theorem uniqueUpToIso_comp {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F₁ F₂ : Companion f) (G₁ G₂ : Companion g) :
    (F₁.comp G₁).uniqueUpToIso (F₂.comp G₂) =
      (F₁.uniqueUpToIso F₂).hcomp (G₁.uniqueUpToIso G₂) := by
  apply CellIso.ext_hom
  refine (eq_uniqueUpToIso_hom_of_unit (F₁.comp G₁) (F₂.comp G₂) _ ?_).symm
  unfold Companion.comp
  dsimp only
  rw [CellIso.hcomp_hom,
    PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 a) (g₂₃ := g),
    ← PseudoDoubleCategory.interchange _ _ _ _ (Category.comp_id _) (Category.comp_id _)
      (Category.comp_id _),
    PseudoDoubleCategory.id_vcomp, unit_vcomp_uniqueUpToIso_hom,
    ← PseudoDoubleCategory.vcomp_id (F₁.uniqueUpToIso F₂).hom,
    ← PseudoDoubleCategory.id_vcomp G₂.unit,
    PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := Category.comp_id _)
      (hh := Category.id_comp _),
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := f),
    PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b),
    ← PseudoDoubleCategory.unitCell_id b, ← GlobularIso.toIso_hom (F₁.uniqueUpToIso F₂),
    ← PseudoDoubleCategory.rightUnitorInv_naturality (F₁.uniqueUpToIso F₂).toIso.hom,
    GlobularIso.toIso_hom,
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := f),
    unit_vcomp_uniqueUpToIso_hom, PseudoDoubleCategory.unitCell_id b,
    PseudoDoubleCategory.id_vcomp]

/-- Left whiskering with a companion arrow agrees with canonical isomorphism of composites. -/
theorem uniqueUpToIso_whiskerLeft {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F : Companion f) (G₁ G₂ : Companion g) :
    Globular.whiskerLeft F.loose (G₁.uniqueUpToIso G₂).hom =
      ((F.comp G₁).uniqueUpToIso (F.comp G₂)).hom := by
  simpa only [uniqueUpToIso_self, CellIso.refl_hom, CellIso.hcomp_hom,
    Globular.whiskerLeft_def] using
    congrArg CellIso.hom (uniqueUpToIso_comp F F G₁ G₂).symm

/-- Right whiskering with a companion arrow agrees with canonical isomorphism of composites. -/
theorem uniqueUpToIso_whiskerRight {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F₁ F₂ : Companion f) (G : Companion g) :
    Globular.whiskerRight (F₁.uniqueUpToIso F₂).hom G.loose =
      ((F₁.comp G).uniqueUpToIso (F₂.comp G)).hom := by
  simpa only [uniqueUpToIso_self, CellIso.refl_hom, CellIso.hcomp_hom,
    Globular.whiskerRight_def] using
    congrArg CellIso.hom (uniqueUpToIso_comp F₁ F₂ G G).symm

/-- Left unitor identification for composites with `Companion.id`. -/
@[simp]
theorem uniqueUpToIso_id_comp {a b : D} {f : a ⟶ b} (F : Companion f) :
    ((Companion.id a).comp F).uniqueUpToIso (F.cast (Category.id_comp f).symm) =
      leftUnitorIso F.loose := by
  apply CellIso.ext_hom
  refine (eq_uniqueUpToIso_hom_of_unit ((Companion.id a).comp F)
    (F.cast (Category.id_comp f).symm) _ ?_).symm
  unfold Companion.comp Companion.id Companion.cast
  dsimp only
  rw [PseudoDoubleCategory.id_vcomp,
    ← PseudoDoubleCategory.leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
    leftUnitorIso_hom, ← PseudoDoubleCategory.unitCell_id a,
    ← PseudoDoubleCategory.cast_vcomp (leftUnitorInv (looseId a))
      (hcomp (unitCell (𝟙 a)) F.unit) (Category.id_comp _) (Category.id_comp _) rfl
      (Category.id_comp f).symm,
    PseudoDoubleCategory.vcomp_cast_left,
    ← PseudoDoubleCategory.cast_vcomp _ (leftUnitor F.loose) (Category.comp_id _)
      (Category.comp_id _) rfl (Category.id_comp f).symm,
    PseudoDoubleCategory.leftUnitorInv_vcomp_hcomp_unitCell_vcomp_leftUnitor]

/-- Right unitor identification for composites with `Companion.id`. -/
@[simp]
theorem uniqueUpToIso_comp_id {a b : D} {f : a ⟶ b} (F : Companion f) :
    (F.comp (Companion.id b)).uniqueUpToIso (F.cast (Category.comp_id f).symm) =
      rightUnitorIso F.loose := by
  apply CellIso.ext_hom
  refine (eq_uniqueUpToIso_hom_of_unit (F.comp (Companion.id b))
    (F.cast (Category.comp_id f).symm) _ ?_).symm
  unfold Companion.comp Companion.id Companion.cast
  dsimp only
  rw [PseudoDoubleCategory.hcomp_cellId, rightUnitorIso_hom,
    ← PseudoDoubleCategory.cast_vcomp (vcomp F.unit (rightUnitorInv F.loose)
        (Category.comp_id _) (Category.comp_id _))
      (cellId (F.loose ⊙ looseId b)) (Category.comp_id _) (Category.comp_id _) rfl
      (Category.comp_id f).symm,
    PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.vcomp_cast_left,
    ← PseudoDoubleCategory.cast_vcomp _ (rightUnitor F.loose) (Category.comp_id _)
      (Category.comp_id _) rfl (Category.comp_id f).symm,
    PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b),
    PseudoDoubleCategory.rightUnitorInv_vcomp, PseudoDoubleCategory.vcomp_id]

/-- Associator identification for composites of three companions. -/
@[simp]
theorem uniqueUpToIso_comp_assoc {a b c d : D} {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d}
    (F : Companion f) (G : Companion g) (H : Companion h) :
    ((F.comp G).comp H).uniqueUpToIso ((F.comp (G.comp H)).cast (Category.assoc f g h).symm) =
      associatorIso F.loose G.loose H.loose := by
  apply CellIso.ext_hom
  refine (eq_uniqueUpToIso_hom_of_unit ((F.comp G).comp H)
    ((F.comp (G.comp H)).cast (Category.assoc f g h).symm) _ ?_).symm
  let f' : (⟨a⟩ : LooseBicat D) ⟶ ⟨b⟩ := F.loose; let g' : (⟨b⟩ : LooseBicat D) ⟶ ⟨c⟩ := G.loose
  have hbicat : vcomp (rightUnitorInv (F.loose ⊙ G.loose)) (associator F.loose G.loose (looseId c))
      (Category.id_comp _) (Category.id_comp _) =
      hcomp (cellId F.loose) (rightUnitorInv G.loose) := by
    have hb : (ρ_ (f' ≫ g')).inv ≫ (α_ f' g' (𝟙 (⟨c⟩ : LooseBicat D))).hom =
        f' ◁ (ρ_ g').inv := by bicategory
    simpa only [f', g', LooseBicat.comp_def, LooseBicat.id_def, LooseHom.comp_def,
      CategoryStruct.comp, CategoryStruct.id, LooseBicat.rightUnitor_inv,
      LooseBicat.associator_hom, LooseBicat.whiskerLeft_def, Globular.whiskerLeft_def,
      Globular.comp_def] using hb
  unfold Companion.comp Companion.cast; dsimp only
  rw [associatorIso_hom, PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 a) (g₂₃ := h),
    ← PseudoDoubleCategory.hcomp_cellId,
    PseudoDoubleCategory.associator_naturality (cellId F.loose) (cellId G.loose) H.unit,
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := f ≫ g)]
  conv_lhs => arg 1; rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 c), hbicat]
  have hG : vcomp (hcomp (cellId F.loose) G.unit)
      (vcomp (hcomp (cellId F.loose) (rightUnitorInv G.loose))
        (hcomp (cellId F.loose) (hcomp (cellId G.loose) H.unit))
        (Category.id_comp _) (Category.id_comp _)) (Category.id_comp _) rfl =
      hcomp (cellId F.loose)
        (vcomp (vcomp G.unit (rightUnitorInv G.loose) (Category.comp_id _) (Category.comp_id _))
          (hcomp (cellId G.loose) H.unit) (Category.id_comp _) rfl) := by
    rw [← PseudoDoubleCategory.interchange _ _ _ _ (Category.comp_id _) (Category.id_comp _)
        (Category.id_comp _), PseudoDoubleCategory.id_vcomp,
      ← PseudoDoubleCategory.interchange _ _ _ _ (Category.comp_id _) (Category.id_comp _) rfl,
      PseudoDoubleCategory.id_vcomp, ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 b) (g₁₂ := g)]
  rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 a) (g₂₃ := h),
    PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 a) (g₂₃ := g ≫ h), hG,
    ← PseudoDoubleCategory.cast_vcomp _ _ (Category.id_comp (𝟙 a)) rfl rfl
      (Category.assoc f g h).symm]

end Companion

namespace Conjoint

/-! ### Functoriality of canonical isomorphisms for conjoints -/

/-- Moving a `cast` from the second argument of `uniqueUpToIso` to the first. -/
theorem uniqueUpToIso_cast_right {a b : D} {f g : a ⟶ b} (h : f = g)
    (G₁ : Conjoint f) (G₂ : Conjoint g) :
    G₁.uniqueUpToIso (G₂.cast h.symm) = (G₁.cast h).uniqueUpToIso G₂ := by
  subst h
  rw [uniqueUpToIso_cast_self_right, uniqueUpToIso_cast_self_left]

/-- Transitivity of `uniqueUpToIso` absorbs an intervening `cast`. -/
@[simp]
theorem uniqueUpToIso_trans_cast_right {a b : D} {f g : a ⟶ b} (h : f = g)
    (G₁ G₂ : Conjoint f) (G₃ : Conjoint g) :
    (G₁.uniqueUpToIso G₂).trans ((G₂.cast h).uniqueUpToIso G₃) =
      (G₁.cast h).uniqueUpToIso G₃ := by
  subst h
  simp

/-- Canonical isomorphism between composites of conjoints is the horizontal composite of
canonical isomorphisms (in contravariant order). -/
@[simp]
theorem uniqueUpToIso_comp {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F₁ F₂ : Conjoint f) (G₁ G₂ : Conjoint g) :
    (F₁.comp G₁).uniqueUpToIso (F₂.comp G₂) =
      (G₁.uniqueUpToIso G₂).hcomp (F₁.uniqueUpToIso F₂) := by
  apply CellIso.ext_hom
  refine (eq_uniqueUpToIso_hom_of_unit (F₁.comp G₁) (F₂.comp G₂) _ ?_).symm
  unfold Conjoint.comp
  dsimp only
  rw [CellIso.hcomp_hom,
    PseudoDoubleCategory.vcomp_assoc (f₂₃ := g) (g₂₃ := 𝟙 a),
    ← PseudoDoubleCategory.interchange _ _ _ _ (Category.comp_id _) (Category.comp_id _)
      (Category.comp_id _),
    PseudoDoubleCategory.id_vcomp, unit_vcomp_uniqueUpToIso_hom,
    ← PseudoDoubleCategory.vcomp_id (F₁.uniqueUpToIso F₂).hom,
    ← PseudoDoubleCategory.id_vcomp G₂.unit,
    PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.comp_id _)
      (hh := Category.comp_id _),
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := f) (g₁₂ := 𝟙 a),
    PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 b) (g₂₃ := 𝟙 a),
    ← PseudoDoubleCategory.unitCell_id b, ← GlobularIso.toIso_hom (F₁.uniqueUpToIso F₂),
    ← PseudoDoubleCategory.leftUnitorInv_naturality (F₁.uniqueUpToIso F₂).toIso.hom,
    GlobularIso.toIso_hom,
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := f) (g₁₂ := 𝟙 a),
    unit_vcomp_uniqueUpToIso_hom, PseudoDoubleCategory.unitCell_id b,
    PseudoDoubleCategory.id_vcomp]

/-- Left whiskering with a conjoint arrow agrees with canonical isomorphism of composites. -/
theorem uniqueUpToIso_whiskerLeft {a b c : D} {f : b ⟶ c} {g : a ⟶ b}
    (F : Conjoint f) (G₁ G₂ : Conjoint g) :
    Globular.whiskerLeft F.loose (G₁.uniqueUpToIso G₂).hom =
      ((G₁.comp F).uniqueUpToIso (G₂.comp F)).hom := by
  simpa only [uniqueUpToIso_self, CellIso.refl_hom, CellIso.hcomp_hom,
    Globular.whiskerLeft_def] using
    congrArg CellIso.hom (uniqueUpToIso_comp G₁ G₂ F F).symm

/-- Right whiskering with a conjoint arrow agrees with canonical isomorphism of composites. -/
theorem uniqueUpToIso_whiskerRight {a b c : D} {f : b ⟶ c} {g : a ⟶ b}
    (F₁ F₂ : Conjoint f) (G : Conjoint g) :
    Globular.whiskerRight (F₁.uniqueUpToIso F₂).hom G.loose =
      ((G.comp F₁).uniqueUpToIso (G.comp F₂)).hom := by
  simpa only [uniqueUpToIso_self, CellIso.refl_hom, CellIso.hcomp_hom,
    Globular.whiskerRight_def] using
    congrArg CellIso.hom (uniqueUpToIso_comp G G F₁ F₂).symm

/-- Right unitor identification for composites with `Conjoint.id` on the left. -/
@[simp]
theorem uniqueUpToIso_id_comp {a b : D} {f : a ⟶ b} (F : Conjoint f) :
    ((Conjoint.id a).comp F).uniqueUpToIso (F.cast (Category.id_comp f).symm) =
      rightUnitorIso F.loose := by
  apply CellIso.ext_hom
  refine (eq_uniqueUpToIso_hom_of_unit ((Conjoint.id a).comp F)
    (F.cast (Category.id_comp f).symm) _ ?_).symm
  unfold Conjoint.comp Conjoint.id Conjoint.cast
  dsimp only
  rw [PseudoDoubleCategory.id_vcomp,
    PseudoDoubleCategory.leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
    rightUnitorIso_hom, ← PseudoDoubleCategory.unitCell_id a,
    ← PseudoDoubleCategory.cast_vcomp (rightUnitorInv (looseId a))
      (hcomp F.unit (unitCell (𝟙 a))) (Category.id_comp _) (Category.id_comp _)
      (Category.id_comp f).symm rfl,
    PseudoDoubleCategory.vcomp_cast_left,
    ← PseudoDoubleCategory.cast_vcomp _ (rightUnitor F.loose) (Category.comp_id _)
      (Category.comp_id _) (Category.id_comp f).symm rfl,
    PseudoDoubleCategory.rightUnitorInv_vcomp_hcomp_unitCell_vcomp_rightUnitor]

/-- Left unitor identification for composites with `Conjoint.id` on the right. -/
@[simp]
theorem uniqueUpToIso_comp_id {a b : D} {f : a ⟶ b} (F : Conjoint f) :
    (F.comp (Conjoint.id b)).uniqueUpToIso (F.cast (Category.comp_id f).symm) =
      leftUnitorIso F.loose := by
  apply CellIso.ext_hom
  refine (eq_uniqueUpToIso_hom_of_unit (F.comp (Conjoint.id b))
    (F.cast (Category.comp_id f).symm) _ ?_).symm
  unfold Conjoint.comp Conjoint.id Conjoint.cast
  dsimp only
  rw [PseudoDoubleCategory.hcomp_cellId, leftUnitorIso_hom,
    ← PseudoDoubleCategory.cast_vcomp (vcomp F.unit (leftUnitorInv F.loose)
        (Category.comp_id _) (Category.comp_id _))
      (cellId (looseId b ⊙ F.loose)) (Category.comp_id _) (Category.comp_id _)
      (Category.comp_id f).symm rfl,
    PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.vcomp_cast_left,
    ← PseudoDoubleCategory.cast_vcomp _ (leftUnitor F.loose) (Category.comp_id _)
      (Category.comp_id _) (Category.comp_id f).symm rfl,
    PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 b) (g₂₃ := 𝟙 a),
    PseudoDoubleCategory.leftUnitorInv_vcomp, PseudoDoubleCategory.vcomp_id]

/-- Associator identification for composites of three conjoints. -/
@[simp]
theorem uniqueUpToIso_comp_assoc {a b c d : D} {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d}
    (F : Conjoint f) (G : Conjoint g) (H : Conjoint h) :
    ((F.comp G).comp H).uniqueUpToIso ((F.comp (G.comp H)).cast (Category.assoc f g h).symm) =
      (associatorIso H.loose G.loose F.loose).symm := by
  apply CellIso.ext_hom
  refine (eq_uniqueUpToIso_hom_of_unit ((F.comp G).comp H)
    ((F.comp (G.comp H)).cast (Category.assoc f g h).symm) _ ?_).symm
  let f' : (⟨b⟩ : LooseBicat D) ⟶ ⟨a⟩ := F.loose
  let g' : (⟨c⟩ : LooseBicat D) ⟶ ⟨b⟩ := G.loose
  have hbicat :
      vcomp (leftUnitorInv (G.loose ⊙ F.loose)) (associatorInv (looseId c) G.loose F.loose)
        (Category.id_comp _) (Category.id_comp _) =
        hcomp (leftUnitorInv G.loose) (cellId F.loose) := by
    have hb : (λ_ (g' ≫ f')).inv ≫ (α_ (𝟙 (⟨c⟩ : LooseBicat D)) g' f').inv =
        (λ_ g').inv ▷ f' := by bicategory
    simpa only [f', g', LooseBicat.comp_def, LooseBicat.id_def, LooseHom.comp_def,
      CategoryStruct.comp, CategoryStruct.id, LooseBicat.leftUnitor_inv,
      LooseBicat.associator_inv, LooseBicat.whiskerRight_def, Globular.whiskerRight_def,
      Globular.comp_def] using hb
  unfold Conjoint.comp Conjoint.cast; dsimp only
  rw [CellIso.symm_hom, associatorIso_inv,
    PseudoDoubleCategory.vcomp_assoc (f₂₃ := h) (g₂₃ := 𝟙 a),
    ← PseudoDoubleCategory.hcomp_cellId,
    PseudoDoubleCategory.associatorInv_naturality H.unit (cellId G.loose) (cellId F.loose),
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := f ≫ g) (g₁₂ := 𝟙 a)]
  conv_lhs =>
    arg 1
    rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 c) (g₂₃ := 𝟙 a), hbicat]
  have hG :
      vcomp (hcomp G.unit (cellId F.loose))
        (vcomp (hcomp (leftUnitorInv G.loose) (cellId F.loose))
          (hcomp (hcomp H.unit (cellId G.loose)) (cellId F.loose))
          (Category.id_comp _) (Category.id_comp _))
        rfl (Category.id_comp _) =
        hcomp
          (vcomp (vcomp G.unit (leftUnitorInv G.loose)
              (Category.comp_id _) (Category.comp_id _))
            (hcomp H.unit (cellId G.loose)) rfl (Category.id_comp _))
          (cellId F.loose) := by
    rw [← PseudoDoubleCategory.interchange _ _ _ _ (Category.id_comp _) (Category.comp_id _)
        (Category.comp_id _),
      PseudoDoubleCategory.id_vcomp,
      ← PseudoDoubleCategory.interchange _ _ _ _ rfl (Category.id_comp _) (Category.comp_id _),
      PseudoDoubleCategory.id_vcomp,
      ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := g) (g₁₂ := 𝟙 b)]
  rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := h) (g₂₃ := 𝟙 a),
    PseudoDoubleCategory.vcomp_assoc (f₂₃ := g ≫ h) (g₂₃ := 𝟙 a),
    hG, ← PseudoDoubleCategory.cast_vcomp _ _
      rfl (Category.id_comp (𝟙 a)) (Category.assoc f g h).symm rfl]

end Conjoint

/-! ### Chosen companions and conjoints -/

/-- A chosen companion of a tight arrow `f`, available whenever `HasCompanions D` holds. -/
noncomputable def Companion.choose [HasCompanions D] {a b : D} (f : a ⟶ b) : Companion f :=
  (HasCompanions.nonempty_companion f).some

/-- A chosen conjoint of a tight arrow `f`, available whenever `HasConjoints D` holds. -/
noncomputable def Conjoint.choose [HasConjoints D] {a b : D} (f : a ⟶ b) : Conjoint f :=
  (HasConjoints.nonempty_conjoint f).some

@[simp]
theorem Companion.eqToHom_choose_eq_uniqueUpToIso [HasCompanions D] {a b : D} {f g : a ⟶ b}
    (h : f = g) :
    eqToHom (C := LooseHom a b)
        (congrArg (fun k => ((Companion.choose k).loose : LooseHom a b)) h) =
      (((Companion.choose f).cast h).uniqueUpToIso (Companion.choose g)).hom := by
  subst h
  simp

@[simp]
theorem Conjoint.eqToHom_choose_eq_uniqueUpToIso [HasConjoints D] {a b : D} {f g : a ⟶ b}
    (h : f = g) :
    eqToHom (C := LooseHom b a)
        (congrArg (fun k => ((Conjoint.choose k).loose : LooseHom b a)) h) =
      (((Conjoint.choose f).cast h).uniqueUpToIso (Conjoint.choose g)).hom := by
  subst h
  simp

/-! ### Reducible-endpoint isomorphisms and coherence helpers -/

namespace Companion

/-- Companion composition isomorphism packaged in `LooseHom` with reducible endpoints. -/
def compIso {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (FG : Companion (f ≫ g)) (F : Companion f) (G : Companion g) :
    Iso (C := LooseHom a c) FG.loose (F.loose ⊙ G.loose) where
  hom := (FG.uniqueUpToIso (F.comp G)).hom
  inv := (FG.uniqueUpToIso (F.comp G)).inv
  hom_inv_id := by
    have h := (FG.uniqueUpToIso (F.comp G)).toIso.hom_inv_id
    simp only [GlobularIso.toIso_hom, GlobularIso.toIso_inv] at h
    exact h
  inv_hom_id := by
    have h := (FG.uniqueUpToIso (F.comp G)).toIso.inv_hom_id
    simp only [GlobularIso.toIso_hom, GlobularIso.toIso_inv] at h
    exact h

/-- Companion identity isomorphism packaged in `LooseHom` with reducible endpoints. -/
def idIso {a : D} (F : Companion (𝟙 a)) : Iso (C := LooseHom a a) F.loose (looseId a) where
  hom := (F.uniqueUpToIso (Companion.id a)).hom
  inv := (F.uniqueUpToIso (Companion.id a)).inv
  hom_inv_id := by
    have h := (F.uniqueUpToIso (Companion.id a)).toIso.hom_inv_id
    simp only [GlobularIso.toIso_hom, GlobularIso.toIso_inv] at h
    exact h
  inv_hom_id := by
    have h := (F.uniqueUpToIso (Companion.id a)).toIso.inv_hom_id
    simp only [GlobularIso.toIso_hom, GlobularIso.toIso_inv] at h
    exact h

@[simp]
theorem unit_vcomp_compIso_hom {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (FG : Companion (f ≫ g)) (F : Companion f) (G : Companion g) :
    vcomp FG.unit (compIso FG F G).hom (Category.comp_id _) (Category.comp_id _) =
      vcomp (vcomp F.unit (rightUnitorInv F.loose) (Category.comp_id _) (Category.comp_id _))
        (hcomp (cellId F.loose) G.unit) (Category.id_comp _) rfl :=
  FG.unit_vcomp_uniqueUpToIso_hom (F.comp G)

@[simp]
theorem unit_vcomp_compIso_inv {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (FG : Companion (f ≫ g)) (F : Companion f) (G : Companion g) :
    vcomp
        (vcomp (vcomp F.unit (rightUnitorInv F.loose) (Category.comp_id _) (Category.comp_id _))
          (hcomp (cellId F.loose) G.unit) (Category.id_comp _) rfl)
        (compIso FG F G).inv (Category.comp_id _) (Category.comp_id _) =
      FG.unit := by
  have h := (F.comp G).unit_vcomp_uniqueUpToIso_hom FG
  rw [← uniqueUpToIso_symm, CellIso.symm_hom] at h
  exact h

@[simp]
theorem unit_vcomp_idIso_hom {a : D} (F : Companion (𝟙 a)) :
    vcomp F.unit (idIso F).hom (Category.comp_id _) (Category.comp_id _) = cellId (looseId a) :=
  F.unit_vcomp_uniqueUpToIso_hom (Companion.id a)

theorem unit_vcomp_compIso_right {a b c d : D} {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d}
    (F₁₂ : Companion (f ≫ g)) (F₁ : Companion f) (F₂ : Companion g) (G : Companion h) :
    vcomp
        (vcomp (vcomp F₁₂.unit (rightUnitorInv F₁₂.loose)
            (Category.comp_id _) (Category.comp_id _))
          (hcomp (cellId F₁₂.loose) G.unit) (Category.id_comp _) rfl)
        (hcomp (compIso F₁₂ F₁ F₂).hom (cellId G.loose))
        (Category.comp_id _) (Category.comp_id _) =
      vcomp
        (vcomp
          (vcomp (vcomp F₁.unit (rightUnitorInv F₁.loose)
              (Category.comp_id _) (Category.comp_id _))
            (hcomp (cellId F₁.loose) F₂.unit) (Category.id_comp _) rfl)
          (rightUnitorInv (F₁.loose ⊙ F₂.loose)) (Category.comp_id _) (Category.comp_id _))
        (hcomp (cellId (F₁.loose ⊙ F₂.loose)) G.unit) (Category.id_comp _) rfl := by
  rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 a) (g₂₃ := h),
    ← PseudoDoubleCategory.interchange _ _ _ _ (Category.comp_id _) (Category.comp_id _)
      (Category.comp_id _),
    PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.vcomp_id (compIso F₁₂ F₁ F₂).hom,
    ← PseudoDoubleCategory.id_vcomp G.unit, ← PseudoDoubleCategory.unitCell_id c,
    PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := Category.comp_id _)
      (hh := Category.id_comp _),
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := f ≫ g),
    PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 c),
    ← PseudoDoubleCategory.rightUnitorInv_naturality (compIso F₁₂ F₁ F₂).hom,
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := f ≫ g),
    unit_vcomp_compIso_hom, PseudoDoubleCategory.unitCell_id c, PseudoDoubleCategory.id_vcomp]

theorem unit_comp_left_unitor {a b : D} {f : a ⟶ b}
    (F₀ : Companion (𝟙 a)) (F : Companion f) (F₁₂ : Companion (𝟙 a ≫ f)) :
    vcomp (F₁₂.unit.cast rfl (Category.id_comp f))
        (vcomp (compIso F₁₂ F₀ F).hom
          (vcomp (hcomp (idIso F₀).hom (cellId F.loose)) (leftUnitor F.loose)
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id _) (Category.comp_id _) = F.unit := by
  rw [PseudoDoubleCategory.vcomp_cast_left,
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 a ≫ f),
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 a ≫ f),
    unit_vcomp_compIso_hom]
  conv_lhs =>
    arg 1
    rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 a) (g₂₃ := f),
      ← PseudoDoubleCategory.interchange _ _ _ _ (Category.comp_id _) (Category.comp_id _)
        (Category.comp_id _),
      PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id,
      ← PseudoDoubleCategory.vcomp_id (idIso F₀).hom, ← PseudoDoubleCategory.id_vcomp F.unit,
      PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := Category.comp_id _)
        (hh := Category.id_comp _),
      ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 a),
      PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 a),
      ← PseudoDoubleCategory.unitCell_id a,
      ← PseudoDoubleCategory.rightUnitorInv_naturality (idIso F₀).hom,
      ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 a),
      unit_vcomp_idIso_hom, PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.id_vcomp,
      ← PseudoDoubleCategory.leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
      ← PseudoDoubleCategory.unitCell_id a]
  rw [← PseudoDoubleCategory.cast_vcomp (leftUnitorInv (looseId a))
      (hcomp (unitCell (𝟙 a)) F.unit) (Category.id_comp _) (Category.id_comp _) rfl
      (Category.id_comp f).symm,
    PseudoDoubleCategory.vcomp_cast_left,
    PseudoDoubleCategory.leftUnitorInv_vcomp_hcomp_unitCell_vcomp_leftUnitor]

theorem unit_comp_right_unitor {a b : D} {f : a ⟶ b}
    (F : Companion f) (F₁ : Companion (𝟙 b)) (F₁₂ : Companion (f ≫ 𝟙 b)) :
    vcomp (F₁₂.unit.cast rfl (Category.comp_id f))
        (vcomp (compIso F₁₂ F F₁).hom
          (vcomp (hcomp (cellId F.loose) (idIso F₁).hom) (rightUnitor F.loose)
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id _) (Category.comp_id _) = F.unit := by
  rw [PseudoDoubleCategory.vcomp_cast_left,
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := f ≫ 𝟙 b),
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := f ≫ 𝟙 b),
    unit_vcomp_compIso_hom]
  conv_lhs =>
    arg 1
    rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b),
      ← PseudoDoubleCategory.interchange _ _ _ _ (Category.comp_id _) (Category.comp_id _)
        (Category.comp_id _),
      PseudoDoubleCategory.id_vcomp, unit_vcomp_idIso_hom, PseudoDoubleCategory.hcomp_cellId]
  have hcast :
      vcomp (vcomp F.unit (rightUnitorInv F.loose) (Category.comp_id _) (Category.comp_id _))
          (cellId (F.loose ⊙ looseId b)) (Category.comp_id _)
          ((Category.comp_id f).trans (Category.comp_id f).symm) =
        (vcomp F.unit (rightUnitorInv F.loose) (Category.comp_id _)
          (Category.comp_id _)).cast rfl (Category.comp_id f).symm := by
    rw [← PseudoDoubleCategory.cast_vcomp _ _ (Category.comp_id _) (Category.comp_id _) rfl
        (Category.comp_id f).symm,
      PseudoDoubleCategory.vcomp_id]
  conv_lhs => arg 1; rw [hcast]
  rw [PseudoDoubleCategory.vcomp_cast_left,
    PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b),
    PseudoDoubleCategory.rightUnitorInv_vcomp, PseudoDoubleCategory.vcomp_id]

private theorem rightUnitorInv_vcomp_associator {a b c : D} (m : Loose a b) (n : Loose b c) :
    vcomp (rightUnitorInv (m ⊙ n)) (associator m n (looseId c))
        (Category.id_comp _) (Category.id_comp _) =
      hcomp (cellId m) (rightUnitorInv n) := by
  let a' : LooseBicat D := ⟨a⟩
  let b' : LooseBicat D := ⟨b⟩
  let c' : LooseBicat D := ⟨c⟩
  let m' : a' ⟶ b' := m
  let n' : b' ⟶ c' := n
  have hb : (ρ_ (m' ≫ n')).inv ≫ (α_ m' n' (𝟙 c')).hom = m' ◁ (ρ_ n').inv := by bicategory
  simpa only [a', b', c', m', n', LooseBicat.comp_def, LooseBicat.id_def, LooseHom.comp_def,
    CategoryStruct.comp, CategoryStruct.id, LooseBicat.rightUnitor_inv,
    LooseBicat.associator_hom, LooseBicat.whiskerLeft_def, Globular.whiskerLeft_def,
    Globular.comp_def] using hb

theorem unit_comp_associator {a b c d : D} {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d}
    (F₁ : Companion f) (F₂ : Companion g) (F₃ : Companion h)
    (F₁₂ : Companion (f ≫ g)) (F₂₃ : Companion (g ≫ h))
    (F₁₂₃ : Companion ((f ≫ g) ≫ h)) (F'₁₂₃ : Companion (f ≫ (g ≫ h))) :
    vcomp (F₁₂₃.unit.cast rfl (Category.assoc f g h))
        (vcomp (compIso F₁₂₃ F₁₂ F₃).hom
          (vcomp (hcomp (compIso F₁₂ F₁ F₂).hom (cellId F₃.loose))
            (vcomp (associator F₁.loose F₂.loose F₃.loose)
              (vcomp (hcomp (cellId F₁.loose) (compIso F₂₃ F₂ F₃).inv)
                (compIso F'₁₂₃ F₁ F₂₃).inv
                (Category.id_comp _) (Category.id_comp _))
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id _) (Category.comp_id _) = F'₁₂₃.unit := by
  rw [PseudoDoubleCategory.vcomp_cast_left,
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := (f ≫ g) ≫ h),
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := (f ≫ g) ≫ h),
    unit_vcomp_compIso_hom]
  conv_lhs => arg 1; rw [unit_vcomp_compIso_right F₁₂ F₁ F₂ F₃]
  rw [← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := (f ≫ g) ≫ h),
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := f ≫ g ≫ h)]
  conv_lhs =>
    arg 1; arg 1
    rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 a) (g₂₃ := h),
      ← PseudoDoubleCategory.hcomp_cellId,
      PseudoDoubleCategory.associator_naturality (cellId F₁.loose) (cellId F₂.loose) F₃.unit,
      ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := f ≫ g)]
    arg 1
    rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 c),
      rightUnitorInv_vcomp_associator]
  conv_lhs =>
    arg 1; arg 1
    rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 a) (g₂₃ := h),
      PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 a) (g₂₃ := g ≫ h),
      ← PseudoDoubleCategory.interchange _ _ _ _ (Category.comp_id _) (Category.id_comp _)
        (Category.id_comp _), PseudoDoubleCategory.id_vcomp,
      ← PseudoDoubleCategory.interchange _ _ _ _ (Category.comp_id _) (Category.id_comp _) rfl,
      PseudoDoubleCategory.id_vcomp]
    arg 2; arg 2; rw [← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 b) (g₁₂ := g)]
  conv_lhs =>
    arg 1
    rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 a) (g₂₃ := g ≫ h),
      ← PseudoDoubleCategory.interchange _ _ _ _ (Category.comp_id _) (Category.id_comp _)
        (Category.comp_id _), PseudoDoubleCategory.vcomp_id, unit_vcomp_compIso_inv]
  exact unit_vcomp_compIso_inv F'₁₂₃ F₁ F₂₃

end Companion

namespace Conjoint

/-- Conjoint composition isomorphism packaged in `LooseHom` with reducible endpoints. -/
def compIso {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (FG : Conjoint (f ≫ g)) (F : Conjoint f) (G : Conjoint g) :
    Iso (C := LooseHom c a) FG.loose (G.loose ⊙ F.loose) where
  hom := (FG.uniqueUpToIso (F.comp G)).hom
  inv := (FG.uniqueUpToIso (F.comp G)).inv
  hom_inv_id := by
    have h := (FG.uniqueUpToIso (F.comp G)).toIso.hom_inv_id
    simp only [GlobularIso.toIso_hom, GlobularIso.toIso_inv] at h
    exact h
  inv_hom_id := by
    have h := (FG.uniqueUpToIso (F.comp G)).toIso.inv_hom_id
    simp only [GlobularIso.toIso_hom, GlobularIso.toIso_inv] at h
    exact h

/-- Conjoint identity isomorphism packaged in `LooseHom` with reducible endpoints. -/
def idIso {a : D} (F : Conjoint (𝟙 a)) : Iso (C := LooseHom a a) F.loose (looseId a) where
  hom := (F.uniqueUpToIso (Conjoint.id a)).hom
  inv := (F.uniqueUpToIso (Conjoint.id a)).inv
  hom_inv_id := by
    have h := (F.uniqueUpToIso (Conjoint.id a)).toIso.hom_inv_id
    simp only [GlobularIso.toIso_hom, GlobularIso.toIso_inv] at h
    exact h
  inv_hom_id := by
    have h := (F.uniqueUpToIso (Conjoint.id a)).toIso.inv_hom_id
    simp only [GlobularIso.toIso_hom, GlobularIso.toIso_inv] at h
    exact h

@[simp]
theorem unit_vcomp_compIso_hom {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (FG : Conjoint (f ≫ g)) (F : Conjoint f) (G : Conjoint g) :
    vcomp FG.unit (compIso FG F G).hom (Category.comp_id _) (Category.comp_id _) =
      vcomp (vcomp F.unit (leftUnitorInv F.loose) (Category.comp_id _) (Category.comp_id _))
        (hcomp G.unit (cellId F.loose)) rfl (Category.id_comp _) :=
  FG.unit_vcomp_uniqueUpToIso_hom (F.comp G)

@[simp]
theorem unit_vcomp_compIso_inv {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (FG : Conjoint (f ≫ g)) (F : Conjoint f) (G : Conjoint g) :
    vcomp
        (vcomp (vcomp F.unit (leftUnitorInv F.loose) (Category.comp_id _) (Category.comp_id _))
          (hcomp G.unit (cellId F.loose)) rfl (Category.id_comp _))
        (compIso FG F G).inv (Category.comp_id _) (Category.comp_id _) =
      FG.unit := by
  have h := (F.comp G).unit_vcomp_uniqueUpToIso_hom FG
  rw [← uniqueUpToIso_symm, CellIso.symm_hom] at h
  exact h

@[simp]
theorem unit_vcomp_idIso_hom {a : D} (F : Conjoint (𝟙 a)) :
    vcomp F.unit (idIso F).hom (Category.comp_id _) (Category.comp_id _) = cellId (looseId a) :=
  F.unit_vcomp_uniqueUpToIso_hom (Conjoint.id a)

theorem unit_vcomp_compIso_right {a b c d : D} {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d}
    (F₂₃ : Conjoint (g ≫ h)) (F₂ : Conjoint g) (F₃ : Conjoint h) (F₁ : Conjoint f) :
    vcomp
        (vcomp (vcomp F₁.unit (leftUnitorInv F₁.loose)
            (Category.comp_id _) (Category.comp_id _))
          (hcomp F₂₃.unit (cellId F₁.loose)) rfl (Category.id_comp _))
        (hcomp (compIso F₂₃ F₂ F₃).hom (cellId F₁.loose))
        (Category.comp_id _) (Category.comp_id _) =
      vcomp
        (vcomp F₁.unit (leftUnitorInv F₁.loose) (Category.comp_id _) (Category.comp_id _))
        (hcomp
          (vcomp
            (vcomp F₂.unit (leftUnitorInv F₂.loose) (Category.comp_id _) (Category.comp_id _))
            (hcomp F₃.unit (cellId F₂.loose)) rfl (Category.id_comp _))
          (cellId F₁.loose))
        rfl (Category.id_comp _) := by
  rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := g ≫ h) (g₂₃ := 𝟙 a),
    ← PseudoDoubleCategory.interchange _ _ _ _ (Category.comp_id _) (Category.id_comp _)
      (Category.id_comp _),
    PseudoDoubleCategory.id_vcomp, unit_vcomp_compIso_hom]

theorem unit_comp_left_unitor {a b : D} {f : a ⟶ b}
    (F : Conjoint f) (F₁ : Conjoint (𝟙 b)) (F₁₂ : Conjoint (f ≫ 𝟙 b)) :
    vcomp (F₁₂.unit.cast (Category.comp_id f) rfl)
        (vcomp (compIso F₁₂ F F₁).hom
          (vcomp (hcomp (idIso F₁).hom (cellId F.loose)) (leftUnitor F.loose)
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id _) (Category.comp_id _) = F.unit := by
  rw [PseudoDoubleCategory.vcomp_cast_left,
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := f ≫ 𝟙 b) (g₁₂ := 𝟙 a),
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := f ≫ 𝟙 b) (g₁₂ := 𝟙 a),
    unit_vcomp_compIso_hom]
  conv_lhs =>
    arg 1
    rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 b) (g₂₃ := 𝟙 a),
      ← PseudoDoubleCategory.interchange _ _ _ _ (Category.comp_id _) (Category.comp_id _)
        (Category.comp_id _),
      PseudoDoubleCategory.id_vcomp, unit_vcomp_idIso_hom, PseudoDoubleCategory.hcomp_cellId]
  have hcast :
      vcomp (vcomp F.unit (leftUnitorInv F.loose) (Category.comp_id _) (Category.comp_id _))
          (cellId (looseId b ⊙ F.loose))
          ((Category.comp_id f).trans (Category.comp_id f).symm) (Category.comp_id _) =
        (vcomp F.unit (leftUnitorInv F.loose) (Category.comp_id _)
          (Category.comp_id _)).cast (Category.comp_id f).symm rfl := by
    rw [← PseudoDoubleCategory.cast_vcomp _ _ (Category.comp_id _) (Category.comp_id _)
        (Category.comp_id f).symm rfl,
      PseudoDoubleCategory.vcomp_id]
  conv_lhs => arg 1; rw [hcast]
  rw [PseudoDoubleCategory.vcomp_cast_left,
    PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 b) (g₂₃ := 𝟙 a),
    PseudoDoubleCategory.leftUnitorInv_vcomp, PseudoDoubleCategory.vcomp_id]

theorem unit_comp_right_unitor {a b : D} {f : a ⟶ b}
    (F₀ : Conjoint (𝟙 a)) (F : Conjoint f) (F₁₂ : Conjoint (𝟙 a ≫ f)) :
    vcomp (F₁₂.unit.cast (Category.id_comp f) rfl)
        (vcomp (compIso F₁₂ F₀ F).hom
          (vcomp (hcomp (cellId F.loose) (idIso F₀).hom) (rightUnitor F.loose)
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id _) (Category.comp_id _) = F.unit := by
  rw [PseudoDoubleCategory.vcomp_cast_left,
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a ≫ f) (g₁₂ := 𝟙 a),
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a ≫ f) (g₁₂ := 𝟙 a),
    unit_vcomp_compIso_hom]
  conv_lhs =>
    arg 1
    rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := f) (g₂₃ := 𝟙 a),
      ← PseudoDoubleCategory.interchange _ _ _ _ (Category.comp_id _) (Category.comp_id _)
        (Category.comp_id _),
      PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id,
      ← PseudoDoubleCategory.id_vcomp F.unit,
      ← PseudoDoubleCategory.vcomp_id (idIso F₀).hom,
      PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.comp_id _)
        (hh := Category.comp_id _),
      ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 a),
      PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 a),
      ← PseudoDoubleCategory.unitCell_id a,
      ← PseudoDoubleCategory.leftUnitorInv_naturality (idIso F₀).hom,
      ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 a),
      unit_vcomp_idIso_hom, PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.id_vcomp,
      PseudoDoubleCategory.leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
      ← PseudoDoubleCategory.unitCell_id a]
  rw [← PseudoDoubleCategory.cast_vcomp (rightUnitorInv (looseId a))
      (hcomp F.unit (unitCell (𝟙 a))) (Category.id_comp _) (Category.id_comp _)
      (Category.id_comp f).symm rfl,
    PseudoDoubleCategory.vcomp_cast_left,
    PseudoDoubleCategory.rightUnitorInv_vcomp_hcomp_unitCell_vcomp_rightUnitor]

private theorem hcomp_leftUnitorInv_vcomp_associator {a b c : D} (n : Loose c b) (m : Loose b a) :
    vcomp (hcomp (leftUnitorInv n) (cellId m)) (associator (looseId c) n m)
        (Category.id_comp _) (Category.id_comp _) =
      leftUnitorInv (n ⊙ m) := by
  let a' : LooseBicat D := ⟨a⟩
  let b' : LooseBicat D := ⟨b⟩
  let c' : LooseBicat D := ⟨c⟩
  let n' : c' ⟶ b' := n
  let m' : b' ⟶ a' := m
  have hb : (λ_ n').inv ▷ m' ≫ (α_ (𝟙 c') n' m').hom = (λ_ (n' ≫ m')).inv := by bicategory
  simpa only [a', b', c', n', m', LooseBicat.comp_def, LooseBicat.id_def, LooseHom.comp_def,
    CategoryStruct.comp, CategoryStruct.id, LooseBicat.leftUnitor_inv,
    LooseBicat.associator_hom, LooseBicat.whiskerRight_def, Globular.whiskerRight_def,
    Globular.comp_def] using hb

private theorem unit_comp_associator_slide {a b c d : D} {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d}
    (F₁ : Conjoint f) (F₂ : Conjoint g) (F₃ : Conjoint h) :
    vcomp
        (hcomp
          (vcomp (vcomp F₂.unit (leftUnitorInv F₂.loose) (Category.comp_id _) (Category.comp_id _))
            (hcomp F₃.unit (cellId F₂.loose)) rfl (Category.id_comp _))
          (cellId F₁.loose))
        (associator F₃.loose F₂.loose F₁.loose) (Category.comp_id _) (Category.id_comp _) =
      vcomp
        (vcomp (hcomp F₂.unit (cellId F₁.loose)) (leftUnitorInv (F₂.loose ⊙ F₁.loose))
          (Category.comp_id _) (Category.comp_id _))
        (hcomp F₃.unit (hcomp (cellId F₂.loose) (cellId F₁.loose)))
        rfl (Category.id_comp _) := by
  conv_lhs =>
    arg 1; rw [← PseudoDoubleCategory.vcomp_id (cellId F₁.loose),
      PseudoDoubleCategory.interchange (hf := rfl) (hg := Category.id_comp _)
        (hh := Category.id_comp _)]
  rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := h) (g₂₃ := 𝟙 a),
    PseudoDoubleCategory.associator_naturality F₃.unit (cellId F₂.loose) (cellId F₁.loose),
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := g) (g₁₂ := 𝟙 a)]
  conv_lhs =>
    arg 1; rw [← PseudoDoubleCategory.vcomp_id (cellId F₁.loose),
      PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := Category.comp_id _)
        (hh := Category.id_comp _),
      PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 c) (g₂₃ := 𝟙 a),
      hcomp_leftUnitorInv_vcomp_associator]

theorem unit_comp_associator {a b c d : D} {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d}
    (F₁ : Conjoint f) (F₂ : Conjoint g) (F₃ : Conjoint h)
    (F₁₂ : Conjoint (f ≫ g)) (F₂₃ : Conjoint (g ≫ h))
    (F₁₂₃ : Conjoint (f ≫ (g ≫ h))) (F'₁₂₃ : Conjoint ((f ≫ g) ≫ h)) :
    vcomp (F₁₂₃.unit.cast (Category.assoc f g h).symm rfl)
        (vcomp (compIso F₁₂₃ F₁ F₂₃).hom
          (vcomp (hcomp (compIso F₂₃ F₂ F₃).hom (cellId F₁.loose))
            (vcomp (associator F₃.loose F₂.loose F₁.loose)
              (vcomp (hcomp (cellId F₃.loose) (compIso F₁₂ F₁ F₂).inv)
                (compIso F'₁₂₃ F₁₂ F₃).inv
                (Category.id_comp _) (Category.id_comp _))
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id _) (Category.comp_id _) = F'₁₂₃.unit := by
  rw [PseudoDoubleCategory.vcomp_cast_left,
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := f ≫ g ≫ h) (g₁₂ := 𝟙 a),
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := f ≫ g ≫ h) (g₁₂ := 𝟙 a),
    unit_vcomp_compIso_hom]
  conv_lhs => arg 1; rw [unit_vcomp_compIso_right F₂₃ F₂ F₃ F₁]
  rw [← PseudoDoubleCategory.vcomp_assoc (f₁₂ := f ≫ g ≫ h) (g₁₂ := 𝟙 a),
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := (f ≫ g) ≫ h) (g₁₂ := 𝟙 a)]
  conv_lhs =>
    arg 1; arg 1; rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := g ≫ h) (g₂₃ := 𝟙 a)]
    arg 2; rw [unit_comp_associator_slide]
  conv_lhs =>
    arg 1; arg 1; rw [PseudoDoubleCategory.hcomp_cellId,
      ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := f ≫ g) (g₁₂ := 𝟙 a)]
    arg 1; rw [← PseudoDoubleCategory.vcomp_assoc (f₁₂ := f ≫ g) (g₁₂ := 𝟙 a)]
  conv_lhs =>
    arg 1; rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := h) (g₂₃ := 𝟙 a),
      ← PseudoDoubleCategory.interchange _ _ _ _ (Category.comp_id _) (Category.id_comp _)
        (Category.comp_id _), PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp,
      ← PseudoDoubleCategory.id_vcomp F₃.unit,
      ← PseudoDoubleCategory.vcomp_id (compIso F₁₂ F₁ F₂).inv,
      PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
        (hh := Category.comp_id _), ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := f ≫ g) (g₁₂ := 𝟙 a)]
    arg 1; rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 c) (g₂₃ := 𝟙 a),
      ← PseudoDoubleCategory.unitCell_id c,
      ← PseudoDoubleCategory.leftUnitorInv_naturality (compIso F₁₂ F₁ F₂).inv,
      ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := f ≫ g) (g₁₂ := 𝟙 a), unit_vcomp_compIso_inv]
  exact unit_vcomp_compIso_inv F'₁₂₃ F₁₂ F₃

end Conjoint

/-! ### Companion and conjoint pseudofunctors -/

/-- The covariant pseudofunctor from `LocallyDiscrete D` to `LooseBicat D` sending a tight arrow
`f` to its chosen companion `(Companion.choose f).loose`. -/
-- Body exposed so `obj`, `map`, `mapId`, `mapComp` reduce definitionally downstream.
@[expose] noncomputable def companionPseudofunctor [HasCompanions D] :
    LocallyDiscrete D ⥤ᵖ LooseBicat D :=
  LocallyDiscrete.mkPseudofunctor
    (fun a => ⟨a⟩)
    (fun f => (Companion.choose f).loose)
    (fun a => Companion.idIso (Companion.choose (𝟙 a)))
    (fun f g =>
      Companion.compIso (Companion.choose (f ≫ g)) (Companion.choose f) (Companion.choose g))
    (fun f g h => by
      rw [Companion.eqToHom_choose_eq_uniqueUpToIso (Category.assoc f g h)]
      refine Companion.eq_uniqueUpToIso_hom_of_unit
        ((Companion.choose ((f ≫ g) ≫ h)).cast (Category.assoc f g h))
        (Companion.choose (f ≫ (g ≫ h))) _ ?_
      simp only [CategoryStruct.comp, LooseBicat.whiskerRight_def, LooseBicat.whiskerLeft_def,
        LooseBicat.associator_hom, Globular.comp_def, Globular.whiskerRight_def,
        Globular.whiskerLeft_def, Companion.cast_unit]
      exact Companion.unit_comp_associator (Companion.choose f) (Companion.choose g)
        (Companion.choose h) (Companion.choose (f ≫ g)) (Companion.choose (g ≫ h))
        (Companion.choose ((f ≫ g) ≫ h)) (Companion.choose (f ≫ (g ≫ h))))
    (fun f => by
      rw [Companion.eqToHom_choose_eq_uniqueUpToIso (Category.id_comp f)]
      refine Companion.eq_uniqueUpToIso_hom_of_unit
        ((Companion.choose (𝟙 _ ≫ f)).cast (Category.id_comp f)) (Companion.choose f) _ ?_
      simp only [CategoryStruct.comp, LooseBicat.whiskerRight_def, LooseBicat.leftUnitor_hom,
        Globular.comp_def, Globular.whiskerRight_def, Companion.cast_unit]
      exact Companion.unit_comp_left_unitor (Companion.choose (𝟙 _)) (Companion.choose f)
        (Companion.choose (𝟙 _ ≫ f)))
    (fun f => by
      rw [Companion.eqToHom_choose_eq_uniqueUpToIso (Category.comp_id f)]
      refine Companion.eq_uniqueUpToIso_hom_of_unit
        ((Companion.choose (f ≫ 𝟙 _)).cast (Category.comp_id f)) (Companion.choose f) _ ?_
      simp only [CategoryStruct.comp, LooseBicat.whiskerLeft_def, LooseBicat.rightUnitor_hom,
        Globular.comp_def, Globular.whiskerLeft_def, Companion.cast_unit]
      exact Companion.unit_comp_right_unitor (Companion.choose f) (Companion.choose (𝟙 _))
        (Companion.choose (f ≫ 𝟙 _)))

@[simp]
theorem companionPseudofunctor_obj [HasCompanions D] (a : LocallyDiscrete D) :
    companionPseudofunctor.obj a = ⟨a.as⟩ := (rfl)

@[simp]
theorem companionPseudofunctor_map [HasCompanions D] {a b : LocallyDiscrete D} (f : a ⟶ b) :
    companionPseudofunctor.map f = (Companion.choose f.as).loose := (rfl)

@[simp]
theorem companionPseudofunctor_mapId [HasCompanions D] (a : LocallyDiscrete D) :
    companionPseudofunctor.mapId a = Companion.idIso (Companion.choose (𝟙 a.as)) := (rfl)

@[simp]
theorem companionPseudofunctor_mapComp [HasCompanions D] {a b c : LocallyDiscrete D}
    (f : a ⟶ b) (g : b ⟶ c) :
    companionPseudofunctor.mapComp f g =
      Companion.compIso (Companion.choose (f.as ≫ g.as)) (Companion.choose f.as)
        (Companion.choose g.as) := (rfl)

/-- The contravariant pseudofunctor from `LocallyDiscrete Dᵒᵖ` to `LooseBicat D` sending a tight
arrow `f` to its chosen conjoint `(Conjoint.choose f.unop).loose`. -/
-- Body exposed so `obj`, `map`, `mapId`, `mapComp` reduce definitionally downstream.
@[expose] noncomputable def conjointPseudofunctor [HasConjoints D] :
    LocallyDiscrete Dᵒᵖ ⥤ᵖ LooseBicat D :=
  LocallyDiscrete.mkPseudofunctor
    (fun a => ⟨a.unop⟩)
    (fun f => (Conjoint.choose f.unop).loose)
    (fun a => Conjoint.idIso (Conjoint.choose (𝟙 a.unop)))
    (fun f g =>
      Conjoint.compIso (Conjoint.choose (f ≫ g).unop) (Conjoint.choose g.unop)
        (Conjoint.choose f.unop))
    (fun f g h => by
      rw [Conjoint.eqToHom_choose_eq_uniqueUpToIso
        (congrArg Quiver.Hom.unop (Category.assoc f g h))]
      refine Conjoint.eq_uniqueUpToIso_hom_of_unit
        ((Conjoint.choose ((f ≫ g) ≫ h).unop).cast
          (congrArg Quiver.Hom.unop (Category.assoc f g h)))
        (Conjoint.choose (f ≫ (g ≫ h)).unop) _ ?_
      simp only [CategoryStruct.comp, LooseBicat.whiskerRight_def, LooseBicat.whiskerLeft_def,
        LooseBicat.associator_hom, Globular.comp_def, Globular.whiskerRight_def,
        Globular.whiskerLeft_def, Conjoint.cast_unit]
      exact Conjoint.unit_comp_associator (Conjoint.choose h.unop) (Conjoint.choose g.unop)
        (Conjoint.choose f.unop) (Conjoint.choose (g ≫ h).unop) (Conjoint.choose (f ≫ g).unop)
        (Conjoint.choose ((f ≫ g) ≫ h).unop) (Conjoint.choose (f ≫ (g ≫ h)).unop))
    (fun f => by
      rw [Conjoint.eqToHom_choose_eq_uniqueUpToIso
        (congrArg Quiver.Hom.unop (Category.id_comp f))]
      refine Conjoint.eq_uniqueUpToIso_hom_of_unit
        ((Conjoint.choose (𝟙 _ ≫ f).unop).cast (congrArg Quiver.Hom.unop (Category.id_comp f)))
        (Conjoint.choose f.unop) _ ?_
      simp only [CategoryStruct.comp, LooseBicat.whiskerRight_def, LooseBicat.leftUnitor_hom,
        Globular.comp_def, Globular.whiskerRight_def, Conjoint.cast_unit]
      exact Conjoint.unit_comp_left_unitor (Conjoint.choose f.unop) (Conjoint.choose (𝟙 _))
        (Conjoint.choose (𝟙 _ ≫ f).unop))
    (fun f => by
      rw [Conjoint.eqToHom_choose_eq_uniqueUpToIso
        (congrArg Quiver.Hom.unop (Category.comp_id f))]
      refine Conjoint.eq_uniqueUpToIso_hom_of_unit
        ((Conjoint.choose (f ≫ 𝟙 _).unop).cast (congrArg Quiver.Hom.unop (Category.comp_id f)))
        (Conjoint.choose f.unop) _ ?_
      simp only [CategoryStruct.comp, LooseBicat.whiskerLeft_def, LooseBicat.rightUnitor_hom,
        Globular.comp_def, Globular.whiskerLeft_def, Conjoint.cast_unit]
      exact Conjoint.unit_comp_right_unitor (Conjoint.choose (𝟙 _)) (Conjoint.choose f.unop)
        (Conjoint.choose (f ≫ 𝟙 _).unop))

@[simp]
theorem conjointPseudofunctor_obj [HasConjoints D] (a : LocallyDiscrete Dᵒᵖ) :
    conjointPseudofunctor.obj a = ⟨a.as.unop⟩ := (rfl)

@[simp]
theorem conjointPseudofunctor_map [HasConjoints D] {a b : LocallyDiscrete Dᵒᵖ} (f : a ⟶ b) :
    conjointPseudofunctor.map f = (Conjoint.choose f.as.unop).loose := (rfl)

@[simp]
theorem conjointPseudofunctor_mapId [HasConjoints D] (a : LocallyDiscrete Dᵒᵖ) :
    conjointPseudofunctor.mapId a = Conjoint.idIso (Conjoint.choose (𝟙 a.as.unop)) := (rfl)

@[simp]
theorem conjointPseudofunctor_mapComp [HasConjoints D] {a b c : LocallyDiscrete Dᵒᵖ}
    (f : a ⟶ b) (g : b ⟶ c) :
    conjointPseudofunctor.mapComp f g =
      Conjoint.compIso (Conjoint.choose (f.as ≫ g.as).unop) (Conjoint.choose g.as.unop)
        (Conjoint.choose f.as.unop) := (rfl)

end

end TauCeti
