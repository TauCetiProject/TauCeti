/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Comp
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-!
# Functoriality and pseudofunctors for companions and conjoints

This file establishes the compatibility of canonical isomorphisms `uniqueUpToIso` between
companions and conjoints with composition, identities, unitors, and associators, and packages
chosen companions and conjoints into pseudofunctors from `LocallyDiscrete D` (respectively
`LocallyDiscrete Dᵒᵖ`) into `LooseBicat D`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Proposition 4.16 (arXiv numbering). The proposition states pseudofunctoriality without proof;
  the coherence laws are verified here.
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

/-- Canonical isomorphism between composites of companions is the horizontal composite of
canonical isomorphisms. -/
@[simp]
theorem uniqueUpToIso_comp {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F₁ F₂ : Companion f) (G₁ G₂ : Companion g) :
    (F₁.comp G₁).uniqueUpToIso (F₂.comp G₂) =
      (F₁.uniqueUpToIso F₂).hcomp (G₁.uniqueUpToIso G₂) := by
  -- Use uniqueness on units; interchange combines the two canonical comparisons.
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
  -- Test on the binding unit and cancel the identity composite using unitor naturality.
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
  -- Test on the binding unit and cancel the identity composite using unitor naturality.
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
  -- Test on the binding unit, move the associator through the pasted units,
  -- and use unitor coherence before applying interchange.
  apply CellIso.ext_hom
  refine (eq_uniqueUpToIso_hom_of_unit ((F.comp G).comp H)
    ((F.comp (G.comp H)).cast (Category.assoc f g h).symm) _ ?_).symm
  unfold Companion.comp Companion.cast; dsimp only
  rw [associatorIso_hom, PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 a) (g₂₃ := h),
    ← PseudoDoubleCategory.hcomp_cellId,
    PseudoDoubleCategory.associator_naturality (cellId F.loose) (cellId G.loose) H.unit,
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := f ≫ g)]
  conv_lhs =>
    arg 1
    rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 c),
      rightUnitorInv_vcomp_associator]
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

/-- Canonical isomorphism between composites of conjoints is the horizontal composite of
canonical isomorphisms (in contravariant order). -/
@[simp]
theorem uniqueUpToIso_comp {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F₁ F₂ : Conjoint f) (G₁ G₂ : Conjoint g) :
    (F₁.comp G₁).uniqueUpToIso (F₂.comp G₂) =
      (G₁.uniqueUpToIso G₂).hcomp (F₁.uniqueUpToIso F₂) := by
  -- Use uniqueness on units; interchange combines the two canonical comparisons.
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
  -- Test on the binding unit and cancel the identity composite using unitor naturality.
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
  -- Test on the binding unit and cancel the identity composite using unitor naturality.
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
  -- Test on the binding unit, move the associator through the pasted units,
  -- and use unitor coherence before applying interchange.
  apply CellIso.ext_hom
  refine (eq_uniqueUpToIso_hom_of_unit ((F.comp G).comp H)
    ((F.comp (G.comp H)).cast (Category.assoc f g h).symm) _ ?_).symm
  unfold Conjoint.comp Conjoint.cast; dsimp only
  rw [CellIso.symm_hom, associatorIso_inv,
    PseudoDoubleCategory.vcomp_assoc (f₂₃ := h) (g₂₃ := 𝟙 a),
    ← PseudoDoubleCategory.hcomp_cellId,
    PseudoDoubleCategory.associatorInv_naturality H.unit (cellId G.loose) (cellId F.loose),
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := f ≫ g) (g₁₂ := 𝟙 a)]
  conv_lhs =>
    arg 1
    rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 c) (g₂₃ := 𝟙 a),
      leftUnitorInv_vcomp_associatorInv]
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

/-! ### Canonical comparison isomorphisms and pseudofunctor coherence -/

namespace Companion

/-- The canonical isomorphism from `FG.loose` to the composite of `F.loose` and `G.loose`
in forward order, induced by `uniqueUpToIso`. -/
def compIso {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (FG : Companion (f ≫ g)) (F : Companion f) (G : Companion g) :
    Iso (C := LooseHom a c) FG.loose (F.loose ⊙ G.loose) :=
  (FG.uniqueUpToIso (F.comp G)).toIso

@[simp]
theorem compIso_hom {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (FG : Companion (f ≫ g)) (F : Companion f) (G : Companion g) :
    (compIso FG F G).hom = (FG.uniqueUpToIso (F.comp G)).hom := by
  unfold compIso
  exact GlobularIso.toIso_hom (FG.uniqueUpToIso (F.comp G))

@[simp]
theorem compIso_inv {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (FG : Companion (f ≫ g)) (F : Companion f) (G : Companion g) :
    (compIso FG F G).inv = (FG.uniqueUpToIso (F.comp G)).inv := by
  unfold compIso
  exact GlobularIso.toIso_inv (FG.uniqueUpToIso (F.comp G))

/-- The canonical isomorphism from the loose arrow of a companion of `𝟙 a`
to `looseId a`, induced by `uniqueUpToIso`. -/
def idIso {a : D} (F : Companion (𝟙 a)) : Iso (C := LooseHom a a) F.loose (looseId a) :=
  (F.uniqueUpToIso (Companion.id a)).toIso

@[simp]
theorem idIso_hom {a : D} (F : Companion (𝟙 a)) :
    (idIso F).hom = (F.uniqueUpToIso (Companion.id a)).hom := by
  unfold idIso
  exact GlobularIso.toIso_hom (F.uniqueUpToIso (Companion.id a))

@[simp]
theorem idIso_inv {a : D} (F : Companion (𝟙 a)) :
    (idIso F).inv = (F.uniqueUpToIso (Companion.id a)).inv := by
  unfold idIso
  exact GlobularIso.toIso_inv (F.uniqueUpToIso (Companion.id a))

private theorem compIso_id_comp_hom {a b : D} {f : a ⟶ b}
    (F₀ : Companion (𝟙 a)) (F : Companion f) (FG : Companion (𝟙 a ≫ f)) :
    vcomp (compIso FG F₀ F).hom
        (vcomp (hcomp (idIso F₀).hom (cellId F.loose)) (leftUnitor F.loose)
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) =
      ((FG.cast (Category.id_comp f)).uniqueUpToIso F).hom := by
  -- Insert the canonical identity composite and use its unitor comparison.
  have hc := congrArg (fun φ : GlobularIso FG.loose F.loose => φ.hom)
    (uniqueUpToIso_trans FG (F₀.comp F) (F.cast (Category.id_comp f).symm))
  rw [← uniqueUpToIso_trans (F₀.comp F) ((Companion.id a).comp F)
    (F.cast (Category.id_comp f).symm)] at hc
  rw [uniqueUpToIso_cast_right (Category.id_comp f) FG F] at hc
  erw [CellIso.trans_hom, CellIso.trans_hom] at hc
  erw [uniqueUpToIso_id_comp F, uniqueUpToIso_comp, uniqueUpToIso_self,
    CellIso.hcomp_hom, CellIso.refl_hom, leftUnitorIso_hom] at hc
  -- Compute only the frame transport so dependent loose endpoints agree.
  unfold cast at hc ⊢
  erw [compIso_hom, idIso_hom]
  exact hc

private theorem compIso_comp_id_hom {a b : D} {f : a ⟶ b}
    (F : Companion f) (F₀ : Companion (𝟙 b)) (FG : Companion (f ≫ 𝟙 b)) :
    vcomp (compIso FG F F₀).hom
        (vcomp (hcomp (cellId F.loose) (idIso F₀).hom) (rightUnitor F.loose)
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) =
      ((FG.cast (Category.comp_id f)).uniqueUpToIso F).hom := by
  -- Insert the canonical identity composite and use its unitor comparison.
  have hc := congrArg (fun φ : GlobularIso FG.loose F.loose => φ.hom)
    (uniqueUpToIso_trans FG (F.comp F₀) (F.cast (Category.comp_id f).symm))
  rw [← uniqueUpToIso_trans (F.comp F₀) (F.comp (Companion.id b))
    (F.cast (Category.comp_id f).symm)] at hc
  rw [uniqueUpToIso_cast_right (Category.comp_id f) FG F] at hc
  erw [CellIso.trans_hom, CellIso.trans_hom] at hc
  erw [uniqueUpToIso_comp_id F, uniqueUpToIso_comp, uniqueUpToIso_self,
    CellIso.hcomp_hom, CellIso.refl_hom, rightUnitorIso_hom] at hc
  -- Compute only the frame transport so dependent loose endpoints agree.
  unfold cast at hc ⊢
  erw [compIso_hom, idIso_hom]
  exact hc

private theorem compIso_assoc_hom {a b c d : D} {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d}
    (F₁ : Companion f) (F₂ : Companion g) (F₃ : Companion h)
    (F₁₂ : Companion (f ≫ g)) (F₂₃ : Companion (g ≫ h))
    (F₁₂₃ : Companion ((f ≫ g) ≫ h)) (F'₁₂₃ : Companion (f ≫ (g ≫ h))) :
    vcomp (compIso F₁₂₃ F₁₂ F₃).hom
          (vcomp (hcomp (compIso F₁₂ F₁ F₂).hom (cellId F₃.loose))
            (vcomp (associator F₁.loose F₂.loose F₃.loose)
              (vcomp (hcomp (cellId F₁.loose) (compIso F₂₃ F₂ F₃).inv)
                (compIso F'₁₂₃ F₁ F₂₃).inv
                (Category.id_comp _) (Category.id_comp _))
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _) =
      ((F₁₂₃.cast (Category.assoc f g h)).uniqueUpToIso F'₁₂₃).hom := by
  -- Insert both canonical triple composites; their comparison is the associator.
  have hc := congrArg (fun φ : GlobularIso F₁₂₃.loose F'₁₂₃.loose => φ.hom)
    (uniqueUpToIso_trans (F₁₂₃.cast (Category.assoc f g h)) (F₁.comp (F₂.comp F₃)) F'₁₂₃)
  rw [← uniqueUpToIso_trans_cast_right (Category.assoc f g h)
      F₁₂₃ ((F₁.comp F₂).comp F₃) (F₁.comp (F₂.comp F₃)),
    ← uniqueUpToIso_trans F₁₂₃ (F₁₂.comp F₃) ((F₁.comp F₂).comp F₃),
    ← uniqueUpToIso_trans (F₁.comp (F₂.comp F₃)) (F₁.comp F₂₃) F'₁₂₃] at hc
  erw [CellIso.trans_hom, CellIso.trans_hom, CellIso.trans_hom, CellIso.trans_hom] at hc
  erw [← uniqueUpToIso_cast_right, uniqueUpToIso_comp_assoc,
    uniqueUpToIso_comp, uniqueUpToIso_comp, uniqueUpToIso_self, uniqueUpToIso_self,
    CellIso.hcomp_hom, CellIso.hcomp_hom, CellIso.refl_hom, CellIso.refl_hom,
    associatorIso_hom, ← uniqueUpToIso_symm F₂₃ (F₂.comp F₃), CellIso.symm_hom,
    ← uniqueUpToIso_symm F'₁₂₃ (F₁.comp F₂₃), CellIso.symm_hom] at hc
  -- Compute only the frame transport so dependent loose endpoints agree.
  unfold cast at hc ⊢
  -- Use globular associativity so all intermediate tight boundaries stay identities.
  erw [← Globular.comp_def, ← Globular.comp_def, ← Globular.comp_def,
    ← Globular.comp_def] at hc
  erw [Globular.comp_assoc, Globular.comp_assoc] at hc
  erw [Globular.comp_def, Globular.comp_def, Globular.comp_def, Globular.comp_def] at hc
  erw [compIso_hom, compIso_hom, compIso_inv, compIso_inv]
  exact hc

end Companion

namespace Conjoint

/-- The canonical isomorphism from `FG.loose` to the composite of `F.loose` and `G.loose`
in contravariant order, induced by `uniqueUpToIso`. -/
def compIso {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (FG : Conjoint (f ≫ g)) (F : Conjoint f) (G : Conjoint g) :
    Iso (C := LooseHom c a) FG.loose (G.loose ⊙ F.loose) :=
  (FG.uniqueUpToIso (F.comp G)).toIso

@[simp]
theorem compIso_hom {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (FG : Conjoint (f ≫ g)) (F : Conjoint f) (G : Conjoint g) :
    (compIso FG F G).hom = (FG.uniqueUpToIso (F.comp G)).hom := by
  unfold compIso
  exact GlobularIso.toIso_hom (FG.uniqueUpToIso (F.comp G))

@[simp]
theorem compIso_inv {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (FG : Conjoint (f ≫ g)) (F : Conjoint f) (G : Conjoint g) :
    (compIso FG F G).inv = (FG.uniqueUpToIso (F.comp G)).inv := by
  unfold compIso
  exact GlobularIso.toIso_inv (FG.uniqueUpToIso (F.comp G))

/-- The canonical isomorphism from the loose arrow of a conjoint of `𝟙 a`
to `looseId a`, induced by `uniqueUpToIso`. -/
def idIso {a : D} (F : Conjoint (𝟙 a)) : Iso (C := LooseHom a a) F.loose (looseId a) :=
  (F.uniqueUpToIso (Conjoint.id a)).toIso

@[simp]
theorem idIso_hom {a : D} (F : Conjoint (𝟙 a)) :
    (idIso F).hom = (F.uniqueUpToIso (Conjoint.id a)).hom := by
  unfold idIso
  exact GlobularIso.toIso_hom (F.uniqueUpToIso (Conjoint.id a))

@[simp]
theorem idIso_inv {a : D} (F : Conjoint (𝟙 a)) :
    (idIso F).inv = (F.uniqueUpToIso (Conjoint.id a)).inv := by
  unfold idIso
  exact GlobularIso.toIso_inv (F.uniqueUpToIso (Conjoint.id a))

private theorem compIso_comp_id_hom {a b : D} {f : a ⟶ b}
    (F : Conjoint f) (F₀ : Conjoint (𝟙 b)) (FG : Conjoint (f ≫ 𝟙 b)) :
    vcomp (compIso FG F F₀).hom
        (vcomp (hcomp (idIso F₀).hom (cellId F.loose)) (leftUnitor F.loose)
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) =
      ((FG.cast (Category.comp_id f)).uniqueUpToIso F).hom := by
  -- Insert the canonical identity composite and use its unitor comparison.
  have hc := congrArg (fun φ : GlobularIso FG.loose F.loose => φ.hom)
    (uniqueUpToIso_trans FG (F.comp F₀) (F.cast (Category.comp_id f).symm))
  rw [← uniqueUpToIso_trans (F.comp F₀) (F.comp (Conjoint.id b))
    (F.cast (Category.comp_id f).symm)] at hc
  rw [uniqueUpToIso_cast_right (Category.comp_id f) FG F] at hc
  erw [CellIso.trans_hom, CellIso.trans_hom] at hc
  erw [uniqueUpToIso_comp_id F, uniqueUpToIso_comp, uniqueUpToIso_self,
    CellIso.hcomp_hom, CellIso.refl_hom, leftUnitorIso_hom] at hc
  -- Compute only the frame transport so dependent loose endpoints agree.
  unfold cast at hc ⊢
  erw [compIso_hom, idIso_hom]
  exact hc

private theorem compIso_id_comp_hom {a b : D} {f : a ⟶ b}
    (F₀ : Conjoint (𝟙 a)) (F : Conjoint f) (FG : Conjoint (𝟙 a ≫ f)) :
    vcomp (compIso FG F₀ F).hom
        (vcomp (hcomp (cellId F.loose) (idIso F₀).hom) (rightUnitor F.loose)
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) =
      ((FG.cast (Category.id_comp f)).uniqueUpToIso F).hom := by
  -- Insert the canonical identity composite and use its unitor comparison.
  have hc := congrArg (fun φ : GlobularIso FG.loose F.loose => φ.hom)
    (uniqueUpToIso_trans FG (F₀.comp F) (F.cast (Category.id_comp f).symm))
  rw [← uniqueUpToIso_trans (F₀.comp F) ((Conjoint.id a).comp F)
    (F.cast (Category.id_comp f).symm)] at hc
  rw [uniqueUpToIso_cast_right (Category.id_comp f) FG F] at hc
  erw [CellIso.trans_hom, CellIso.trans_hom] at hc
  erw [uniqueUpToIso_id_comp F, uniqueUpToIso_comp, uniqueUpToIso_self,
    CellIso.hcomp_hom, CellIso.refl_hom, rightUnitorIso_hom] at hc
  -- Compute only the frame transport so dependent loose endpoints agree.
  unfold cast at hc ⊢
  erw [compIso_hom, idIso_hom]
  exact hc

private theorem compIso_assoc_hom {a b c d : D} {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d}
    (F₁ : Conjoint f) (F₂ : Conjoint g) (F₃ : Conjoint h)
    (F₁₂ : Conjoint (f ≫ g)) (F₂₃ : Conjoint (g ≫ h))
    (F₁₂₃ : Conjoint (f ≫ (g ≫ h))) (F'₁₂₃ : Conjoint ((f ≫ g) ≫ h)) :
    vcomp (compIso F₁₂₃ F₁ F₂₃).hom
          (vcomp (hcomp (compIso F₂₃ F₂ F₃).hom (cellId F₁.loose))
            (vcomp (associator F₃.loose F₂.loose F₁.loose)
              (vcomp (hcomp (cellId F₃.loose) (compIso F₁₂ F₁ F₂).inv)
                (compIso F'₁₂₃ F₁₂ F₃).inv
                (Category.id_comp _) (Category.id_comp _))
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _) =
      ((F₁₂₃.cast ((Category.assoc f g h).symm)).uniqueUpToIso F'₁₂₃).hom := by
  -- The conjoint associator comparison is used in the opposite direction.
  have hc := congrArg (fun φ : GlobularIso F₁₂₃.loose F'₁₂₃.loose => φ.hom)
    (uniqueUpToIso_trans (F₁₂₃.cast (Category.assoc f g h).symm) ((F₁.comp F₂).comp F₃) F'₁₂₃)
  rw [← uniqueUpToIso_trans_cast_right (Category.assoc f g h).symm
      F₁₂₃ (F₁.comp (F₂.comp F₃)) ((F₁.comp F₂).comp F₃),
    ← uniqueUpToIso_trans F₁₂₃ (F₁.comp F₂₃) (F₁.comp (F₂.comp F₃)),
    ← uniqueUpToIso_trans ((F₁.comp F₂).comp F₃) (F₁₂.comp F₃) F'₁₂₃] at hc
  erw [CellIso.trans_hom, CellIso.trans_hom, CellIso.trans_hom, CellIso.trans_hom] at hc
  erw [← uniqueUpToIso_symm ((F₁.comp F₂).comp F₃)
      ((F₁.comp (F₂.comp F₃)).cast (Category.assoc f g h).symm),
    uniqueUpToIso_comp_assoc, CellIso.symm_hom, CellIso.symm_inv,
    uniqueUpToIso_comp, uniqueUpToIso_comp, uniqueUpToIso_self, uniqueUpToIso_self,
    CellIso.hcomp_hom, CellIso.hcomp_hom, CellIso.refl_hom, CellIso.refl_hom,
    associatorIso_hom, ← uniqueUpToIso_symm F₁₂ (F₁.comp F₂), CellIso.symm_hom,
    ← uniqueUpToIso_symm F'₁₂₃ (F₁₂.comp F₃), CellIso.symm_hom] at hc
  -- Compute only the frame transport so dependent loose endpoints agree.
  unfold cast at hc ⊢
  -- Use globular associativity so all intermediate tight boundaries stay identities.
  erw [← Globular.comp_def, ← Globular.comp_def, ← Globular.comp_def,
    ← Globular.comp_def] at hc
  erw [Globular.comp_assoc, Globular.comp_assoc] at hc
  erw [Globular.comp_def, Globular.comp_def, Globular.comp_def, Globular.comp_def] at hc
  erw [compIso_hom, compIso_hom, compIso_inv, compIso_inv]
  exact hc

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
      rw [Companion.eqToHom_choose_loose_eq_uniqueUpToIso_hom (Category.assoc f g h)]
      simp only [CategoryStruct.comp, LooseBicat.whiskerRight_def, LooseBicat.whiskerLeft_def,
        LooseBicat.associator_hom, Globular.comp_def, Globular.whiskerRight_def,
        Globular.whiskerLeft_def]
      exact Companion.compIso_assoc_hom (Companion.choose f) (Companion.choose g)
        (Companion.choose h) (Companion.choose (f ≫ g)) (Companion.choose (g ≫ h))
        (Companion.choose ((f ≫ g) ≫ h)) (Companion.choose (f ≫ (g ≫ h))))
    (fun f => by
      rw [Companion.eqToHom_choose_loose_eq_uniqueUpToIso_hom (Category.id_comp f)]
      simp only [CategoryStruct.comp, LooseBicat.whiskerRight_def, LooseBicat.leftUnitor_hom,
        Globular.comp_def, Globular.whiskerRight_def]
      exact Companion.compIso_id_comp_hom (Companion.choose (𝟙 _)) (Companion.choose f)
        (Companion.choose (𝟙 _ ≫ f)))
    (fun f => by
      rw [Companion.eqToHom_choose_loose_eq_uniqueUpToIso_hom (Category.comp_id f)]
      simp only [CategoryStruct.comp, LooseBicat.whiskerLeft_def, LooseBicat.rightUnitor_hom,
        Globular.comp_def, Globular.whiskerLeft_def]
      exact Companion.compIso_comp_id_hom (Companion.choose f) (Companion.choose (𝟙 _))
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
      rw [Conjoint.eqToHom_choose_loose_eq_uniqueUpToIso_hom
        (congrArg Quiver.Hom.unop (Category.assoc f g h))]
      simp only [CategoryStruct.comp, LooseBicat.whiskerRight_def, LooseBicat.whiskerLeft_def,
        LooseBicat.associator_hom, Globular.comp_def, Globular.whiskerRight_def,
        Globular.whiskerLeft_def]
      exact Conjoint.compIso_assoc_hom (Conjoint.choose h.unop) (Conjoint.choose g.unop)
        (Conjoint.choose f.unop) (Conjoint.choose (g ≫ h).unop) (Conjoint.choose (f ≫ g).unop)
        (Conjoint.choose ((f ≫ g) ≫ h).unop) (Conjoint.choose (f ≫ (g ≫ h)).unop))
    (fun f => by
      rw [Conjoint.eqToHom_choose_loose_eq_uniqueUpToIso_hom
        (congrArg Quiver.Hom.unop (Category.id_comp f))]
      simp only [CategoryStruct.comp, LooseBicat.whiskerRight_def, LooseBicat.leftUnitor_hom,
        Globular.comp_def, Globular.whiskerRight_def]
      exact Conjoint.compIso_comp_id_hom (Conjoint.choose f.unop) (Conjoint.choose (𝟙 _))
        (Conjoint.choose (𝟙 _ ≫ f).unop))
    (fun f => by
      rw [Conjoint.eqToHom_choose_loose_eq_uniqueUpToIso_hom
        (congrArg Quiver.Hom.unop (Category.comp_id f))]
      simp only [CategoryStruct.comp, LooseBicat.whiskerLeft_def, LooseBicat.rightUnitor_hom,
        Globular.comp_def, Globular.whiskerLeft_def]
      exact Conjoint.compIso_id_comp_hom (Conjoint.choose (𝟙 _)) (Conjoint.choose f.unop)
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
