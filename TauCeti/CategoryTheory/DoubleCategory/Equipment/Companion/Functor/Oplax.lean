/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Comp
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Opposite
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Functor.Lax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Oplax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Opposite

/-!
# Preservation of companions and conjoints by oplax double functors

An oplax double functor `F : OplaxDoubleFunctor D E` whose domain unit comparison `F.mapUnit a` is
invertible sends any companion `C : Companion f` of `f : a ⟶ b` to a companion
`F.mapCompanion C : Companion (F.map f)` on `F.mapLoose C.loose`, and any conjoint
`G : Conjoint f` to a conjoint `F.mapConjoint G : Conjoint (F.map f)`. For composable tight arrows
`f : a ⟶ b` and `g : b ⟶ c` with invertible unit comparisons `F.mapUnit a` and `F.mapUnit b` at
their sources, `F.mapComp` coincides with the hom of the canonical comparison isomorphism between
the mapped composites and the composites of the mapped companions or conjoints, so `F.mapComp` is
invertible on all companion and conjoint pairs.

Both companion and conjoint preservation and all their coherence laws are derived by tight duality
(`F.tightOp`, `Conjoint.tightOpEquivCompanion`, and `Companion.tightOpEquivConjoint`) from the
corresponding `LaxDoubleFunctor` results.

## Main declarations

* `TauCeti.OplaxDoubleFunctor.mapCompanion` and `TauCeti.OplaxDoubleFunctor.mapConjoint`:
  preservation of companions and conjoints with `loose`, `unit`, `counit`, `cast`, `id`, and
  `comp` laws.
* `TauCeti.OplaxDoubleFunctor.mapGlobular_uniqueUpToIso_hom_companion` and
  `TauCeti.OplaxDoubleFunctor.mapGlobular_uniqueUpToIso_hom_conjoint`: compatibility of
  `F.mapGlobular` with canonical comparison homs.
* `TauCeti.OplaxDoubleFunctor.mapUnit_eq_uniqueUpToIso_hom_companion` and
  `TauCeti.OplaxDoubleFunctor.mapUnit_eq_uniqueUpToIso_hom_conjoint`: identification of
  `F.mapUnit a` with canonical comparison homs.
* `TauCeti.OplaxDoubleFunctor.mapComp_companion_eq_uniqueUpToIso_hom`,
  `TauCeti.OplaxDoubleFunctor.mapComp_conjoint_eq_uniqueUpToIso_hom`,
  `TauCeti.OplaxDoubleFunctor.isIsoCell_mapComp_companion`, and
  `TauCeti.OplaxDoubleFunctor.isIsoCell_mapComp_conjoint`: identification and invertibility of
  `F.mapComp` on companion and conjoint pairs.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §6.
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂ u₃ v₃ w₃ x₃

namespace TauCeti

open CategoryTheory Opposite PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

namespace OplaxDoubleFunctor

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]

/-! ### Preservation of companions (via tight duality) -/

/-- An oplax double functor whose unit comparison at `a` is invertible sends any companion of
`f : a ⟶ b` to a companion of `F.map f`. -/
-- Exposed so consumers can compute `loose`, `unit`, and `counit` types directly.
@[expose] noncomputable def mapCompanion (F : OplaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit a)] (C : Companion f) : Companion (F.map f) :=
  Conjoint.tightOpEquivCompanion (F.map f)
    (F.tightOp.mapConjoint ((Conjoint.tightOpEquivCompanion f).symm C))

/-- Equal oplax double functors map companions to heterogeneously equal structures. -/
theorem mapCompanion_heq_of_eq {F₁ F₂ : OplaxDoubleFunctor D E} (h : F₁ = F₂)
    {a b : D} {f : a ⟶ b} [IsIsoCell (F₁.mapUnit a)] [IsIsoCell (F₂.mapUnit a)]
    (C : Companion f) : HEq (F₁.mapCompanion C) (F₂.mapCompanion C) := by
  subst h; rfl

/-- The underlying loose arrow of `F.mapCompanion C` is `F.mapLoose C.loose`. -/
@[simp]
theorem mapCompanion_loose (F : OplaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit a)] (C : Companion f) :
    (F.mapCompanion C).loose = F.mapLoose C.loose := (rfl)

/-- The counit of `F.mapCompanion C` is `F.mapCell C.counit` followed by `F.mapUnit b`. -/
@[simp]
theorem mapCompanion_counit (F : OplaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit a)] (C : Companion f) :
    (F.mapCompanion C).counit =
      vcomp (F.mapCell C.counit) (F.mapUnit b)
        (Category.comp_id _) (by rw [F.map_id, Category.comp_id]) := (rfl)

/-- The unit of `F.mapCompanion C` is the inverse of `F.mapUnit a` followed by
`F.mapCell C.unit`. -/
@[simp]
theorem mapCompanion_unit (F : OplaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit a)] (C : Companion f) :
    (F.mapCompanion C).unit =
      vcomp (IsIsoCell.toGlobularIso (F.mapUnit a)).inv (F.mapCell C.unit)
        (by rw [Iso.refl_inv, Category.id_comp, F.map_id]) (Category.id_comp _) := by
  have : IsIsoCell (F.tightOp.mapUnit (op a)).unop :=
    inferInstanceAs (IsIsoCell (F.mapUnit a))
  have hc := congrArg TightOp.Cell.unop
    (LaxDoubleFunctor.mapConjoint_counit F.tightOp ((Conjoint.tightOpEquivCompanion f).symm C))
  rw [TightOp.unop_vcomp, TightOp.unop_toGlobularIso_inv] at hc
  refine (Conjoint.tightOpEquivCompanion_unit _).trans (hc.trans ?_)
  -- `F.tightOp.mapCell`, `F.tightOp.mapUnit`, and `tightOpEquivCompanion.symm` reduce
  -- definitionally.
  rfl

/-- `F.mapGlobular` carries canonical comparisons between companions to the homs of canonical
comparisons between their images. -/
@[simp]
theorem mapGlobular_uniqueUpToIso_hom_companion (F : OplaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit a)] (C₁ C₂ : Companion f) :
    F.mapGlobular (C₁.uniqueUpToIso C₂).hom =
      ((F.mapCompanion C₁).uniqueUpToIso (F.mapCompanion C₂)).hom := by
  have h1 := (F.toPrelaxDoubleFunctor.unop_tightOp_mapGlobular
    (((Conjoint.tightOpEquivCompanion f).symm C₂).uniqueUpToIso
      ((Conjoint.tightOpEquivCompanion f).symm C₁)).hom).symm
  have h2 := congrArg TightOp.Cell.unop (F.tightOp.mapGlobular_uniqueUpToIso_hom_conjoint
    ((Conjoint.tightOpEquivCompanion f).symm C₂)
    ((Conjoint.tightOpEquivCompanion f).symm C₁))
  have h3 := Conjoint.unop_uniqueUpToIso_hom
    (F.tightOp.mapConjoint ((Conjoint.tightOpEquivCompanion f).symm C₂))
    (F.tightOp.mapConjoint ((Conjoint.tightOpEquivCompanion f).symm C₁))
  have h4 := congrArg F.mapGlobular (Conjoint.unop_uniqueUpToIso_hom
    ((Conjoint.tightOpEquivCompanion f).symm C₂)
    ((Conjoint.tightOpEquivCompanion f).symm C₁))
  exact h4.symm.trans (h1.trans (h2.trans h3))

/-- Mapping canonical companion comparisons agrees with the canonical comparison of images. -/
@[simp]
theorem mapGlobularIso_uniqueUpToIso_companion (F : OplaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit a)] (C₁ C₂ : Companion f) :
    F.mapGlobularIso (C₁.uniqueUpToIso C₂) =
      ((F.mapCompanion C₁).uniqueUpToIso (F.mapCompanion C₂)) := by
  apply CellIso.ext_hom
  rw [PrelaxDoubleFunctor.mapGlobularIso_hom]
  exact F.mapGlobular_uniqueUpToIso_hom_companion C₁ C₂

/-- Mapping a transported companion commutes with `Companion.cast` along `congrArg F.map`. -/
@[simp]
theorem mapCompanion_cast (F : OplaxDoubleFunctor D E) {a b : D} {f g : a ⟶ b}
    [IsIsoCell (F.mapUnit a)] (C : Companion f) (h : f = g) :
    F.mapCompanion (C.cast h) = (F.mapCompanion C).cast (congrArg F.map h) := by
  subst h; simp

/-- Mapping a companion by the identity oplax double functor leaves it unchanged. -/
@[simp]
theorem id_mapCompanion {a b : D} {f : a ⟶ b} (C : Companion f) :
    (id D).mapCompanion C = C := by
  dsimp only [mapCompanion]
  exact (congrArg (Conjoint.tightOpEquivCompanion f)
    (eq_of_heq ((LaxDoubleFunctor.mapConjoint_heq_of_eq (tightOp_id (D := D)) _).trans
      (heq_of_eq (LaxDoubleFunctor.id_mapConjoint _))))).trans
    ((Conjoint.tightOpEquivCompanion f).apply_symm_apply C)

/-- Mapping a companion by a composite oplax double functor agrees with successive mapping when
both domain unit comparisons are invertible. -/
@[simp]
theorem comp_mapCompanion (F : OplaxDoubleFunctor D E) (G : OplaxDoubleFunctor E K)
    {a b : D} {f : a ⟶ b} [IsIsoCell (F.mapUnit a)] [IsIsoCell (G.mapUnit (F.obj a))]
    (C : Companion f) :
    (F.comp G).mapCompanion C = G.mapCompanion (F.mapCompanion C) := by
  dsimp only [mapCompanion]
  congr 1
  have : IsIsoCell (G.tightOp.mapUnit (F.tightOp.obj (op a))) :=
    (TightOp.isIsoCell_iff _).mpr (inferInstanceAs (IsIsoCell (G.mapUnit (F.obj a))))
  have : IsIsoCell ((F.tightOp.comp G.tightOp).mapUnit (op a)) :=
    LaxDoubleFunctor.isIsoCell_comp_mapUnit _ _ _
  exact eq_of_heq ((LaxDoubleFunctor.mapConjoint_heq_of_eq (tightOp_comp F G) _).trans
    (heq_of_eq (F.tightOp.comp_mapConjoint G.tightOp _)))

/-- `F.mapUnit a` equals the hom of the canonical comparison from the image of `Companion.id a`
transported along `F.map_id a` to `Companion.id (F.obj a)`. -/
theorem mapUnit_eq_uniqueUpToIso_hom_companion (F : OplaxDoubleFunctor D E) (a : D)
    [IsIsoCell (F.mapUnit a)] :
    F.mapUnit a =
      (((F.mapCompanion (Companion.id a)).cast (F.map_id a)).uniqueUpToIso
        (Companion.id (F.obj a))).hom := by
  -- The exposed opposite functor comparison reduces to the original comparison after unwrapping.
  have h1 := congrArg TightOp.Cell.unop
    (F.tightOp.mapUnit_eq_uniqueUpToIso_hom_conjoint (op a))
  have h2 := Conjoint.unop_uniqueUpToIso_hom
    (Conjoint.id (F.tightOp.obj (op a)))
    ((F.tightOp.mapConjoint (Conjoint.id (op a))).cast (congrArg Quiver.Hom.op (F.map_id a)))
  exact h1.trans (h2.trans (eq_of_heq (by
    -- `Conjoint.tightOpEquivCompanion` commutes with `cast` along `F.map_id a`.
    have hcast :
        Conjoint.tightOpEquivCompanion (𝟙 (F.obj a))
            ((F.tightOp.mapConjoint (Conjoint.id (op a))).cast
              (congrArg Quiver.Hom.op (F.map_id a))) =
          ((F.mapCompanion (Companion.id a)).cast (F.map_id a)) :=
      (Conjoint.tightOpEquivCompanion_cast
        (F.tightOp.mapConjoint (Conjoint.id (op a))) (F.map_id a)).trans (by
          dsimp only [mapCompanion]
          rw [Conjoint.tightOpEquivCompanion_symm_id]
          -- `(𝟙 a).op` reduces to `𝟙 (op a)` and `F.tightOp.obj (op a)` to `op (F.obj a)`.
          rfl)
    have hid :
        Conjoint.tightOpEquivCompanion (𝟙 (F.obj a)) (Conjoint.id (F.tightOp.obj (op a))) =
          Companion.id (F.obj a) := Conjoint.tightOpEquivCompanion_id _
    exact Companion.uniqueUpToIso_hom_heq hcast hid)))

/-- On companions `C₁` and `C₂`, `F.mapComp` equals the hom of the canonical comparison from
`F.mapCompanion (C₁.comp C₂)` transported along `F.map_comp f g` to
`(F.mapCompanion C₁).comp (F.mapCompanion C₂)`. -/
theorem mapComp_companion_eq_uniqueUpToIso_hom (F : OplaxDoubleFunctor D E) {a b c : D}
    {f : a ⟶ b} {g : b ⟶ c} [IsIsoCell (F.mapUnit a)] [IsIsoCell (F.mapUnit b)]
    (C₁ : Companion f) (C₂ : Companion g) :
    F.mapComp C₁.loose C₂.loose =
      (((F.mapCompanion (C₁.comp C₂)).cast (F.map_comp f g)).uniqueUpToIso
        ((F.mapCompanion C₁).comp (F.mapCompanion C₂))).hom := by
  -- The exposed opposite functor comparison reduces to the original comparison after unwrapping.
  have h1 := congrArg TightOp.Cell.unop
    (F.tightOp.mapComp_conjoint_eq_uniqueUpToIso_hom
      ((Conjoint.tightOpEquivCompanion g).symm C₂)
      ((Conjoint.tightOpEquivCompanion f).symm C₁))
  have h2 := Conjoint.unop_uniqueUpToIso_hom
    ((F.tightOp.mapConjoint ((Conjoint.tightOpEquivCompanion g).symm C₂)).comp
      (F.tightOp.mapConjoint ((Conjoint.tightOpEquivCompanion f).symm C₁)))
    ((F.tightOp.mapConjoint
      (((Conjoint.tightOpEquivCompanion g).symm C₂).comp
        ((Conjoint.tightOpEquivCompanion f).symm C₁))).cast
      (congrArg Quiver.Hom.op (F.map_comp f g)))
  exact h1.trans (h2.trans (eq_of_heq (by
    have hcomp_in :
        ((Conjoint.tightOpEquivCompanion g).symm C₂).comp
            ((Conjoint.tightOpEquivCompanion f).symm C₁) =
          (Conjoint.tightOpEquivCompanion (f ≫ g)).symm (C₁.comp C₂) :=
      (Conjoint.tightOpEquivCompanion_symm_comp C₁ C₂).symm
    have hcast :
        Conjoint.tightOpEquivCompanion (F.map f ≫ F.map g)
            ((F.tightOp.mapConjoint
              (((Conjoint.tightOpEquivCompanion g).symm C₂).comp
                ((Conjoint.tightOpEquivCompanion f).symm C₁))).cast
              (congrArg Quiver.Hom.op (F.map_comp f g))) =
          ((F.mapCompanion (C₁.comp C₂)).cast (F.map_comp f g)) :=
      (Conjoint.tightOpEquivCompanion_cast _ (F.map_comp f g)).trans (by
        rw [hcomp_in]
        -- `mapCompanion` unfolds to `tightOpEquivCompanion` of `F.tightOp.mapConjoint`, and
        -- `(f ≫ g).op` reduces to `g.op ≫ f.op`.
        rfl)
    have hcomp_out :
        Conjoint.tightOpEquivCompanion (F.map f ≫ F.map g)
            ((F.tightOp.mapConjoint ((Conjoint.tightOpEquivCompanion g).symm C₂)).comp
              (F.tightOp.mapConjoint ((Conjoint.tightOpEquivCompanion f).symm C₁))) =
          (F.mapCompanion C₁).comp (F.mapCompanion C₂) :=
      Conjoint.tightOpEquivCompanion_comp _ _
    exact Companion.uniqueUpToIso_hom_heq hcast hcomp_out)))

/-- For an oplax double functor `F` with invertible `F.mapUnit a` and `F.mapUnit b`, the
composition comparison `F.mapComp C₁.loose C₂.loose` on companion pairs is invertible. -/
theorem isIsoCell_mapComp_companion (F : OplaxDoubleFunctor D E) {a b c : D}
    {f : a ⟶ b} {g : b ⟶ c} [IsIsoCell (F.mapUnit a)] [IsIsoCell (F.mapUnit b)]
    (C₁ : Companion f) (C₂ : Companion g) :
    IsIsoCell (F.mapComp C₁.loose C₂.loose) := by
  rw [F.mapComp_companion_eq_uniqueUpToIso_hom C₁ C₂]
  exact (((F.mapCompanion (C₁.comp C₂)).cast (F.map_comp f g)).uniqueUpToIso _).isIsoCell

/-! ### Preservation of conjoints (via tight duality) -/

/-- An oplax double functor whose unit comparison at `a` is invertible sends any conjoint of
`f : a ⟶ b` to a conjoint of `F.map f`. -/
-- Exposed so consumers can compute `loose`, `unit`, and `counit` types directly.
@[expose] noncomputable def mapConjoint (F : OplaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit a)] (G : Conjoint f) : Conjoint (F.map f) :=
  Companion.tightOpEquivConjoint (F.map f)
    (F.tightOp.mapCompanion ((Companion.tightOpEquivConjoint f).symm G))

/-- Equal oplax double functors map conjoints to heterogeneously equal structures. -/
theorem mapConjoint_heq_of_eq {F₁ F₂ : OplaxDoubleFunctor D E} (h : F₁ = F₂)
    {a b : D} {f : a ⟶ b} [IsIsoCell (F₁.mapUnit a)] [IsIsoCell (F₂.mapUnit a)]
    (C : Conjoint f) : HEq (F₁.mapConjoint C) (F₂.mapConjoint C) := by
  subst h; rfl

/-- The underlying loose arrow of `F.mapConjoint G` is `F.mapLoose G.loose`. -/
@[simp]
theorem mapConjoint_loose (F : OplaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit a)] (G : Conjoint f) :
    (F.mapConjoint G).loose = F.mapLoose G.loose := (rfl)

/-- The counit of `F.mapConjoint G` is `F.mapCell G.counit` followed by `F.mapUnit b`. -/
@[simp]
theorem mapConjoint_counit (F : OplaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit a)] (G : Conjoint f) :
    (F.mapConjoint G).counit =
      vcomp (F.mapCell G.counit) (F.mapUnit b)
        (by rw [F.map_id, Category.comp_id]) (Category.comp_id _) := (rfl)

/-- The unit of `F.mapConjoint G` is the inverse of `F.mapUnit a` followed by
`F.mapCell G.unit`. -/
@[simp]
theorem mapConjoint_unit (F : OplaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit a)] (G : Conjoint f) :
    (F.mapConjoint G).unit =
      vcomp (IsIsoCell.toGlobularIso (F.mapUnit a)).inv (F.mapCell G.unit)
        (Category.id_comp _) (by rw [Iso.refl_inv, Category.id_comp, F.map_id]) := by
  have : IsIsoCell (F.tightOp.mapUnit (op a)).unop :=
    inferInstanceAs (IsIsoCell (F.mapUnit a))
  have hc := congrArg TightOp.Cell.unop
    (LaxDoubleFunctor.mapCompanion_counit F.tightOp ((Companion.tightOpEquivConjoint f).symm G))
  rw [TightOp.unop_vcomp, TightOp.unop_toGlobularIso_inv] at hc
  refine (Companion.tightOpEquivConjoint_unit _).trans (hc.trans ?_)
  -- `F.tightOp.mapCell`, `F.tightOp.mapUnit`, and `tightOpEquivConjoint.symm` reduce
  -- definitionally.
  rfl

/-- `F.mapGlobular` carries canonical comparisons between conjoints to the homs of canonical
comparisons between their images. -/
@[simp]
theorem mapGlobular_uniqueUpToIso_hom_conjoint (F : OplaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit a)] (G₁ G₂ : Conjoint f) :
    F.mapGlobular (G₁.uniqueUpToIso G₂).hom =
      ((F.mapConjoint G₁).uniqueUpToIso (F.mapConjoint G₂)).hom := by
  have h1 := (F.toPrelaxDoubleFunctor.unop_tightOp_mapGlobular
    (((Companion.tightOpEquivConjoint f).symm G₂).uniqueUpToIso
      ((Companion.tightOpEquivConjoint f).symm G₁)).hom).symm
  have h2 := congrArg TightOp.Cell.unop (F.tightOp.mapGlobular_uniqueUpToIso_hom_companion
    ((Companion.tightOpEquivConjoint f).symm G₂)
    ((Companion.tightOpEquivConjoint f).symm G₁))
  have h3 := Companion.unop_uniqueUpToIso_hom
    (F.tightOp.mapCompanion ((Companion.tightOpEquivConjoint f).symm G₂))
    (F.tightOp.mapCompanion ((Companion.tightOpEquivConjoint f).symm G₁))
  have h4 := congrArg F.mapGlobular (Companion.unop_uniqueUpToIso_hom
    ((Companion.tightOpEquivConjoint f).symm G₂)
    ((Companion.tightOpEquivConjoint f).symm G₁))
  exact h4.symm.trans (h1.trans (h2.trans h3))

/-- Mapping canonical conjoint comparisons agrees with the canonical comparison of images. -/
@[simp]
theorem mapGlobularIso_uniqueUpToIso_conjoint (F : OplaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit a)] (G₁ G₂ : Conjoint f) :
    F.mapGlobularIso (G₁.uniqueUpToIso G₂) =
      ((F.mapConjoint G₁).uniqueUpToIso (F.mapConjoint G₂)) := by
  apply CellIso.ext_hom
  rw [PrelaxDoubleFunctor.mapGlobularIso_hom]
  exact F.mapGlobular_uniqueUpToIso_hom_conjoint G₁ G₂

/-- Mapping a transported conjoint commutes with `Conjoint.cast` along `congrArg F.map`. -/
@[simp]
theorem mapConjoint_cast (F : OplaxDoubleFunctor D E) {a b : D} {f g : a ⟶ b}
    [IsIsoCell (F.mapUnit a)] (G : Conjoint f) (h : f = g) :
    F.mapConjoint (G.cast h) = (F.mapConjoint G).cast (congrArg F.map h) := by
  subst h; simp

/-- Mapping a conjoint by the identity oplax double functor leaves it unchanged. -/
@[simp]
theorem id_mapConjoint {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (id D).mapConjoint G = G := by
  dsimp only [mapConjoint]
  exact (congrArg (Companion.tightOpEquivConjoint f)
    (eq_of_heq ((LaxDoubleFunctor.mapCompanion_heq_of_eq (tightOp_id (D := D)) _).trans
      (heq_of_eq (LaxDoubleFunctor.id_mapCompanion _))))).trans
    ((Companion.tightOpEquivConjoint f).apply_symm_apply G)

/-- Mapping a conjoint by a composite oplax double functor agrees with successive mapping when
both domain unit comparisons are invertible. -/
@[simp]
theorem comp_mapConjoint (F : OplaxDoubleFunctor D E) (G : OplaxDoubleFunctor E K)
    {a b : D} {f : a ⟶ b} [IsIsoCell (F.mapUnit a)] [IsIsoCell (G.mapUnit (F.obj a))]
    (C : Conjoint f) :
    (F.comp G).mapConjoint C = G.mapConjoint (F.mapConjoint C) := by
  dsimp only [mapConjoint]
  congr 1
  have : IsIsoCell (G.tightOp.mapUnit (F.tightOp.obj (op a))) :=
    (TightOp.isIsoCell_iff _).mpr (inferInstanceAs (IsIsoCell (G.mapUnit (F.obj a))))
  have : IsIsoCell ((F.tightOp.comp G.tightOp).mapUnit (op a)) :=
    LaxDoubleFunctor.isIsoCell_comp_mapUnit _ _ _
  exact eq_of_heq ((LaxDoubleFunctor.mapCompanion_heq_of_eq (tightOp_comp F G) _).trans
    (heq_of_eq (F.tightOp.comp_mapCompanion G.tightOp _)))

/-- `F.mapUnit a` equals the hom of the canonical comparison from the image of `Conjoint.id a`
transported along `F.map_id a` to `Conjoint.id (F.obj a)`. -/
theorem mapUnit_eq_uniqueUpToIso_hom_conjoint (F : OplaxDoubleFunctor D E) (a : D)
    [IsIsoCell (F.mapUnit a)] :
    F.mapUnit a =
      (((F.mapConjoint (Conjoint.id a)).cast (F.map_id a)).uniqueUpToIso
        (Conjoint.id (F.obj a))).hom := by
  -- The exposed opposite functor comparison reduces to the original comparison after unwrapping.
  have h1 := congrArg TightOp.Cell.unop
    (F.tightOp.mapUnit_eq_uniqueUpToIso_hom_companion (op a))
  have h2 := Companion.unop_uniqueUpToIso_hom
    (Companion.id (F.tightOp.obj (op a)))
    ((F.tightOp.mapCompanion (Companion.id (op a))).cast (congrArg Quiver.Hom.op (F.map_id a)))
  exact h1.trans (h2.trans (eq_of_heq (by
    -- `Companion.tightOpEquivConjoint` commutes with `cast` along `F.map_id a`.
    have hcast :
        Companion.tightOpEquivConjoint (𝟙 (F.obj a))
            ((F.tightOp.mapCompanion (Companion.id (op a))).cast
              (congrArg Quiver.Hom.op (F.map_id a))) =
          ((F.mapConjoint (Conjoint.id a)).cast (F.map_id a)) :=
      (Companion.tightOpEquivConjoint_cast
        (F.tightOp.mapCompanion (Companion.id (op a))) (F.map_id a)).trans (by
          dsimp only [mapConjoint]
          rw [Companion.tightOpEquivConjoint_symm_id]
          -- `(𝟙 a).op` reduces to `𝟙 (op a)` and `F.tightOp.obj (op a)` to `op (F.obj a)`.
          rfl)
    have hid :
        Companion.tightOpEquivConjoint (𝟙 (F.obj a)) (Companion.id (F.tightOp.obj (op a))) =
          Conjoint.id (F.obj a) := Companion.tightOpEquivConjoint_id _
    exact Conjoint.uniqueUpToIso_hom_heq hcast hid)))

/-- On conjoints `G₁` and `G₂`, `F.mapComp` (in contravariant order) equals the hom of the
canonical comparison from `F.mapConjoint (G₁.comp G₂)` transported along `F.map_comp f g` to
`(F.mapConjoint G₁).comp (F.mapConjoint G₂)`. -/
theorem mapComp_conjoint_eq_uniqueUpToIso_hom (F : OplaxDoubleFunctor D E) {a b c : D}
    {f : a ⟶ b} {g : b ⟶ c} [IsIsoCell (F.mapUnit a)] [IsIsoCell (F.mapUnit b)]
    (G₁ : Conjoint f) (G₂ : Conjoint g) :
    F.mapComp G₂.loose G₁.loose =
      (((F.mapConjoint (G₁.comp G₂)).cast (F.map_comp f g)).uniqueUpToIso
        ((F.mapConjoint G₁).comp (F.mapConjoint G₂))).hom := by
  -- The exposed opposite functor comparison reduces to the original comparison after unwrapping.
  have h1 := congrArg TightOp.Cell.unop
    (F.tightOp.mapComp_companion_eq_uniqueUpToIso_hom
      ((Companion.tightOpEquivConjoint g).symm G₂)
      ((Companion.tightOpEquivConjoint f).symm G₁))
  have h2 := Companion.unop_uniqueUpToIso_hom
    ((F.tightOp.mapCompanion ((Companion.tightOpEquivConjoint g).symm G₂)).comp
      (F.tightOp.mapCompanion ((Companion.tightOpEquivConjoint f).symm G₁)))
    ((F.tightOp.mapCompanion
      (((Companion.tightOpEquivConjoint g).symm G₂).comp
        ((Companion.tightOpEquivConjoint f).symm G₁))).cast
      (congrArg Quiver.Hom.op (F.map_comp f g)))
  exact h1.trans (h2.trans (eq_of_heq (by
    have hcomp_in :
        ((Companion.tightOpEquivConjoint g).symm G₂).comp
            ((Companion.tightOpEquivConjoint f).symm G₁) =
          (Companion.tightOpEquivConjoint (f ≫ g)).symm (G₁.comp G₂) :=
      (Companion.tightOpEquivConjoint_symm_comp G₁ G₂).symm
    have hcast :
        Companion.tightOpEquivConjoint (F.map f ≫ F.map g)
            ((F.tightOp.mapCompanion
              (((Companion.tightOpEquivConjoint g).symm G₂).comp
                ((Companion.tightOpEquivConjoint f).symm G₁))).cast
              (congrArg Quiver.Hom.op (F.map_comp f g))) =
          ((F.mapConjoint (G₁.comp G₂)).cast (F.map_comp f g)) :=
      (Companion.tightOpEquivConjoint_cast _ (F.map_comp f g)).trans (by
        rw [hcomp_in]
        -- `mapConjoint` unfolds to `tightOpEquivConjoint` of `F.tightOp.mapCompanion`, and
        -- `(f ≫ g).op` reduces to `g.op ≫ f.op`.
        rfl)
    have hcomp_out :
        Companion.tightOpEquivConjoint (F.map f ≫ F.map g)
            ((F.tightOp.mapCompanion ((Companion.tightOpEquivConjoint g).symm G₂)).comp
              (F.tightOp.mapCompanion ((Companion.tightOpEquivConjoint f).symm G₁))) =
          (F.mapConjoint G₁).comp (F.mapConjoint G₂) :=
      Companion.tightOpEquivConjoint_comp _ _
    exact Conjoint.uniqueUpToIso_hom_heq hcast hcomp_out)))

/-- For an oplax double functor `F` with invertible `F.mapUnit a` and `F.mapUnit b`, the
composition comparison `F.mapComp G₂.loose G₁.loose` on conjoint pairs is invertible. -/
theorem isIsoCell_mapComp_conjoint (F : OplaxDoubleFunctor D E) {a b c : D}
    {f : a ⟶ b} {g : b ⟶ c} [IsIsoCell (F.mapUnit a)] [IsIsoCell (F.mapUnit b)]
    (G₁ : Conjoint f) (G₂ : Conjoint g) :
    IsIsoCell (F.mapComp G₂.loose G₁.loose) := by
  rw [F.mapComp_conjoint_eq_uniqueUpToIso_hom G₁ G₂]
  exact (((F.mapConjoint (G₁.comp G₂)).cast (F.map_comp f g)).uniqueUpToIso _).isIsoCell

end OplaxDoubleFunctor

end TauCeti
