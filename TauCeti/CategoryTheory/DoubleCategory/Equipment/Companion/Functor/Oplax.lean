/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Comp
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Opposite
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Oplax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.LooseOpposite

/-!
# Preservation of companions and conjoints by oplax double functors

An oplax double functor `F : OplaxDoubleFunctor D E` whose domain unit comparison `F.mapUnit a` is
invertible sends any companion `C : Companion f` of `f : a ⟶ b` to a companion
`F.mapCompanion C : Companion (F.map f)` on `F.mapLoose C.loose`, and any conjoint
`G : Conjoint f` to a conjoint `F.mapConjoint G : Conjoint (F.map f)`. For composable tight arrows
`f : a ⟶ b` and `g : b ⟶ c` with invertible unit comparisons `F.mapUnit a` and `F.mapUnit b` at
their sources, `F.mapComp` coincides with the canonical comparison isomorphism between the mapped
compounds and the composites of the mapped companions or conjoints, so `F.mapComp` is invertible on
all companion and conjoint pairs.

Conjoint preservation and all its coherence laws are derived by loose duality (`F.looseOp` and
`Companion.looseOpEquivConjoint`) from the companion results.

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

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

namespace OplaxDoubleFunctor

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]

/-! ### Preservation of companions -/

private theorem mapCompanion_unit_vcomp_counit (F : OplaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit a)] (C : Companion f) :
    vcomp
      (vcomp (IsIsoCell.toGlobularIso (F.mapUnit a)).inv (F.mapCell C.unit)
        (by rw [Iso.refl_inv, Category.id_comp, F.map_id]) (Category.id_comp _))
      (vcomp (F.mapCell C.counit) (F.mapUnit b) (Category.comp_id _)
        (by rw [F.map_id, Category.comp_id]))
      (Category.id_comp _) (Category.comp_id _) = unitCell (F.map f) := by
  -- Reassociate to cancel `C.unit` against `C.counit`, then pull `F.mapUnit` past `unitCell`.
  rw [vcomp_assoc_right_globular_left,
    ← vcomp_assoc (F.mapCell C.unit) (F.mapCell C.counit) (F.mapUnit b)
      (f₁₂ := F.map f) (g₁₂ := F.map f) (f₂₃ := F.map f) (g₂₃ := 𝟙 (F.obj b))
      (f₁₂₃ := F.map f) (g₁₂₃ := F.map f)
      (by rw [← F.map_comp, Category.id_comp]) (by rw [← F.map_comp, Category.comp_id])
      (Category.comp_id _) (by rw [F.map_id, Category.comp_id]),
    ← F.mapCell_vcomp C.unit C.counit (Category.id_comp f) (Category.comp_id f),
    C.unit_vcomp_counit, F.mapUnit_naturality f, vcomp_assoc_globular_left]
  simp

private theorem mapCompanion_unit_hcomp_counit (F : OplaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit a)] (C : Companion f) :
    vcomp (vcomp (leftUnitorInv (F.mapLoose C.loose))
        (hcomp (vcomp (IsIsoCell.toGlobularIso (F.mapUnit a)).inv (F.mapCell C.unit)
            (by rw [Iso.refl_inv, Category.id_comp, F.map_id]) (Category.id_comp _))
          (vcomp (F.mapCell C.counit) (F.mapUnit b) (Category.comp_id _)
            (by rw [F.map_id, Category.comp_id])))
        (Category.id_comp _) (Category.id_comp _))
      (rightUnitor (F.mapLoose C.loose)) (Category.comp_id _)
      (Category.comp_id _) = cellId (F.mapLoose C.loose) := by
  -- Factor `hcomp` of the mapped unit and counit, then rewrite in `Globular.comp` form using
  -- left/right unitor coherence, `mapComp` naturality, and `C`'s triangle identity.
  rw [hcomp_vcomp_globular_left_right_of_eq_id (IsIsoCell.toGlobularIso (F.mapUnit a)).inv
      (F.mapCell C.unit) (F.mapCell C.counit) (F.mapUnit b) (F.map_id a) (F.map_id b),
    ← Globular.comp_def, ← Globular.comp_def]
  calc
    Globular.comp (Globular.comp (leftUnitorInv (F.mapLoose C.loose))
        (Globular.comp (Globular.whiskerRight
              (IsIsoCell.toGlobularIso (F.mapUnit a)).inv (F.mapLoose C.loose))
          (Globular.comp ((hcomp (F.mapCell C.unit) (F.mapCell C.counit)).cast
              (F.map_id a) (F.map_id b))
            (Globular.whiskerLeft (F.mapLoose C.loose) (F.mapUnit b)))))
        (rightUnitor (F.mapLoose C.loose))
      = Globular.comp (Globular.comp (F.mapGlobular (leftUnitorInv C.loose))
            (F.mapComp (looseId a) C.loose))
          (Globular.comp ((hcomp (F.mapCell C.unit) (F.mapCell C.counit)).cast
              (F.map_id a) (F.map_id b))
            (Globular.comp (Globular.whiskerLeft (F.mapLoose C.loose) (F.mapUnit b))
              (rightUnitor (F.mapLoose C.loose)))) := by
        simp only [Globular.comp_assoc, ← F.leftUnitorInv_comp_whiskerRight_inv C.loose]
    _ = Globular.comp (F.mapGlobular (leftUnitorInv C.loose))
          (Globular.comp (F.mapGlobular (hcomp C.unit C.counit))
            (Globular.comp (F.mapComp C.loose (looseId b))
              (Globular.comp (Globular.whiskerLeft (F.mapLoose C.loose) (F.mapUnit b))
                (rightUnitor (F.mapLoose C.loose))))) := by
        simp only [Globular.comp_assoc]
        rw [← Globular.comp_assoc (F.mapComp (looseId a) C.loose),
          ← F.mapComp_naturality_hcomp_globular C.unit C.counit, Globular.comp_assoc]
    _ = F.mapGlobular (vcomp (vcomp (leftUnitorInv C.loose) (hcomp C.unit C.counit)
            (Category.id_comp _) (Category.id_comp _))
          (rightUnitor C.loose) (Category.comp_id _) (Category.comp_id _)) := by
        rw [F.mapUnit_right C.loose, ← Globular.comp_assoc, ← F.mapGlobular_comp,
          ← F.mapGlobular_comp, Globular.comp_def, Globular.comp_def]
    _ = cellId (F.mapLoose C.loose) := by
        rw [C.leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor, F.mapGlobular_cellId]

/-- An oplax double functor whose unit comparison at `a` is invertible sends any companion of
`f : a ⟶ b` to a companion of `F.map f`. -/
-- Exposed so consumers can compute `loose`, `unit`, and `counit` types directly.
@[expose] noncomputable def mapCompanion (F : OplaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit a)] (C : Companion f) : Companion (F.map f) where
  loose := F.mapLoose C.loose
  counit := vcomp (F.mapCell C.counit) (F.mapUnit b)
    (Category.comp_id _) (by rw [F.map_id, Category.comp_id])
  unit := vcomp (IsIsoCell.toGlobularIso (F.mapUnit a)).inv (F.mapCell C.unit)
    (by rw [Iso.refl_inv, Category.id_comp, F.map_id]) (Category.id_comp _)
  unit_vcomp_counit := by exact mapCompanion_unit_vcomp_counit F C
  leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor := by
    exact mapCompanion_unit_hcomp_counit F C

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
        (by rw [Iso.refl_inv, Category.id_comp, F.map_id]) (Category.id_comp _) := (rfl)

/-- `F.mapGlobular` carries canonical comparisons between companions to the homs of canonical
comparisons between their images. -/
@[simp]
theorem mapGlobular_uniqueUpToIso_hom_companion (F : OplaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit a)] (C₁ C₂ : Companion f) :
    F.mapGlobular (C₁.uniqueUpToIso C₂).hom =
      ((F.mapCompanion C₁).uniqueUpToIso (F.mapCompanion C₂)).hom := by
  refine Companion.eq_uniqueUpToIso_hom_of_counit (F.mapCompanion C₁) (F.mapCompanion C₂) _ ?_
  dsimp only [mapCompanion]
  rw [← vcomp_assoc (F.mapGlobular (C₁.uniqueUpToIso C₂).hom)
      (F.mapCell C₂.counit) (F.mapUnit b) (Category.id_comp _) (Category.id_comp _)
      (Category.comp_id _) (by rw [F.map_id, Category.comp_id]),
    F.mapGlobular_vcomp, Companion.uniqueUpToIso_hom_vcomp_counit]

/-- Mapping a transported companion commutes with `Companion.cast` along `congrArg F.map`. -/
@[simp]
theorem mapCompanion_cast (F : OplaxDoubleFunctor D E) {a b : D} {f g : a ⟶ b}
    [IsIsoCell (F.mapUnit a)] (C : Companion f) (h : f = g) :
    F.mapCompanion (C.cast h) = (F.mapCompanion C).cast (congrArg F.map h) := by
  subst h; simp

/-- Mapping a companion by the identity oplax double functor leaves it unchanged. -/
@[simp]
theorem id_mapCompanion {a b : D} {f : a ⟶ b} (C : Companion f) :
    (id D).mapCompanion C = C :=
  Companion.ext_of_counit rfl (heq_of_eq (vcomp_id _))

/-- Mapping a companion by a composite oplax double functor agrees with successive mapping when
both domain unit comparisons are invertible. -/
@[simp]
theorem comp_mapCompanion (F : OplaxDoubleFunctor D E) (G : OplaxDoubleFunctor E K)
    {a b : D} {f : a ⟶ b} [IsIsoCell (F.mapUnit a)] [IsIsoCell (G.mapUnit (F.obj a))]
    (C : Companion f) :
    (F.comp G).mapCompanion C = G.mapCompanion (F.mapCompanion C) := by
  refine Companion.ext_of_counit rfl (heq_of_eq ?_)
  have h1 : ((F.comp G).mapCompanion C).counit =
      vcomp (G.mapCell (F.mapCell C.counit))
        (vcomp (G.mapGlobular (F.mapUnit b)) (G.mapUnit (F.obj b))
          (Category.id_comp _) (Category.id_comp _))
        (f'' := G.map (F.map f)) (g'' := 𝟙 (G.obj (F.obj b)))
        (Category.comp_id _) (by rw [F.map_id, G.map_id, Category.comp_id]) := by
    rw [mapCompanion_counit, comp_mapUnit, Globular.comp_def]; rfl
  have h2 : vcomp (G.mapCell (F.mapCell C.counit))
        (vcomp (G.mapGlobular (F.mapUnit b)) (G.mapUnit (F.obj b))
          (Category.id_comp _) (Category.id_comp _))
        (f'' := G.map (F.map f)) (g'' := 𝟙 (G.obj (F.obj b)))
        (Category.comp_id _) (by rw [F.map_id, G.map_id, Category.comp_id]) =
      (G.mapCompanion (F.mapCompanion C)).counit := by
    rw [mapCompanion_counit, mapCompanion_counit,
      ← vcomp_assoc (G.mapCell (F.mapCell C.counit)) (G.mapGlobular (F.mapUnit b))
        (G.mapUnit (F.obj b))
        (f₁₂ := G.map (F.map f)) (g₁₂ := G.map (𝟙 (F.obj b)))
        (f₂₃ := 𝟙 (G.obj (F.obj b))) (g₂₃ := 𝟙 (G.obj (F.obj b)))
        (Category.comp_id _) (by rw [F.map_id, Category.comp_id])
        (Category.id_comp _) (Category.id_comp _)
        (Category.comp_id _) (by rw [G.map_id, Category.comp_id])
        (Category.comp_id _) (by rw [F.map_id, G.map_id, Category.comp_id])]
    dsimp only [mapCompanion]
    rw [G.mapGlobular_def, vcomp_cast_right,
      ← G.mapCell_vcomp (F.mapCell C.counit) (F.mapUnit b) (Category.comp_id _)
        (by rw [F.map_id, Category.comp_id])]
  exact h1.trans h2

/-- `F.mapUnit a` equals the hom of the canonical comparison from the image of `Companion.id a`
transported along `F.map_id a` to `Companion.id (F.obj a)`. -/
theorem mapUnit_eq_uniqueUpToIso_hom_companion (F : OplaxDoubleFunctor D E) (a : D)
    [IsIsoCell (F.mapUnit a)] :
    F.mapUnit a =
      (((F.mapCompanion (Companion.id a)).cast (F.map_id a)).uniqueUpToIso
        (Companion.id (F.obj a))).hom := by
  refine Companion.eq_uniqueUpToIso_hom_of_counit
    ((F.mapCompanion (Companion.id a)).cast (F.map_id a)) (Companion.id (F.obj a))
    (F.mapUnit a) ?_
  dsimp only [Companion.id, Companion.cast, mapCompanion]
  rw [F.mapCell_id, vcomp_cast_left, vcomp_id,
    ← cast_vcomp (cellId (F.mapLoose (looseId a))) (F.mapUnit a)
      (Category.id_comp _) (Category.id_comp _) (F.map_id a).symm rfl,
    id_vcomp, Cell.cast_cast, Cell.cast_rfl]

/-- On companions `C₁` and `C₂`, `F.mapComp` equals the hom of the canonical comparison from
`F.mapCompanion (C₁.comp C₂)` transported along `F.map_comp f g` to
`(F.mapCompanion C₁).comp (F.mapCompanion C₂)`. -/
theorem mapComp_companion_eq_uniqueUpToIso_hom (F : OplaxDoubleFunctor D E) {a b c : D}
    {f : a ⟶ b} {g : b ⟶ c} [IsIsoCell (F.mapUnit a)] [IsIsoCell (F.mapUnit b)]
    (C₁ : Companion f) (C₂ : Companion g) :
    F.mapComp C₁.loose C₂.loose =
      (((F.mapCompanion (C₁.comp C₂)).cast (F.map_comp f g)).uniqueUpToIso
        ((F.mapCompanion C₁).comp (F.mapCompanion C₂))).hom := by
  refine Companion.eq_uniqueUpToIso_hom_of_counit
    ((F.mapCompanion (C₁.comp C₂)).cast (F.map_comp f g))
    ((F.mapCompanion C₁).comp (F.mapCompanion C₂)) (F.mapComp C₁.loose C₂.loose) ?_
  dsimp only [Companion.comp, mapCompanion, Companion.cast]
  -- Reassociate to apply `mapComp_vcomp_hcomp_mapUnit_cellId_vcomp_leftUnitor`, then combine
  -- mapped cells via `mapCell_vcomp`.
  rw [vcomp_assoc_globular_left (F.mapComp C₁.loose C₂.loose) _
      (vcomp (F.mapCell C₂.counit) (F.mapUnit c) _ _),
    F.mapComp_vcomp_hcomp_mapUnit_cellId_vcomp_leftUnitor C₁.counit C₂.loose,
    vcomp_assoc (F.mapCell (hcomp C₁.counit (cellId C₂.loose)))
      (F.mapGlobular (leftUnitor C₂.loose)) (vcomp (F.mapCell C₂.counit) (F.mapUnit c) _ _)
      (f₂₃ := F.map g) (g₂₃ := 𝟙 (F.obj c))
      (f₁₂₃ := F.map f ≫ F.map g) (g₁₂₃ := 𝟙 (F.obj c)),
    vcomp_assoc_globular_left (F.mapGlobular (leftUnitor C₂.loose))
      (F.mapCell C₂.counit) (F.mapUnit c),
    ← vcomp_assoc (F.mapCell (hcomp C₁.counit (cellId C₂.loose))) _ (F.mapUnit c)
      (f₁₂ := F.map f ≫ F.map g) (g₁₂ := 𝟙 (F.obj c))
      (f₂₃ := F.map g) (g₂₃ := 𝟙 (F.obj c))
      (f₁₂₃ := F.map f ≫ F.map g) (g₁₂₃ := 𝟙 (F.obj c)),
    F.mapGlobular_vcomp (leftUnitor C₂.loose) C₂.counit,
    vcomp_assoc (hcomp C₁.counit (cellId C₂.loose)) (leftUnitor C₂.loose) C₂.counit
      (f₁₂ := f) (g₁₂ := 𝟙 c) (f₂₃ := g) (g₂₃ := 𝟙 c),
    cast_vcomp, ← vcomp_cast_left _ (F.mapUnit c) (F.map_comp f g) (F.map_id c)
      (hf := Category.comp_id _) (hg := Category.id_comp _),
    F.cast_mapCell_vcomp (hcomp C₁.counit (cellId C₂.loose))
      (vcomp (leftUnitor C₂.loose) C₂.counit (Category.id_comp _) (Category.id_comp _))
      rfl (Category.id_comp _) (F.map_comp f g) (F.map_id c)]

/-- For an oplax double functor `F` with invertible `F.mapUnit a` and `F.mapUnit b`, the
composition comparison `F.mapComp C₁.loose C₂.loose` on companion pairs is invertible. -/
theorem isIsoCell_mapComp_companion (F : OplaxDoubleFunctor D E) {a b c : D}
    {f : a ⟶ b} {g : b ⟶ c} [IsIsoCell (F.mapUnit a)] [IsIsoCell (F.mapUnit b)]
    (C₁ : Companion f) (C₂ : Companion g) :
    IsIsoCell (F.mapComp C₁.loose C₂.loose) := by
  rw [F.mapComp_companion_eq_uniqueUpToIso_hom C₁ C₂]
  exact (((F.mapCompanion (C₁.comp C₂)).cast (F.map_comp f g)).uniqueUpToIso _).isIsoCell

/-! ### Preservation of conjoints (via loose duality) -/

private theorem mapCompanion_heq_of_eq {F₁ F₂ : OplaxDoubleFunctor D E} (h : F₁ = F₂)
    {a b : D} {f : a ⟶ b} [IsIsoCell (F₁.mapUnit a)] [IsIsoCell (F₂.mapUnit a)]
    (C : Companion f) : HEq (F₁.mapCompanion C) (F₂.mapCompanion C) := by
  subst h; rfl

private theorem unlop_uniqueUpToIso_hom {a b : D} {f : a ⟶ b}
    (C₁ C₂ : Companion (LooseOp.lopHom f)) :
    ((C₁.uniqueUpToIso C₂).hom).unlop =
      ((Companion.looseOpEquivConjoint f C₁).uniqueUpToIso
        (Companion.looseOpEquivConjoint f C₂)).hom := by
  refine Conjoint.eq_uniqueUpToIso_hom_of_counit
    (Companion.looseOpEquivConjoint f C₁) (Companion.looseOpEquivConjoint f C₂) _ ?_
  exact congrArg LooseOp.Cell.unlop (Companion.uniqueUpToIso_hom_vcomp_counit C₁ C₂)

private theorem unlop_uniqueUpToIso_hom_cast_left {a b : D} {f g : a ⟶ b}
    (C₁ : Companion (LooseOp.lopHom f)) (C₂ : Companion (LooseOp.lopHom g)) (h : f = g) :
    (((C₁.cast (congrArg LooseOp.lopHom h)).uniqueUpToIso C₂).hom).unlop =
      (((Companion.looseOpEquivConjoint f C₁).cast h).uniqueUpToIso
        (Companion.looseOpEquivConjoint g C₂)).hom := by
  subst h
  rw [Companion.uniqueUpToIso_cast_self_left, Conjoint.uniqueUpToIso_cast_self_left]
  exact unlop_uniqueUpToIso_hom C₁ C₂

/-- An oplax double functor whose unit comparison at `a` is invertible sends any conjoint of
`f : a ⟶ b` to a conjoint of `F.map f`. -/
-- Exposed so consumers can compute `loose`, `unit`, and `counit` types directly.
@[expose] noncomputable def mapConjoint (F : OplaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit a)] (G : Conjoint f) : Conjoint (F.map f) :=
  Companion.looseOpEquivConjoint (F.map f)
    (F.looseOp.mapCompanion ((Companion.looseOpEquivConjoint f).symm G))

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
  have : IsIsoCell (F.looseOp.mapUnit (LooseOp.lop a)).unlop :=
    inferInstanceAs (IsIsoCell (F.mapUnit a))
  change (F.looseOp.mapCompanion ((Companion.looseOpEquivConjoint f).symm G)).unit.unlop = _
  rw [mapCompanion_unit, LooseOp.unlop_vcomp, LooseOp.unlop_toGlobularIso_inv]
  rfl

/-- `F.mapGlobular` carries canonical comparisons between conjoints to the homs of canonical
comparisons between their images. -/
@[simp]
theorem mapGlobular_uniqueUpToIso_hom_conjoint (F : OplaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit a)] (G₁ G₂ : Conjoint f) :
    F.mapGlobular (G₁.uniqueUpToIso G₂).hom =
      ((F.mapConjoint G₁).uniqueUpToIso (F.mapConjoint G₂)).hom := by
  have h1 := (F.toPrelaxDoubleFunctor.looseOp_mapGlobular
    (((Companion.looseOpEquivConjoint f).symm G₁).uniqueUpToIso
      ((Companion.looseOpEquivConjoint f).symm G₂)).hom).symm
  have h2 := congrArg LooseOp.Cell.unlop (F.looseOp.mapGlobular_uniqueUpToIso_hom_companion
    ((Companion.looseOpEquivConjoint f).symm G₁)
    ((Companion.looseOpEquivConjoint f).symm G₂))
  have h3 := unlop_uniqueUpToIso_hom
    (F.looseOp.mapCompanion ((Companion.looseOpEquivConjoint f).symm G₁))
    (F.looseOp.mapCompanion ((Companion.looseOpEquivConjoint f).symm G₂))
  have h4 := congrArg F.mapGlobular (unlop_uniqueUpToIso_hom
    ((Companion.looseOpEquivConjoint f).symm G₁)
    ((Companion.looseOpEquivConjoint f).symm G₂))
  change F.mapGlobular _ = F.mapGlobular (G₁.uniqueUpToIso G₂).hom at h4
  exact h4.symm.trans (h1.trans (h2.trans h3))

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
  exact (congrArg (Companion.looseOpEquivConjoint f)
    (eq_of_heq ((mapCompanion_heq_of_eq (looseOp_id (D := D)) _).trans
      (heq_of_eq (id_mapCompanion _))))).trans
    ((Companion.looseOpEquivConjoint f).apply_symm_apply G)

/-- Mapping a conjoint by a composite oplax double functor agrees with successive mapping when
both domain unit comparisons are invertible. -/
@[simp]
theorem comp_mapConjoint (F : OplaxDoubleFunctor D E) (G : OplaxDoubleFunctor E K)
    {a b : D} {f : a ⟶ b} [IsIsoCell (F.mapUnit a)] [IsIsoCell (G.mapUnit (F.obj a))]
    (C : Conjoint f) :
    (F.comp G).mapConjoint C = G.mapConjoint (F.mapConjoint C) := by
  dsimp only [mapConjoint]
  congr 1
  have : IsIsoCell (G.looseOp.mapUnit (F.looseOp.obj (LooseOp.lop a))) :=
    (LooseOp.isIsoCell_iff _).mpr (inferInstanceAs (IsIsoCell (G.mapUnit (F.obj a))))
  have : IsIsoCell ((F.looseOp.comp G.looseOp).mapUnit (LooseOp.lop a)) :=
    isIsoCell_comp_mapUnit _ _ _
  exact eq_of_heq ((mapCompanion_heq_of_eq (looseOp_comp F G) _).trans
    (heq_of_eq (F.looseOp.comp_mapCompanion G.looseOp _)))

/-- `F.mapUnit a` equals the hom of the canonical comparison from the image of `Conjoint.id a`
transported along `F.map_id a` to `Conjoint.id (F.obj a)`. -/
theorem mapUnit_eq_uniqueUpToIso_hom_conjoint (F : OplaxDoubleFunctor D E) (a : D)
    [IsIsoCell (F.mapUnit a)] :
    F.mapUnit a =
      (((F.mapConjoint (Conjoint.id a)).cast (F.map_id a)).uniqueUpToIso
        (Conjoint.id (F.obj a))).hom := by
  have h1 := congrArg LooseOp.Cell.unlop
    (F.looseOp.mapUnit_eq_uniqueUpToIso_hom_companion (LooseOp.lop a))
  exact h1.trans (unlop_uniqueUpToIso_hom_cast_left
    (F.looseOp.mapCompanion (Companion.id (LooseOp.lop a)))
    (Companion.id (F.looseOp.obj (LooseOp.lop a))) (F.map_id a))

/-- On conjoints `G₁` and `G₂`, `F.mapComp` (in contravariant order) equals the hom of the
canonical comparison from `F.mapConjoint (G₁.comp G₂)` transported along `F.map_comp f g` to
`(F.mapConjoint G₁).comp (F.mapConjoint G₂)`. -/
theorem mapComp_conjoint_eq_uniqueUpToIso_hom (F : OplaxDoubleFunctor D E) {a b c : D}
    {f : a ⟶ b} {g : b ⟶ c} [IsIsoCell (F.mapUnit a)] [IsIsoCell (F.mapUnit b)]
    (G₁ : Conjoint f) (G₂ : Conjoint g) :
    F.mapComp G₂.loose G₁.loose =
      (((F.mapConjoint (G₁.comp G₂)).cast (F.map_comp f g)).uniqueUpToIso
        ((F.mapConjoint G₁).comp (F.mapConjoint G₂))).hom := by
  have h1 := congrArg LooseOp.Cell.unlop
    (F.looseOp.mapComp_companion_eq_uniqueUpToIso_hom
      ((Companion.looseOpEquivConjoint f).symm G₁)
      ((Companion.looseOpEquivConjoint g).symm G₂))
  exact h1.trans (unlop_uniqueUpToIso_hom_cast_left
    (F.looseOp.mapCompanion
      (((Companion.looseOpEquivConjoint f).symm G₁).comp
        ((Companion.looseOpEquivConjoint g).symm G₂)))
    ((F.looseOp.mapCompanion ((Companion.looseOpEquivConjoint f).symm G₁)).comp
      (F.looseOp.mapCompanion ((Companion.looseOpEquivConjoint g).symm G₂)))
    (F.map_comp f g))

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
