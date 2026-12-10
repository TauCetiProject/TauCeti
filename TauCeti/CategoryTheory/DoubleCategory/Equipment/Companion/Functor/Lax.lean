/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Comp
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Opposite
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Lax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Opposite

/-!
# Preservation of companions and conjoints by lax double functors

A lax double functor `F : LaxDoubleFunctor D E` whose codomain unit comparison `F.mapUnit b` is
invertible sends any companion `C : Companion f` of `f : a ⟶ b` to a companion
`F.mapCompanion C : Companion (F.map f)` on `F.mapLoose C.loose`, and any conjoint
`G : Conjoint f` to a conjoint `F.mapConjoint G : Conjoint (F.map f)`. For composable arrows
`f : a ⟶ b` and `g : b ⟶ c`, composition compatibility requires `F.mapUnit b` and `F.mapUnit c`
(the codomain unit comparisons of `f` and `g`) to be invertible.

Invertibility of the unit comparison cannot be dropped: the lax double functor
`LaxDoubleFunctor.natMonoid` (and more generally `LaxDoubleFunctor.ofMonObj M` for nontrivial
`M : Type u`, in
`TauCeti.Examples.CategoryTheory.DoubleCategory.NonNormalLaxFunctor`), whose unit comparison is not
invertible, fails to preserve the identity companion.

## Main declarations

* `TauCeti.LaxDoubleFunctor.mapCompanion` and `TauCeti.LaxDoubleFunctor.mapConjoint`:
  preservation of companions and conjoints with `id`, `comp`, and canonical unit/composition
  comparison laws (`mapUnit_eq_uniqueUpToIso_hom_*`, `mapComp_*_eq_uniqueUpToIso_hom`).
* `TauCeti.LaxDoubleFunctor.isIsoCell_mapComp_companion` and
  `TauCeti.LaxDoubleFunctor.isIsoCell_mapComp_conjoint`: invertibility of `F.mapComp` on companion
  and conjoint pairs when the unit comparisons at the codomains of `f` and `g` are invertible.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §6.
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂ u₃ v₃ w₃ x₃

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

namespace LaxDoubleFunctor

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]

/-! ### Preservation of companions -/

private theorem mapCompanion_unit_vcomp_counit (F : LaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (C : Companion f) :
    vcomp (vcomp (F.mapUnit a) (F.mapCell C.unit)
        (by rw [Category.id_comp, F.map_id]) (Category.id_comp _))
      (vcomp (F.mapCell C.counit) (IsIsoCell.toGlobularIso (F.mapUnit b)).inv
        (Category.comp_id _) (by rw [F.map_id, Iso.refl_inv, Category.comp_id]))
      (Category.id_comp _) (Category.comp_id _) = unitCell (F.map f) := by
  -- Reassociate to cancel `C.unit` against `C.counit`, then pull `F.mapUnit` past `unitCell`.
  rw [vcomp_assoc_right_globular_left,
    vcomp_assoc_globular_right (F.mapCell C.unit) (F.mapCell C.counit),
    ← F.cast_mapCell_vcomp C.unit C.counit (Category.id_comp f) (Category.comp_id f)
      (by rw [← F.map_comp, Category.id_comp]) (by rw [← F.map_comp, Category.comp_id]),
    C.unit_vcomp_counit, vcomp_cast_left, vcomp_assoc_globular_left, ← F.mapUnit_naturality f,
    vcomp_assoc_right_globular_right]
  simp

private theorem mapCompanion_unit_hcomp_counit (F : LaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (C : Companion f) :
    vcomp (vcomp (leftUnitorInv (F.mapLoose C.loose))
        (hcomp (vcomp (F.mapUnit a) (F.mapCell C.unit) (f'' := 𝟙 (F.obj a)) (g'' := F.map f)
            (by rw [Category.id_comp, F.map_id]) (Category.id_comp _))
          (vcomp (F.mapCell C.counit) (IsIsoCell.toGlobularIso (F.mapUnit b)).inv
            (f'' := F.map f) (g'' := 𝟙 (F.obj b)) (Category.comp_id _)
            (by rw [F.map_id, Iso.refl_inv, Category.comp_id])))
        (Category.id_comp _) (Category.id_comp _))
      (rightUnitor (F.mapLoose C.loose)) (Category.id_comp _)
      (Category.comp_id _) = cellId (F.mapLoose C.loose) := by
  -- Factor `hcomp` of the mapped unit and counit, then rewrite in `Globular.comp` form using
  -- right/left unitor coherence, `mapComp` naturality, and `C`'s triangle identity.
  rw [hcomp_vcomp_globular_left_right_of_eq_id (F.mapUnit a) (F.mapCell C.unit)
      (F.mapCell C.counit) (IsIsoCell.toGlobularIso (F.mapUnit b)).inv
      (F.map_id a) (F.map_id b),
    ← Globular.comp_def, ← Globular.comp_def]
  calc
    Globular.comp (Globular.comp (leftUnitorInv (F.mapLoose C.loose))
        (Globular.comp (Globular.whiskerRight (F.mapUnit a) (F.mapLoose C.loose))
          (Globular.comp ((hcomp (F.mapCell C.unit) (F.mapCell C.counit)).cast
              (F.map_id a) (F.map_id b))
            (Globular.whiskerLeft (F.mapLoose C.loose)
              (IsIsoCell.toGlobularIso (F.mapUnit b)).inv))))
        (rightUnitor (F.mapLoose C.loose))
      = Globular.comp (leftUnitorInv (F.mapLoose C.loose))
          (Globular.comp (Globular.whiskerRight (F.mapUnit a) (F.mapLoose C.loose))
            (Globular.comp ((hcomp (F.mapCell C.unit) (F.mapCell C.counit)).cast
                (F.map_id a) (F.map_id b))
              (Globular.comp (F.mapComp C.loose (looseId b))
                (F.mapGlobular (rightUnitor C.loose))))) := by
        simp only [Globular.comp_assoc, F.mapComp_comp_mapGlobular_rightUnitor C.loose]
    _ = Globular.comp (Globular.comp (leftUnitorInv (F.mapLoose C.loose))
            (Globular.comp (Globular.whiskerRight (F.mapUnit a) (F.mapLoose C.loose))
              (F.mapComp (looseId a) C.loose)))
          (Globular.comp (F.mapGlobular (hcomp C.unit C.counit))
            (F.mapGlobular (rightUnitor C.loose))) := by
        rw [← Globular.comp_assoc ((hcomp (F.mapCell C.unit) (F.mapCell C.counit)).cast _ _),
          F.mapComp_naturality_hcomp_globular C.unit C.counit]
        simp only [Globular.comp_assoc]
    _ = F.mapGlobular (vcomp (vcomp (leftUnitorInv C.loose) (hcomp C.unit C.counit)
            (Category.id_comp _) (Category.id_comp _))
          (rightUnitor C.loose) (Category.comp_id _) (Category.comp_id _)) := by
        rw [← F.mapGlobular_leftUnitorInv C.loose, ← Globular.comp_assoc,
          ← F.mapGlobular_comp, ← F.mapGlobular_comp, Globular.comp_def, Globular.comp_def]
    _ = cellId (F.mapLoose C.loose) := by
        rw [C.leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor, F.mapGlobular_cellId]

/-- A lax double functor whose unit comparison at `b` is invertible sends any companion of
`f : a ⟶ b` to a companion of `F.map f`. -/
-- Exposed so consumers can compute `loose`, `unit`, and `counit` types directly.
@[expose] noncomputable def mapCompanion (F : LaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (C : Companion f) : Companion (F.map f) where
  loose := F.mapLoose C.loose
  counit := vcomp (F.mapCell C.counit) (IsIsoCell.toGlobularIso (F.mapUnit b)).inv
    (Category.comp_id _) (by rw [F.map_id, Iso.refl_inv, Category.comp_id])
  unit := vcomp (F.mapUnit a) (F.mapCell C.unit)
    (by rw [Category.id_comp, F.map_id]) (Category.id_comp _)
  unit_vcomp_counit := by exact mapCompanion_unit_vcomp_counit F C
  leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor := by
    exact mapCompanion_unit_hcomp_counit F C

@[simp]
theorem mapCompanion_loose (F : LaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (C : Companion f) :
    (F.mapCompanion C).loose = F.mapLoose C.loose := (rfl)

@[simp]
theorem mapCompanion_counit (F : LaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (C : Companion f) :
    (F.mapCompanion C).counit =
      vcomp (F.mapCell C.counit) (IsIsoCell.toGlobularIso (F.mapUnit b)).inv
        (Category.comp_id _) (by rw [F.map_id, Iso.refl_inv, Category.comp_id]) := (rfl)

@[simp]
theorem mapCompanion_unit (F : LaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (C : Companion f) :
    (F.mapCompanion C).unit =
      vcomp (F.mapUnit a) (F.mapCell C.unit)
        (by rw [Category.id_comp, F.map_id]) (Category.id_comp _) := (rfl)

/-- `F.mapGlobular` carries canonical comparisons between companions to the homs of canonical
comparisons between their images. -/
@[simp]
theorem mapGlobular_uniqueUpToIso_hom_companion (F : LaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (C₁ C₂ : Companion f) :
    F.mapGlobular (C₁.uniqueUpToIso C₂).hom =
      ((F.mapCompanion C₁).uniqueUpToIso (F.mapCompanion C₂)).hom := by
  refine Companion.eq_uniqueUpToIso_hom_of_unit (F.mapCompanion C₁) (F.mapCompanion C₂) _ ?_
  dsimp only [mapCompanion]
  rw [vcomp_assoc_right_globular_right (F.mapUnit a) (F.mapCell C₁.unit)
      (F.mapGlobular (C₁.uniqueUpToIso C₂).hom),
    F.vcomp_mapGlobular, Companion.unit_vcomp_uniqueUpToIso_hom]

/-- Mapping canonical companion comparisons agrees with the canonical comparison of images. -/
@[simp]
theorem mapGlobularIso_uniqueUpToIso_companion (F : LaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (C₁ C₂ : Companion f) :
    F.mapGlobularIso (C₁.uniqueUpToIso C₂) =
      ((F.mapCompanion C₁).uniqueUpToIso (F.mapCompanion C₂)) := by
  apply CellIso.ext_hom
  rw [PrelaxDoubleFunctor.mapGlobularIso_hom]
  exact F.mapGlobular_uniqueUpToIso_hom_companion C₁ C₂

/-- Mapping a transported companion commutes with `Companion.cast` along `congrArg F.map`. -/
@[simp]
theorem mapCompanion_cast (F : LaxDoubleFunctor D E) {a b : D} {f g : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (C : Companion f) (h : f = g) :
    F.mapCompanion (C.cast h) = (F.mapCompanion C).cast (congrArg F.map h) := by
  subst h; simp

/-- Mapping a companion by the identity lax double functor leaves it unchanged. -/
@[simp]
theorem id_mapCompanion {a b : D} {f : a ⟶ b} (C : Companion f) :
    (id D).mapCompanion C = C :=
  Companion.ext_of_unit rfl (heq_of_eq (id_vcomp _))

/-- Mapping a companion by a composite lax double functor agrees with successive mapping when both
codomain unit comparisons are invertible. -/
@[simp]
theorem comp_mapCompanion (F : LaxDoubleFunctor D E) (G : LaxDoubleFunctor E K)
    {a b : D} {f : a ⟶ b} [IsIsoCell (F.mapUnit b)] [IsIsoCell (G.mapUnit (F.obj b))]
    (C : Companion f) :
    (F.comp G).mapCompanion C = G.mapCompanion (F.mapCompanion C) := by
  refine Companion.ext_of_unit rfl (heq_of_eq ?_)
  -- Reassociate `G.mapGlobular (F.mapUnit a)` onto `G.mapCell (F.mapCell C.unit)` to fold
  -- `G.mapCell (F.mapCompanion C).unit`.
  have h1 : (vcomp (vcomp (G.mapUnit (F.obj a)) (G.mapGlobular (F.mapUnit a))
            (Category.id_comp _) (Category.id_comp _))
          (G.mapCell (F.mapCell C.unit))
          (by rw [Category.id_comp, F.map_id, G.map_id]) (Category.id_comp _) :
        Cell (looseId (G.obj (F.obj a))) (G.mapLoose (F.mapLoose C.loose))
          (𝟙 (G.obj (F.obj a))) (G.map (F.map f))) =
      ((F.comp G).mapCompanion C).unit := by
    -- `(F.comp G).mapUnit`, `.mapCell`, and `.map` reduce definitionally to `G`'s.
    rw [mapCompanion_unit, comp_mapUnit, Globular.comp_def]; rfl
  have h2 : (vcomp (vcomp (G.mapUnit (F.obj a)) (G.mapGlobular (F.mapUnit a))
            (Category.id_comp _) (Category.id_comp _))
          (G.mapCell (F.mapCell C.unit))
          (by rw [Category.id_comp, F.map_id, G.map_id]) (Category.id_comp _) :
        Cell (looseId (G.obj (F.obj a))) (G.mapLoose (F.mapLoose C.loose))
          (𝟙 (G.obj (F.obj a))) (G.map (F.map f))) =
      (G.mapCompanion (F.mapCompanion C)).unit := by
    rw [mapCompanion_unit, mapCompanion_unit]
    dsimp only [mapCompanion]
    rw [vcomp_assoc_right_globular_middle, G.mapGlobular_def, vcomp_cast_left,
      ← vcomp_cast_right (G.mapUnit (F.obj a))
        (G.mapCell (vcomp (F.mapUnit a) (F.mapCell C.unit)
          (by rw [Category.id_comp, F.map_id]) (Category.id_comp _)))
        (congrArg G.map (F.map_id a)).symm rfl
        (by rw [Category.id_comp, F.map_id, G.map_id]) (Category.id_comp _),
      G.cast_mapCell_vcomp (F.mapUnit a) (F.mapCell C.unit)
        (by rw [Category.id_comp, F.map_id]) (Category.id_comp _)
        (congrArg G.map (F.map_id a)).symm rfl]
  exact h1.symm.trans h2

/-- `F.mapUnit a` equals the hom of the canonical comparison from `Companion.id (F.obj a)` to the
image of `Companion.id a` transported along `F.map_id a`. -/
theorem mapUnit_eq_uniqueUpToIso_hom_companion (F : LaxDoubleFunctor D E) (a : D)
    [IsIsoCell (F.mapUnit a)] :
    F.mapUnit a =
      ((Companion.id (F.obj a)).uniqueUpToIso
        ((F.mapCompanion (Companion.id a)).cast (F.map_id a))).hom := by
  refine Companion.eq_uniqueUpToIso_hom_of_unit (Companion.id (F.obj a))
    ((F.mapCompanion (Companion.id a)).cast (F.map_id a)) (F.mapUnit a) ?_
  dsimp only [Companion.id, Companion.cast, mapCompanion]
  simp

/-- On companions `C₁` and `C₂`, `F.mapComp` equals the hom of the canonical comparison from
`(F.mapCompanion C₁).comp (F.mapCompanion C₂)` to the image `F.mapCompanion (C₁.comp C₂)`
transported along `F.map_comp f g`. -/
theorem mapComp_companion_eq_uniqueUpToIso_hom (F : LaxDoubleFunctor D E) {a b c : D}
    {f : a ⟶ b} {g : b ⟶ c} [IsIsoCell (F.mapUnit b)] [IsIsoCell (F.mapUnit c)]
    (C₁ : Companion f) (C₂ : Companion g) :
    F.mapComp C₁.loose C₂.loose =
      (((F.mapCompanion C₁).comp (F.mapCompanion C₂)).uniqueUpToIso
        ((F.mapCompanion (C₁.comp C₂)).cast (F.map_comp f g))).hom := by
  refine Companion.eq_uniqueUpToIso_hom_of_unit ((F.mapCompanion C₁).comp (F.mapCompanion C₂))
    ((F.mapCompanion (C₁.comp C₂)).cast (F.map_comp f g)) (F.mapComp C₁.loose C₂.loose) ?_
  dsimp only [Companion.comp, mapCompanion, Companion.cast]
  -- Reassociate to isolate `rightUnitorInv_vcomp_hcomp_cellId_mapUnit_vcomp_mapComp`, then combine
  -- mapped cells via `mapCell_vcomp`.
  rw [vcomp_assoc_right_globular_middle (vcomp (F.mapUnit a) (F.mapCell C₁.unit) _ _)
      (rightUnitorInv (F.mapLoose C₁.loose)) _ (Category.comp_id _) (Category.comp_id _),
    vcomp_assoc_right_globular_right (vcomp (F.mapUnit a) (F.mapCell C₁.unit) _ _) _
      (F.mapComp C₁.loose C₂.loose),
    vcomp_assoc_right_globular_left (rightUnitorInv (F.mapLoose C₁.loose)) _
      (F.mapComp C₁.loose C₂.loose),
    F.rightUnitorInv_vcomp_hcomp_cellId_mapUnit_vcomp_mapComp C₁.loose C₂.unit,
    vcomp_assoc_right_globular_left (F.mapUnit a) (F.mapCell C₁.unit) _,
    vcomp_assoc_globular_middle (F.mapCell C₁.unit) (F.mapGlobular (rightUnitorInv C₁.loose))
      (F.mapCell (hcomp (cellId C₁.loose) C₂.unit))
      (by rw [Category.id_comp, F.map_id]) (Category.id_comp _),
    F.vcomp_mapGlobular,
    cast_vcomp, ← vcomp_cast_right (F.mapUnit a) _ (F.map_id a) (F.map_comp f g)
      (Category.id_comp _) (Category.id_comp _),
    F.cast_mapCell_vcomp
      (vcomp C₁.unit (rightUnitorInv C₁.loose) (Category.comp_id _) (Category.comp_id _))
      (hcomp (cellId C₁.loose) C₂.unit) (Category.id_comp _) rfl (F.map_id a) (F.map_comp f g)]

/-- For a lax double functor `F` with invertible `F.mapUnit b` and `F.mapUnit c`, the composition
comparison `F.mapComp C₁.loose C₂.loose` on companion pairs is invertible. -/
theorem isIsoCell_mapComp_companion (F : LaxDoubleFunctor D E) {a b c : D}
    {f : a ⟶ b} {g : b ⟶ c} [IsIsoCell (F.mapUnit b)] [IsIsoCell (F.mapUnit c)]
    (C₁ : Companion f) (C₂ : Companion g) :
    IsIsoCell (F.mapComp C₁.loose C₂.loose) := by
  rw [F.mapComp_companion_eq_uniqueUpToIso_hom C₁ C₂]
  exact (((F.mapCompanion C₁).comp (F.mapCompanion C₂)).uniqueUpToIso _).isIsoCell

/-- Equal lax double functors send a companion to heterogeneously equal companions. -/
theorem mapCompanion_heq_of_eq {F₁ F₂ : LaxDoubleFunctor D E} (h : F₁ = F₂)
    {a b : D} {f : a ⟶ b} [IsIsoCell (F₁.mapUnit b)] [IsIsoCell (F₂.mapUnit b)]
    (C : Companion f) : HEq (F₁.mapCompanion C) (F₂.mapCompanion C) := by
  subst h; rfl

/-! ### Preservation of conjoints (via loose duality) -/

/-- A lax double functor whose unit comparison at `b` is invertible sends any conjoint of
`f : a ⟶ b` to a conjoint of `F.map f`. -/
-- Exposed so consumers can compute `loose`, `unit`, and `counit` types directly.
@[expose] noncomputable def mapConjoint (F : LaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (G : Conjoint f) : Conjoint (F.map f) :=
  Companion.looseOpEquivConjoint (F.map f)
    (F.looseOp.mapCompanion ((Companion.looseOpEquivConjoint f).symm G))

/-- Equal lax double functors send a conjoint to heterogeneously equal conjoints. -/
theorem mapConjoint_heq_of_eq {F₁ F₂ : LaxDoubleFunctor D E} (h : F₁ = F₂)
    {a b : D} {f : a ⟶ b} [IsIsoCell (F₁.mapUnit b)] [IsIsoCell (F₂.mapUnit b)]
    (G : Conjoint f) : HEq (F₁.mapConjoint G) (F₂.mapConjoint G) := by
  subst h; rfl

@[simp]
theorem mapConjoint_loose (F : LaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (G : Conjoint f) :
    (F.mapConjoint G).loose = F.mapLoose G.loose := (rfl)

@[simp]
theorem mapConjoint_counit (F : LaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (G : Conjoint f) :
    (F.mapConjoint G).counit =
      vcomp (F.mapCell G.counit) (IsIsoCell.toGlobularIso (F.mapUnit b)).inv
        (by rw [F.map_id, Iso.refl_inv, Category.comp_id]) (Category.comp_id _) := by
  have : IsIsoCell (F.looseOp.mapUnit (LooseOp.lop b)).unlop :=
    inferInstanceAs (IsIsoCell (F.mapUnit b))
  have hc := congrArg LooseOp.Cell.unlop
    (mapCompanion_counit F.looseOp ((Companion.looseOpEquivConjoint f).symm G))
  rw [LooseOp.unlop_vcomp, LooseOp.unlop_toGlobularIso_inv] at hc
  refine (Companion.looseOpEquivConjoint_counit _).trans (hc.trans ?_)
  -- `F.looseOp.mapCell`, `F.looseOp.mapUnit`, and `looseOpEquivConjoint.symm` reduce
  -- definitionally.
  rfl

@[simp]
theorem mapConjoint_unit (F : LaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (G : Conjoint f) :
    (F.mapConjoint G).unit =
      vcomp (F.mapUnit a) (F.mapCell G.unit)
        (Category.id_comp _) (by rw [Category.id_comp, F.map_id]) := (rfl)

/-- `F.mapGlobular` carries canonical comparisons between conjoints to the homs of canonical
comparisons between their images. -/
@[simp]
theorem mapGlobular_uniqueUpToIso_hom_conjoint (F : LaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (G₁ G₂ : Conjoint f) :
    F.mapGlobular (G₁.uniqueUpToIso G₂).hom =
      ((F.mapConjoint G₁).uniqueUpToIso (F.mapConjoint G₂)).hom := by
  have h1 := (F.toPrelaxDoubleFunctor.unlop_looseOp_mapGlobular
    (((Companion.looseOpEquivConjoint f).symm G₁).uniqueUpToIso
      ((Companion.looseOpEquivConjoint f).symm G₂)).hom).symm
  have h2 := congrArg LooseOp.Cell.unlop (F.looseOp.mapGlobular_uniqueUpToIso_hom_companion
    ((Companion.looseOpEquivConjoint f).symm G₁)
    ((Companion.looseOpEquivConjoint f).symm G₂))
  have h3 := Companion.unlop_uniqueUpToIso_hom
    (F.looseOp.mapCompanion ((Companion.looseOpEquivConjoint f).symm G₁))
    (F.looseOp.mapCompanion ((Companion.looseOpEquivConjoint f).symm G₂))
  have h4 := congrArg F.mapGlobular (Companion.unlop_uniqueUpToIso_hom
    ((Companion.looseOpEquivConjoint f).symm G₁)
    ((Companion.looseOpEquivConjoint f).symm G₂))
  exact h4.symm.trans (h1.trans (h2.trans h3))

/-- Mapping canonical conjoint comparisons agrees with the canonical comparison of images. -/
@[simp]
theorem mapGlobularIso_uniqueUpToIso_conjoint (F : LaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (G₁ G₂ : Conjoint f) :
    F.mapGlobularIso (G₁.uniqueUpToIso G₂) =
      ((F.mapConjoint G₁).uniqueUpToIso (F.mapConjoint G₂)) := by
  apply CellIso.ext_hom
  rw [PrelaxDoubleFunctor.mapGlobularIso_hom]
  exact F.mapGlobular_uniqueUpToIso_hom_conjoint G₁ G₂

/-- Mapping a transported conjoint commutes with `Conjoint.cast` along `congrArg F.map`. -/
@[simp]
theorem mapConjoint_cast (F : LaxDoubleFunctor D E) {a b : D} {f g : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (G : Conjoint f) (h : f = g) :
    F.mapConjoint (G.cast h) = (F.mapConjoint G).cast (congrArg F.map h) := by
  subst h; simp

/-- Mapping a conjoint by the identity lax double functor leaves it unchanged. -/
@[simp]
theorem id_mapConjoint {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (id D).mapConjoint G = G := by
  dsimp only [mapConjoint]
  exact (congrArg (Companion.looseOpEquivConjoint f)
    (eq_of_heq ((mapCompanion_heq_of_eq (looseOp_id (D := D)) _).trans
      (heq_of_eq (id_mapCompanion _))))).trans
    ((Companion.looseOpEquivConjoint f).apply_symm_apply G)

/-- Mapping a conjoint by a composite lax double functor agrees with successive mapping when both
codomain unit comparisons are invertible. -/
@[simp]
theorem comp_mapConjoint (F : LaxDoubleFunctor D E) (G : LaxDoubleFunctor E K)
    {a b : D} {f : a ⟶ b} [IsIsoCell (F.mapUnit b)] [IsIsoCell (G.mapUnit (F.obj b))]
    (C : Conjoint f) :
    (F.comp G).mapConjoint C = G.mapConjoint (F.mapConjoint C) := by
  dsimp only [mapConjoint]
  congr 1
  have : IsIsoCell (G.looseOp.mapUnit (F.looseOp.obj (LooseOp.lop b))) :=
    (LooseOp.isIsoCell_iff _).mpr (inferInstanceAs (IsIsoCell (G.mapUnit (F.obj b))))
  have : IsIsoCell ((F.looseOp.comp G.looseOp).mapUnit (LooseOp.lop b)) :=
    isIsoCell_comp_mapUnit _ _ _
  exact eq_of_heq ((mapCompanion_heq_of_eq (looseOp_comp F G) _).trans
    (heq_of_eq (F.looseOp.comp_mapCompanion G.looseOp _)))

/-- `F.mapUnit a` equals the hom of the canonical comparison from `Conjoint.id (F.obj a)` to the
image of `Conjoint.id a` transported along `F.map_id a`. -/
theorem mapUnit_eq_uniqueUpToIso_hom_conjoint (F : LaxDoubleFunctor D E) (a : D)
    [IsIsoCell (F.mapUnit a)] :
    F.mapUnit a =
      ((Conjoint.id (F.obj a)).uniqueUpToIso
        ((F.mapConjoint (Conjoint.id a)).cast (F.map_id a))).hom := by
  -- The exposed opposite functor comparison reduces to the original comparison after unwrapping.
  have h1 := congrArg LooseOp.Cell.unlop
    (F.looseOp.mapUnit_eq_uniqueUpToIso_hom_companion (LooseOp.lop a))
  have h2 := Companion.unlop_uniqueUpToIso_hom
    (Companion.id (F.looseOp.obj (LooseOp.lop a)))
    ((F.looseOp.mapCompanion (Companion.id (LooseOp.lop a))).cast
      (congrArg LooseOp.lopHom (F.map_id a)))
  exact h1.trans (h2.trans (eq_of_heq (by
    -- `Companion.looseOpEquivConjoint` commutes with `cast` along `F.map_id a`.
    have hcast :
        Companion.looseOpEquivConjoint (𝟙 (F.obj a))
            ((F.looseOp.mapCompanion (Companion.id (LooseOp.lop a))).cast
              (congrArg LooseOp.lopHom (F.map_id a))) =
          ((F.mapConjoint (Conjoint.id a)).cast (F.map_id a)) :=
      (Companion.looseOpEquivConjoint_cast
        (F.looseOp.mapCompanion (Companion.id (LooseOp.lop a))) (F.map_id a)).trans (by
          -- Loose duality keeps the underlying loose arrow and the two defining cells.
          rfl)
    have hid :
        Companion.looseOpEquivConjoint (𝟙 (F.obj a))
            (Companion.id (F.looseOp.obj (LooseOp.lop a))) =
          Conjoint.id (F.obj a) := Conjoint.ext_of_unit rfl HEq.rfl
    exact Conjoint.uniqueUpToIso_hom_heq hid hcast)))

/-- On conjoints `G₁` and `G₂`, `F.mapComp` (in contravariant order) equals the hom of the
canonical comparison from `(F.mapConjoint G₁).comp (F.mapConjoint G₂)` to the image
`F.mapConjoint (G₁.comp G₂)` transported along `F.map_comp f g`. -/
theorem mapComp_conjoint_eq_uniqueUpToIso_hom (F : LaxDoubleFunctor D E) {a b c : D}
    {f : a ⟶ b} {g : b ⟶ c} [IsIsoCell (F.mapUnit b)] [IsIsoCell (F.mapUnit c)]
    (G₁ : Conjoint f) (G₂ : Conjoint g) :
    F.mapComp G₂.loose G₁.loose =
      (((F.mapConjoint G₁).comp (F.mapConjoint G₂)).uniqueUpToIso
        ((F.mapConjoint (G₁.comp G₂)).cast (F.map_comp f g))).hom := by
  -- The exposed opposite functor comparison reduces to the original comparison after unwrapping.
  have h1 := congrArg LooseOp.Cell.unlop
    (F.looseOp.mapComp_companion_eq_uniqueUpToIso_hom
      ((Companion.looseOpEquivConjoint f).symm G₁)
      ((Companion.looseOpEquivConjoint g).symm G₂))
  have h2 := Companion.unlop_uniqueUpToIso_hom
    ((F.looseOp.mapCompanion ((Companion.looseOpEquivConjoint f).symm G₁)).comp
      (F.looseOp.mapCompanion ((Companion.looseOpEquivConjoint g).symm G₂)))
    ((F.looseOp.mapCompanion
      (((Companion.looseOpEquivConjoint f).symm G₁).comp
        ((Companion.looseOpEquivConjoint g).symm G₂))).cast
      (congrArg LooseOp.lopHom (F.map_comp f g)))
  exact h1.trans (h2.trans (eq_of_heq (by
    have hcast :
        Companion.looseOpEquivConjoint (F.map f ≫ F.map g)
            ((F.looseOp.mapCompanion
              (((Companion.looseOpEquivConjoint f).symm G₁).comp
                ((Companion.looseOpEquivConjoint g).symm G₂))).cast
              (congrArg LooseOp.lopHom (F.map_comp f g))) =
          ((F.mapConjoint (G₁.comp G₂)).cast (F.map_comp f g)) :=
      (Companion.looseOpEquivConjoint_cast
        (F.looseOp.mapCompanion
          (((Companion.looseOpEquivConjoint f).symm G₁).comp
            ((Companion.looseOpEquivConjoint g).symm G₂))) (F.map_comp f g)).trans (by
          -- Loose duality preserves the composite loose arrow and its defining cells.
          rfl)
    have hcomp :
        Companion.looseOpEquivConjoint (F.map f ≫ F.map g)
            ((F.looseOp.mapCompanion ((Companion.looseOpEquivConjoint f).symm G₁)).comp
              (F.looseOp.mapCompanion ((Companion.looseOpEquivConjoint g).symm G₂))) =
          (F.mapConjoint G₁).comp (F.mapConjoint G₂) :=
      Conjoint.ext_of_counit rfl HEq.rfl
    exact Conjoint.uniqueUpToIso_hom_heq hcomp hcast)))

/-- For a lax double functor `F` with invertible `F.mapUnit b` and `F.mapUnit c`, the composition
comparison `F.mapComp G₂.loose G₁.loose` on conjoint pairs is invertible. -/
theorem isIsoCell_mapComp_conjoint (F : LaxDoubleFunctor D E) {a b c : D}
    {f : a ⟶ b} {g : b ⟶ c} [IsIsoCell (F.mapUnit b)] [IsIsoCell (F.mapUnit c)]
    (G₁ : Conjoint f) (G₂ : Conjoint g) :
    IsIsoCell (F.mapComp G₂.loose G₁.loose) := by
  rw [F.mapComp_conjoint_eq_uniqueUpToIso_hom G₁ G₂]
  exact (((F.mapConjoint G₁).comp (F.mapConjoint G₂)).uniqueUpToIso _).isIsoCell

end LaxDoubleFunctor

end TauCeti
