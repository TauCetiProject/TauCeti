/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Comp
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Lax

/-!
# Preservation of companions and conjoints by lax double functors

A lax double functor `F : LaxDoubleFunctor D E` whose codomain unit comparison `F.mapUnit b` is
invertible sends any companion `C : Companion f` of `f : a ⟶ b` to a companion
`F.mapCompanion C : Companion (F.map f)` on `F.mapLoose C.loose`, and any conjoint
`G : Conjoint f` to a conjoint `F.mapConjoint G : Conjoint (F.map f)`.

Invertibility of the unit comparison cannot be dropped: the lax double functor
`LaxDoubleFunctor.boolMonoid` (in
`TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Functor.LaxCounterexample`), whose unit
comparison is not invertible, fails to preserve the identity companion.

## Main declarations

* `TauCeti.LaxDoubleFunctor.mapCompanion` and `TauCeti.LaxDoubleFunctor.mapConjoint`:
  preservation of companions and conjoints with `id`, `comp`, and `mapComp` laws.
* `TauCeti.LaxDoubleFunctor.isIsoCell_mapComp_companion` and
  `TauCeti.LaxDoubleFunctor.isIsoCell_mapComp_conjoint`: invertibility of `F.mapComp` on companion
  and conjoint pairs when the unit comparisons at the relevant endpoints are invertible.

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

private theorem mapCompanion_unit_vcomp_counit (F : LaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (C : Companion f) :
    vcomp (vcomp (F.mapUnit a) (F.mapCell C.unit)
        (by rw [Category.id_comp, F.map_id]) (Category.id_comp _))
      (vcomp (F.mapCell C.counit) (IsIsoCell.toGlobularIso (F.mapUnit b)).inv
        (Category.comp_id _) (by rw [F.map_id, Iso.refl_inv, Category.comp_id]))
      (Category.id_comp _) (Category.comp_id _) = unitCell (F.map f) := by
  -- Reassociate to cancel `C.unit` against `C.counit`, then pull `F.mapUnit` past `unitCell`.
  rw [vcomp_assoc_right_globular_left,
    ← vcomp_assoc (F.mapCell C.unit) (F.mapCell C.counit)
      (IsIsoCell.toGlobularIso (F.mapUnit b)).inv
      (f₁₂ := F.map f) (g₁₂ := F.map f) (f₂₃ := F.map f) (g₂₃ := 𝟙 (F.obj b))
      (f₁₂₃ := F.map f) (g₁₂₃ := F.map f)
      (by rw [← F.map_comp, Category.id_comp]) (by rw [← F.map_comp, Category.comp_id])
      (Category.comp_id _) (by rw [F.map_id, Iso.refl_inv, Category.comp_id]),
    ← F.mapCell_vcomp C.unit C.counit (Category.id_comp f) (Category.comp_id f),
    C.unit_vcomp_counit, vcomp_assoc_globular_left, ← F.mapUnit_naturality f,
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
  rw [hcomp_vcomp_globular_left_right (F.mapUnit a) (F.mapCell C.unit) (F.mapCell C.counit)
      (IsIsoCell.toGlobularIso (F.mapUnit b)).inv (F.map_id a) (F.map_id b),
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

/-- `F.mapGlobular` carries canonical comparisons between companions to canonical comparisons. -/
theorem mapGlobular_uniqueUpToIso_companion (F : LaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (C₁ C₂ : Companion f) :
    F.mapGlobular (C₁.uniqueUpToIso C₂).hom =
      ((F.mapCompanion C₁).uniqueUpToIso (F.mapCompanion C₂)).hom := by
  refine Companion.eq_uniqueUpToIso_hom_of_unit (F.mapCompanion C₁) (F.mapCompanion C₂) _ ?_
  dsimp only [mapCompanion]
  rw [vcomp_assoc_right_globular_right (F.mapUnit a) (F.mapCell C₁.unit)
      (F.mapGlobular (C₁.uniqueUpToIso C₂).hom),
    F.mapGlobular_def, vcomp_cast_right,
    ← F.mapCell_vcomp C₁.unit (C₁.uniqueUpToIso C₂).hom (Category.comp_id _) (Category.comp_id _),
    Companion.unit_vcomp_uniqueUpToIso_hom]

@[simp]
theorem mapCompanion_cast (F : LaxDoubleFunctor D E) {a b : D} {f g : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (C : Companion f) (h : f = g) :
    F.mapCompanion (C.cast h) = (F.mapCompanion C).cast (congrArg F.map h) := by
  subst h; simp

@[simp]
theorem id_mapCompanion {a b : D} {f : a ⟶ b} (C : Companion f) :
    (id D).mapCompanion C = C :=
  Companion.ext_of_unit rfl (heq_of_eq (id_vcomp _))

@[simp]
theorem comp_mapCompanion (F : LaxDoubleFunctor D E) (G : LaxDoubleFunctor E K)
    {a b : D} {f : a ⟶ b} [IsIsoCell (F.mapUnit b)] [IsIsoCell (G.mapUnit (F.obj b))]
    (C : Companion f) :
    (F.comp G).mapCompanion C = G.mapCompanion (F.mapCompanion C) := by
  refine Companion.ext_of_unit rfl (heq_of_eq ?_)
  dsimp only [mapCompanion, comp, PrelaxDoubleFunctor.comp]
  rw [Globular.comp_def, PrelaxDoubleFunctor.mapGlobular_def, vcomp_cast_right,
    vcomp_assoc (G.mapUnit (F.obj a)) (G.mapCell (F.mapUnit a)) (G.mapCell (F.mapCell C.unit))
      (f₁₂ := 𝟙 (G.obj (F.obj a))) (g₁₂ := 𝟙 (G.obj (F.obj a)))
      (f₂₃ := G.map (𝟙 (F.obj a))) (g₂₃ := G.map (F.map f))
      (by simp) (by simp) (by simp) (by simp),
    ← G.mapCell_vcomp]

private theorem mapComp_rightUnitorInv_aux (F : LaxDoubleFunctor D E) {a b c : D}
    (m : Loose a b) {n : Loose b c} {g : b ⟶ c} (β : Cell (looseId b) n (𝟙 b) g) :
    vcomp (rightUnitorInv (F.mapLoose m))
        (vcomp (hcomp (cellId (F.mapLoose m)) (vcomp (F.mapUnit b) (F.mapCell β)
            (by rw [Category.id_comp, F.map_id]) (Category.id_comp _)))
          (F.mapComp m n) (Category.comp_id _) (Category.comp_id _))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (F.mapGlobular (rightUnitorInv m)) (F.mapCell (hcomp (cellId m) β))
        (by rw [Category.id_comp, F.map_id]) (Category.id_comp _) := by
  have hcid : cellId (F.mapLoose m) = vcomp (cellId (F.mapLoose m)) (F.mapCell (cellId m))
      (by rw [Category.id_comp, F.map_id]) (by rw [Category.id_comp, F.map_id]) := by
    rw [F.mapCell_id, vcomp_cast_right, id_vcomp]
  nth_rw 1 [hcid]
  rw [interchange (hf := by rw [Category.id_comp, F.map_id])
      (hg := by rw [Category.id_comp, F.map_id]) (hh := Category.id_comp _),
    ← Globular.whiskerLeft_def,
    vcomp_assoc (Globular.whiskerLeft (F.mapLoose m) (F.mapUnit b))
      (hcomp (F.mapCell (cellId m)) (F.mapCell β)) (F.mapComp m n)
      (f₂₃ := F.map (𝟙 a)) (g₂₃ := F.map g)
      (by rw [Category.id_comp, F.map_id]) (Category.id_comp _)
      (Category.comp_id _) (Category.comp_id _),
    F.mapComp_naturality (cellId m) β, vcomp_assoc_globular_left,
    vcomp_assoc_globular_left (vcomp (rightUnitorInv (F.mapLoose m)) _ _ _),
    ← Globular.comp_def, ← Globular.comp_def, Globular.comp_assoc,
    ← F.mapGlobular_rightUnitorInv m]

/-- On companions `C₁` and `C₂`, `F.mapComp` agrees with the canonical comparison between
`(F.mapCompanion C₁).comp (F.mapCompanion C₂)` and `F.mapCompanion (C₁.comp C₂)`. -/
theorem mapComp_companion_eq_uniqueUpToIso (F : LaxDoubleFunctor D E) {a b c : D}
    {f : a ⟶ b} {g : b ⟶ c} [IsIsoCell (F.mapUnit b)] [IsIsoCell (F.mapUnit c)]
    (C₁ : Companion f) (C₂ : Companion g) :
    F.mapComp C₁.loose C₂.loose =
      (((F.mapCompanion C₁).comp (F.mapCompanion C₂)).uniqueUpToIso
        ((F.mapCompanion (C₁.comp C₂)).cast (F.map_comp f g))).hom := by
  refine Companion.eq_uniqueUpToIso_hom_of_unit ((F.mapCompanion C₁).comp (F.mapCompanion C₂))
    ((F.mapCompanion (C₁.comp C₂)).cast (F.map_comp f g)) (F.mapComp C₁.loose C₂.loose) ?_
  dsimp only [Companion.comp, mapCompanion, Companion.cast]
  -- Reassociate to isolate `mapComp_rightUnitorInv_aux`, then combine mapped cells via
  -- `mapCell_vcomp`.
  rw [vcomp_assoc_right_globular_middle (vcomp (F.mapUnit a) (F.mapCell C₁.unit) _ _)
      (rightUnitorInv (F.mapLoose C₁.loose)) _ (Category.comp_id _) (Category.comp_id _),
    vcomp_assoc_right_globular_right (vcomp (F.mapUnit a) (F.mapCell C₁.unit) _ _) _
      (F.mapComp C₁.loose C₂.loose),
    vcomp_assoc_right_globular_left (rightUnitorInv (F.mapLoose C₁.loose)) _
      (F.mapComp C₁.loose C₂.loose),
    mapComp_rightUnitorInv_aux F C₁.loose C₂.unit,
    vcomp_assoc (F.mapUnit a) (F.mapCell C₁.unit) _
      (f₂₃ := F.map (𝟙 a)) (g₂₃ := F.map f ≫ F.map g)
      (by rw [Category.id_comp, F.map_id]) (Category.id_comp _)
      (Category.comp_id _) rfl (Category.id_comp _) rfl
      (by rw [Category.id_comp, F.map_id]) (Category.id_comp _),
    vcomp_assoc_globular_middle (F.mapCell C₁.unit) (F.mapGlobular (rightUnitorInv C₁.loose))
      (F.mapCell (hcomp (cellId C₁.loose) C₂.unit))
      (by rw [Category.id_comp, F.map_id]) (Category.id_comp _),
    F.mapGlobular_def, vcomp_cast_right,
    ← F.mapCell_vcomp C₁.unit (rightUnitorInv C₁.loose) (Category.comp_id _) (Category.comp_id _),
    cast_vcomp, ← vcomp_cast_right (F.mapUnit a) _ rfl (F.map_comp f g)
      (by rw [Category.id_comp, F.map_id]) (Category.id_comp _),
    F.cast_mapCell_vcomp
      (vcomp C₁.unit (rightUnitorInv C₁.loose) (Category.comp_id _) (Category.comp_id _))
      (hcomp (cellId C₁.loose) C₂.unit) (Category.id_comp _) rfl rfl (F.map_comp f g)]

/-- For a lax double functor `F` with invertible `F.mapUnit b` and `F.mapUnit c`, the composition
comparison `F.mapComp C₁.loose C₂.loose` on companion pairs is invertible. -/
instance isIsoCell_mapComp_companion (F : LaxDoubleFunctor D E) {a b c : D}
    {f : a ⟶ b} {g : b ⟶ c} [IsIsoCell (F.mapUnit b)] [IsIsoCell (F.mapUnit c)]
    (C₁ : Companion f) (C₂ : Companion g) :
    IsIsoCell (F.mapComp C₁.loose C₂.loose) := by
  rw [F.mapComp_companion_eq_uniqueUpToIso C₁ C₂]
  exact (((F.mapCompanion C₁).comp (F.mapCompanion C₂)).uniqueUpToIso _).isIsoCell

private theorem mapConjoint_unit_vcomp_counit (F : LaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (G : Conjoint f) :
    vcomp (vcomp (F.mapUnit a) (F.mapCell G.unit)
        (Category.id_comp _) (by rw [Category.id_comp, F.map_id]))
      (vcomp (F.mapCell G.counit) (IsIsoCell.toGlobularIso (F.mapUnit b)).inv
        (by rw [F.map_id, Iso.refl_inv, Category.comp_id]) (Category.comp_id _))
      (Category.comp_id _) (Category.id_comp _) = unitCell (F.map f) := by
  -- Reassociate to cancel `G.unit` against `G.counit`, then pull `F.mapUnit` past `unitCell`.
  rw [vcomp_assoc_right_globular_left,
    ← vcomp_assoc (F.mapCell G.unit) (F.mapCell G.counit)
      (IsIsoCell.toGlobularIso (F.mapUnit b)).inv
      (f₁₂ := F.map f) (g₁₂ := F.map f) (f₂₃ := 𝟙 (F.obj b)) (g₂₃ := F.map f)
      (f₁₂₃ := F.map f) (g₁₂₃ := F.map f)
      (by rw [← F.map_comp, Category.comp_id]) (by rw [← F.map_comp, Category.id_comp])
      (by rw [F.map_id, Iso.refl_inv, Category.comp_id]) (Category.comp_id _),
    ← F.mapCell_vcomp G.unit G.counit (Category.comp_id f) (Category.id_comp f),
    G.unit_vcomp_counit, vcomp_assoc_globular_left, ← F.mapUnit_naturality f,
    vcomp_assoc_right_globular_right]
  simp

private theorem mapConjoint_counit_hcomp_unit (F : LaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (G : Conjoint f) :
    vcomp (vcomp (rightUnitorInv (F.mapLoose G.loose))
        (hcomp (vcomp (F.mapCell G.counit) (IsIsoCell.toGlobularIso (F.mapUnit b)).inv
            (f'' := 𝟙 (F.obj b)) (g'' := F.map f)
            (by rw [F.map_id, Iso.refl_inv, Category.comp_id]) (Category.comp_id _))
          (vcomp (F.mapUnit a) (F.mapCell G.unit) (f'' := F.map f) (g'' := 𝟙 (F.obj a))
            (Category.id_comp _) (by rw [Category.id_comp, F.map_id])))
        (Category.id_comp _) (Category.id_comp _))
      (leftUnitor (F.mapLoose G.loose)) (Category.comp_id _)
      (Category.comp_id _) = cellId (F.mapLoose G.loose) := by
  -- Factor `hcomp` of the mapped counit and unit, then rewrite in `Globular.comp` form using
  -- left/right unitor coherence, `mapComp` naturality, and `G`'s triangle identity.
  rw [hcomp_vcomp_globular_right_left (F.mapCell G.counit)
      (IsIsoCell.toGlobularIso (F.mapUnit b)).inv (F.mapUnit a) (F.mapCell G.unit)
      (F.map_id b) (F.map_id a),
    ← Globular.comp_def, ← Globular.comp_def]
  calc
    Globular.comp (Globular.comp (rightUnitorInv (F.mapLoose G.loose))
        (Globular.comp (Globular.whiskerLeft (F.mapLoose G.loose) (F.mapUnit a))
          (Globular.comp ((hcomp (F.mapCell G.counit) (F.mapCell G.unit)).cast
              (F.map_id b) (F.map_id a))
            (Globular.whiskerRight (IsIsoCell.toGlobularIso (F.mapUnit b)).inv
              (F.mapLoose G.loose)))))
        (leftUnitor (F.mapLoose G.loose))
      = Globular.comp (rightUnitorInv (F.mapLoose G.loose))
          (Globular.comp (Globular.whiskerLeft (F.mapLoose G.loose) (F.mapUnit a))
            (Globular.comp ((hcomp (F.mapCell G.counit) (F.mapCell G.unit)).cast
                (F.map_id b) (F.map_id a))
              (Globular.comp (F.mapComp (looseId b) G.loose)
                (F.mapGlobular (leftUnitor G.loose))))) := by
        simp only [Globular.comp_assoc, F.mapComp_comp_mapGlobular_leftUnitor G.loose]
    _ = Globular.comp (Globular.comp (rightUnitorInv (F.mapLoose G.loose))
            (Globular.comp (Globular.whiskerLeft (F.mapLoose G.loose) (F.mapUnit a))
              (F.mapComp G.loose (looseId a))))
          (Globular.comp (F.mapGlobular (hcomp G.counit G.unit))
            (F.mapGlobular (leftUnitor G.loose))) := by
        rw [← Globular.comp_assoc ((hcomp (F.mapCell G.counit) (F.mapCell G.unit)).cast _ _),
          F.mapComp_naturality_hcomp_globular G.counit G.unit]
        simp only [Globular.comp_assoc]
    _ = F.mapGlobular (vcomp (vcomp (rightUnitorInv G.loose) (hcomp G.counit G.unit)
            (Category.id_comp _) (Category.id_comp _))
          (leftUnitor G.loose) (Category.comp_id _) (Category.comp_id _)) := by
        rw [← F.mapGlobular_rightUnitorInv G.loose, ← Globular.comp_assoc,
          ← F.mapGlobular_comp, ← F.mapGlobular_comp, Globular.comp_def, Globular.comp_def]
    _ = cellId (F.mapLoose G.loose) := by
        rw [G.rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor, F.mapGlobular_cellId]

/-- A lax double functor whose unit comparison at `b` is invertible sends any conjoint of
`f : a ⟶ b` to a conjoint of `F.map f`. -/
-- Exposed so consumers can compute `loose`, `unit`, and `counit` types directly.
@[expose] noncomputable def mapConjoint (F : LaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (G : Conjoint f) : Conjoint (F.map f) where
  loose := F.mapLoose G.loose
  counit := vcomp (F.mapCell G.counit) (IsIsoCell.toGlobularIso (F.mapUnit b)).inv
    (by rw [F.map_id, Iso.refl_inv, Category.comp_id]) (Category.comp_id _)
  unit := vcomp (F.mapUnit a) (F.mapCell G.unit)
    (Category.id_comp _) (by rw [Category.id_comp, F.map_id])
  unit_vcomp_counit := by exact mapConjoint_unit_vcomp_counit F G
  rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor := by
    exact mapConjoint_counit_hcomp_unit F G

@[simp]
theorem mapConjoint_loose (F : LaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (G : Conjoint f) :
    (F.mapConjoint G).loose = F.mapLoose G.loose := (rfl)

@[simp]
theorem mapConjoint_counit (F : LaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (G : Conjoint f) :
    (F.mapConjoint G).counit =
      vcomp (F.mapCell G.counit) (IsIsoCell.toGlobularIso (F.mapUnit b)).inv
        (by rw [F.map_id, Iso.refl_inv, Category.comp_id]) (Category.comp_id _) := (rfl)

@[simp]
theorem mapConjoint_unit (F : LaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (G : Conjoint f) :
    (F.mapConjoint G).unit =
      vcomp (F.mapUnit a) (F.mapCell G.unit)
        (Category.id_comp _) (by rw [Category.id_comp, F.map_id]) := (rfl)

/-- `F.mapGlobular` carries canonical comparisons between conjoints to canonical comparisons. -/
theorem mapGlobular_uniqueUpToIso_conjoint (F : LaxDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (G₁ G₂ : Conjoint f) :
    F.mapGlobular (G₁.uniqueUpToIso G₂).hom =
      ((F.mapConjoint G₁).uniqueUpToIso (F.mapConjoint G₂)).hom := by
  refine Conjoint.eq_uniqueUpToIso_hom_of_unit (F.mapConjoint G₁) (F.mapConjoint G₂) _ ?_
  dsimp only [mapConjoint]
  rw [vcomp_assoc_right_globular_right (F.mapUnit a) (F.mapCell G₁.unit)
      (F.mapGlobular (G₁.uniqueUpToIso G₂).hom),
    F.mapGlobular_def, vcomp_cast_right,
    ← F.mapCell_vcomp G₁.unit (G₁.uniqueUpToIso G₂).hom (Category.comp_id _) (Category.comp_id _),
    Conjoint.unit_vcomp_uniqueUpToIso_hom]

@[simp]
theorem mapConjoint_cast (F : LaxDoubleFunctor D E) {a b : D} {f g : a ⟶ b}
    [IsIsoCell (F.mapUnit b)] (G : Conjoint f) (h : f = g) :
    F.mapConjoint (G.cast h) = (F.mapConjoint G).cast (congrArg F.map h) := by
  subst h; simp

@[simp]
theorem id_mapConjoint {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (id D).mapConjoint G = G :=
  Conjoint.ext_of_unit rfl (heq_of_eq (id_vcomp _))

@[simp]
theorem comp_mapConjoint (F : LaxDoubleFunctor D E) (G : LaxDoubleFunctor E K)
    {a b : D} {f : a ⟶ b} [IsIsoCell (F.mapUnit b)] [IsIsoCell (G.mapUnit (F.obj b))]
    (C : Conjoint f) :
    (F.comp G).mapConjoint C = G.mapConjoint (F.mapConjoint C) := by
  refine Conjoint.ext_of_unit rfl (heq_of_eq ?_)
  dsimp only [mapConjoint, comp, PrelaxDoubleFunctor.comp]
  rw [Globular.comp_def, PrelaxDoubleFunctor.mapGlobular_def, vcomp_cast_right,
    vcomp_assoc (G.mapUnit (F.obj a)) (G.mapCell (F.mapUnit a)) (G.mapCell (F.mapCell C.unit))
      (f₁₂ := 𝟙 (G.obj (F.obj a))) (g₁₂ := 𝟙 (G.obj (F.obj a)))
      (f₂₃ := G.map (F.map f)) (g₂₃ := G.map (𝟙 (F.obj a)))
      (by simp) (by simp) (by simp) (by simp),
    ← G.mapCell_vcomp]

private theorem mapComp_leftUnitorInv_aux (F : LaxDoubleFunctor D E) {a b c : D}
    {m : Loose c b} (n : Loose b a) {g : b ⟶ c} (β : Cell (looseId b) m g (𝟙 b)) :
    vcomp (leftUnitorInv (F.mapLoose n))
        (vcomp (hcomp (vcomp (F.mapUnit b) (F.mapCell β)
            (Category.id_comp _) (by rw [Category.id_comp, F.map_id])) (cellId (F.mapLoose n)))
          (F.mapComp m n) (Category.comp_id _) (Category.comp_id _))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (F.mapGlobular (leftUnitorInv n)) (F.mapCell (hcomp β (cellId n)))
        (Category.id_comp _) (by rw [Category.id_comp, F.map_id]) := by
  have hcid : cellId (F.mapLoose n) = vcomp (cellId (F.mapLoose n)) (F.mapCell (cellId n))
      (by rw [Category.id_comp, F.map_id]) (by rw [Category.id_comp, F.map_id]) := by
    rw [F.mapCell_id, vcomp_cast_right, id_vcomp]
  nth_rw 1 [hcid]
  rw [interchange (hf := Category.id_comp _)
      (hg := by rw [Category.id_comp, F.map_id]) (hh := by rw [Category.id_comp, F.map_id]),
    ← Globular.whiskerRight_def,
    vcomp_assoc (Globular.whiskerRight (F.mapUnit b) (F.mapLoose n))
      (hcomp (F.mapCell β) (F.mapCell (cellId n))) (F.mapComp m n)
      (f₂₃ := F.map g) (g₂₃ := F.map (𝟙 a))
      (Category.id_comp _) (by rw [Category.id_comp, F.map_id])
      (Category.comp_id _) (Category.comp_id _),
    F.mapComp_naturality β (cellId n), vcomp_assoc_globular_left,
    vcomp_assoc_globular_left (vcomp (leftUnitorInv (F.mapLoose n)) _ _ _),
    ← Globular.comp_def, ← Globular.comp_def, Globular.comp_assoc,
    ← F.mapGlobular_leftUnitorInv n]

/-- On conjoints `G₁` and `G₂`, `F.mapComp` (in contravariant order) agrees with the canonical
comparison between `(F.mapConjoint G₁).comp (F.mapConjoint G₂)` and
`F.mapConjoint (G₁.comp G₂)`. -/
theorem mapComp_conjoint_eq_uniqueUpToIso (F : LaxDoubleFunctor D E) {a b c : D}
    {f : a ⟶ b} {g : b ⟶ c} [IsIsoCell (F.mapUnit b)] [IsIsoCell (F.mapUnit c)]
    (G₁ : Conjoint f) (G₂ : Conjoint g) :
    F.mapComp G₂.loose G₁.loose =
      (((F.mapConjoint G₁).comp (F.mapConjoint G₂)).uniqueUpToIso
        ((F.mapConjoint (G₁.comp G₂)).cast (F.map_comp f g))).hom := by
  refine Conjoint.eq_uniqueUpToIso_hom_of_unit ((F.mapConjoint G₁).comp (F.mapConjoint G₂))
    ((F.mapConjoint (G₁.comp G₂)).cast (F.map_comp f g)) (F.mapComp G₂.loose G₁.loose) ?_
  dsimp only [Conjoint.comp, mapConjoint, Conjoint.cast]
  -- Reassociate to isolate `mapComp_leftUnitorInv_aux`, then combine mapped cells via
  -- `mapCell_vcomp`.
  rw [vcomp_assoc_right_globular_middle (vcomp (F.mapUnit a) (F.mapCell G₁.unit) _ _)
      (leftUnitorInv (F.mapLoose G₁.loose)) _ (Category.comp_id _) (Category.comp_id _),
    vcomp_assoc_right_globular_right (vcomp (F.mapUnit a) (F.mapCell G₁.unit) _ _) _
      (F.mapComp G₂.loose G₁.loose),
    vcomp_assoc_right_globular_left (leftUnitorInv (F.mapLoose G₁.loose)) _
      (F.mapComp G₂.loose G₁.loose),
    mapComp_leftUnitorInv_aux F G₁.loose G₂.unit,
    vcomp_assoc (F.mapUnit a) (F.mapCell G₁.unit) _
      (f₂₃ := F.map f ≫ F.map g) (g₂₃ := F.map (𝟙 a))
      (Category.id_comp _) (by rw [Category.id_comp, F.map_id]) rfl
      (Category.comp_id _) rfl (Category.id_comp _)
      (Category.id_comp _) (by rw [Category.id_comp, F.map_id]),
    vcomp_assoc_globular_middle (F.mapCell G₁.unit) (F.mapGlobular (leftUnitorInv G₁.loose))
      (F.mapCell (hcomp G₂.unit (cellId G₁.loose)))
      (Category.id_comp _) (by rw [Category.id_comp, F.map_id]),
    F.mapGlobular_def, vcomp_cast_right,
    ← F.mapCell_vcomp G₁.unit (leftUnitorInv G₁.loose) (Category.comp_id _) (Category.comp_id _),
    cast_vcomp, ← vcomp_cast_right (F.mapUnit a) _ (F.map_comp f g) rfl
      (Category.id_comp _) (by rw [Category.id_comp, F.map_id]),
    F.cast_mapCell_vcomp
      (vcomp G₁.unit (leftUnitorInv G₁.loose) (Category.comp_id _) (Category.comp_id _))
      (hcomp G₂.unit (cellId G₁.loose)) rfl (Category.id_comp _) (F.map_comp f g) rfl]

/-- For a lax double functor `F` with invertible `F.mapUnit b` and `F.mapUnit c`, the composition
comparison `F.mapComp G₂.loose G₁.loose` on conjoint pairs is invertible. -/
instance isIsoCell_mapComp_conjoint (F : LaxDoubleFunctor D E) {a b c : D}
    {f : a ⟶ b} {g : b ⟶ c} [IsIsoCell (F.mapUnit b)] [IsIsoCell (F.mapUnit c)]
    (G₁ : Conjoint f) (G₂ : Conjoint g) :
    IsIsoCell (F.mapComp G₂.loose G₁.loose) := by
  rw [F.mapComp_conjoint_eq_uniqueUpToIso G₁ G₂]
  exact (((F.mapConjoint G₁).comp (F.mapConjoint G₂)).uniqueUpToIso _).isIsoCell

end LaxDoubleFunctor

end TauCeti
