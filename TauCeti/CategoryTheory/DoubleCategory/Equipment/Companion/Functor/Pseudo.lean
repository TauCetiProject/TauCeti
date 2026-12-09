/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Functor.Lax
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Functor.Oplax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Pseudo

/-!
# Preservation of companions and conjoints by pseudo double functors

A pseudo double functor `F : PseudoDoubleFunctor D E` sends any companion `C : Companion f` of
`f : a ⟶ b` to a companion `F.mapCompanion C : Companion (F.map f)` and any conjoint
`G : Conjoint f` to a conjoint `F.mapConjoint G : Conjoint (F.map f)`, agreeing with both
`F.toLax` and `F.toOplax`.

## Main declarations

* `TauCeti.PseudoDoubleFunctor.mapCompanion` and `TauCeti.PseudoDoubleFunctor.mapConjoint`:
  preservation of companions and conjoints with `toLax`/`toOplax`, `id`, and `comp` laws.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §6.
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂ u₃ v₃ w₃ x₃

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

namespace PseudoDoubleFunctor

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]

/-- A pseudo double functor sends any companion of `f : a ⟶ b` to a companion of `F.map f`. -/
-- Exposed so consumers can compute `loose`, `unit`, and `counit` types directly.
@[expose] noncomputable def mapCompanion (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    (C : Companion f) : Companion (F.map f) :=
  F.toLax.mapCompanion C

@[simp]
theorem mapCompanion_loose (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).loose = F.mapLoose C.loose := (rfl)

@[simp]
theorem toLax_mapCompanion (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b} (C : Companion f) :
    F.toLax.mapCompanion C = F.mapCompanion C :=
  -- `F.mapCompanion C` is defined as `F.toLax.mapCompanion C`.
  (rfl)

@[simp]
theorem mapCompanion_counit (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).counit =
      vcomp (F.mapCell C.counit) (F.mapUnit b).inv (by simp) (by simp [F.map_id]) :=
  -- `F.toLax.mapCell` and `F.toLax.map` are definitionally `F.mapCell` and `F.map`.
  (LaxDoubleFunctor.mapCompanion_counit F.toLax C).trans (by rw [toLax_mapUnit_inv]; rfl)

@[simp]
theorem mapCompanion_unit (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).unit =
      vcomp (F.mapUnit a).hom (F.mapCell C.unit) (by simp [F.map_id]) (by simp) :=
  -- `F.toLax.mapUnit`, `F.toLax.mapCell`, and `F.toLax.map` are definitionally `F`'s.
  (rfl)

@[simp]
theorem toOplax_mapCompanion (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    (C : Companion f) :
    F.toOplax.mapCompanion C = F.mapCompanion C := by
  refine Companion.ext_of_counit rfl (heq_of_eq ?_)
  rw [OplaxDoubleFunctor.mapCompanion_counit, mapCompanion_counit, toOplax_mapUnit]
  -- `F.toOplax.mapCell` and `F.toOplax.map` are definitionally `F.mapCell` and `F.map`.
  rfl

/-- `F.mapGlobular` carries canonical comparisons between companions to canonical comparisons. -/
theorem mapGlobular_uniqueUpToIso_companion (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    (C₁ C₂ : Companion f) :
    F.mapGlobular (C₁.uniqueUpToIso C₂).hom =
      ((F.mapCompanion C₁).uniqueUpToIso (F.mapCompanion C₂)).hom := by
  -- `F.toLax.mapGlobular`, `F.toLax.mapLoose`, and `F.toLax.mapCompanion` match `F`'s
  -- definitionally.
  exact F.toLax.mapGlobular_uniqueUpToIso_companion C₁ C₂

@[simp]
theorem mapCompanion_cast (F : PseudoDoubleFunctor D E) {a b : D} {f g : a ⟶ b}
    (C : Companion f) (h : f = g) :
    F.mapCompanion (C.cast h) = (F.mapCompanion C).cast (congrArg F.map h) := by
  subst h; simp

@[simp]
theorem id_mapCompanion {a b : D} {f : a ⟶ b} (C : Companion f) :
    (id D).mapCompanion C = C := by
  have h : (id D).toLax.mapCompanion C = (LaxDoubleFunctor.id D).mapCompanion C := by
    refine Companion.ext_of_unit rfl (heq_of_eq ?_)
    simp [LaxDoubleFunctor.mapCompanion_unit]
    -- `(id D).toLax.mapCell` and `(LaxDoubleFunctor.id D).mapCell` both reduce to `id`.
    rfl
  exact (toLax_mapCompanion (id D) C).symm.trans (h.trans (LaxDoubleFunctor.id_mapCompanion C))

@[simp]
theorem comp_mapCompanion (F : PseudoDoubleFunctor D E) (G : PseudoDoubleFunctor E K)
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.comp G).mapCompanion C = G.mapCompanion (F.mapCompanion C) := by
  have h : (F.comp G).toLax.mapCompanion C = (F.toLax.comp G.toLax).mapCompanion C := by
    refine Companion.ext_of_unit rfl (heq_of_eq ?_)
    dsimp only [LaxDoubleFunctor.mapCompanion, toLax, comp, LaxDoubleFunctor.comp,
      PrelaxDoubleFunctor.comp, Functor.comp]
    simp only [CellIso.trans_hom, PrelaxDoubleFunctor.mapGlobularIso_hom, Globular.comp_def]
  exact (toLax_mapCompanion (F.comp G) C).symm.trans
    (h.trans (LaxDoubleFunctor.comp_mapCompanion F.toLax G.toLax C))

/-- A pseudo double functor sends any conjoint of `f : a ⟶ b` to a conjoint of `F.map f`. -/
-- Exposed so consumers can compute `loose`, `unit`, and `counit` types directly.
@[expose] noncomputable def mapConjoint (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    (G : Conjoint f) : Conjoint (F.map f) :=
  F.toLax.mapConjoint G

@[simp]
theorem mapConjoint_loose (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (F.mapConjoint G).loose = F.mapLoose G.loose := (rfl)

@[simp]
theorem toLax_mapConjoint (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    F.toLax.mapConjoint G = F.mapConjoint G :=
  -- `F.mapConjoint G` is defined as `F.toLax.mapConjoint G`.
  (rfl)

@[simp]
theorem mapConjoint_counit (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (F.mapConjoint G).counit =
      vcomp (F.mapCell G.counit) (F.mapUnit b).inv (by simp [F.map_id]) (by simp) :=
  -- `F.toLax.mapCell` and `F.toLax.map` are definitionally `F.mapCell` and `F.map`.
  (LaxDoubleFunctor.mapConjoint_counit F.toLax G).trans (by rw [toLax_mapUnit_inv]; rfl)

@[simp]
theorem mapConjoint_unit (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (F.mapConjoint G).unit =
      vcomp (F.mapUnit a).hom (F.mapCell G.unit) (by simp) (by simp [F.map_id]) :=
  -- `F.toLax.mapUnit`, `F.toLax.mapCell`, and `F.toLax.map` are definitionally `F`'s.
  (rfl)

@[simp]
theorem toOplax_mapConjoint (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    F.toOplax.mapConjoint G = F.mapConjoint G := by
  refine Conjoint.ext_of_counit rfl (heq_of_eq ?_)
  rw [OplaxDoubleFunctor.mapConjoint_counit, mapConjoint_counit, toOplax_mapUnit]
  -- `F.toOplax.mapCell` and `F.toOplax.map` are definitionally `F.mapCell` and `F.map`.
  rfl

/-- `F.mapGlobular` carries canonical comparisons between conjoints to canonical comparisons. -/
theorem mapGlobular_uniqueUpToIso_conjoint (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    (G₁ G₂ : Conjoint f) :
    F.mapGlobular (G₁.uniqueUpToIso G₂).hom =
      ((F.mapConjoint G₁).uniqueUpToIso (F.mapConjoint G₂)).hom := by
  -- `F.toLax.mapGlobular`, `F.toLax.mapLoose`, and `F.toLax.mapConjoint` match `F`'s
  -- definitionally.
  exact F.toLax.mapGlobular_uniqueUpToIso_conjoint G₁ G₂

@[simp]
theorem mapConjoint_cast (F : PseudoDoubleFunctor D E) {a b : D} {f g : a ⟶ b}
    (G : Conjoint f) (h : f = g) :
    F.mapConjoint (G.cast h) = (F.mapConjoint G).cast (congrArg F.map h) := by
  subst h; simp

@[simp]
theorem id_mapConjoint {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (id D).mapConjoint G = G := by
  have h : (id D).toLax.mapConjoint G = (LaxDoubleFunctor.id D).mapConjoint G := by
    refine Conjoint.ext_of_unit rfl (heq_of_eq ?_)
    simp [LaxDoubleFunctor.mapConjoint_unit]
    -- `(id D).toLax.mapCell` and `(LaxDoubleFunctor.id D).mapCell` both reduce to `id`.
    rfl
  exact (toLax_mapConjoint (id D) G).symm.trans (h.trans (LaxDoubleFunctor.id_mapConjoint G))

@[simp]
theorem comp_mapConjoint (F : PseudoDoubleFunctor D E) (G : PseudoDoubleFunctor E K)
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    (F.comp G).mapConjoint C = G.mapConjoint (F.mapConjoint C) := by
  have h : (F.comp G).toLax.mapConjoint C = (F.toLax.comp G.toLax).mapConjoint C := by
    refine Conjoint.ext_of_unit rfl (heq_of_eq ?_)
    dsimp only [LaxDoubleFunctor.mapConjoint, toLax, comp, LaxDoubleFunctor.comp,
      PrelaxDoubleFunctor.comp, Functor.comp]
    simp only [CellIso.trans_hom, PrelaxDoubleFunctor.mapGlobularIso_hom, Globular.comp_def]
  exact (toLax_mapConjoint (F.comp G) C).symm.trans
    (h.trans (LaxDoubleFunctor.comp_mapConjoint F.toLax G.toLax C))

end PseudoDoubleFunctor

end TauCeti
