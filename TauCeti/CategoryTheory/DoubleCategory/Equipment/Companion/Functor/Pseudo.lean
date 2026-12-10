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
`F.toLax` and `F.toOplax` as chosen structures. Moreover, `F.mapUnit` and `F.mapComp` coincide as
globular isomorphisms with the canonical comparisons between the corresponding companions and
conjoints.

## Main declarations

* `TauCeti.PseudoDoubleFunctor.mapCompanion` and `TauCeti.PseudoDoubleFunctor.mapConjoint`:
  preservation of companions and conjoints, agreeing with `F.toLax` and `F.toOplax`, together with
  `loose`, `unit`, `counit`, `cast`, `id`, and `comp` laws.
* `TauCeti.PseudoDoubleFunctor.mapGlobular_uniqueUpToIso_hom_companion` and
  `TauCeti.PseudoDoubleFunctor.mapGlobular_uniqueUpToIso_hom_conjoint`: compatibility of
  `F.mapGlobular` with canonical comparison homs.
* `TauCeti.PseudoDoubleFunctor.mapUnit_eq_uniqueUpToIso_companion`,
  `TauCeti.PseudoDoubleFunctor.mapUnit_eq_uniqueUpToIso_conjoint`,
  `TauCeti.PseudoDoubleFunctor.mapComp_companion_eq_uniqueUpToIso`, and
  `TauCeti.PseudoDoubleFunctor.mapComp_conjoint_eq_uniqueUpToIso`: bundled globular-isomorphism
  identifications of `F.mapUnit` and `F.mapComp` on companions and conjoints.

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

/-- The underlying loose arrow of `F.mapCompanion C` is `F.mapLoose C.loose`. -/
@[simp]
theorem mapCompanion_loose (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).loose = F.mapLoose C.loose := (rfl)

/-- Mapping a companion by `F.toLax` equals mapping it by `F` as chosen structures. -/
@[simp]
theorem toLax_mapCompanion (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b} (C : Companion f) :
    F.toLax.mapCompanion C = F.mapCompanion C :=
  -- `F.mapCompanion C` is defined as `F.toLax.mapCompanion C`.
  (rfl)

/-- The counit of `F.mapCompanion C` is `F.mapCell C.counit` followed by `(F.mapUnit b).inv`. -/
@[simp]
theorem mapCompanion_counit (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).counit =
      vcomp (F.mapCell C.counit) (F.mapUnit b).inv (by simp) (by simp [F.map_id]) :=
  -- `F.toLax.mapCell` and `F.toLax.map` are definitionally `F.mapCell` and `F.map`.
  (LaxDoubleFunctor.mapCompanion_counit F.toLax C).trans (by rw [toLax_mapUnit_inv]; rfl)

/-- The unit of `F.mapCompanion C` is `(F.mapUnit a).hom` followed by `F.mapCell C.unit`. -/
@[simp]
theorem mapCompanion_unit (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.mapCompanion C).unit =
      vcomp (F.mapUnit a).hom (F.mapCell C.unit) (by simp [F.map_id]) (by simp) :=
  -- `F.toLax.mapUnit`, `F.toLax.mapCell`, and `F.toLax.map` are definitionally `F`'s.
  (rfl)

/-- Mapping a companion by `F.toOplax` equals mapping it by `F` as chosen structures. -/
@[simp]
theorem toOplax_mapCompanion (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    (C : Companion f) :
    F.toOplax.mapCompanion C = F.mapCompanion C := by
  refine Companion.ext_of_counit rfl (heq_of_eq ?_)
  rw [OplaxDoubleFunctor.mapCompanion_counit, mapCompanion_counit, toOplax_mapUnit]
  -- `F.toOplax.mapCell` and `F.toOplax.map` are definitionally `F.mapCell` and `F.map`.
  rfl

/-- `F.mapGlobular` carries canonical comparisons between companions to the homs of canonical
comparisons between their images. -/
@[simp]
theorem mapGlobular_uniqueUpToIso_hom_companion (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    (C₁ C₂ : Companion f) :
    F.mapGlobular (C₁.uniqueUpToIso C₂).hom =
      ((F.mapCompanion C₁).uniqueUpToIso (F.mapCompanion C₂)).hom := by
  -- `F.toLax.mapGlobular`, `F.toLax.mapLoose`, and `F.toLax.mapCompanion` match `F`'s
  -- definitionally.
  exact F.toLax.mapGlobular_uniqueUpToIso_hom_companion C₁ C₂

/-- Mapping canonical companion comparisons agrees with the canonical comparison of images. -/
@[simp]
theorem mapGlobularIso_uniqueUpToIso_companion (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    (C₁ C₂ : Companion f) :
    F.mapGlobularIso (C₁.uniqueUpToIso C₂) =
      ((F.mapCompanion C₁).uniqueUpToIso (F.mapCompanion C₂)) := by
  apply CellIso.ext_hom
  rw [PrelaxDoubleFunctor.mapGlobularIso_hom]
  exact F.mapGlobular_uniqueUpToIso_hom_companion C₁ C₂

/-- Mapping a transported companion commutes with `Companion.cast` along `congrArg F.map`. -/
@[simp]
theorem mapCompanion_cast (F : PseudoDoubleFunctor D E) {a b : D} {f g : a ⟶ b}
    (C : Companion f) (h : f = g) :
    F.mapCompanion (C.cast h) = (F.mapCompanion C).cast (congrArg F.map h) :=
  F.toLax.mapCompanion_cast C h

/-- Mapping a companion by the identity pseudo double functor leaves it unchanged. -/
@[simp]
theorem id_mapCompanion {a b : D} {f : a ⟶ b} (C : Companion f) :
    (id D).mapCompanion C = C :=
  (toLax_mapCompanion (id D) C).symm.trans
    ((eq_of_heq (LaxDoubleFunctor.mapCompanion_heq_of_eq (id_toLax (D := D)) C)).trans
      (LaxDoubleFunctor.id_mapCompanion C))

/-- Mapping a companion by a composite pseudo double functor agrees with successive mapping. -/
@[simp]
theorem comp_mapCompanion (F : PseudoDoubleFunctor D E) (G : PseudoDoubleFunctor E K)
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    (F.comp G).mapCompanion C = G.mapCompanion (F.mapCompanion C) :=
  (toLax_mapCompanion (F.comp G) C).symm.trans
    ((eq_of_heq (LaxDoubleFunctor.mapCompanion_heq_of_eq (comp_toLax F G) C)).trans
      (LaxDoubleFunctor.comp_mapCompanion F.toLax G.toLax C))

/-- `F.mapUnit a` equals the canonical comparison isomorphism from `Companion.id (F.obj a)` to
the image of `Companion.id a` transported along `F.map_id a`. -/
theorem mapUnit_eq_uniqueUpToIso_companion (F : PseudoDoubleFunctor D E) (a : D) :
    F.mapUnit a =
      (Companion.id (F.obj a)).uniqueUpToIso
        ((F.mapCompanion (Companion.id a)).cast (F.map_id a)) :=
  CellIso.ext_hom (F.toLax.mapUnit_eq_uniqueUpToIso_hom_companion a)

/-- On companions `C₁` and `C₂`, `F.mapComp C₁.loose C₂.loose` equals the canonical comparison
isomorphism from `(F.mapCompanion C₁).comp (F.mapCompanion C₂)` to the image
`F.mapCompanion (C₁.comp C₂)` transported along `F.map_comp f g`. -/
theorem mapComp_companion_eq_uniqueUpToIso (F : PseudoDoubleFunctor D E) {a b c : D}
    {f : a ⟶ b} {g : b ⟶ c} (C₁ : Companion f) (C₂ : Companion g) :
    F.mapComp C₁.loose C₂.loose =
      ((F.mapCompanion C₁).comp (F.mapCompanion C₂)).uniqueUpToIso
        ((F.mapCompanion (C₁.comp C₂)).cast (F.map_comp f g)) :=
  CellIso.ext_hom (F.toLax.mapComp_companion_eq_uniqueUpToIso_hom C₁ C₂)

/-- A pseudo double functor sends any conjoint of `f : a ⟶ b` to a conjoint of `F.map f`. -/
-- Exposed so consumers can compute `loose`, `unit`, and `counit` types directly.
@[expose] noncomputable def mapConjoint (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    (G : Conjoint f) : Conjoint (F.map f) :=
  F.toLax.mapConjoint G

/-- The underlying loose arrow of `F.mapConjoint G` is `F.mapLoose G.loose`. -/
@[simp]
theorem mapConjoint_loose (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (F.mapConjoint G).loose = F.mapLoose G.loose := (rfl)

/-- Mapping a conjoint by `F.toLax` equals mapping it by `F` as chosen structures. -/
@[simp]
theorem toLax_mapConjoint (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    F.toLax.mapConjoint G = F.mapConjoint G :=
  -- `F.mapConjoint G` is defined as `F.toLax.mapConjoint G`.
  (rfl)

/-- The counit of `F.mapConjoint G` is `F.mapCell G.counit` followed by `(F.mapUnit b).inv`. -/
@[simp]
theorem mapConjoint_counit (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (F.mapConjoint G).counit =
      vcomp (F.mapCell G.counit) (F.mapUnit b).inv (by simp [F.map_id]) (by simp) :=
  -- `F.toLax.mapCell` and `F.toLax.map` are definitionally `F.mapCell` and `F.map`.
  (LaxDoubleFunctor.mapConjoint_counit F.toLax G).trans (by rw [toLax_mapUnit_inv]; rfl)

/-- The unit of `F.mapConjoint G` is `(F.mapUnit a).hom` followed by `F.mapCell G.unit`. -/
@[simp]
theorem mapConjoint_unit (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (F.mapConjoint G).unit =
      vcomp (F.mapUnit a).hom (F.mapCell G.unit) (by simp) (by simp [F.map_id]) :=
  -- `F.toLax.mapUnit`, `F.toLax.mapCell`, and `F.toLax.map` are definitionally `F`'s.
  (rfl)

/-- Mapping a conjoint by `F.toOplax` equals mapping it by `F` as chosen structures. -/
@[simp]
theorem toOplax_mapConjoint (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    F.toOplax.mapConjoint G = F.mapConjoint G := by
  refine Conjoint.ext_of_counit rfl (heq_of_eq ?_)
  rw [OplaxDoubleFunctor.mapConjoint_counit, mapConjoint_counit, toOplax_mapUnit]
  -- `F.toOplax.mapCell` and `F.toOplax.map` are definitionally `F.mapCell` and `F.map`.
  rfl

/-- `F.mapGlobular` carries canonical comparisons between conjoints to the homs of canonical
comparisons between their images. -/
@[simp]
theorem mapGlobular_uniqueUpToIso_hom_conjoint (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    (G₁ G₂ : Conjoint f) :
    F.mapGlobular (G₁.uniqueUpToIso G₂).hom =
      ((F.mapConjoint G₁).uniqueUpToIso (F.mapConjoint G₂)).hom := by
  -- `F.toLax.mapGlobular`, `F.toLax.mapLoose`, and `F.toLax.mapConjoint` match `F`'s
  -- definitionally.
  exact F.toLax.mapGlobular_uniqueUpToIso_hom_conjoint G₁ G₂

/-- Mapping canonical conjoint comparisons agrees with the canonical comparison of images. -/
@[simp]
theorem mapGlobularIso_uniqueUpToIso_conjoint (F : PseudoDoubleFunctor D E) {a b : D} {f : a ⟶ b}
    (G₁ G₂ : Conjoint f) :
    F.mapGlobularIso (G₁.uniqueUpToIso G₂) =
      ((F.mapConjoint G₁).uniqueUpToIso (F.mapConjoint G₂)) := by
  apply CellIso.ext_hom
  rw [PrelaxDoubleFunctor.mapGlobularIso_hom]
  exact F.mapGlobular_uniqueUpToIso_hom_conjoint G₁ G₂

/-- Mapping a transported conjoint commutes with `Conjoint.cast` along `congrArg F.map`. -/
@[simp]
theorem mapConjoint_cast (F : PseudoDoubleFunctor D E) {a b : D} {f g : a ⟶ b}
    (G : Conjoint f) (h : f = g) :
    F.mapConjoint (G.cast h) = (F.mapConjoint G).cast (congrArg F.map h) :=
  F.toLax.mapConjoint_cast G h

/-- Mapping a conjoint by the identity pseudo double functor leaves it unchanged. -/
@[simp]
theorem id_mapConjoint {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (id D).mapConjoint G = G :=
  (toLax_mapConjoint (id D) G).symm.trans
    ((eq_of_heq (LaxDoubleFunctor.mapConjoint_heq_of_eq (id_toLax (D := D)) G)).trans
      (LaxDoubleFunctor.id_mapConjoint G))

/-- Mapping a conjoint by a composite pseudo double functor agrees with successive mapping. -/
@[simp]
theorem comp_mapConjoint (F : PseudoDoubleFunctor D E) (G : PseudoDoubleFunctor E K)
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    (F.comp G).mapConjoint C = G.mapConjoint (F.mapConjoint C) :=
  (toLax_mapConjoint (F.comp G) C).symm.trans
    ((eq_of_heq (LaxDoubleFunctor.mapConjoint_heq_of_eq (comp_toLax F G) C)).trans
      (LaxDoubleFunctor.comp_mapConjoint F.toLax G.toLax C))

/-- `F.mapUnit a` equals the canonical comparison isomorphism from `Conjoint.id (F.obj a)` to
the image of `Conjoint.id a` transported along `F.map_id a`. -/
theorem mapUnit_eq_uniqueUpToIso_conjoint (F : PseudoDoubleFunctor D E) (a : D) :
    F.mapUnit a =
      (Conjoint.id (F.obj a)).uniqueUpToIso
        ((F.mapConjoint (Conjoint.id a)).cast (F.map_id a)) :=
  CellIso.ext_hom (F.toLax.mapUnit_eq_uniqueUpToIso_hom_conjoint a)

/-- On conjoints `G₁` and `G₂`, `F.mapComp G₂.loose G₁.loose` (in contravariant order) equals the
canonical comparison isomorphism from `(F.mapConjoint G₁).comp (F.mapConjoint G₂)` to the image
`F.mapConjoint (G₁.comp G₂)` transported along `F.map_comp f g`. -/
theorem mapComp_conjoint_eq_uniqueUpToIso (F : PseudoDoubleFunctor D E) {a b c : D}
    {f : a ⟶ b} {g : b ⟶ c} (G₁ : Conjoint f) (G₂ : Conjoint g) :
    F.mapComp G₂.loose G₁.loose =
      ((F.mapConjoint G₁).comp (F.mapConjoint G₂)).uniqueUpToIso
        ((F.mapConjoint (G₁.comp G₂)).cast (F.map_comp f g)) :=
  CellIso.ext_hom (F.toLax.mapComp_conjoint_eq_uniqueUpToIso_hom G₁ G₂)

end PseudoDoubleFunctor

end TauCeti
