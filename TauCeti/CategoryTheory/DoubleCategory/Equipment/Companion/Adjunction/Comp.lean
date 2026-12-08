/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Adjunction.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Comp
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Postcomp
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Precomp
import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Functoriality and compatibility of the companion–conjoint adjunction

This module establishes compatibility of the companion–conjoint adjunction
`TauCeti.Companion.adjunction` with identities, frame transports, composites, and tight
isomorphisms (yielding an adjoint equivalence in `LooseBicat D`), together with the induced
postcomposition and precomposition adjunctions on globular hom-categories.

## Main declarations

* `TauCeti.Companion.adjunction_id`: the adjunction of `Companion.id a` and `Conjoint.id a` is
  the identity adjunction on `⟨a⟩`.
* `TauCeti.Companion.adjunction_comp`: the adjunction of composite companions and conjoints
  equals the composite of the individual adjunctions.
* `TauCeti.Companion.equivalenceOfIso`: the adjoint equivalence `⟨a⟩ ≌ ⟨b⟩` in `LooseBicat D`
  induced by a companion and a conjoint of a tight isomorphism `e : a ≅ b`.
* `TauCeti.Companion.postcompAdj` and `TauCeti.Companion.precompAdj`: the induced functor
  adjunctions `(− ⊙ f_!) ⊣ (− ⊙ f^*)` and `(f^* ⊙ −) ⊣ (f_! ⊙ −)` on globular hom-categories.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Proposition 5.3 and §4 (companions of isomorphisms).
* Constructed using Mathlib's `CategoryTheory.Bicategory.Adjunction` and Tau Ceti's
  `Bicategory.Adjunction.postcomp` and `Bicategory.Adjunction.precomp`.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct CategoryTheory.Bicategory

section

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

attribute [local simp] Globular.comp_def Globular.id_def
  Globular.whiskerLeft_def Globular.whiskerRight_def

/-! ### Bicategorical coherence helpers -/

-- File-local bicategorical coherence identities discharged by `bicategory` and instantiated at
-- `LooseBicat D` in the proofs below.
section Coherence

private theorem bicat_adj_comp_unit {B : Type*} [Bicategory B]
    {a b c : B} {f₁ : a ⟶ b} {f₂ : b ⟶ c} {g₁ : b ⟶ a} {g₂ : c ⟶ b}
    (u₁ : 𝟙 a ≫ 𝟙 a ⟶ f₁ ≫ g₁) (u₂ : 𝟙 b ≫ 𝟙 b ⟶ f₂ ≫ g₂) :
    (ρ_ (𝟙 a)).inv ≫
        (u₁ ≫ ((ρ_ f₁).inv ▷ g₁ ≫ (f₁ ≫ 𝟙 b) ◁ (λ_ g₁).inv)) ≫
        ((α_ f₁ (𝟙 b) (𝟙 b ≫ g₁)).hom ≫
          f₁ ◁ ((α_ (𝟙 b) (𝟙 b) g₁).inv ≫ u₂ ▷ g₁ ≫ (α_ f₂ g₂ g₁).hom) ≫
          (α_ f₁ f₂ (g₂ ≫ g₁)).inv) =
      ((ρ_ (𝟙 a)).inv ≫ u₁) ≫
        (ρ_ f₁).inv ▷ g₁ ≫
        (f₁ ◁ ((ρ_ (𝟙 b)).inv ≫ u₂)) ▷ g₁ ≫
        (α_ f₁ f₂ g₂).inv ▷ g₁ ≫ (α_ (f₁ ≫ f₂) g₂ g₁).hom := by
  bicategory

private theorem bicat_adj_comp_counit {B : Type*} [Bicategory B]
    {a b c : B} {f₁ : a ⟶ b} {f₂ : b ⟶ c} {g₁ : b ⟶ a} {g₂ : c ⟶ b}
    (c₁ : g₁ ≫ f₁ ⟶ 𝟙 b ≫ 𝟙 b) (c₂ : g₂ ≫ f₂ ⟶ 𝟙 c ≫ 𝟙 c) :
    (((α_ g₂ g₁ (f₁ ≫ f₂)).hom ≫
          g₂ ◁ ((α_ g₁ f₁ f₂).inv ≫ c₁ ▷ f₂ ≫ (α_ (𝟙 b) (𝟙 b) f₂).hom) ≫
          (α_ g₂ (𝟙 b) (𝟙 b ≫ f₂)).inv) ≫
        ((ρ_ g₂).hom ▷ (𝟙 b ≫ f₂) ≫ g₂ ◁ (λ_ f₂).hom) ≫ c₂) ≫
      (ρ_ (𝟙 c)).hom =
    (α_ (g₂ ≫ g₁) f₁ f₂).inv ≫
      (α_ g₂ g₁ f₁).hom ▷ f₂ ≫
      (g₂ ◁ (c₁ ≫ (ρ_ (𝟙 b)).hom)) ▷ f₂ ≫
      (ρ_ g₂).hom ▷ f₂ ≫ (c₂ ≫ (ρ_ (𝟙 c)).hom) := by
  bicategory

end Coherence

/-! ### Compatibility with identities, composites, casts, and tight isomorphisms -/

namespace Companion

/-- The companion–conjoint adjunction of `𝟙 a` is the identity adjunction on `⟨a⟩`. -/
@[simp]
theorem adjunction_id (a : D) :
    (Companion.id a).adjunction (Conjoint.id a) =
      Bicategory.Adjunction.id (B := LooseBicat D) ⟨a⟩ := by
  ext <;>
    · dsimp only [Bicategory.Adjunction.id, CategoryStruct.id, Bicategory.toCategoryStruct,
        LooseBicat.categoryStruct]
      simp

/-- The companion–conjoint adjunction is invariant under frame equality casts. -/
@[simp]
theorem adjunction_cast {a b : D} {f g : a ⟶ b}
    (F : Companion f) (G : Conjoint f) (h : f = g) :
    (F.cast h).adjunction (G.cast h) = F.adjunction G := by
  subst h
  ext <;> simp

private theorem adjunction_comp_unit {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F : Companion f) (F' : Companion g) (G : Conjoint f) (G' : Conjoint g) :
    ((F.comp F').adjunction (G.comp G')).unit =
      ((F.adjunction G).comp (F'.adjunction G')).unit := by
  dsimp only [Bicategory.Adjunction.comp]
  simp only [adjunction_unit, comp_loose, comp_unit, Conjoint.comp_loose, Conjoint.comp_unit,
    Bicategory.Adjunction.compUnit_eq]
  rw [PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := rfl)
      (hh := Category.id_comp _),
    PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := Category.comp_id f)
      (hh := Category.comp_id _),
    hcomp_hcomp_eq_associator_vcomp (cellId F.loose) F'.unit (hcomp G'.unit (cellId G.loose)),
    hcomp_hcomp_eq_associatorInv_vcomp F'.unit G'.unit (cellId G.loose),
    Globular.hcomp_eq_whiskerRight_comp_whiskerLeft
      (α := rightUnitorInv F.loose) (β := leftUnitorInv G.loose)]
  have hbicat := bicat_adj_comp_unit
    (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩)
    (f₁ := F.loose) (f₂ := F'.loose) (g₁ := G.loose) (g₂ := G'.loose)
    (hcomp F.unit G.unit) (hcomp F'.unit G'.unit)
  dsimp only [CategoryStruct.id, CategoryStruct.comp, Bicategory.toCategoryStruct,
    LooseBicat.categoryStruct] at hbicat ⊢
  simp only [LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_inv,
    LooseBicat.associator_hom, LooseBicat.associator_inv,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.comp_def, Globular.whiskerLeft_def, Globular.whiskerRight_def,
    vcomp_globular_vcomp] at hbicat ⊢
  exact hbicat

private theorem adjunction_comp_counit {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F : Companion f) (F' : Companion g) (G : Conjoint f) (G' : Conjoint g) :
    ((F.comp F').adjunction (G.comp G')).counit =
      ((F.adjunction G).comp (F'.adjunction G')).counit := by
  dsimp only [Bicategory.Adjunction.comp]
  simp only [adjunction_counit, comp_loose, comp_counit, Conjoint.comp_loose, Conjoint.comp_counit,
    Bicategory.Adjunction.compCounit_eq]
  rw [PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := rfl)
      (hh := Category.comp_id _),
    PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := Category.comp_id f)
      (hh := Category.comp_id _),
    hcomp_hcomp_eq_associator_vcomp (cellId G'.loose) G.counit (hcomp F.counit (cellId F'.loose)),
    hcomp_hcomp_eq_associatorInv_vcomp G.counit F.counit (cellId F'.loose),
    Globular.hcomp_eq_whiskerRight_comp_whiskerLeft
      (α := rightUnitor G'.loose) (β := leftUnitor F'.loose)]
  have hbicat := bicat_adj_comp_counit
    (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩)
    (f₁ := F.loose) (f₂ := F'.loose) (g₁ := G.loose) (g₂ := G'.loose)
    (hcomp G.counit F.counit) (hcomp G'.counit F'.counit)
  dsimp only [CategoryStruct.id, CategoryStruct.comp, Bicategory.toCategoryStruct,
    LooseBicat.categoryStruct] at hbicat ⊢
  simp only [LooseBicat.leftUnitor_hom, LooseBicat.rightUnitor_hom,
    LooseBicat.associator_hom, LooseBicat.associator_inv,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.comp_def, Globular.whiskerLeft_def, Globular.whiskerRight_def,
    vcomp_globular_vcomp] at hbicat ⊢
  exact hbicat

/-- The adjunction of composite companions and conjoints is the composite adjunction. -/
@[simp]
theorem adjunction_comp {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F : Companion f) (F' : Companion g) (G : Conjoint f) (G' : Conjoint g) :
    (F.comp F').adjunction (G.comp G') = (F.adjunction G).comp (F'.adjunction G') := by
  ext
  · exact adjunction_comp_unit F F' G G'
  · exact adjunction_comp_counit F F' G G'

private theorem counit_inv_vcomp_unit_companion {a b : D} (e : a ≅ b) (F : Companion e.hom) :
    vcomp (vcomp F.counit (unitCell e.inv) e.hom_inv_id (Category.id_comp e.inv)) F.unit
        (Category.id_comp _) e.inv_hom_id = cellId F.loose := by
  refine F.eq_uniqueUpToIso_hom_of_unit F _ ?_ |>.trans
    (by simp [Companion.uniqueUpToIso_self, CellIso.refl_hom])
  rw [← PseudoDoubleCategory.vcomp_assoc F.unit
      (vcomp F.counit (unitCell e.inv) e.hom_inv_id (Category.id_comp e.inv)) F.unit
      (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 a) (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b) (f₁₂₃ := 𝟙 a) (g₁₂₃ := e.hom),
    ← PseudoDoubleCategory.vcomp_assoc F.unit F.counit (unitCell e.inv)
      (f₁₂ := e.hom) (g₁₂ := e.hom) (f₂₃ := 𝟙 a) (g₂₃ := e.inv) (f₁₂₃ := 𝟙 a) (g₁₂₃ := 𝟙 a),
    F.unit_vcomp_counit, PseudoDoubleCategory.unitCell_comp e.hom e.inv e.hom_inv_id,
    PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.id_vcomp]

private theorem counit_vcomp_unit_inv_companion {a b : D} (e : a ≅ b) (F : Companion e.hom) :
    vcomp F.counit (vcomp (unitCell e.inv) F.unit (Category.comp_id e.inv) e.inv_hom_id)
        e.hom_inv_id (Category.comp_id _) = cellId F.loose := by
  rw [← PseudoDoubleCategory.vcomp_assoc F.counit (unitCell e.inv) F.unit
    (f₁₂ := 𝟙 a) (g₁₂ := e.inv) (f₂₃ := e.inv) (g₂₃ := 𝟙 b) (f₁₂₃ := 𝟙 a) (g₁₂₃ := 𝟙 b)]
  exact counit_inv_vcomp_unit_companion e F

private theorem counit_inv_vcomp_unit_conjoint {a b : D} (e : a ≅ b) (G : Conjoint e.hom) :
    vcomp (vcomp G.counit (unitCell e.inv) (Category.id_comp e.inv) e.hom_inv_id) G.unit
        e.inv_hom_id (Category.id_comp _) = cellId G.loose := by
  refine G.eq_uniqueUpToIso_hom_of_unit G _ ?_ |>.trans
    (by simp [Conjoint.uniqueUpToIso_self, CellIso.refl_hom])
  rw [← PseudoDoubleCategory.vcomp_assoc G.unit
      (vcomp G.counit (unitCell e.inv) (Category.id_comp e.inv) e.hom_inv_id) G.unit
      (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 a) (f₂₃ := 𝟙 b) (g₂₃ := 𝟙 a) (f₁₂₃ := e.hom) (g₁₂₃ := 𝟙 a),
    ← PseudoDoubleCategory.vcomp_assoc G.unit G.counit (unitCell e.inv)
      (f₁₂ := e.hom) (g₁₂ := e.hom) (f₂₃ := e.inv) (g₂₃ := 𝟙 a) (f₁₂₃ := 𝟙 a) (g₁₂₃ := 𝟙 a),
    G.unit_vcomp_counit, PseudoDoubleCategory.unitCell_comp e.hom e.inv e.hom_inv_id,
    PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.id_vcomp]

private theorem counit_vcomp_unit_inv_conjoint {a b : D} (e : a ≅ b) (G : Conjoint e.hom) :
    vcomp G.counit (vcomp (unitCell e.inv) G.unit e.inv_hom_id (Category.comp_id e.inv))
        (Category.comp_id _) e.hom_inv_id = cellId G.loose := by
  rw [← PseudoDoubleCategory.vcomp_assoc G.counit (unitCell e.inv) G.unit
    (f₁₂ := e.inv) (g₁₂ := 𝟙 a) (f₂₃ := 𝟙 b) (g₂₃ := e.inv) (f₁₂₃ := 𝟙 b) (g₁₂₃ := 𝟙 a)]
  exact counit_inv_vcomp_unit_conjoint e G

private theorem equivOfIso_unit_hom_inv_id {a b : D} (e : a ≅ b)
    (F : Companion e.hom) (G : Conjoint e.hom) :
    vcomp (F.adjunction G).unit ((G.toCompanionInv e).adjunction (F.toConjointInv e)).counit
        (Category.id_comp _) (Category.id_comp _) = cellId (looseId a) := by
  simp only [adjunction_unit, adjunction_counit, Conjoint.toCompanionInv_loose, toConjointInv_loose,
    Conjoint.toCompanionInv_counit, toConjointInv_counit]
  rw [PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (looseId a)) (hcomp F.unit G.unit) _
      (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 a),
    ← PseudoDoubleCategory.vcomp_assoc (hcomp F.unit G.unit) _ (rightUnitor (looseId a))
      (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 a),
    ← PseudoDoubleCategory.interchange F.unit _ G.unit _
      (Category.comp_id _) e.hom_inv_id (Category.comp_id _),
    ← PseudoDoubleCategory.vcomp_assoc F.unit F.counit (unitCell e.inv)
      (f₁₂ := e.hom) (g₁₂ := e.hom) (f₂₃ := 𝟙 a) (g₂₃ := e.inv)
      (f₁₂₃ := 𝟙 a) (g₁₂₃ := 𝟙 a),
    ← PseudoDoubleCategory.vcomp_assoc G.unit G.counit (unitCell e.inv)
      (f₁₂ := e.hom) (g₁₂ := e.hom) (f₂₃ := e.inv) (g₂₃ := 𝟙 a)
      (f₁₂₃ := 𝟙 a) (g₁₂₃ := 𝟙 a),
    F.unit_vcomp_counit, G.unit_vcomp_counit,
    PseudoDoubleCategory.unitCell_comp e.hom e.inv e.hom_inv_id,
    PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.hcomp_cellId,
    PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.rightUnitorInv_vcomp]

private theorem equivOfIso_unit_inv_hom_id {a b : D} (e : a ≅ b)
    (F : Companion e.hom) (G : Conjoint e.hom) :
    vcomp ((G.toCompanionInv e).adjunction (F.toConjointInv e)).counit (F.adjunction G).unit
        (Category.id_comp _) (Category.id_comp _) = cellId (F.loose ⊙ G.loose) := by
  simp only [adjunction_unit, adjunction_counit, Conjoint.toCompanionInv_loose, toConjointInv_loose,
    Conjoint.toCompanionInv_counit, toConjointInv_counit]
  rw [PseudoDoubleCategory.vcomp_assoc (hcomp _ _) (rightUnitor (looseId a)) _
      (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 a),
    ← PseudoDoubleCategory.vcomp_assoc (rightUnitor (looseId a)) (rightUnitorInv (looseId a))
      (hcomp F.unit G.unit) (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 a),
    PseudoDoubleCategory.rightUnitor_vcomp_inv, PseudoDoubleCategory.id_vcomp,
    ← PseudoDoubleCategory.interchange _ F.unit _ G.unit
      (Category.id_comp _) e.inv_hom_id (Category.id_comp _),
    counit_inv_vcomp_unit_companion e F, counit_inv_vcomp_unit_conjoint e G,
    PseudoDoubleCategory.hcomp_cellId]

private theorem equivOfIso_counit_hom_inv_id {a b : D} (e : a ≅ b)
    (F : Companion e.hom) (G : Conjoint e.hom) :
    vcomp (F.adjunction G).counit ((G.toCompanionInv e).adjunction (F.toConjointInv e)).unit
        (Category.id_comp _) (Category.id_comp _) = cellId (G.loose ⊙ F.loose) := by
  simp only [adjunction_unit, adjunction_counit, Conjoint.toCompanionInv_loose, toConjointInv_loose,
    Conjoint.toCompanionInv_unit, toConjointInv_unit]
  rw [PseudoDoubleCategory.vcomp_assoc (hcomp G.counit F.counit) (rightUnitor (looseId b)) _
      (f₂₃ := 𝟙 b) (g₂₃ := 𝟙 b),
    ← PseudoDoubleCategory.vcomp_assoc (rightUnitor (looseId b)) (rightUnitorInv (looseId b))
      (hcomp _ _) (f₁₂ := 𝟙 b) (g₁₂ := 𝟙 b),
    PseudoDoubleCategory.rightUnitor_vcomp_inv, PseudoDoubleCategory.id_vcomp,
    ← PseudoDoubleCategory.interchange G.counit _ F.counit _
      (Category.comp_id _) e.hom_inv_id (Category.comp_id _),
    counit_vcomp_unit_inv_conjoint e G, counit_vcomp_unit_inv_companion e F,
    PseudoDoubleCategory.hcomp_cellId]

private theorem equivOfIso_counit_inv_hom_id {a b : D} (e : a ≅ b)
    (F : Companion e.hom) (G : Conjoint e.hom) :
    vcomp ((G.toCompanionInv e).adjunction (F.toConjointInv e)).unit (F.adjunction G).counit
        (Category.id_comp _) (Category.id_comp _) = cellId (looseId b) := by
  simp only [adjunction_unit, adjunction_counit, Conjoint.toCompanionInv_loose, toConjointInv_loose,
    Conjoint.toCompanionInv_unit, toConjointInv_unit]
  rw [PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (looseId b)) (hcomp _ _) _
      (f₂₃ := 𝟙 b) (g₂₃ := 𝟙 b),
    ← PseudoDoubleCategory.vcomp_assoc (hcomp _ _) (hcomp G.counit F.counit)
      (rightUnitor (looseId b)) (f₁₂ := 𝟙 b) (g₁₂ := 𝟙 b),
    ← PseudoDoubleCategory.interchange _ G.counit _ F.counit
      (Category.id_comp _) e.inv_hom_id (Category.id_comp _),
    PseudoDoubleCategory.vcomp_assoc (unitCell e.inv) G.unit G.counit
      (f₂₃ := e.hom) (g₂₃ := e.hom) (f₁₂₃ := 𝟙 b) (g₁₂₃ := 𝟙 b),
    PseudoDoubleCategory.vcomp_assoc (unitCell e.inv) F.unit F.counit
      (f₂₃ := e.hom) (g₂₃ := e.hom) (f₁₂₃ := 𝟙 b) (g₁₂₃ := 𝟙 b),
    G.unit_vcomp_counit, F.unit_vcomp_counit,
    PseudoDoubleCategory.unitCell_comp e.inv e.hom e.inv_hom_id,
    PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.hcomp_cellId,
    PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.rightUnitorInv_vcomp]

/-- A companion `F` and a conjoint `G` of a tight isomorphism `e : a ≅ b` induce an adjoint
equivalence `⟨a⟩ ≌ ⟨b⟩` in `LooseBicat D`. -/
-- Body exposed so consumers can compute `hom`/`inv` in the types of `unit`, `counit`, and `adj`.
@[expose] def equivalenceOfIso {a b : D} (e : a ≅ b) (F : Companion e.hom) (G : Conjoint e.hom) :
    Bicategory.Equivalence (B := LooseBicat D) ⟨a⟩ ⟨b⟩ where
  hom := F.loose
  inv := G.loose
  unit :=
    { hom := (F.adjunction G).unit
      inv := ((G.toCompanionInv e).adjunction (F.toConjointInv e)).counit
      hom_inv_id := by
        exact (LooseBicat.hom_comp_def _ _).trans
          ((equivOfIso_unit_hom_inv_id e F G).trans (LooseBicat.hom_id_def _).symm)
      inv_hom_id := by
        exact (LooseBicat.hom_comp_def _ _).trans
          ((equivOfIso_unit_inv_hom_id e F G).trans (LooseBicat.hom_id_def _).symm) }
  counit :=
    { hom := (F.adjunction G).counit
      inv := ((G.toCompanionInv e).adjunction (F.toConjointInv e)).unit
      hom_inv_id := by
        exact (LooseBicat.hom_comp_def _ _).trans
          ((equivOfIso_counit_hom_inv_id e F G).trans (LooseBicat.hom_id_def _).symm)
      inv_hom_id := by
        exact (LooseBicat.hom_comp_def _ _).trans
          ((equivOfIso_counit_inv_hom_id e F G).trans (LooseBicat.hom_id_def _).symm) }
  left_triangle := Iso.ext (F.adjunction G).left_triangle

@[simp]
theorem equivalenceOfIso_hom {a b : D} (e : a ≅ b) (F : Companion e.hom) (G : Conjoint e.hom) :
    (F.equivalenceOfIso e G).hom = F.loose := rfl

@[simp]
theorem equivalenceOfIso_inv {a b : D} (e : a ≅ b) (F : Companion e.hom) (G : Conjoint e.hom) :
    (F.equivalenceOfIso e G).inv = G.loose := rfl

@[simp]
theorem equivalenceOfIso_unit_hom {a b : D} (e : a ≅ b)
    (F : Companion e.hom) (G : Conjoint e.hom) :
    (F.equivalenceOfIso e G).unit.hom = (F.adjunction G).unit := rfl

@[simp]
theorem equivalenceOfIso_unit_inv {a b : D} (e : a ≅ b)
    (F : Companion e.hom) (G : Conjoint e.hom) :
    (F.equivalenceOfIso e G).unit.inv =
      ((G.toCompanionInv e).adjunction (F.toConjointInv e)).counit := rfl

@[simp]
theorem equivalenceOfIso_counit_hom {a b : D} (e : a ≅ b)
    (F : Companion e.hom) (G : Conjoint e.hom) :
    (F.equivalenceOfIso e G).counit.hom = (F.adjunction G).counit := rfl

@[simp]
theorem equivalenceOfIso_counit_inv {a b : D} (e : a ≅ b)
    (F : Companion e.hom) (G : Conjoint e.hom) :
    (F.equivalenceOfIso e G).counit.inv =
      ((G.toCompanionInv e).adjunction (F.toConjointInv e)).unit := rfl

/-- The underlying adjunction of `F.equivalenceOfIso e G` is `F.adjunction G`. -/
@[simp]
theorem equivalenceOfIso_adj {a b : D} (e : a ≅ b) (F : Companion e.hom) (G : Conjoint e.hom) :
    (F.equivalenceOfIso e G).adj = F.adjunction G := by
  ext <;> rfl

/-! ### Induced postcomposition and precomposition adjunctions -/

/-- Postcomposition with a companion and conjoint of `f : a ⟶ b` gives an adjunction
`(- ⊙ F.loose) ⊣ (- ⊙ G.loose)` on globular hom-categories from `c`. -/
def postcompAdj {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) (c : D) :
    CategoryTheory.Adjunction
      (Bicategory.postcomp (B := LooseBicat D) ⟨c⟩ F.loose)
      (Bicategory.postcomp (B := LooseBicat D) ⟨c⟩ G.loose) :=
  (F.adjunction G).postcomp ⟨c⟩

theorem postcompAdj_def {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) (c : D) :
    F.postcompAdj G c = (F.adjunction G).postcomp ⟨c⟩ := by
  unfold postcompAdj; rfl

@[simp]
theorem postcompAdj_homEquiv {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) (c : D) (p : Loose c a) (q : Loose c b) :
    (F.postcompAdj G c).homEquiv p q = (F.adjunction G).homEquiv₂ := by
  unfold postcompAdj
  exact Bicategory.Adjunction.postcomp_homEquiv (F.adjunction G) ⟨c⟩ p q

@[simp]
theorem postcompAdj_unit_app {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) (c : D) (p : Loose c a) :
    (F.postcompAdj G c).unit.app p =
      (Bicategory.rightUnitor (B := LooseBicat D) (a := ⟨c⟩) (b := ⟨a⟩) p).inv ≫
        p ◁ (F.adjunction G).unit ≫
        (Bicategory.associator (B := LooseBicat D) p F.loose G.loose).inv := by
  unfold postcompAdj
  exact Bicategory.Adjunction.postcomp_unit_app (F.adjunction G) ⟨c⟩ p

@[simp]
theorem postcompAdj_counit_app {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) (c : D) (q : Loose c b) :
    (F.postcompAdj G c).counit.app q =
      (Bicategory.associator (B := LooseBicat D) (a := ⟨c⟩) (b := ⟨b⟩) q G.loose F.loose).hom ≫
        q ◁ (F.adjunction G).counit ≫
        (Bicategory.rightUnitor (B := LooseBicat D) (a := ⟨c⟩) (b := ⟨b⟩) q).hom := by
  unfold postcompAdj
  exact Bicategory.Adjunction.postcomp_counit_app (F.adjunction G) ⟨c⟩ q

/-- Precomposition with a companion and conjoint of `f : a ⟶ b` gives an adjunction
`(G.loose ⊙ -) ⊣ (F.loose ⊙ -)` on globular hom-categories to `c`. -/
def precompAdj {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) (c : D) :
    CategoryTheory.Adjunction
      (Bicategory.precomp (B := LooseBicat D) ⟨c⟩ G.loose)
      (Bicategory.precomp (B := LooseBicat D) ⟨c⟩ F.loose) :=
  (F.adjunction G).precomp ⟨c⟩

theorem precompAdj_def {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) (c : D) :
    F.precompAdj G c = (F.adjunction G).precomp ⟨c⟩ := by
  unfold precompAdj; rfl

@[simp]
theorem precompAdj_homEquiv {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) (c : D) (p : Loose a c) (q : Loose b c) :
    (F.precompAdj G c).homEquiv p q = (F.adjunction G).homEquiv₁.symm := by
  unfold precompAdj
  exact Bicategory.Adjunction.precomp_homEquiv (F.adjunction G) ⟨c⟩ p q

@[simp]
theorem precompAdj_unit_app {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) (c : D) (p : Loose a c) :
    (F.precompAdj G c).unit.app p =
      (Bicategory.leftUnitor (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨c⟩) p).inv ≫
        (F.adjunction G).unit ▷ p ≫
        (Bicategory.associator (B := LooseBicat D) F.loose G.loose p).hom := by
  unfold precompAdj
  exact Bicategory.Adjunction.precomp_unit_app (F.adjunction G) ⟨c⟩ p

@[simp]
theorem precompAdj_counit_app {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) (c : D) (q : Loose b c) :
    (F.precompAdj G c).counit.app q =
      (Bicategory.associator (B := LooseBicat D) (a := ⟨b⟩) (b := ⟨a⟩) G.loose F.loose q).inv ≫
        (F.adjunction G).counit ▷ q ≫
        (Bicategory.leftUnitor (B := LooseBicat D) (a := ⟨b⟩) (b := ⟨c⟩) q).hom := by
  unfold precompAdj
  exact Bicategory.Adjunction.precomp_counit_app (F.adjunction G) ⟨c⟩ q

end Companion

end

end TauCeti
