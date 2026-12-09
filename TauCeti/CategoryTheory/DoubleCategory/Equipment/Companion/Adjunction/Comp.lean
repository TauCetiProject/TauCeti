/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Adjunction.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Comp
import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Functoriality and compatibility of the companion–conjoint adjunction

This module establishes compatibility of the companion–conjoint adjunction
`TauCeti.Companion.adjunction` with identities, frame transports, composites, and tight
isomorphisms (yielding an adjoint equivalence in `LooseBicat D`).

## Main declarations

* `TauCeti.Companion.adjunction_id`: the adjunction of `Companion.id a` and `Conjoint.id a` is
  the identity adjunction on `⟨a⟩`.
* `TauCeti.Companion.adjunction_comp`: the adjunction of composite companions and conjoints
  equals the composite of the individual adjunctions.
* `TauCeti.Companion.equivalenceOfIso`: the adjoint equivalence `⟨a⟩ ≌ ⟨b⟩` in `LooseBicat D`
  induced by companions of `e.hom` and `e.inv` for a tight isomorphism `e : a ≅ b`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Proposition 5.3 and §4 (companions of isomorphisms).
* Constructed using Mathlib's `CategoryTheory.Bicategory.Adjunction`.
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

/-! ### Compatibility with identities, composites, casts, and tight isomorphisms -/

namespace Companion

/-- The companion–conjoint adjunction of `𝟙 a` is the identity adjunction on `⟨a⟩`. -/
@[simp]
theorem adjunction_id (a : D) :
    (Companion.id a).adjunction (Conjoint.id a) =
      Bicategory.Adjunction.id (B := LooseBicat D) ⟨a⟩ := by
  ext <;> · dsimp only [Bicategory.Adjunction.id]; simp; rfl

/-- The companion–conjoint adjunction is invariant under frame equality casts. -/
@[simp]
theorem adjunction_cast {a b : D} {f g : a ⟶ b}
    (F : Companion f) (G : Conjoint f) (h : f = g) :
    (F.cast h).adjunction (G.cast h) = F.adjunction G := by
  subst h
  ext <;> simp

private theorem adjunction_comp_unit_past {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F : Companion f) (F' : Companion g) (G : Conjoint f) (G' : Conjoint g) :
    hcomp (F.comp F').unit (G.comp G').unit =
      vcomp (hcomp F.unit G.unit)
        (vcomp (hcomp (rightUnitorInv F.loose) (cellId G.loose))
          (vcomp (hcomp (cellId (F.loose ⊙ looseId b)) (leftUnitorInv G.loose))
            (vcomp (associator F.loose (looseId b) (looseId b ⊙ G.loose))
              (vcomp (hcomp (cellId F.loose)
                  (vcomp (associatorInv (looseId b) (looseId b) G.loose)
                    (vcomp (hcomp (hcomp F'.unit G'.unit) (cellId G.loose))
                      (associator F'.loose G'.loose G.loose)
                      (Category.id_comp _) (Category.id_comp _))
                    (Category.id_comp _) (Category.id_comp _)))
                (associatorInv F.loose F'.loose (G'.loose ⊙ G.loose))
                (Category.id_comp _) (Category.id_comp _))
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  -- Interchange separates the inner `(F', G')` unit from `(F, G)`, then associators rebracket.
  simp only [comp_loose, comp_unit, Conjoint.comp_loose, Conjoint.comp_unit]
  rw [PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := rfl)
      (hh := Category.id_comp _),
    PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := Category.comp_id f)
      (hh := Category.comp_id _),
    hcomp_hcomp_eq_associator_vcomp (cellId F.loose) F'.unit (hcomp G'.unit (cellId G.loose)),
    hcomp_hcomp_eq_associatorInv_vcomp F'.unit G'.unit (cellId G.loose),
    Globular.hcomp_eq_whiskerRight_comp_whiskerLeft
      (α := rightUnitorInv F.loose) (β := leftUnitorInv G.loose)]
  simp only [Globular.comp_def, Globular.whiskerLeft_def, Globular.whiskerRight_def,
    vcomp_globular_vcomp]

private theorem adjunction_comp_unit {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F : Companion f) (F' : Companion g) (G : Conjoint f) (G' : Conjoint g) :
    ((F.comp F').adjunction (G.comp G')).unit =
      ((F.adjunction G).comp (F'.adjunction G')).unit := by
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩; let c' : LooseBicat D := ⟨c⟩
  let f₁ : a' ⟶ b' := F.loose; let f₂ : b' ⟶ c' := F'.loose
  let g₁ : b' ⟶ a' := G.loose; let g₂ : c' ⟶ b' := G'.loose
  let u₁ : 𝟙 a' ≫ 𝟙 a' ⟶ f₁ ≫ g₁ := hcomp F.unit G.unit
  let u₂ : 𝟙 b' ≫ 𝟙 b' ⟶ f₂ ≫ g₂ := hcomp F'.unit G'.unit
  have hpast :
      (hcomp (F.comp F').unit (G.comp G').unit : 𝟙 a' ≫ 𝟙 a' ⟶ (f₁ ≫ f₂) ≫ (g₂ ≫ g₁)) =
        u₁ ≫ ((ρ_ f₁).inv ▷ g₁ ≫ (f₁ ≫ 𝟙 b') ◁ (λ_ g₁).inv) ≫
          ((α_ f₁ (𝟙 b') (𝟙 b' ≫ g₁)).hom ≫
            f₁ ◁ ((α_ (𝟙 b') (𝟙 b') g₁).inv ≫ u₂ ▷ g₁ ≫ (α_ f₂ g₂ g₁).hom) ≫
            (α_ f₁ f₂ (g₂ ≫ g₁)).inv) := by
    simp only [u₁, u₂, LooseBicat.hom_comp_def, LooseBicat.leftUnitor_inv,
      LooseBicat.rightUnitor_inv, LooseBicat.associator_hom, LooseBicat.associator_inv,
      LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def, Globular.whiskerLeft_def,
      Globular.whiskerRight_def, vcomp_globular_vcomp]
    exact adjunction_comp_unit_past F F' G G'
  have hrhs :
      ((F.adjunction G).comp (F'.adjunction G')).unit =
        ((ρ_ (𝟙 a')).inv ≫ u₁) ≫ (ρ_ f₁).inv ▷ g₁ ≫ (f₁ ◁ ((ρ_ (𝟙 b')).inv ≫ u₂)) ▷ g₁ ≫
          (α_ f₁ f₂ g₂).inv ▷ g₁ ≫ (α_ (f₁ ≫ f₂) g₂ g₁).hom := by
    dsimp only [Bicategory.Adjunction.comp]
    rw [Bicategory.Adjunction.compUnit_eq, adjunction_unit_eq_comp F G,
      adjunction_unit_eq_comp F' G']
  have hbicat :
      (ρ_ (𝟙 a')).inv ≫
          (u₁ ≫ ((ρ_ f₁).inv ▷ g₁ ≫ (f₁ ≫ 𝟙 b') ◁ (λ_ g₁).inv) ≫
            ((α_ f₁ (𝟙 b') (𝟙 b' ≫ g₁)).hom ≫
              f₁ ◁ ((α_ (𝟙 b') (𝟙 b') g₁).inv ≫ u₂ ▷ g₁ ≫ (α_ f₂ g₂ g₁).hom) ≫
              (α_ f₁ f₂ (g₂ ≫ g₁)).inv)) =
        ((ρ_ (𝟙 a')).inv ≫ u₁) ≫ (ρ_ f₁).inv ▷ g₁ ≫ (f₁ ◁ ((ρ_ (𝟙 b')).inv ≫ u₂)) ▷ g₁ ≫
          (α_ f₁ f₂ g₂).inv ▷ g₁ ≫ (α_ (f₁ ≫ f₂) g₂ g₁).hom := by
    bicategory
  rw [hrhs]
  refine (adjunction_unit_eq_comp (F.comp F') (G.comp G')).trans ?_
  -- Identify `(F.comp F').loose` and `(G.comp G').loose` with `f₁ ≫ f₂` and `g₂ ≫ g₁`.
  exact (congrArg ((ρ_ (𝟙 a')).inv ≫ ·) hpast).trans hbicat

private theorem adjunction_comp_counit_past {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F : Companion f) (F' : Companion g) (G : Conjoint f) (G' : Conjoint g) :
    hcomp (G.comp G').counit (F.comp F').counit =
      vcomp (associator G'.loose G.loose (F.loose ⊙ F'.loose))
        (vcomp (hcomp (cellId G'.loose)
            (vcomp (associatorInv G.loose F.loose F'.loose)
              (vcomp (hcomp (hcomp G.counit F.counit) (cellId F'.loose))
                (associator (looseId b) (looseId b) F'.loose)
                (Category.id_comp _) (Category.id_comp _))
              (Category.id_comp _) (Category.id_comp _)))
          (vcomp (associatorInv G'.loose (looseId b) (looseId b ⊙ F'.loose))
            (vcomp (hcomp (rightUnitor G'.loose) (cellId (looseId b ⊙ F'.loose)))
              (vcomp (hcomp (cellId G'.loose) (leftUnitor F'.loose))
                (hcomp G'.counit F'.counit) (Category.id_comp _) (Category.id_comp _))
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  -- Interchange exposes the inner `(G, F)` counit, then associators rebracket for `bicategory`.
  simp only [comp_loose, comp_counit, Conjoint.comp_loose, Conjoint.comp_counit]
  rw [PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := rfl)
      (hh := Category.comp_id _),
    PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := Category.comp_id f)
      (hh := Category.comp_id _),
    hcomp_hcomp_eq_associator_vcomp (cellId G'.loose) G.counit (hcomp F.counit (cellId F'.loose)),
    hcomp_hcomp_eq_associatorInv_vcomp G.counit F.counit (cellId F'.loose),
    Globular.hcomp_eq_whiskerRight_comp_whiskerLeft
      (α := rightUnitor G'.loose) (β := leftUnitor F'.loose)]
  simp only [Globular.comp_def, Globular.whiskerLeft_def, Globular.whiskerRight_def,
    vcomp_globular_vcomp]

private theorem adjunction_comp_counit {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F : Companion f) (F' : Companion g) (G : Conjoint f) (G' : Conjoint g) :
    ((F.comp F').adjunction (G.comp G')).counit =
      ((F.adjunction G).comp (F'.adjunction G')).counit := by
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩; let c' : LooseBicat D := ⟨c⟩
  let f₁ : a' ⟶ b' := F.loose; let f₂ : b' ⟶ c' := F'.loose
  let g₁ : b' ⟶ a' := G.loose; let g₂ : c' ⟶ b' := G'.loose
  let c₁ : g₁ ≫ f₁ ⟶ 𝟙 b' ≫ 𝟙 b' := hcomp G.counit F.counit
  let c₂ : g₂ ≫ f₂ ⟶ 𝟙 c' ≫ 𝟙 c' := hcomp G'.counit F'.counit
  have hpast :
      (hcomp (G.comp G').counit (F.comp F').counit : (g₂ ≫ g₁) ≫ (f₁ ≫ f₂) ⟶ 𝟙 c' ≫ 𝟙 c') =
        ((α_ g₂ g₁ (f₁ ≫ f₂)).hom ≫
          g₂ ◁ ((α_ g₁ f₁ f₂).inv ≫ c₁ ▷ f₂ ≫ (α_ (𝟙 b') (𝟙 b') f₂).hom) ≫
          (α_ g₂ (𝟙 b') (𝟙 b' ≫ f₂)).inv) ≫
        ((ρ_ g₂).hom ▷ (𝟙 b' ≫ f₂) ≫ g₂ ◁ (λ_ f₂).hom) ≫ c₂ := by
    simp only [c₁, c₂, LooseBicat.hom_comp_def, LooseBicat.leftUnitor_hom,
      LooseBicat.rightUnitor_hom, LooseBicat.associator_hom, LooseBicat.associator_inv,
      LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def, Globular.whiskerLeft_def,
      Globular.whiskerRight_def, vcomp_globular_vcomp]
    exact adjunction_comp_counit_past F F' G G'
  have hrhs :
      ((F.adjunction G).comp (F'.adjunction G')).counit =
        (α_ (g₂ ≫ g₁) f₁ f₂).inv ≫ (α_ g₂ g₁ f₁).hom ▷ f₂ ≫
          (g₂ ◁ (c₁ ≫ (ρ_ (𝟙 b')).hom)) ▷ f₂ ≫ (ρ_ g₂).hom ▷ f₂ ≫ (c₂ ≫ (ρ_ (𝟙 c')).hom) := by
    dsimp only [Bicategory.Adjunction.comp]
    rw [Bicategory.Adjunction.compCounit_eq, adjunction_counit_eq_comp F G,
      adjunction_counit_eq_comp F' G']
  have hbicat :
      ((((α_ g₂ g₁ (f₁ ≫ f₂)).hom ≫
          g₂ ◁ ((α_ g₁ f₁ f₂).inv ≫ c₁ ▷ f₂ ≫ (α_ (𝟙 b') (𝟙 b') f₂).hom) ≫
          (α_ g₂ (𝟙 b') (𝟙 b' ≫ f₂)).inv) ≫
        ((ρ_ g₂).hom ▷ (𝟙 b' ≫ f₂) ≫ g₂ ◁ (λ_ f₂).hom) ≫ c₂) ≫ (ρ_ (𝟙 c')).hom :
        (g₂ ≫ g₁) ≫ (f₁ ≫ f₂) ⟶ 𝟙 c') =
        (α_ (g₂ ≫ g₁) f₁ f₂).inv ≫ (α_ g₂ g₁ f₁).hom ▷ f₂ ≫
          (g₂ ◁ (c₁ ≫ (ρ_ (𝟙 b')).hom)) ▷ f₂ ≫ (ρ_ g₂).hom ▷ f₂ ≫ (c₂ ≫ (ρ_ (𝟙 c')).hom) := by
    bicategory
  rw [hrhs]
  refine (adjunction_counit_eq_comp (F.comp F') (G.comp G')).trans ?_
  -- Identify `(F.comp F').loose` and `(G.comp G').loose` with `f₁ ≫ f₂` and `g₂ ≫ g₁`.
  exact (congrArg (· ≫ (ρ_ (𝟙 c')).hom) hpast).trans hbicat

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
  -- Precompose with `F.unit` to apply `F.unit_vcomp_counit_assoc`, then use companion uniqueness.
  refine F.eq_uniqueUpToIso_hom_of_unit F _ ?_ |>.trans
    (by simp [Companion.uniqueUpToIso_self, CellIso.refl_hom])
  rw [← PseudoDoubleCategory.vcomp_assoc (hf₁₂ := Category.id_comp _) (hg₁₂ := e.hom_inv_id)
      (hf₂₃ := Category.id_comp _) (hg₂₃ := e.inv_hom_id),
    F.unit_vcomp_counit_assoc, PseudoDoubleCategory.unitCell_comp e.hom e.inv e.hom_inv_id,
    PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.id_vcomp]

private theorem counit_vcomp_unit_inv_companion {a b : D} (e : a ≅ b) (F : Companion e.hom) :
    vcomp F.counit (vcomp (unitCell e.inv) F.unit (Category.comp_id e.inv) e.inv_hom_id)
        e.hom_inv_id (Category.comp_id _) = cellId F.loose := by
  -- Reassociate `(F.counit ≫ unitCell e.inv) ≫ F.unit` to reuse `counit_inv_vcomp_unit_companion`.
  rw [← PseudoDoubleCategory.vcomp_assoc (hf₁₂ := e.hom_inv_id) (hg₁₂ := Category.id_comp e.inv)
      (hf₂₃ := Category.comp_id e.inv) (hg₂₃ := e.inv_hom_id)]
  exact counit_inv_vcomp_unit_companion e F

private theorem equivOfIso_unit_hom_inv_id {a b : D} (e : a ≅ b)
    (F : Companion e.hom) (H : Companion e.inv) :
    vcomp (F.adjunction (H.toConjointInv e.symm)).unit
        (H.adjunction (F.toConjointInv e)).counit
        (Category.id_comp _) (Category.id_comp _) = cellId (looseId a) := by
  -- Interchange cancels `F.unit` against `F.counit` and `H.unit` against `H.counit`.
  simp only [adjunction_unit, adjunction_counit, toConjointInv_loose, toConjointInv_unit,
    toConjointInv_counit, Iso.symm_inv]
  rw [globular_vcomp_vcomp (rightUnitorInv (looseId a)) (hcomp F.unit _) _,
    ← vcomp_vcomp_globular (hcomp F.unit _) _ (rightUnitor (looseId a)),
    ← PseudoDoubleCategory.interchange F.unit _ _ _
      (Category.comp_id _) e.hom_inv_id (Category.comp_id _),
    F.unit_vcomp_counit_assoc,
    PseudoDoubleCategory.vcomp_assoc (unitCell e.hom) H.unit H.counit
      (Category.comp_id _) e.hom_inv_id (Category.id_comp _) (Category.comp_id _),
    H.unit_vcomp_counit,
    PseudoDoubleCategory.unitCell_comp e.hom e.inv e.hom_inv_id,
    PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.hcomp_cellId,
    PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.rightUnitorInv_vcomp]

private theorem equivOfIso_unit_inv_hom_id {a b : D} (e : a ≅ b)
    (F : Companion e.hom) (H : Companion e.inv) :
    vcomp (H.adjunction (F.toConjointInv e)).counit
        (F.adjunction (H.toConjointInv e.symm)).unit
        (Category.id_comp _) (Category.id_comp _) = cellId (F.loose ⊙ H.loose) := by
  -- Cancel the middle `rightUnitor`/`rightUnitorInv`, then cancel by interchange.
  simp only [adjunction_unit, adjunction_counit, toConjointInv_loose, toConjointInv_unit,
    toConjointInv_counit]
  rw [globular_vcomp_vcomp (hcomp _ _) (rightUnitor (looseId a)) _,
    ← vcomp_vcomp_globular (rightUnitor (looseId a)) (rightUnitorInv (looseId a))
      (hcomp F.unit _),
    PseudoDoubleCategory.rightUnitor_vcomp_inv, PseudoDoubleCategory.id_vcomp,
    ← PseudoDoubleCategory.interchange _ F.unit _ _
      (Category.id_comp _) e.inv_hom_id (Category.id_comp _),
    counit_inv_vcomp_unit_companion e F, counit_vcomp_unit_inv_companion e.symm H,
    PseudoDoubleCategory.hcomp_cellId]

/-- Companions `F` of `e.hom` and `H` of `e.inv` for a tight isomorphism `e : a ≅ b` induce an
adjoint equivalence `⟨a⟩ ≌ ⟨b⟩` in `LooseBicat D`. -/
-- Body exposed so consumers can compute `hom`/`inv` in the types of `unit`, `counit`, and `adj`.
@[expose] def equivalenceOfIso {a b : D} {e : a ≅ b}
    (F : Companion e.hom) (H : Companion e.inv) :
    Bicategory.Equivalence (B := LooseBicat D) ⟨a⟩ ⟨b⟩ where
  hom := F.loose
  inv := H.loose
  unit :=
    { hom := (F.adjunction (H.toConjointInv e.symm)).unit
      inv := (H.adjunction (F.toConjointInv e)).counit
      hom_inv_id := by
        exact (LooseBicat.hom_comp_def _ _).trans
          ((equivOfIso_unit_hom_inv_id e F H).trans (LooseBicat.hom_id_def _).symm)
      inv_hom_id := by
        exact (LooseBicat.hom_comp_def _ _).trans
          ((equivOfIso_unit_inv_hom_id e F H).trans (LooseBicat.hom_id_def _).symm) }
  counit :=
    { hom := (F.adjunction (H.toConjointInv e.symm)).counit
      inv := (H.adjunction (F.toConjointInv e)).unit
      hom_inv_id := by
        exact (LooseBicat.hom_comp_def _ _).trans
          ((equivOfIso_unit_inv_hom_id e.symm H F).trans (LooseBicat.hom_id_def _).symm)
      inv_hom_id := by
        exact (LooseBicat.hom_comp_def _ _).trans
          ((equivOfIso_unit_hom_inv_id e.symm H F).trans (LooseBicat.hom_id_def _).symm) }
  left_triangle := Iso.ext (F.adjunction (H.toConjointInv e.symm)).left_triangle

@[simp]
theorem equivalenceOfIso_hom {a b : D} {e : a ≅ b}
    (F : Companion e.hom) (H : Companion e.inv) :
    (F.equivalenceOfIso H).hom = F.loose := rfl

@[simp]
theorem equivalenceOfIso_inv {a b : D} {e : a ≅ b}
    (F : Companion e.hom) (H : Companion e.inv) :
    (F.equivalenceOfIso H).inv = H.loose := rfl

@[simp]
theorem equivalenceOfIso_unit_hom {a b : D} {e : a ≅ b}
    (F : Companion e.hom) (H : Companion e.inv) :
    (F.equivalenceOfIso H).unit.hom = (F.adjunction (H.toConjointInv e.symm)).unit := rfl

@[simp]
theorem equivalenceOfIso_unit_inv {a b : D} {e : a ≅ b}
    (F : Companion e.hom) (H : Companion e.inv) :
    (F.equivalenceOfIso H).unit.inv = (H.adjunction (F.toConjointInv e)).counit := rfl

@[simp]
theorem equivalenceOfIso_counit_hom {a b : D} {e : a ≅ b}
    (F : Companion e.hom) (H : Companion e.inv) :
    (F.equivalenceOfIso H).counit.hom = (F.adjunction (H.toConjointInv e.symm)).counit := rfl

@[simp]
theorem equivalenceOfIso_counit_inv {a b : D} {e : a ≅ b}
    (F : Companion e.hom) (H : Companion e.inv) :
    (F.equivalenceOfIso H).counit.inv = (H.adjunction (F.toConjointInv e)).unit := rfl

/-- The underlying adjunction of `F.equivalenceOfIso H` is
`F.adjunction (H.toConjointInv e.symm)`. -/
@[simp]
theorem equivalenceOfIso_adj {a b : D} {e : a ≅ b}
    (F : Companion e.hom) (H : Companion e.inv) :
    (F.equivalenceOfIso H).adj = F.adjunction (H.toConjointInv e.symm) := by
  ext <;> rfl

end Companion

end

end TauCeti
