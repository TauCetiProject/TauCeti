/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
public import TauCeti.AlgebraicTopology.Quasicategory.IdempotentComplete.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.IdempotentComplete.Retract
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Basic

/-!
# Idempotent completeness and closure under retracts

A retract in the homotopy category extends to a coherent splitting. Restricting
it to the walking idempotent lets one split it in an idempotent complete full
subcategory containing its base. The images of both splittings are isomorphic
in the homotopy category.
-/

public section

universe u

open CategoryTheory Idempotents WalkingIdempotent Simplicial

namespace SSet

open HomotopyCategory

namespace WalkingSplitIdempotent

variable {X : SSet.{u}}

/-- The vertex which is the image of a coherent idempotent under a given splitting. -/
abbrev imageVertex (G : nerve Split.{u} ⟶ X) : X _⦋0⦌ :=
  G.app _ (nerveEquiv.symm (splitObj false))

/-- The vertex on which a coherent idempotent acts. -/
abbrev baseVertex (F : nerve WalkingIdempotent.{u} ⟶ X) : X _⦋0⦌ :=
  F.app _ (nerveEquiv.symm pt)

private theorem split_retract {G : nerve Split.{u} ⟶ X}
    {F : nerve WalkingIdempotent.{u} ⟶ X} (h : nerveMap (toKaroubi _) ≫ G = F) :
    ∃ r : Retract (mk (imageVertex G)) (mk (baseVertex F)),
      r.r ≫ r.i = homMk ((nerve.edgeMk idem).map F) := by
  subst F
  let a := splitObj.{u} false
  let b := (toKaroubi WalkingIdempotent.{u}).obj pt
  let i := idemHom a b
  let r := idemHom b a
  have hir := homMk_comp_homMk
    ((nerve.nonempty_compStruct_iff i r (𝟙 a)).2
      ((idemHom_comp r).trans id_splitObj_false.symm)).some
  erw [nerve.edgeMk_id, homMk_id] at hir
  have hri := homMk_comp_homMk
    ((nerve.nonempty_compStruct_iff r i ((toKaroubi _).map idem)).2
      ((idemHom_comp i).trans idemHom_toKaroubi_obj)).some
  let T := mapHomotopyCategory G
  refine ⟨⟨T.map (homMk (nerve.edgeMk i)), T.map (homMk (nerve.edgeMk r)), ?_⟩, ?_⟩
  · exact (T.map_comp _ _).symm.trans ((congrArg T.map hir).trans (T.map_id _))
  · refine (T.map_comp _ _).symm.trans ((congrArg T.map hri).trans ?_)
    refine (mapHomotopyCategory_map_homMk G (nerve.edgeMk ((toKaroubi _).map idem))).trans ?_
    apply congrArg homMk
    apply Edge.ext
    exact congrArg (G.app _) (congrArg Edge.edge
      (nerve.edgeMk_map_nerveMap (toKaroubi WalkingIdempotent.{u}) idem)).symm

private theorem iso_of_retracts {C : Type*} [Category* C] {a b c : C}
    (r : Retract a c) (s : Retract b c) (h : r.r ≫ r.i = s.r ≫ s.i) :
    Nonempty (a ≅ b) := by
  refine ⟨⟨r.i ≫ s.r, s.i ≫ r.r, ?_, ?_⟩⟩
  · rw [Category.assoc, ← Category.assoc s.r, ← h]
    simp
  · rw [Category.assoc, ← Category.assoc r.r, h]
    simp

/-- Two splittings of the same coherent idempotent have equivalent image vertices. -/
theorem nonempty_iso_imageVertex {G H : nerve Split.{u} ⟶ X}
    (h : nerveMap (toKaroubi _) ≫ G = nerveMap (toKaroubi _) ≫ H) :
    Nonempty (mk (imageVertex G) ≅ mk (imageVertex H)) := by
  obtain ⟨r, hr⟩ := split_retract h
  obtain ⟨s, hs⟩ := split_retract (G := H) rfl
  exact iso_of_retracts r s (hr.trans hs.symm)

/-- A coherent splitting exhibits its image vertex as a retract of its base vertex. -/
theorem nonempty_retract_imageVertex (G : nerve Split.{u} ⟶ X) :
    Nonempty (Retract (mk (imageVertex G))
      (mk (baseVertex (nerveMap (toKaroubi _) ≫ G)))) := by
  obtain ⟨r, -⟩ := split_retract (G := G) rfl
  exact ⟨r⟩

variable [Quasicategory X]

/-- Represent a retract in the homotopy category by a coherent splitting with
the prescribed image and base vertices. -/
theorem exists_splitting {x y : X _⦋0⦌} (r : Retract (mk y) (mk x)) :
    ∃ G : nerve Split.{u} ⟶ X, imageVertex G = y ∧
      baseVertex (nerveMap (toKaroubi _) ≫ G) = x := by
  obtain ⟨i, hi⟩ := homMk_surjective r.i
  obtain ⟨p, hp⟩ := homMk_surjective r.r
  obtain ⟨t⟩ := (homMk_comp_homMk_eq_iff i p (Edge.id y)).1
    (by rw [hi, hp, r.retract, homMk_id])
  obtain ⟨G, hG⟩ := t.exists_nerve_karoubi_app_eq
  have he : G.app _ ((nerve Split).δ 2 retractionTriangle) = i.edge := by
    rw [SSet.δ_naturality_apply, hG, t.d₂]
  refine ⟨G, ?_, ?_⟩
  · have h : G.app _ ((nerve Split).δ 1 ((nerve Split).δ 2 retractionTriangle)) = y := by
      rw [SSet.δ_naturality_apply, he, i.src_eq]
    refine Eq.trans (congrArg (G.app _) ?_) h
    apply nerveEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact retractionTriangle_obj_zero.symm
  · have h : G.app _ ((nerve Split).δ 0 ((nerve Split).δ 2 retractionTriangle)) = x := by
      rw [SSet.δ_naturality_apply, he, i.tgt_eq]
    change G.app (Opposite.op ⦋0⦌) (nerveEquiv.symm ((toKaroubi _).obj pt)) = x
    refine Eq.trans (congrArg (G.app _) ?_) h
    apply nerveEquiv.injective
    rw [Equiv.apply_symm_apply, ← splitObj_true]
    exact retractionTriangle_obj_one.symm

end WalkingSplitIdempotent

open WalkingSplitIdempotent

variable {X : SSet.{u}} {P : X _⦋0⦌ → Prop}

/-- An idempotent complete full subcategory contains each retract of one of its
vertices, up to equivalence. The ambient quasicategory need not be idempotent complete. -/
theorem IsIdempotentComplete.exists_iso_of_retract [Quasicategory X]
    [IsIdempotentComplete (X.fullEnhancedSubcategory P : SSet)]
    {x y : X _⦋0⦌} (hx : P x)
    (r : Retract (HomotopyCategory.mk y) (HomotopyCategory.mk x)) :
    ∃ z, P z ∧ Nonempty (HomotopyCategory.mk y ≅ HomotopyCategory.mk z) := by
  obtain ⟨G, hy, h⟩ := exists_splitting r
  let F := nerveMap (toKaroubi _) ≫ G
  have hF : Subcomplex.range F ≤ X.fullEnhancedSubcategory P := by
    apply (range_le_fullEnhancedSubcategory_iff P F).2
    intro v
    obtain ⟨w, rfl⟩ := nerveEquiv.symm.surjective v
    cases w
    exact (congrArg P h).mpr hx
  obtain ⟨H, hH⟩ := exists_nerveMap_toKaroubi_comp_eq (Subcomplex.lift F hF)
  let i := (X.fullEnhancedSubcategory P).ι
  have he : nerveMap (toKaroubi _) ≫ (H ≫ i) = F := by
    rw [← Category.assoc, hH]
    exact Subcomplex.lift_ι F hF
  refine ⟨imageVertex (H ≫ i), ?_, ?_⟩
  · exact (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (imageVertex H).property
  · rw [← hy]
    exact nonempty_iso_imageVertex he.symm

/-- A full subcategory of an idempotent complete simplicial set which is closed
under retracts in the homotopy category is idempotent complete. -/
theorem isIdempotentComplete_fullEnhancedSubcategory [IsIdempotentComplete X]
    (hP : ∀ {x y : X _⦋0⦌}, P x → Retract (mk y) (mk x) → P y) :
    IsIdempotentComplete (X.fullEnhancedSubcategory P : SSet) where
  exists_nerveMap_toKaroubi_comp_eq F := by
    let i := (X.fullEnhancedSubcategory P).ι
    obtain ⟨G, hG⟩ := IsIdempotentComplete.exists_nerveMap_toKaroubi_comp_eq (F ≫ i)
    have hx : P (baseVertex (nerveMap (toKaroubi _) ≫ G)) := by
      rw [hG]
      exact (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (baseVertex F).property
    have h : Subcomplex.range G ≤ X.fullEnhancedSubcategory P := by
      apply (range_le_fullEnhancedSubcategory_iff P G).2
      intro v
      obtain ⟨w, rfl⟩ := nerveEquiv.symm.surjective v
      obtain ⟨b, rfl⟩ := exists_splitObj_eq w
      cases b
      · exact hP hx (nonempty_retract_imageVertex G).some
      · rw [splitObj_true]
        exact hx
    refine ⟨Subcomplex.lift G h, ?_⟩
    rw [← cancel_mono i, Category.assoc]
    exact (congrArg (_ ≫ ·) (Subcomplex.lift_ι G h)).trans hG

/-- In an idempotent complete quasicategory a replete full subcategory is
idempotent complete exactly when it is closed under homotopy category retracts. -/
theorem isIdempotentComplete_fullEnhancedSubcategory_iff [Quasicategory X]
    [IsIdempotentComplete X] (hP : ∀ {x y : X _⦋0⦌}, P x → (mk y ≅ mk x) → P y) :
    IsIdempotentComplete (X.fullEnhancedSubcategory P : SSet) ↔
      ∀ {x y : X _⦋0⦌}, P x → Retract (mk y) (mk x) → P y := by
  refine ⟨fun h _ _ hx r ↦ ?_, isIdempotentComplete_fullEnhancedSubcategory⟩
  obtain ⟨z, hz, ⟨e⟩⟩ := IsIdempotentComplete.exists_iso_of_retract hx r
  exact hP hz e

end SSet
