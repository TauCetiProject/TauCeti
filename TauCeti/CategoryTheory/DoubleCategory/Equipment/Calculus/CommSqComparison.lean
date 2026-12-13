/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.BeckChevalley
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Pseudofunctor
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Comp
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Adjunction

/-!
# Commutative-square comparisons and Beck–Chevalley mates

For a commuting square `s : CommSq h f p u` (`h ≫ p = f ≫ u`), restriction and extension along
single tight arrows yield a canonical globular comparison
`commSqComparison s H F' P' U : F'.loose ⊙ H.loose ⟶ U.loose ⊙ P'.loose`, which is the
bicategorical mate (in `LooseBicat D`, under the companion–conjoint adjunctions) of the canonical
companion composition isomorphism `commSqCompIso s H F P U : H.loose ⊙ P.loose ≅ F.loose ⊙ U.loose`.

Packaging `IsEquipment.beckChevalley s t` into a natural transformation
`IsEquipment.beckChevalleyNatTrans : restrictFunctor h k ⋙ extendFunctor f g ⟶`
`extendFunctor p q ⋙ restrictFunctor u v`, its mate under
`IsEquipment.extensionRestrictionAdjunction` is `(restrictCommSqIso s t).hom`, and dually it is
the mate of `(extendCommSqIso s t).inv`. Finally, `IsEquipment.beckChevalley_eq_hcomp` expresses
`beckChevalley s t m` via horizontal composition of `commSqComparison s`, `cellId m`, and
`commSqComparison t.flip`, conjugated by associators.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738, Theorem 4.1 and §5.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct CategoryTheory.Bicategory

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

section ChoiceFree

variable {a' a x' x : D} {h : a' ⟶ a} {f : a' ⟶ x'} {p : a ⟶ x} {u : x' ⟶ x}

/-- The canonical globular comparison `F'.loose ⊙ H.loose ⟶ U.loose ⊙ P'.loose` induced by a
commutative square `h ≫ p = f ≫ u`, defined as a Beck–Chevalley comparison of universal cells
without choosing an equipment structure. -/
noncomputable def commSqComparison (s : CommSq h f p u)
    (H : Companion h) (F' : Conjoint f) (P' : Conjoint p) (U : Companion u) :
    Globular (F'.loose ⊙ H.loose) (U.loose ⊙ P'.loose) :=
  (Restriction.ofIsCartesianCell H.counit).beckChevalley
    (Extension.ofIsOpcartesianCell P'.unit)
    (Extension.ofConjointLeft F' H.loose)
    (Restriction.ofCompanionLeft U P'.loose)
    s ⟨by simp⟩

/-- Pasting `commSqComparison` between the left-conjoint extension cell of `F'` and the
left-companion restriction cell of `U` recovers the vertical composite of `H.counit` and
`P'.unit`. -/
theorem extension_vcomp_commSqComparison_vcomp_restriction (s : CommSq h f p u)
    (H : Companion h) (F' : Conjoint f) (P' : Conjoint p) (U : Companion u) :
    vcomp (Extension.ofConjointLeft F' H.loose).cell
        (vcomp (commSqComparison s H F' P' U) (Restriction.ofCompanionLeft U P'.loose).cell
          (Category.id_comp u) (Category.id_comp (𝟙 a)))
        s.w.symm rfl =
      vcomp H.counit P'.unit rfl rfl :=
  (Restriction.ofIsCartesianCell H.counit).cell_vcomp_beckChevalley_vcomp_cell
    (Extension.ofIsOpcartesianCell P'.unit)
    (Extension.ofConjointLeft F' H.loose)
    (Restriction.ofCompanionLeft U P'.loose)
    s ⟨by simp⟩

/-- The universal-cell pasting equation uniquely determines `commSqComparison`. -/
theorem commSqComparison_unique (s : CommSq h f p u)
    (H : Companion h) (F' : Conjoint f) (P' : Conjoint p) (U : Companion u)
    (β : Globular (F'.loose ⊙ H.loose) (U.loose ⊙ P'.loose))
    (hβ : vcomp (Extension.ofConjointLeft F' H.loose).cell
        (vcomp β (Restriction.ofCompanionLeft U P'.loose).cell
          (Category.id_comp u) (Category.id_comp (𝟙 a)))
        s.w.symm rfl =
      vcomp H.counit P'.unit rfl rfl) :
    β = commSqComparison s H F' P' U :=
  (Restriction.ofIsCartesianCell H.counit).beckChevalley_unique
    (Extension.ofIsOpcartesianCell P'.unit)
    (Extension.ofConjointLeft F' H.loose)
    (Restriction.ofCompanionLeft U P'.loose)
    s ⟨by simp⟩ β hβ

/-- The canonical globular isomorphism `H.loose ⊙ P.loose ≅ F.loose ⊙ U.loose` comparing
composite companions around a commutative square `s : h ≫ p = f ≫ u`. -/
def commSqCompIso (s : CommSq h f p u)
    (H : Companion h) (F : Companion f) (P : Companion p) (U : Companion u) :
    GlobularIso (H.loose ⊙ P.loose) (F.loose ⊙ U.loose) :=
  ((H.comp P).cast s.w).uniqueUpToIso (F.comp U)

/-- Pasting `(H.comp P).unit` before `(commSqCompIso s H F P U).hom` yields `(F.comp U).unit`. -/
theorem unit_vcomp_commSqCompIso_hom (s : CommSq h f p u)
    (H : Companion h) (F : Companion f) (P : Companion p) (U : Companion u) :
    vcomp (H.comp P).unit (commSqCompIso s H F P U).hom
        (Category.comp_id (𝟙 a')) ((Category.comp_id (h ≫ p)).trans s.w) =
      (F.comp U).unit := by
  have hu := Companion.unit_vcomp_uniqueUpToIso_hom ((H.comp P).cast s.w) (F.comp U)
  rw [commSqCompIso, ← hu, Companion.cast_unit]
  erw [PseudoDoubleCategory.vcomp_cast_left]
  rfl

/-- Pasting `(commSqCompIso s H F P U).hom` before `(F.comp U).counit` yields
`(H.comp P).counit`. -/
theorem commSqCompIso_hom_vcomp_counit (s : CommSq h f p u)
    (H : Companion h) (F : Companion f) (P : Companion p) (U : Companion u) :
    vcomp (commSqCompIso s H F P U).hom (F.comp U).counit
        ((Category.id_comp (f ≫ u)).trans s.w.symm) (Category.id_comp (𝟙 x)) =
      (H.comp P).counit := by
  have hc := Companion.uniqueUpToIso_hom_vcomp_counit ((H.comp P).cast s.w) (F.comp U)
  rw [Companion.cast_counit] at hc
  apply (Cell.cast_inj s.w rfl).mp
  erw [PseudoDoubleCategory.cast_vcomp]
  exact hc

private theorem associator_vcomp_ofCompanionLeft_vcomp_ofCompanionLeft {a c d e : D}
    {f : a ⟶ c} {u : c ⟶ d} (F : Companion f) (U : Companion u) (n : Loose d e) :
    vcomp (associator F.loose U.loose n)
        (vcomp (Restriction.ofCompanionLeft F (U.loose ⊙ n)).cell
          (Restriction.ofCompanionLeft U n).cell rfl (Category.id_comp (𝟙 e)))
        (Category.id_comp (f ≫ u)) (Category.id_comp (𝟙 e)) =
      (Restriction.ofCompanionLeft (F.comp U) n).cell := by
  dsimp only [Restriction.ofCompanionLeft]
  rw [Companion.comp_counit]
  dsimp only [Companion.comp_loose]
  simp only [← PseudoDoubleCategory.globular_vcomp_vcomp]
  rw [← PseudoDoubleCategory.hcomp_cellId U.loose n,
    ← PseudoDoubleCategory.associator_naturality F.counit (cellId U.loose) (cellId n)]
  simp only [PseudoDoubleCategory.vcomp_vcomp_globular,
    PseudoDoubleCategory.associator_vcomp_leftUnitor]
  simp only [← PseudoDoubleCategory.interchange (hf := Category.comp_id f)
      (hg := Category.id_comp (𝟙 d)) (hh := Category.id_comp (𝟙 e)),
    PseudoDoubleCategory.id_vcomp]
  rw [← PseudoDoubleCategory.vcomp_assoc _ _ (leftUnitor n) (f₁₂ := f ≫ u) (g₁₂ := 𝟙 e)]
  simp only [← PseudoDoubleCategory.interchange (hf := Eq.refl (f ≫ u))
      (hg := Category.comp_id (𝟙 d)) (hh := Category.id_comp (𝟙 e)),
    PseudoDoubleCategory.id_vcomp]

private theorem adjunction_unit_vcomp_ofCompanionLeft_cell {a x : D} {p : a ⟶ x}
    (P : Companion p) (P' : Conjoint p) :
    vcomp (P.adjunction P').unit (Restriction.ofCompanionLeft P P'.loose).cell
        (Category.id_comp p) (Category.id_comp (𝟙 a)) =
      P'.unit := by
  rw [Companion.adjunction_unit, Restriction.ofCompanionLeft_cell]
  rw [PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (looseId a)) (hcomp P.unit P'.unit)
      (vcomp (hcomp P.counit (cellId P'.loose)) (leftUnitor P'.loose)
        (Category.comp_id p) (Category.comp_id (𝟙 a)))
      (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 a) (f₂₃ := p) (g₂₃ := 𝟙 a),
    ← PseudoDoubleCategory.vcomp_assoc (hcomp P.unit P'.unit) (hcomp P.counit (cellId P'.loose))
      (leftUnitor P'.loose) (f₁₂ := p) (g₁₂ := 𝟙 a),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp p)
      (hg := Category.comp_id p) (hh := Category.comp_id (𝟙 a)),
    P.unit_vcomp_counit, PseudoDoubleCategory.vcomp_id]
  have hnat :
      vcomp (rightUnitorInv (looseId a))
          (vcomp (hcomp (unitCell p) P'.unit) (leftUnitor P'.loose)
            (Category.comp_id p) (Category.comp_id (𝟙 a)))
          (Category.id_comp p) (Category.id_comp (𝟙 a)) =
        vcomp (rightUnitorInv (looseId a))
          (vcomp (leftUnitor (looseId a)) P'.unit (Category.id_comp p) (Category.id_comp (𝟙 a)))
          (Category.id_comp p) (Category.id_comp (𝟙 a)) :=
    congrArg (vcomp (rightUnitorInv (looseId a)) ·
      (Category.id_comp p) (Category.id_comp (𝟙 a)))
      (PseudoDoubleCategory.leftUnitor_naturality P'.unit)
  have hcancel :
      vcomp (rightUnitorInv (looseId a))
          (vcomp (leftUnitor (looseId a)) P'.unit (Category.id_comp p) (Category.id_comp (𝟙 a)))
          (Category.id_comp p) (Category.id_comp (𝟙 a)) =
        P'.unit := by
    refine (PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (looseId a))
        (leftUnitor (looseId a)) P'.unit (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 a)
        (hf₁₂ := Category.id_comp (𝟙 a)) (hg₁₂ := Category.id_comp (𝟙 a))
        (hf₂₃ := Category.id_comp p) (hg₂₃ := Category.id_comp (𝟙 a))
        (hf := Category.id_comp p) (hg := Category.id_comp (𝟙 a))
        (hf' := Category.id_comp p) (hg' := Category.id_comp (𝟙 a))).symm.trans ?_
    rw [← PseudoDoubleCategory.leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
      PseudoDoubleCategory.leftUnitorInv_vcomp, PseudoDoubleCategory.id_vcomp]
  exact hnat.trans hcancel

private theorem commSqCompIso_hom_hcomp_vcomp_ofCompanionLeft {a' a x' x : D}
    {h : a' ⟶ a} {f : a' ⟶ x'} {p : a ⟶ x} {u : x' ⟶ x}
    (s : CommSq h f p u) (H : Companion h) (F : Companion f)
    (P : Companion p) (P' : Conjoint p) (U : Companion u) :
    vcomp (hcomp (commSqCompIso s H F P U).hom (cellId P'.loose))
        (Restriction.ofCompanionLeft (F.comp U) P'.loose).cell
        ((Category.id_comp (f ≫ u)).trans s.w.symm) (Category.id_comp (𝟙 a)) =
      (Restriction.ofCompanionLeft (H.comp P) P'.loose).cell := by
  rw [Restriction.ofCompanionLeft_cell, Restriction.ofCompanionLeft_cell]
  have hmid :
      (vcomp (hcomp (commSqCompIso s H F P U).hom (cellId P'.loose))
          (hcomp (F.comp U).counit (cellId P'.loose))
          ((Category.id_comp (f ≫ u)).trans s.w.symm) (Category.id_comp (𝟙 a)) :
        Cell ((H.loose ⊙ P.loose) ⊙ P'.loose) (looseId x ⊙ P'.loose) (h ≫ p) (𝟙 a)) =
        hcomp (H.comp P).counit (cellId P'.loose) := by
    refine (PseudoDoubleCategory.interchange (commSqCompIso s H F P U).hom (F.comp U).counit
        (cellId P'.loose) (cellId P'.loose)
        (g'' := 𝟙 x) (hf := (Category.id_comp (f ≫ u)).trans s.w.symm)
        (hg := by simp) (hh := Category.id_comp (𝟙 a))).symm.trans ?_
    rw [PseudoDoubleCategory.id_vcomp, commSqCompIso_hom_vcomp_counit]
    rfl
  refine (PseudoDoubleCategory.vcomp_assoc
      (hcomp (commSqCompIso s H F P U).hom (cellId P'.loose))
      (hcomp (F.comp U).counit (cellId P'.loose)) (leftUnitor P'.loose)
      (f₁₂ := h ≫ p) (g₁₂ := 𝟙 a) (f₂₃ := f ≫ u) (g₂₃ := 𝟙 a)
      (hf₁₂ := (Category.id_comp (f ≫ u)).trans s.w.symm) (hg₁₂ := Category.id_comp _)
      (hf₂₃ := Category.comp_id _) (hg₂₃ := Category.comp_id _)
      (hf := Category.comp_id (h ≫ p)) (hg := Category.id_comp _)
      (hf' := (Category.id_comp (f ≫ u)).trans s.w.symm)
      (hg' := Category.id_comp _)).symm.trans ?_
  exact congrArg (vcomp · (leftUnitor P'.loose)
    (Category.comp_id (h ≫ p)) (Category.comp_id (𝟙 a))) hmid

private theorem homEquiv₂_vcomp_ofCompanionLeft_comp_counit_mid {a' a x' x : D}
    {h : a' ⟶ a} {f : a' ⟶ x'} {p : a ⟶ x} {u : x' ⟶ x}
    (s : CommSq h f p u) (H : Companion h) (F : Companion f)
    (P : Companion p) (P' : Conjoint p) (U : Companion u) :
    vcomp
        (vcomp (associatorInv H.loose P.loose P'.loose)
          (hcomp (commSqCompIso s H F P U).hom (cellId P'.loose))
          (Category.id_comp _) (Category.id_comp _))
        (Restriction.ofCompanionLeft (F.comp U) P'.loose).cell
        ((Category.id_comp (f ≫ u)).trans s.w.symm) (Category.id_comp _) =
      vcomp (associatorInv H.loose P.loose P'.loose)
        (Restriction.ofCompanionLeft (H.comp P) P'.loose).cell
        (Category.id_comp _) (Category.id_comp _) :=
  (PseudoDoubleCategory.vcomp_assoc (associatorInv H.loose P.loose P'.loose)
      (hcomp (commSqCompIso s H F P U).hom (cellId P'.loose))
      (Restriction.ofCompanionLeft (F.comp U) P'.loose).cell
      (f₁₂ := 𝟙 a') (g₁₂ := 𝟙 a) (f₂₃ := h ≫ p) (g₂₃ := 𝟙 a)
      (hf₁₂ := by simp) (hg₁₂ := Category.id_comp _)
      (hf₂₃ := (Category.id_comp (f ≫ u)).trans s.w.symm) (hg₂₃ := Category.id_comp _)
      (hf := (Category.id_comp (f ≫ u)).trans s.w.symm) (hg := Category.id_comp _)
      (hf' := Category.id_comp _) (hg' := Category.id_comp _)).trans
    (congrArg (vcomp (associatorInv H.loose P.loose P'.loose) ·
      (Category.id_comp _) (Category.id_comp _))
      (commSqCompIso_hom_hcomp_vcomp_ofCompanionLeft s H F P P' U))

private theorem homEquiv₂_vcomp_ofCompanionLeft_comp_counit_inner {a' a x' x : D}
    {h : a' ⟶ a} {f : a' ⟶ x'} {p : a ⟶ x} {u : x' ⟶ x}
    (s : CommSq h f p u) (H : Companion h) (F : Companion f)
    (P : Companion p) (P' : Conjoint p) (U : Companion u) :
    vcomp
        (vcomp (hcomp (cellId H.loose) (P.adjunction P').unit)
          (vcomp (associatorInv H.loose P.loose P'.loose)
            (hcomp (commSqCompIso s H F P U).hom (cellId P'.loose))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Restriction.ofCompanionLeft (F.comp U) P'.loose).cell
        ((Category.id_comp (f ≫ u)).trans s.w.symm) (Category.id_comp _) =
      vcomp (rightUnitor H.loose) (vcomp H.counit P'.unit rfl (Category.comp_id (𝟙 a)))
        (Category.id_comp (h ≫ p)) (Category.id_comp _) := by
  refine (PseudoDoubleCategory.vcomp_assoc (hcomp (cellId H.loose) (P.adjunction P').unit) _
      (Restriction.ofCompanionLeft (F.comp U) P'.loose).cell
      (f₁₂ := 𝟙 a') (g₁₂ := 𝟙 a) (f₂₃ := h ≫ p) (g₂₃ := 𝟙 a)
      (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _)
      (hf₂₃ := (Category.id_comp (f ≫ u)).trans s.w.symm) (hg₂₃ := Category.id_comp _)
      (hf := (Category.id_comp (f ≫ u)).trans s.w.symm) (hg := Category.id_comp _)
      (hf' := Category.id_comp _) (hg' := Category.id_comp _)).trans ?_
  refine (congrArg (vcomp (hcomp (cellId H.loose) (P.adjunction P').unit) ·
      (Category.id_comp _) (Category.id_comp _))
    (homEquiv₂_vcomp_ofCompanionLeft_comp_counit_mid s H F P P' U)).trans ?_
  rw [← associator_vcomp_ofCompanionLeft_vcomp_ofCompanionLeft H P P'.loose,
    ← PseudoDoubleCategory.vcomp_assoc (associatorInv H.loose P.loose P'.loose)
      (associator H.loose P.loose P'.loose) _ (f₁₂ := 𝟙 a') (g₁₂ := 𝟙 a),
    PseudoDoubleCategory.associatorInv_vcomp, PseudoDoubleCategory.id_vcomp,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId H.loose) (P.adjunction P').unit)
      (Restriction.ofCompanionLeft H (P.loose ⊙ P'.loose)).cell
      (Restriction.ofCompanionLeft P P'.loose).cell (f₁₂ := h) (g₁₂ := 𝟙 a),
    Restriction.hcomp_vcomp_ofCompanionLeft_cell]
  refine (PseudoDoubleCategory.vcomp_assoc _ (P.adjunction P').unit
      (Restriction.ofCompanionLeft P P'.loose).cell
      (f₁₂ := h) (g₁₂ := 𝟙 a) (f₂₃ := p) (g₂₃ := 𝟙 a)
      (hf₁₂ := Category.comp_id h) (hg₁₂ := Category.comp_id (𝟙 a))
      (hf₂₃ := Category.id_comp p) (hg₂₃ := Category.id_comp (𝟙 a))
      (hf := rfl) (hg := Category.id_comp (𝟙 a))
      (hf' := rfl) (hg' := Category.comp_id (𝟙 a))).trans ?_
  refine (congrArg (vcomp (Restriction.ofCompanionLeft H (looseId a)).cell ·
      rfl (Category.comp_id (𝟙 a)))
    (adjunction_unit_vcomp_ofCompanionLeft_cell P P')).trans ?_
  rw [Restriction.ofCompanionLeft_looseId_cell H]
  exact PseudoDoubleCategory.vcomp_assoc (rightUnitor H.loose) H.counit P'.unit
    (f₁₂ := h) (g₁₂ := 𝟙 a) (f₂₃ := h ≫ p) (g₂₃ := 𝟙 a)

private theorem homEquiv₂_vcomp_ofCompanionLeft_comp_counit {a' a x' x : D}
    {h : a' ⟶ a} {f : a' ⟶ x'} {p : a ⟶ x} {u : x' ⟶ x}
    (s : CommSq h f p u) (H : Companion h) (F : Companion f)
    (P : Companion p) (P' : Conjoint p) (U : Companion u) :
    vcomp ((P.adjunction P').homEquiv₂ (commSqCompIso s H F P U).hom)
        (Restriction.ofCompanionLeft (F.comp U) P'.loose).cell
        ((Category.id_comp (f ≫ u)).trans s.w.symm) (Category.id_comp (𝟙 a)) =
      vcomp H.counit P'.unit rfl (Category.comp_id (𝟙 a)) := by
  rw [Bicategory.Adjunction.homEquiv₂_apply]
  simp only [LooseBicat.hom_comp_def, LooseBicat.rightUnitor_inv, LooseBicat.associator_inv,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def]
  refine (PseudoDoubleCategory.vcomp_assoc (rightUnitorInv H.loose) _
      (Restriction.ofCompanionLeft (F.comp U) P'.loose).cell
      (f₁₂ := 𝟙 a') (g₁₂ := 𝟙 a) (f₂₃ := h ≫ p) (g₂₃ := 𝟙 a)
      (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _)
      (hf₂₃ := (Category.id_comp (f ≫ u)).trans s.w.symm) (hg₂₃ := Category.id_comp _)
      (hf := (Category.id_comp (f ≫ u)).trans s.w.symm) (hg := Category.id_comp _)
      (hf' := Category.id_comp _) (hg' := Category.id_comp _)).trans ?_
  refine (congrArg (vcomp (rightUnitorInv H.loose) ·
      (Category.id_comp (h ≫ p)) (Category.id_comp (𝟙 a)))
    (homEquiv₂_vcomp_ofCompanionLeft_comp_counit_inner s H F P P' U)).trans ?_
  rw [← PseudoDoubleCategory.vcomp_assoc (rightUnitorInv H.loose) (rightUnitor H.loose)
      (vcomp H.counit P'.unit rfl (Category.comp_id (𝟙 a)))
      (f₁₂ := 𝟙 a') (g₁₂ := 𝟙 a),
    PseudoDoubleCategory.rightUnitorInv_vcomp, PseudoDoubleCategory.id_vcomp]

/-- `commSqComparison s H F' P' U` is the bicategorical mate in `LooseBicat D` of the
companion composition isomorphism `commSqCompIso s H F P U`. -/
theorem commSqComparison_eq_mateEquiv (s : CommSq h f p u)
    (H : Companion h) (F : Companion f) (F' : Conjoint f)
    (P : Companion p) (P' : Conjoint p) (U : Companion u) :
    commSqComparison s H F' P' U =
      Bicategory.mateEquiv (B := LooseBicat D) (F.adjunction F') (P.adjunction P')
        (commSqCompIso s H F P U).hom := by
  symm
  apply commSqComparison_unique s H F' P' U
  let β : Globular H.loose (F.loose ⊙ (U.loose ⊙ P'.loose)) :=
    vcomp ((P.adjunction P').homEquiv₂ (commSqCompIso s H F P U).hom)
      (associator F.loose U.loose P'.loose) (Category.id_comp _) (Category.id_comp _)
  let α : Globular (F'.loose ⊙ H.loose) (U.loose ⊙ P'.loose) := (F.adjunction F').homEquiv₁ β
  have hme :
      Bicategory.mateEquiv (B := LooseBicat D) (F.adjunction F') (P.adjunction P')
        (commSqCompIso s H F P U).hom = α := by
    rw [Bicategory.mateEquiv_apply]
    simp only [LooseBicat.hom_comp_def, LooseBicat.associator_hom]
    rfl
  rw [hme]
  refine (PseudoDoubleCategory.vcomp_assoc (Extension.ofConjointLeft F' H.loose).cell
      α (Restriction.ofCompanionLeft U P'.loose).cell
      (f₁₂ := f) (g₁₂ := 𝟙 a) (f₂₃ := u) (g₂₃ := 𝟙 a)
      (hf₁₂ := Category.comp_id f) (hg₁₂ := Category.id_comp (𝟙 a))
      (hf₂₃ := Category.id_comp u) (hg₂₃ := Category.id_comp (𝟙 a))
      (hf := s.w.symm) (hg := rfl) (hf' := s.w.symm) (hg' := rfl)).symm.trans ?_
  refine (congrArg (vcomp · (Restriction.ofCompanionLeft U P'.loose).cell s.w.symm rfl)
      (Extension.ofConjointLeft_cell_vcomp_homEquiv₁ F F' β)).trans ?_
  refine (PseudoDoubleCategory.vcomp_assoc β
      (Restriction.ofCompanionLeft F (U.loose ⊙ P'.loose)).cell
      (Restriction.ofCompanionLeft U P'.loose).cell
      (f₁₂ := f) (g₁₂ := 𝟙 a) (f₂₃ := f ≫ u) (g₂₃ := 𝟙 a)
      (hf₁₂ := Category.id_comp f) (hg₁₂ := Category.comp_id (𝟙 a))
      (hf₂₃ := rfl) (hg₂₃ := Category.comp_id (𝟙 a))
      (hf := by simp [s.w]) (hg := rfl)
      (hf' := (Category.id_comp (f ≫ u)).trans s.w.symm) (hg' := rfl)).trans ?_
  refine (PseudoDoubleCategory.vcomp_assoc
      ((P.adjunction P').homEquiv₂ (commSqCompIso s H F P U).hom)
      (associator F.loose U.loose P'.loose) _
      (f₁₂ := 𝟙 a') (g₁₂ := 𝟙 a) (f₂₃ := f ≫ u) (g₂₃ := 𝟙 a)
      (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _)
      (hf₂₃ := Category.id_comp (f ≫ u)) (hg₂₃ := Category.comp_id (𝟙 a))
      (hf := (Category.id_comp (f ≫ u)).trans s.w.symm) (hg := rfl)
      (hf' := (Category.id_comp (f ≫ u)).trans s.w.symm) (hg' := rfl)).trans ?_
  rw [associator_vcomp_ofCompanionLeft_vcomp_ofCompanionLeft F U P'.loose]
  have hc := congrArg (Cell.cast · rfl (Category.id_comp (𝟙 a)).symm)
    (homEquiv₂_vcomp_ofCompanionLeft_comp_counit s H F P P' U)
  erw [PseudoDoubleCategory.cast_vcomp, PseudoDoubleCategory.cast_vcomp] at hc
  exact hc

private theorem conjoint_unit_vcomp_ofCompanionRight_cell {b' b y' : D}
    {k : b' ⟶ b} {g : b' ⟶ y'} (K' : Conjoint k) (G : Companion g) :
    vcomp K'.unit (Extension.ofCompanionRight K'.loose G).cell
        (Category.comp_id k) (Category.id_comp g) =
      vcomp G.unit (Extension.ofConjointLeft K' G.loose).cell
        (Category.id_comp k) (Category.comp_id g) := by
  rw [Extension.ofCompanionRight_cell, Extension.ofConjointLeft_cell]
  calc
    vcomp K'.unit
        (vcomp (rightUnitorInv K'.loose) (hcomp (cellId K'.loose) G.unit)
          (Category.id_comp (𝟙 b)) (Category.id_comp g))
        (Category.comp_id k) (Category.id_comp g)
      = vcomp (vcomp K'.unit (rightUnitorInv K'.loose)
            (Category.comp_id k) (Category.comp_id (𝟙 b')))
          (hcomp (cellId K'.loose) G.unit) (Category.comp_id k) (Category.id_comp g) :=
        (PseudoDoubleCategory.vcomp_assoc K'.unit (rightUnitorInv K'.loose)
          (hcomp (cellId K'.loose) G.unit) (f₂₃ := 𝟙 b) (g₂₃ := g)).symm
    _ = vcomp (rightUnitorInv (looseId b'))
          (vcomp (hcomp K'.unit (unitCell (𝟙 b'))) (hcomp (cellId K'.loose) G.unit)
            (Category.comp_id k) (Category.id_comp g))
          (Category.id_comp k) (Category.id_comp g) := by
        rw [PseudoDoubleCategory.rightUnitorInv_naturality K'.unit]
        exact PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (looseId b'))
          (hcomp K'.unit (unitCell (𝟙 b'))) (hcomp (cellId K'.loose) G.unit)
          (f₁₂ := k) (g₁₂ := 𝟙 b')
    _ = vcomp (rightUnitorInv (looseId b')) (hcomp K'.unit G.unit)
          (Category.id_comp k) (Category.id_comp g) := by
        rw [PseudoDoubleCategory.unitCell_id,
          ← PseudoDoubleCategory.interchange (hf := Category.comp_id k)
            (hg := Category.id_comp (𝟙 b')) (hh := Category.id_comp g),
          PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp]
    _ = vcomp (leftUnitorInv (looseId b'))
          (vcomp (hcomp (unitCell (𝟙 b')) G.unit) (hcomp K'.unit (cellId G.loose))
            (Category.id_comp k) (Category.comp_id g))
          (Category.id_comp k) (Category.id_comp g) := by
        rw [← PseudoDoubleCategory.leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
          PseudoDoubleCategory.unitCell_id,
          ← PseudoDoubleCategory.interchange (hf := Category.id_comp k)
            (hg := Category.id_comp (𝟙 b')) (hh := Category.comp_id g),
          PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id]
    _ = vcomp (vcomp G.unit (leftUnitorInv G.loose)
            (Category.id_comp (𝟙 b')) (Category.comp_id g))
          (hcomp K'.unit (cellId G.loose)) (Category.id_comp k) (Category.comp_id g) := by
        rw [← PseudoDoubleCategory.vcomp_assoc (leftUnitorInv (looseId b'))
            (hcomp (unitCell (𝟙 b')) G.unit) (hcomp K'.unit (cellId G.loose))
            (f₁₂ := 𝟙 b') (g₁₂ := g),
          PseudoDoubleCategory.leftUnitorInv_naturality G.unit]
    _ = _ := PseudoDoubleCategory.vcomp_assoc G.unit (leftUnitorInv G.loose)
          (hcomp K'.unit (cellId G.loose)) (f₂₃ := k) (g₂₃ := 𝟙 y')

private theorem ofConjointRight_cell_vcomp_companion_counit {b y' y : D}
    {q : b ⟶ y} {v : y' ⟶ y} (Q : Companion q) (V' : Conjoint v) :
    vcomp (Restriction.ofConjointRight Q.loose V').cell Q.counit
        (Category.id_comp q) (Category.comp_id v) =
      vcomp (Restriction.ofCompanionLeft Q V'.loose).cell V'.counit
        (Category.comp_id q) (Category.id_comp v) := by
  rw [Restriction.ofConjointRight_cell, Restriction.ofCompanionLeft_cell]
  calc
    vcomp
        (vcomp (hcomp (cellId Q.loose) V'.counit) (rightUnitor Q.loose)
          (Category.comp_id (𝟙 b)) (Category.comp_id v))
        Q.counit (Category.id_comp q) (Category.comp_id v)
      = vcomp (hcomp (cellId Q.loose) V'.counit)
          (vcomp (hcomp Q.counit (unitCell (𝟙 y))) (rightUnitor (looseId y))
            (Category.comp_id q) (Category.comp_id (𝟙 y)))
          (Category.id_comp q) (Category.comp_id v) := by
        rw [PseudoDoubleCategory.vcomp_assoc (hcomp (cellId Q.loose) V'.counit)
            (rightUnitor Q.loose) Q.counit (f₂₃ := q) (g₂₃ := 𝟙 y),
          ← PseudoDoubleCategory.rightUnitor_naturality Q.counit]
    _ = vcomp (hcomp Q.counit V'.counit) (leftUnitor (looseId y))
          (Category.comp_id q) (Category.comp_id v) := by
        rw [← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId Q.loose) V'.counit)
            (hcomp Q.counit (unitCell (𝟙 y))) (rightUnitor (looseId y))
            (f₁₂ := q) (g₁₂ := v),
          PseudoDoubleCategory.unitCell_id,
          ← PseudoDoubleCategory.interchange (hf := Category.id_comp q)
            (hg := Category.comp_id (𝟙 y)) (hh := Category.comp_id v),
          PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id,
          PseudoDoubleCategory.leftUnitor_looseId_eq_rightUnitor_looseId]
    _ = vcomp (hcomp Q.counit (cellId V'.loose))
          (vcomp (hcomp (unitCell (𝟙 y)) V'.counit) (leftUnitor (looseId y))
            (Category.comp_id (𝟙 y)) (Category.comp_id v))
          (Category.comp_id q) (Category.id_comp v) := by
        rw [← PseudoDoubleCategory.vcomp_assoc (hcomp Q.counit (cellId V'.loose))
            (hcomp (unitCell (𝟙 y)) V'.counit) (leftUnitor (looseId y))
            (f₁₂ := q) (g₁₂ := v),
          PseudoDoubleCategory.unitCell_id,
          ← PseudoDoubleCategory.interchange (hf := Category.comp_id q)
            (hg := Category.id_comp (𝟙 y)) (hh := Category.id_comp v),
          PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp]
    _ = _ := by
        rw [PseudoDoubleCategory.leftUnitor_naturality V'.counit]
        exact (PseudoDoubleCategory.vcomp_assoc (hcomp Q.counit (cellId V'.loose))
          (leftUnitor V'.loose) V'.counit (f₁₂ := q) (g₁₂ := 𝟙 y')).symm

private theorem extensionRight_vcomp_restrictionRight_counit {b' b y' y : D}
    {k : b' ⟶ b} {g : b' ⟶ y'} {q : b ⟶ y} {v : y' ⟶ y}
    (t : CommSq k g q v) (G : Companion g) (K' : Conjoint k)
    (V' : Conjoint v) (Q : Companion q) :
    vcomp
        (vcomp (Extension.ofCompanionRight K'.loose G).cell
          (vcomp (commSqComparison t.flip G K' V' Q)
            (Restriction.ofConjointRight Q.loose V').cell
            (Category.id_comp (𝟙 b)) (Category.id_comp v))
          (Category.id_comp (𝟙 b)) t.w.symm)
        Q.counit (Category.id_comp q) (Category.comp_id (k ≫ q)) =
      vcomp (Extension.ofCompanionRight K'.loose G).cell
        (vcomp
          (vcomp (commSqComparison t.flip G K' V' Q)
            (Restriction.ofCompanionLeft Q V'.loose).cell
            (Category.id_comp q) (Category.id_comp (𝟙 y')))
          V'.counit (Category.comp_id q) (Category.id_comp v))
        (Category.id_comp q) t.w.symm := by
  refine (PseudoDoubleCategory.vcomp_assoc (Extension.ofCompanionRight K'.loose G).cell _
      Q.counit (f₁₂ := 𝟙 b) (g₁₂ := k ≫ q) (f₂₃ := q) (g₂₃ := v)
      (hg₁₂ := t.w.symm) (hg' := t.w.symm)).trans ?_
  congr 1
  refine (PseudoDoubleCategory.vcomp_assoc (commSqComparison t.flip G K' V' Q)
      (Restriction.ofConjointRight Q.loose V').cell Q.counit
      (f₁₂ := 𝟙 b) (g₁₂ := v) (f₂₃ := q) (g₂₃ := v)).trans ?_
  refine (congrArg (vcomp (commSqComparison t.flip G K' V' Q) ·
      (Category.id_comp q) (Category.id_comp v))
    (ofConjointRight_cell_vcomp_companion_counit Q V')).trans ?_
  exact (PseudoDoubleCategory.vcomp_assoc (commSqComparison t.flip G K' V' Q)
    (Restriction.ofCompanionLeft Q V'.loose).cell V'.counit
    (f₁₂ := q) (g₁₂ := 𝟙 y') (f₂₃ := q) (g₂₃ := v)).symm

private theorem extensionRight_vcomp_commSqComparison_flip_reduce
    {b' b y' y : D} {k : b' ⟶ b} {g : b' ⟶ y'} {q : b ⟶ y} {v : y' ⟶ y}
    (t : CommSq k g q v) (G : Companion g) (K' : Conjoint k)
    (V' : Conjoint v) (Q : Companion q) :
    vcomp K'.unit
        (vcomp (Extension.ofCompanionRight K'.loose G).cell
          (vcomp
            (vcomp (commSqComparison t.flip G K' V' Q)
              (Restriction.ofCompanionLeft Q V'.loose).cell
              (Category.id_comp q) (Category.id_comp (𝟙 y')))
            V'.counit (Category.comp_id q) (Category.id_comp v))
          (Category.id_comp q) t.w.symm)
        rfl (Category.id_comp (k ≫ q)) =
      vcomp
        (vcomp G.unit
          (vcomp G.counit V'.unit rfl rfl)
          (Category.id_comp (g ≫ v)) (by simp))
        V'.counit (congrArg (· ≫ 𝟙 y) t.w.symm |>.trans (Category.comp_id _)) t.w.symm := by
  refine (PseudoDoubleCategory.vcomp_assoc K'.unit (Extension.ofCompanionRight K'.loose G).cell _
      (f₁₂ := k) (g₁₂ := g) (f₂₃ := q) (g₂₃ := k ≫ q)
      (hf₁₂ := Category.comp_id k) (hg₁₂ := Category.id_comp g)
      (hf₂₃ := Category.id_comp q) (hg₂₃ := t.w.symm)
      (hf := rfl) (hg := t.w.symm)
      (hf' := rfl) (hg' := Category.id_comp (k ≫ q))).symm.trans ?_
  refine (congrArg (vcomp · _ rfl t.w.symm)
      (conjoint_unit_vcomp_ofCompanionRight_cell K' G)).trans ?_
  refine (PseudoDoubleCategory.vcomp_assoc G.unit (Extension.ofConjointLeft K' G.loose).cell
      (vcomp
        (vcomp (commSqComparison t.flip G K' V' Q)
          (Restriction.ofCompanionLeft Q V'.loose).cell
          (Category.id_comp q) (Category.id_comp (𝟙 y')))
        V'.counit (Category.comp_id q) (Category.id_comp v))
      (f₁₂ := k) (g₁₂ := g) (f₂₃ := k ≫ q) (g₂₃ := v)
      (hf₁₂ := Category.id_comp k) (hg₁₂ := Category.comp_id g)
      (hf₂₃ := rfl) (hg₂₃ := Category.id_comp v)
      (hf := rfl) (hg := t.w.symm)
      (hf' := Category.id_comp (k ≫ q)) (hg' := t.w.symm)).trans ?_
  have h2 := PseudoDoubleCategory.vcomp_assoc (Extension.ofConjointLeft K' G.loose).cell
      (vcomp (commSqComparison t.flip G K' V' Q) (Restriction.ofCompanionLeft Q V'.loose).cell
        (Category.id_comp q) (Category.id_comp (𝟙 y')))
      V'.counit (f₁₂ := g ≫ v) (g₁₂ := 𝟙 y' ≫ 𝟙 y') (f₂₃ := q) (g₂₃ := v)
      (hf₁₂ := t.w) (hg₁₂ := rfl)
      (hf₂₃ := Category.comp_id q) (hg₂₃ := Category.id_comp v)
      (hf := congrArg (· ≫ 𝟙 y) t.w.symm |>.trans (Category.comp_id _)) (hg := by simp)
      (hf' := rfl) (hg' := Category.id_comp v)
  rw [extension_vcomp_commSqComparison_vcomp_restriction t.flip G K' V' Q] at h2
  refine (congrArg (vcomp G.unit · (Category.id_comp (k ≫ q)) t.w.symm) h2.symm).trans ?_
  exact (PseudoDoubleCategory.vcomp_assoc G.unit (vcomp G.counit V'.unit rfl rfl) V'.counit
    (f₁₂ := g ≫ v) (g₁₂ := g) (f₂₃ := k ≫ q) (g₂₃ := v)
    (hf₁₂ := Category.id_comp (g ≫ v)) (hg₁₂ := by simp)
    (hf₂₃ := congrArg (· ≫ 𝟙 y) t.w.symm |>.trans (Category.comp_id _)) (hg₂₃ := by simp)
    (hf := congrArg (· ≫ 𝟙 y) t.w.symm |>.trans (Category.comp_id _)) (hg := t.w.symm)
    (hf' := Category.id_comp (k ≫ q)) (hg' := t.w.symm)).symm

/-- Pasting `commSqComparison t.flip` between the right-companion extension cell of `G` and the
right-conjoint restriction cell of `V'` recovers the vertical composite of `K'.counit` and
`Q.unit`. -/
theorem extensionRight_vcomp_commSqComparison_flip_vcomp_restrictionRight
    {b' b y' y : D} {k : b' ⟶ b} {g : b' ⟶ y'} {q : b ⟶ y} {v : y' ⟶ y}
    (t : CommSq k g q v) (G : Companion g) (K' : Conjoint k)
    (V' : Conjoint v) (Q : Companion q) :
    vcomp (Extension.ofCompanionRight K'.loose G).cell
        (vcomp (commSqComparison t.flip G K' V' Q) (Restriction.ofConjointRight Q.loose V').cell
          (Category.id_comp (𝟙 b)) (Category.id_comp v))
        (Category.id_comp (𝟙 b)) t.w.symm =
      vcomp K'.counit Q.unit (Category.id_comp (𝟙 b)) rfl := by
  apply IsCartesianCell.vcomp_ext Q.counit (Category.id_comp q) (Category.comp_id (k ≫ q))
  apply IsOpcartesianCell.vcomp_ext K'.unit rfl (Category.id_comp (k ≫ q))
  have hrhs :
      vcomp K'.unit
          (vcomp (vcomp K'.counit Q.unit (Category.id_comp (𝟙 b)) rfl) Q.counit
            (Category.id_comp q) (Category.comp_id (k ≫ q)))
          rfl (Category.id_comp (k ≫ q)) =
        unitCell (k ≫ q) := by
    rw [PseudoDoubleCategory.vcomp_assoc K'.counit Q.unit Q.counit
        (f₁₂ := 𝟙 b) (g₁₂ := k ≫ q) (f₂₃ := q) (g₂₃ := q),
      Q.unit_vcomp_counit,
      ← PseudoDoubleCategory.vcomp_assoc K'.unit K'.counit (unitCell q)
        (f₁₂ := k) (g₁₂ := k),
      K'.unit_vcomp_counit, PseudoDoubleCategory.unitCell_comp k q rfl]
  rw [hrhs, extensionRight_vcomp_restrictionRight_counit t G K' V' Q]
  refine (extensionRight_vcomp_commSqComparison_flip_reduce t G K' V' Q).trans ?_
  rw [← PseudoDoubleCategory.vcomp_assoc G.unit G.counit V'.unit
      (f₁₂ := g) (g₁₂ := g) (f₂₃ := g ≫ v) (g₂₃ := 𝟙 y' ≫ 𝟙 y')
      (hf := rfl) (hg := Category.comp_id g)
      (hf' := Category.id_comp (g ≫ v)) (hg' := by simp),
    G.unit_vcomp_counit,
    PseudoDoubleCategory.vcomp_assoc (unitCell g) V'.unit V'.counit
      (f₁₂ := g ≫ v) (g₁₂ := g) (f₂₃ := v) (g₂₃ := v)
      (hf₁₂ := rfl) (hg₁₂ := Category.comp_id g)
      (hf := congrArg (· ≫ 𝟙 y) t.w.symm |>.trans (Category.comp_id _)) (hg := t.w.symm)
      (hf' := t.w.symm) (hg' := t.w.symm),
    V'.unit_vcomp_counit,
    PseudoDoubleCategory.unitCell_comp g v t.w.symm]

end ChoiceFree

section FiveFactorCoherence

/-- Canonical globular isomorphism gathering the outer companion/conjoint factors of a
five-fold loose composite `(a ⊙ ((b ⊙ m) ⊙ c)) ⊙ d ≅ ((a ⊙ b) ⊙ m) ⊙ (c ⊙ d)`. -/
def gatherSidesIso {v₀ v₁ v₂ v₃ v₄ v₅ : D}
    (a : Loose v₀ v₁) (b : Loose v₁ v₂) (m : Loose v₂ v₃)
    (c : Loose v₃ v₄) (d : Loose v₄ v₅) :
    GlobularIso ((a ⊙ ((b ⊙ m) ⊙ c)) ⊙ d) (((a ⊙ b) ⊙ m) ⊙ (c ⊙ d)) where
  hom :=
    vcomp (hcomp (associatorInv a (b ⊙ m) c) (cellId d))
      (vcomp (hcomp (hcomp (associatorInv a b m) (cellId c)) (cellId d))
        (associator ((a ⊙ b) ⊙ m) c d) (Category.id_comp _) (Category.id_comp _))
      (Category.id_comp _) (Category.id_comp _)
  inv :=
    vcomp (associatorInv ((a ⊙ b) ⊙ m) c d)
      (vcomp (hcomp (hcomp (associator a b m) (cellId c)) (cellId d))
        (hcomp (associator a (b ⊙ m) c) (cellId d))
        (Category.id_comp _) (Category.id_comp _))
      (Category.id_comp _) (Category.id_comp _)
  hom_inv_id := by
    let v₀' : LooseBicat D := ⟨v₀⟩; let v₁' : LooseBicat D := ⟨v₁⟩; let v₂' : LooseBicat D := ⟨v₂⟩
    let v₃' : LooseBicat D := ⟨v₃⟩; let v₄' : LooseBicat D := ⟨v₄⟩; let v₅' : LooseBicat D := ⟨v₅⟩
    let a' : v₀' ⟶ v₁' := a; let b' : v₁' ⟶ v₂' := b; let m' : v₂' ⟶ v₃' := m
    let c' : v₃' ⟶ v₄' := c; let d' : v₄' ⟶ v₅' := d
    have hbicat :
        (((α_ a' (b' ≫ m') c').inv ▷ d') ≫
            ((((α_ a' b' m').inv ▷ c') ▷ d') ≫ (α_ ((a' ≫ b') ≫ m') c' d').hom)) ≫
          ((α_ ((a' ≫ b') ≫ m') c' d').inv ≫
            ((((α_ a' b' m').hom ▷ c') ▷ d') ≫ ((α_ a' (b' ≫ m') c').hom ▷ d'))) =
          𝟙 ((a' ≫ ((b' ≫ m') ≫ c')) ≫ d') := by bicategory
    simp only [LooseBicat.hom_comp_def, LooseBicat.associator_hom, LooseBicat.associator_inv,
      LooseBicat.whiskerRight_def, LooseBicat.hom_id_def, Globular.whiskerRight_def,
      v₀', v₁', v₂', v₃', v₄', v₅', a', b', m', c', d'] at hbicat
    exact hbicat
  inv_hom_id := by
    let v₀' : LooseBicat D := ⟨v₀⟩; let v₁' : LooseBicat D := ⟨v₁⟩; let v₂' : LooseBicat D := ⟨v₂⟩
    let v₃' : LooseBicat D := ⟨v₃⟩; let v₄' : LooseBicat D := ⟨v₄⟩; let v₅' : LooseBicat D := ⟨v₅⟩
    let a' : v₀' ⟶ v₁' := a; let b' : v₁' ⟶ v₂' := b; let m' : v₂' ⟶ v₃' := m
    let c' : v₃' ⟶ v₄' := c; let d' : v₄' ⟶ v₅' := d
    have hbicat :
        ((α_ ((a' ≫ b') ≫ m') c' d').inv ≫
            ((((α_ a' b' m').hom ▷ c') ▷ d') ≫ ((α_ a' (b' ≫ m') c').hom ▷ d'))) ≫
          (((α_ a' (b' ≫ m') c').inv ▷ d') ≫
            ((((α_ a' b' m').inv ▷ c') ▷ d') ≫ (α_ ((a' ≫ b') ≫ m') c' d').hom)) =
          𝟙 (((a' ≫ b') ≫ m') ≫ (c' ≫ d')) := by bicategory
    simp only [LooseBicat.hom_comp_def, LooseBicat.associator_hom, LooseBicat.associator_inv,
      LooseBicat.whiskerRight_def, LooseBicat.hom_id_def, Globular.whiskerRight_def,
      v₀', v₁', v₂', v₃', v₄', v₅', a', b', m', c', d'] at hbicat
    exact hbicat

@[simp]
theorem gatherSidesIso_hom {v₀ v₁ v₂ v₃ v₄ v₅ : D}
    (a : Loose v₀ v₁) (b : Loose v₁ v₂) (m : Loose v₂ v₃)
    (c : Loose v₃ v₄) (d : Loose v₄ v₅) :
    (gatherSidesIso a b m c d).hom =
      vcomp (hcomp (associatorInv a (b ⊙ m) c) (cellId d))
        (vcomp (hcomp (hcomp (associatorInv a b m) (cellId c)) (cellId d))
          (associator ((a ⊙ b) ⊙ m) c d) (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := (rfl)

@[simp]
theorem gatherSidesIso_inv {v₀ v₁ v₂ v₃ v₄ v₅ : D}
    (a : Loose v₀ v₁) (b : Loose v₁ v₂) (m : Loose v₂ v₃)
    (c : Loose v₃ v₄) (d : Loose v₄ v₅) :
    (gatherSidesIso a b m c d).inv =
      vcomp (associatorInv ((a ⊙ b) ⊙ m) c d)
        (vcomp (hcomp (hcomp (associator a b m) (cellId c)) (cellId d))
          (hcomp (associator a (b ⊙ m) c) (cellId d))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := (rfl)

private theorem unitorInv_vcomp_gatherSidesIso_hom {v₁ v₂ v₃ v₄ : D}
    (b : Loose v₁ v₂) (m : Loose v₂ v₃) (c : Loose v₃ v₄) :
    vcomp
        (vcomp (leftUnitorInv ((b ⊙ m) ⊙ c)) (rightUnitorInv (looseId v₁ ⊙ ((b ⊙ m) ⊙ c)))
          (Category.id_comp _) (Category.id_comp _))
        (gatherSidesIso (looseId v₁) b m c (looseId v₄)).hom
        (Category.id_comp _) (Category.id_comp _) =
      hcomp (hcomp (leftUnitorInv b) (cellId m)) (rightUnitorInv c) := by
  let v₁' : LooseBicat D := ⟨v₁⟩; let v₂' : LooseBicat D := ⟨v₂⟩
  let v₃' : LooseBicat D := ⟨v₃⟩; let v₄' : LooseBicat D := ⟨v₄⟩
  let b' : v₁' ⟶ v₂' := b; let m' : v₂' ⟶ v₃' := m; let c' : v₃' ⟶ v₄' := c
  have hbicat :
      ((λ_ ((b' ≫ m') ≫ c')).inv ≫ (ρ_ (𝟙 v₁' ≫ ((b' ≫ m') ≫ c'))).inv) ≫
          (((α_ (𝟙 v₁') (b' ≫ m') c').inv ▷ (𝟙 v₄')) ≫
            ((((α_ (𝟙 v₁') b' m').inv ▷ c') ▷ (𝟙 v₄')) ≫
            (α_ ((𝟙 v₁' ≫ b') ≫ m') c' (𝟙 v₄')).hom)) =
        (((b' ≫ m') ◁ (ρ_ c').inv) ≫
          (((b' ◁ 𝟙 m') ≫ ((λ_ b').inv ▷ m')) ▷ (c' ≫ 𝟙 v₄'))) := by
    bicategory
  rw [gatherSidesIso_hom, Globular.hcomp_eq_whiskerLeft_comp_whiskerRight
      (hcomp (leftUnitorInv b) (cellId m)) (rightUnitorInv c),
    Globular.hcomp_eq_whiskerLeft_comp_whiskerRight (leftUnitorInv b) (cellId m)]
  simp only [LooseBicat.hom_comp_def, LooseBicat.associator_hom, LooseBicat.associator_inv,
    LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_inv, LooseBicat.whiskerLeft_def,
    LooseBicat.whiskerRight_def, LooseBicat.hom_id_def, Globular.comp_def, Globular.whiskerLeft_def,
    Globular.whiskerRight_def, v₁', v₂', v₃', v₄', b', m', c'] at hbicat ⊢
  exact hbicat

private theorem gatherSidesIso_inv_vcomp_unitor {v₁ v₂ v₃ v₄ : D}
    (b : Loose v₁ v₂) (m : Loose v₂ v₃) (c : Loose v₃ v₄) :
    vcomp (gatherSidesIso (looseId v₁) b m c (looseId v₄)).inv
        (vcomp (rightUnitor (looseId v₁ ⊙ ((b ⊙ m) ⊙ c))) (leftUnitor ((b ⊙ m) ⊙ c))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) =
      hcomp (hcomp (leftUnitor b) (cellId m)) (rightUnitor c) := by
  let v₁' : LooseBicat D := ⟨v₁⟩; let v₂' : LooseBicat D := ⟨v₂⟩
  let v₃' : LooseBicat D := ⟨v₃⟩; let v₄' : LooseBicat D := ⟨v₄⟩
  let b' : v₁' ⟶ v₂' := b; let m' : v₂' ⟶ v₃' := m; let c' : v₃' ⟶ v₄' := c
  have hbicat :
      ((α_ ((𝟙 v₁' ≫ b') ≫ m') c' (𝟙 v₄')).inv ≫
          ((((α_ (𝟙 v₁') b' m').hom ▷ c') ▷ (𝟙 v₄')) ≫
            ((α_ (𝟙 v₁') (b' ≫ m') c').hom ▷ (𝟙 v₄')))) ≫
          ((ρ_ (𝟙 v₁' ≫ ((b' ≫ m') ≫ c'))).hom ≫ (λ_ ((b' ≫ m') ≫ c')).hom) =
        ((((𝟙 v₁' ≫ b') ≫ m') ◁ (ρ_ c').hom) ≫
          ((((𝟙 v₁' ≫ b') ◁ 𝟙 m') ≫ ((λ_ b').hom ▷ m')) ▷ c')) := by
    bicategory
  rw [gatherSidesIso_inv, Globular.hcomp_eq_whiskerLeft_comp_whiskerRight
      (hcomp (leftUnitor b) (cellId m)) (rightUnitor c),
    Globular.hcomp_eq_whiskerLeft_comp_whiskerRight (leftUnitor b) (cellId m)]
  simp only [LooseBicat.hom_comp_def, LooseBicat.associator_hom, LooseBicat.associator_inv,
    LooseBicat.leftUnitor_hom, LooseBicat.rightUnitor_hom, LooseBicat.whiskerLeft_def,
    LooseBicat.whiskerRight_def, LooseBicat.hom_id_def, Globular.comp_def, Globular.whiskerLeft_def,
    Globular.whiskerRight_def, v₁', v₂', v₃', v₄', b', m', c'] at hbicat ⊢
  exact hbicat

private theorem hcomp_vcomp_gatherSidesIso_hom {v₀ v₀' v₁ v₂ v₃ v₄ v₅ v₅' : D}
    {f : v₀ ⟶ v₀'} {g : v₅ ⟶ v₅'}
    {a : Loose v₀ v₁} {a' : Loose v₀' v₁} (α : Cell a a' f (𝟙 v₁))
    (b : Loose v₁ v₂) (m : Loose v₂ v₃) (c : Loose v₃ v₄)
    {d : Loose v₄ v₅} {d' : Loose v₄ v₅'} (δ : Cell d d' (𝟙 v₄) g) :
    vcomp (hcomp (hcomp α (cellId ((b ⊙ m) ⊙ c))) δ)
        (gatherSidesIso a' b m c d').hom (Category.comp_id f) (Category.comp_id g) =
      vcomp (gatherSidesIso a b m c d).hom
        (hcomp (hcomp (hcomp α (cellId b)) (cellId m)) (hcomp (cellId c) δ))
        (Category.id_comp f) (Category.id_comp g) := by
  conv_lhs =>
    rw [gatherSidesIso_hom,
      ← PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp α (cellId ((b ⊙ m) ⊙ c))) δ)
        (hcomp (associatorInv a' (b ⊙ m) c) (cellId d')) _
        (f₁₂ := f) (g₁₂ := g) (f₂₃ := 𝟙 _) (g₂₃ := 𝟙 _),
      ← PseudoDoubleCategory.hcomp_cellId (b ⊙ m) c,
      ← PseudoDoubleCategory.interchange (hf := Category.comp_id f) (hg := Category.comp_id (𝟙 v₄))
        (hh := Category.comp_id g),
      PseudoDoubleCategory.vcomp_id δ,
      PseudoDoubleCategory.associatorInv_naturality α (cellId (b ⊙ m)) (cellId c),
      ← PseudoDoubleCategory.id_vcomp δ,
      PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.id_comp (𝟙 v₄))
        (hh := Category.id_comp g),
      PseudoDoubleCategory.vcomp_assoc (hcomp (associatorInv a (b ⊙ m) c) (cellId d))
        (hcomp (hcomp (hcomp α (cellId (b ⊙ m))) (cellId c)) δ) _
        (f₁₂ := f) (g₁₂ := g) (f₂₃ := f) (g₂₃ := g),
      ← PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp (hcomp α (cellId (b ⊙ m))) (cellId c)) δ)
        (hcomp (hcomp (associatorInv a' b m) (cellId c)) (cellId d')) _
        (f₁₂ := f) (g₁₂ := g) (f₂₃ := 𝟙 _) (g₂₃ := 𝟙 _),
      ← PseudoDoubleCategory.hcomp_cellId b m,
      ← PseudoDoubleCategory.interchange (hf := Category.comp_id f) (hg := Category.comp_id (𝟙 v₄))
        (hh := Category.comp_id g),
      PseudoDoubleCategory.vcomp_id δ,
      ← PseudoDoubleCategory.interchange (hf := Category.comp_id f) (hg := Category.comp_id (𝟙 v₃))
        (hh := Category.comp_id (𝟙 v₄)),
      PseudoDoubleCategory.vcomp_id (cellId c),
      PseudoDoubleCategory.associatorInv_naturality α (cellId b) (cellId m),
      ← PseudoDoubleCategory.id_vcomp (cellId c),
      PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.id_comp (𝟙 v₃))
        (hh := Category.id_comp (𝟙 v₄)),
      ← PseudoDoubleCategory.id_vcomp δ,
      PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.id_comp (𝟙 v₄))
        (hh := Category.id_comp g),
      PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp (associatorInv a b m) (cellId c)) (cellId d))
        (hcomp (hcomp (hcomp (hcomp α (cellId b)) (cellId m)) (cellId c)) δ)
        (associator ((a' ⊙ b) ⊙ m) c d') (f₁₂ := f) (g₁₂ := g) (f₂₃ := f) (g₂₃ := g),
      PseudoDoubleCategory.associator_naturality (hcomp (hcomp α (cellId b)) (cellId m))
        (cellId c) δ,
      ← PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp (associatorInv a b m) (cellId c)) (cellId d))
        (associator ((a ⊙ b) ⊙ m) c d) _
        (f₁₂ := 𝟙 _) (g₁₂ := 𝟙 _) (hf := Category.id_comp f) (hg := Category.id_comp g),
      ← PseudoDoubleCategory.vcomp_assoc (hcomp (associatorInv a (b ⊙ m) c) (cellId d)) _ _
        (f₁₂ := 𝟙 _) (g₁₂ := 𝟙 _) (hf := Category.id_comp f) (hg := Category.id_comp g),
      ← gatherSidesIso_hom]

private theorem associator_hcomp_vcomp_middle {v₀ v₀' v₁ v₂ v₃ v₄ v₅ v₅' : D}
    {f : v₀ ⟶ v₀'} {g : v₅ ⟶ v₅'}
    {a : Loose v₀ v₁} {a' : Loose v₀' v₁} (α : Cell a a' f (𝟙 v₁))
    (b : Loose v₁ v₂) (m : Loose v₂ v₃) (c : Loose v₃ v₄)
    {d : Loose v₄ v₅} {d' : Loose v₄ v₅'} (δ : Cell d d' (𝟙 v₄) g) :
    vcomp (hcomp (associator a (b ⊙ m) c) (cellId d))
        (hcomp (hcomp α (cellId ((b ⊙ m) ⊙ c))) δ)
        (Category.id_comp f) (Category.id_comp g) =
      vcomp (hcomp (hcomp (hcomp α (cellId (b ⊙ m))) (cellId c)) δ)
        (hcomp (associator a' (b ⊙ m) c) (cellId d'))
        (Category.comp_id f) (Category.comp_id g) := by
  conv_lhs =>
    rw [← PseudoDoubleCategory.hcomp_cellId (b ⊙ m) c,
      ← PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.id_comp (𝟙 v₄))
        (hh := Category.id_comp g),
      PseudoDoubleCategory.id_vcomp δ,
      ← PseudoDoubleCategory.associator_naturality α (cellId (b ⊙ m)) (cellId c),
      ← PseudoDoubleCategory.vcomp_id δ,
      PseudoDoubleCategory.interchange (hf := Category.comp_id f) (hg := Category.comp_id (𝟙 v₄))
        (hh := Category.comp_id g)]

private theorem associator_hcomp_vcomp_inner {v₀ v₀' v₁ v₂ v₃ v₄ v₅ v₅' : D}
    {f : v₀ ⟶ v₀'} {g : v₅ ⟶ v₅'}
    {a : Loose v₀ v₁} {a' : Loose v₀' v₁} (α : Cell a a' f (𝟙 v₁))
    (b : Loose v₁ v₂) (m : Loose v₂ v₃) (c : Loose v₃ v₄)
    {d : Loose v₄ v₅} {d' : Loose v₄ v₅'} (δ : Cell d d' (𝟙 v₄) g) :
    vcomp (hcomp (hcomp (associator a b m) (cellId c)) (cellId d))
        (hcomp (hcomp (hcomp α (cellId (b ⊙ m))) (cellId c)) δ)
        (Category.id_comp f) (Category.id_comp g) =
      vcomp (hcomp (hcomp (hcomp (hcomp α (cellId b)) (cellId m)) (cellId c)) δ)
        (hcomp (hcomp (associator a' b m) (cellId c)) (cellId d'))
        (Category.comp_id f) (Category.comp_id g) := by
  conv_lhs =>
    rw [← PseudoDoubleCategory.hcomp_cellId b m,
      ← PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.id_comp (𝟙 v₄))
        (hh := Category.id_comp g),
      PseudoDoubleCategory.id_vcomp δ,
      ← PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.id_comp (𝟙 v₃))
        (hh := Category.id_comp (𝟙 v₄)),
      PseudoDoubleCategory.id_vcomp (cellId c),
      ← PseudoDoubleCategory.associator_naturality α (cellId b) (cellId m),
      ← PseudoDoubleCategory.vcomp_id (cellId c),
      PseudoDoubleCategory.interchange (hf := Category.comp_id f) (hg := Category.comp_id (𝟙 v₃))
        (hh := Category.comp_id (𝟙 v₄)),
      ← PseudoDoubleCategory.vcomp_id δ,
      PseudoDoubleCategory.interchange (hf := Category.comp_id f) (hg := Category.comp_id (𝟙 v₄))
        (hh := Category.comp_id g)]

private theorem gatherSidesIso_inv_vcomp_hcomp {v₀ v₀' v₁ v₂ v₃ v₄ v₅ v₅' : D}
    {f : v₀ ⟶ v₀'} {g : v₅ ⟶ v₅'}
    {a : Loose v₀ v₁} {a' : Loose v₀' v₁} (α : Cell a a' f (𝟙 v₁))
    (b : Loose v₁ v₂) (m : Loose v₂ v₃) (c : Loose v₃ v₄)
    {d : Loose v₄ v₅} {d' : Loose v₄ v₅'} (δ : Cell d d' (𝟙 v₄) g) :
    vcomp (gatherSidesIso a b m c d).inv
        (hcomp (hcomp α (cellId ((b ⊙ m) ⊙ c))) δ)
        (Category.id_comp f) (Category.id_comp g) =
      vcomp (hcomp (hcomp (hcomp α (cellId b)) (cellId m)) (hcomp (cellId c) δ))
        (gatherSidesIso a' b m c d').inv
        (Category.comp_id f) (Category.comp_id g) := by
  conv_lhs =>
    rw [gatherSidesIso_inv,
      PseudoDoubleCategory.vcomp_assoc (associatorInv ((a ⊙ b) ⊙ m) c d) _
        (hcomp (hcomp α (cellId ((b ⊙ m) ⊙ c))) δ)
        (f₁₂ := 𝟙 _) (g₁₂ := 𝟙 _) (f₂₃ := f) (g₂₃ := g),
      PseudoDoubleCategory.vcomp_assoc
        (hcomp (hcomp (associator a b m) (cellId c)) (cellId d))
        (hcomp (associator a (b ⊙ m) c) (cellId d))
        (hcomp (hcomp α (cellId ((b ⊙ m) ⊙ c))) δ)
        (f₁₂ := 𝟙 _) (g₁₂ := 𝟙 _) (f₂₃ := f) (g₂₃ := g),
      associator_hcomp_vcomp_middle α b m c δ,
      ← PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp (associator a b m) (cellId c)) (cellId d))
        (hcomp (hcomp (hcomp α (cellId (b ⊙ m))) (cellId c)) δ)
        (hcomp (associator a' (b ⊙ m) c) (cellId d'))
        (f₁₂ := f) (g₁₂ := g) (f₂₃ := f) (g₂₃ := g),
      associator_hcomp_vcomp_inner α b m c δ,
      ← PseudoDoubleCategory.vcomp_assoc (associatorInv ((a ⊙ b) ⊙ m) c d) _
        (hcomp (associator a' (b ⊙ m) c) (cellId d'))
        (f₁₂ := f) (g₁₂ := g) (f₂₃ := f) (g₂₃ := g),
      ← PseudoDoubleCategory.vcomp_assoc (associatorInv ((a ⊙ b) ⊙ m) c d) _
        (hcomp (hcomp (associator a' b m) (cellId c)) (cellId d'))
        (f₁₂ := f) (g₁₂ := g) (f₂₃ := f) (g₂₃ := g),
      ← PseudoDoubleCategory.associatorInv_naturality (hcomp (hcomp α (cellId b)) (cellId m))
        (cellId c) δ,
      PseudoDoubleCategory.vcomp_assoc _ (associatorInv ((a' ⊙ b) ⊙ m) c d')
        (hcomp (hcomp (associator a' b m) (cellId c)) (cellId d'))
        (f₁₂ := f) (g₁₂ := g) (f₂₃ := 𝟙 _) (g₂₃ := 𝟙 _),
      PseudoDoubleCategory.vcomp_assoc _
        (vcomp (associatorInv ((a' ⊙ b) ⊙ m) c d')
          (hcomp (hcomp (associator a' b m) (cellId c)) (cellId d'))
          (Category.id_comp _) (Category.id_comp _))
        (hcomp (associator a' (b ⊙ m) c) (cellId d'))
        (f₁₂ := f) (g₁₂ := g) (f₂₃ := 𝟙 _) (g₂₃ := 𝟙 _),
      PseudoDoubleCategory.vcomp_assoc (associatorInv ((a' ⊙ b) ⊙ m) c d')
        (hcomp (hcomp (associator a' b m) (cellId c)) (cellId d'))
        (hcomp (associator a' (b ⊙ m) c) (cellId d'))
        (f₁₂ := 𝟙 _) (g₁₂ := 𝟙 _) (f₂₃ := 𝟙 _) (g₂₃ := 𝟙 _)]
  conv_rhs => rw [gatherSidesIso_inv]

end FiveFactorCoherence

namespace IsEquipment

variable [IsEquipment D]

section CommSq

variable {a' a b' b x' x y' y : D}
  {h : a' ⟶ a} {k : b' ⟶ b} {f : a' ⟶ x'} {g : b' ⟶ y'}
  {p : a ⟶ x} {q : b ⟶ y} {u : x' ⟶ x} {v : y' ⟶ y}

/-- The canonical globular comparison `(Conjoint.choose f).loose ⊙ (Companion.choose h).loose ⟶`
`(Companion.choose u).loose ⊙ (Conjoint.choose p).loose` associated to `s : CommSq h f p u`. -/
noncomputable def commSqComparison (s : CommSq h f p u) :
    Globular ((Conjoint.choose f).loose ⊙ (Companion.choose h).loose)
      ((Companion.choose u).loose ⊙ (Conjoint.choose p).loose) :=
  TauCeti.commSqComparison s (Companion.choose h) (Conjoint.choose f)
    (Conjoint.choose p) (Companion.choose u)

/-- Package the chosen Beck–Chevalley comparisons for commutative squares `s` and `t` into a
natural transformation `restrictFunctor h k ⋙ extendFunctor f g ⟶`
`extendFunctor p q ⋙ restrictFunctor u v`. -/
-- Exposed so `.app` reduces definitionally to `beckChevalley`.
@[expose]
noncomputable def beckChevalleyNatTrans (s : CommSq h f p u) (t : CommSq k g q v) :
    restrictFunctor h k ⋙ extendFunctor f g ⟶
      extendFunctor p q ⋙ restrictFunctor u v where
  app m := beckChevalley s t m
  naturality _ _ α := beckChevalley_naturality s t α

@[simp]
theorem beckChevalleyNatTrans_app (s : CommSq h f p u) (t : CommSq k g q v)
    (m : LooseHom a b) :
    (beckChevalleyNatTrans s t).app m = beckChevalley s t m := (rfl)

private theorem mateEquiv_beckChevalleyNatTrans_aux
    (s : CommSq h f p u) (t : CommSq k g q v) (n : LooseHom x y) :
    let cou : Globular (extend p (restrict p n q) q) n :=
      (extensionRestrictionHomEquiv p q (restrict p n q) n).symm (cellId (restrict p n q))
    vcomp (vcomp (extendCell f (restrict h (restrict p n q) k) g)
        (vcomp (beckChevalley s t (restrict p n q)) (restrictMap u v cou)
          (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id f) (Category.comp_id g))
      (restrictCell u n v) rfl rfl =
    (vcomp (restrictCell h (restrict p n q) k) (restrictCell p n q) rfl rfl).cast s.w t.w := by
  intro cou
  rw [PseudoDoubleCategory.vcomp_assoc (extendCell f _ g) _ (restrictCell u n v)
      (f₁₂ := f) (g₁₂ := g) (f₂₃ := u) (g₂₃ := v),
    PseudoDoubleCategory.vcomp_assoc (beckChevalley s t _) (restrictMap u v cou)
      (restrictCell u n v) (f₁₂ := 𝟙 x') (g₁₂ := 𝟙 y') (f₂₃ := u) (g₂₃ := v),
    restrictMap_vcomp_restrictCell,
    ← PseudoDoubleCategory.vcomp_assoc (beckChevalley s t _) (restrictCell u _ v) cou
      (f₁₂ := u) (g₁₂ := v),
    ← PseudoDoubleCategory.vcomp_assoc (extendCell f _ g)
      (vcomp (beckChevalley s t _) (restrictCell u _ v) (Category.id_comp u) (Category.id_comp v))
      cou (f₁₂ := h ≫ p) (g₁₂ := k ≫ q) (hf₁₂ := s.w.symm) (hg₁₂ := t.w.symm)
      (hf := (Category.comp_id _).trans s.w) (hg := (Category.comp_id _).trans t.w),
    extendCell_vcomp_beckChevalley_vcomp_restrictCell,
    PseudoDoubleCategory.vcomp_assoc (restrictCell h _ k) (extendCell p _ q) cou
      (f₁₂ := h ≫ p) (g₁₂ := k ≫ q) (hf := (Category.comp_id _).trans s.w)
      (hg := (Category.comp_id _).trans t.w) (hf' := s.w) (hg' := t.w),
    extendCell_vcomp_extensionRestrictionHomEquiv_symm, PseudoDoubleCategory.id_vcomp]
  exact (PseudoDoubleCategory.cast_vcomp _ _ rfl rfl s.w t.w).symm

/-- Under the extension–restriction adjunctions, the mate of `beckChevalleyNatTrans s t` is
the restriction pseudofunctoriality isomorphism `(restrictCommSqIso s t).hom`. -/
theorem mateEquiv_beckChevalleyNatTrans (s : CommSq h f p u) (t : CommSq k g q v) :
    CategoryTheory.mateEquiv (extensionRestrictionAdjunction p q)
        (extensionRestrictionAdjunction f g) (beckChevalleyNatTrans s t) =
      (restrictCommSqIso s t).hom := by
  ext n
  rw [CategoryTheory.mateEquiv_apply]
  dsimp only [NatTrans.comp_app, Functor.leftUnitor_hom_app,
    Functor.rightUnitor_inv_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app]
  simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Category.id_comp,
    Category.comp_id]
  rw [← Functor.map_comp, ← Adjunction.homEquiv_unit, extensionRestrictionAdjunction_homEquiv]
  erw [extensionRestrictionHomEquiv_eq_iff, beckChevalleyNatTrans_app, LooseHom.comp_def]
  apply IsCartesianCell.vcomp_ext (restrictCell u n v) rfl rfl
  refine (PseudoDoubleCategory.vcomp_assoc ((restrictCommSqIso s t).hom.app n)
      (restrictCell f (restrict u n v) g) (restrictCell u n v)
      (f₁₂ := f) (g₁₂ := g) (f₂₃ := f ≫ u) (g₂₃ := g ≫ v)).trans ?_
  rw [restrictCommSqIso_hom_app_vcomp s t n]
  symm
  let cou : Globular (extend p (restrict p n q) q) n :=
    (extensionRestrictionHomEquiv p q (restrict p n q) n).symm (cellId (restrict p n q))
  have hcou : (restrictFunctor u v).map ((extensionRestrictionAdjunction p q).counit.app n) =
      restrictMap u v cou := by
    rw [restrictFunctor_map]
    erw [extensionRestrictionAdjunction_counit_app p q n]
    rfl
  refine Eq.trans ?_ (mateEquiv_beckChevalleyNatTrans_aux s t n)
  exact congrArg (fun α : Globular (restrict u (extend p (restrict p n q) q) v) (restrict u n v) ↦
    vcomp (vcomp (extendCell f (restrict h (restrict p n q) k) g)
        (vcomp (beckChevalley s t (restrict p n q)) α
          (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id f) (Category.comp_id g))
      (restrictCell u n v) rfl rfl) hcou

private theorem extendCell_vcomp_extendCommSqIso_inv_app
    (s : CommSq h f p u) (t : CommSq k g q v) (m : LooseHom a' b') :
    vcomp (vcomp (extendCell f m g) (extendCell u (extend f m g) v) rfl rfl)
        ((extendCommSqIso s t).inv.app m) (Category.comp_id _) (Category.comp_id _) =
      (vcomp (extendCell h m k) (extendCell p (extend h m k) q) rfl rfl).cast s.w t.w := by
  have hi : ((extendCommSqIso s t).hom.app m) ≫ ((extendCommSqIso s t).inv.app m) = 𝟙 _ := by
    rw [← NatTrans.comp_app, Iso.hom_inv_id, NatTrans.id_app]
  have hc := congrArg
    (vcomp · ((extendCommSqIso s t).inv.app m) (Category.comp_id _) (Category.comp_id _))
    (extendCell_vcomp_extendCommSqIso_hom_app s t m)
  erw [PseudoDoubleCategory.vcomp_assoc _ ((extendCommSqIso s t).hom.app m)
      ((extendCommSqIso s t).inv.app m) (f₂₃ := 𝟙 _) (g₂₃ := 𝟙 _)] at hc
  erw [← LooseHom.comp_def, hi, LooseHom.id_def, PseudoDoubleCategory.vcomp_id,
    PseudoDoubleCategory.vcomp_cast_left] at hc
  apply (Cell.cast_inj s.w.symm t.w.symm).mp
  refine (PseudoDoubleCategory.cast_vcomp
      (vcomp (extendCell f m g) (extendCell u (extend f m g) v) rfl rfl)
      ((extendCommSqIso s t).inv.app m) (Category.comp_id _) (Category.comp_id _)
      s.w.symm t.w.symm).trans ?_
  exact hc.symm.trans ((Cell.cast_cast _ _ _ _ _).trans (Cell.cast_rfl _)).symm

private theorem mateEquiv_extendCommSqIso_inv_tail
    (h : a' ⟶ a) (k : b' ⟶ b) (p : a ⟶ x) (q : b ⟶ y) (m : LooseHom a b) :
    let cou : Globular (extend h (restrict h m k) k) m :=
      (extensionRestrictionHomEquiv h k (restrict h m k) m).symm (cellId (restrict h m k))
    vcomp (vcomp (extendCell h (restrict h m k) k)
        (extendCell p (extend h (restrict h m k) k) q) rfl rfl)
      (extendMap p q cou) (Category.comp_id _) (Category.comp_id _) =
    vcomp (restrictCell h m k) (extendCell p m q) rfl rfl := by
  intro cou
  rw [PseudoDoubleCategory.vcomp_assoc (extendCell h (restrict h m k) k)
      (extendCell p _ q) (extendMap p q cou)
      (f₁₂ := h ≫ p) (g₁₂ := k ≫ q) (f₂₃ := p) (g₂₃ := q),
    extendCell_vcomp_extendMap p q cou,
    ← PseudoDoubleCategory.vcomp_assoc (extendCell h (restrict h m k) k) cou
      (extendCell p m q) (f₁₂ := h) (g₁₂ := k) (f₂₃ := p) (g₂₃ := q),
    extendCell_vcomp_extensionRestrictionHomEquiv_symm, PseudoDoubleCategory.id_vcomp]

private theorem mateEquiv_extendCommSqIso_inv_aux
    (s : CommSq h f p u) (t : CommSq k g q v) (m : LooseHom a b) :
    let cou : Globular (extend h (restrict h m k) k) m :=
      (extensionRestrictionHomEquiv h k (restrict h m k) m).symm (cellId (restrict h m k))
    vcomp (extendCell f (restrict h m k) g)
        (vcomp (extendCell u (extend f (restrict h m k) g) v)
          (vcomp ((extendCommSqIso s t).inv.app (restrict h m k)) (extendMap p q cou)
            (Category.id_comp _) (Category.id_comp _))
          (Category.comp_id u) (Category.comp_id v))
        s.w.symm t.w.symm =
      vcomp (restrictCell h m k) (extendCell p m q) rfl rfl := by
  intro cou
  erw [← PseudoDoubleCategory.vcomp_assoc
      (extendCell f (restrict h m k) g) (extendCell u _ v) _
      (f₁₂ := f ≫ u) (g₁₂ := g ≫ v)
      (hf := (Category.comp_id _).trans s.w.symm)
      (hg := (Category.comp_id _).trans t.w.symm)
      (hf' := s.w.symm) (hg' := t.w.symm),
    ← PseudoDoubleCategory.vcomp_assoc
      (vcomp (extendCell f (restrict h m k) g) (extendCell u _ v) rfl rfl)
      ((extendCommSqIso s t).inv.app (restrict h m k)) (extendMap p q cou)
      (f₁₂ := f ≫ u) (g₁₂ := g ≫ v)
      (hf := (Category.comp_id _).trans s.w.symm)
      (hg := (Category.comp_id _).trans t.w.symm)
      (hf' := (Category.comp_id _).trans s.w.symm)
      (hg' := (Category.comp_id _).trans t.w.symm),
    extendCell_vcomp_extendCommSqIso_inv_app, PseudoDoubleCategory.vcomp_cast_left]
  exact mateEquiv_extendCommSqIso_inv_tail h k p q m

/-- Under the extension–restriction adjunctions, the mate of `(extendCommSqIso s t).inv` is
`beckChevalleyNatTrans s t`. -/
theorem mateEquiv_extendCommSqIso_inv (s : CommSq h f p u) (t : CommSq k g q v) :
    CategoryTheory.mateEquiv (extensionRestrictionAdjunction h k)
        (extensionRestrictionAdjunction u v) (extendCommSqIso s t).inv =
      beckChevalleyNatTrans s t := by
  ext m
  rw [CategoryTheory.mateEquiv_apply]
  dsimp only [NatTrans.comp_app, Functor.leftUnitor_hom_app,
    Functor.rightUnitor_inv_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, beckChevalleyNatTrans_app]
  simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Category.id_comp,
    Category.comp_id]
  rw [← Functor.map_comp, ← Adjunction.homEquiv_unit, extensionRestrictionAdjunction_homEquiv]
  apply beckChevalley_unique s t m
  erw [extensionRestrictionHomEquiv_vcomp, LooseHom.comp_def]
  let cou : Globular (extend h (restrict h m k) k) m :=
    (extensionRestrictionHomEquiv h k (restrict h m k) m).symm (cellId (restrict h m k))
  have hcou : (extendFunctor p q).map ((extensionRestrictionAdjunction h k).counit.app m) =
      extendMap p q cou := by
    rw [extendFunctor_map]
    erw [extensionRestrictionAdjunction_counit_app h k m]
    rfl
  refine Eq.trans ?_ (mateEquiv_extendCommSqIso_inv_aux s t m)
  exact congrArg (fun α : Globular (extend p (extend h (restrict h m k) k) q) (extend p m q) ↦
    vcomp (extendCell f (restrict h m k) g)
      (vcomp (extendCell u (extend f (restrict h m k) g) v)
        (vcomp ((extendCommSqIso s t).inv.app (restrict h m k)) α
          (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id u) (Category.comp_id v))
      s.w.symm t.w.symm) hcou

private theorem extendCell_vcomp_gatherSidesIso_hom (m : Loose a b) :
    vcomp (extendCell f (restrict h m k) g)
        (gatherSidesIso (Conjoint.choose f).loose (Companion.choose h).loose m
          (Conjoint.choose k).loose (Companion.choose g).loose).hom
        (Category.comp_id f) (Category.comp_id g) =
      hcomp
        (hcomp (Extension.ofConjointLeft (Conjoint.choose f) (Companion.choose h).loose).cell
          (cellId m))
        (Extension.ofCompanionRight (Conjoint.choose k).loose (Companion.choose g)).cell := by
  let H := Companion.choose h; let K' := Conjoint.choose k
  let F' := Conjoint.choose f; let G := Companion.choose g
  erw [extendCell_eq, PseudoDoubleCategory.vcomp_assoc _
      (hcomp (hcomp F'.unit (cellId ((H.loose ⊙ m) ⊙ K'.loose))) G.unit) _
      (f₁₂ := f) (g₁₂ := g) (f₂₃ := f) (g₂₃ := g)]
  dsimp only [restrict]
  rw [hcomp_vcomp_gatherSidesIso_hom F'.unit H.loose m K'.loose G.unit,
    ← PseudoDoubleCategory.vcomp_assoc
      (vcomp (leftUnitorInv _) (rightUnitorInv _) (Category.id_comp _) (Category.id_comp _))
      (gatherSidesIso (looseId a') H.loose m K'.loose (looseId b')).hom _
      (f₁₂ := 𝟙 _) (g₁₂ := 𝟙 _) (hf := Category.id_comp f) (hg := Category.id_comp g),
    unitorInv_vcomp_gatherSidesIso_hom H.loose m K'.loose,
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.id_comp (𝟙 b))
      (hh := Category.id_comp g),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.id_comp (𝟙 a))
      (hh := Category.id_comp (𝟙 b)),
    PseudoDoubleCategory.id_vcomp (cellId m)]
  erw [← Extension.ofConjointLeft_cell F' H.loose, ← Extension.ofCompanionRight_cell K'.loose G]
  rfl

private theorem gatherSidesIso_inv_vcomp_restrictCell (m : Loose a b) :
    vcomp
        (gatherSidesIso (Companion.choose u).loose (Conjoint.choose p).loose m
          (Companion.choose q).loose (Conjoint.choose v).loose).inv
        (restrictCell u (extend p m q) v) (Category.id_comp u) (Category.id_comp v) =
      hcomp
        (hcomp (Restriction.ofCompanionLeft (Companion.choose u) (Conjoint.choose p).loose).cell
          (cellId m))
        (Restriction.ofConjointRight (Companion.choose q).loose (Conjoint.choose v)).cell := by
  let P' := Conjoint.choose p; let Q := Companion.choose q
  let U := Companion.choose u; let V' := Conjoint.choose v
  erw [restrictCell_eq,
    PseudoDoubleCategory.vcomp_assoc (f₁₂ := u) (g₁₂ := v) (f₂₃ := 𝟙 x) (g₂₃ := 𝟙 y),
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := u) (g₁₂ := v) (f₂₃ := u) (g₂₃ := v)]
  dsimp only [extend]
  rw [gatherSidesIso_inv_vcomp_hcomp U.counit P'.loose m Q.loose V'.counit,
    PseudoDoubleCategory.vcomp_assoc
      (hcomp (hcomp (hcomp U.counit (cellId P'.loose)) (cellId m))
        (hcomp (cellId Q.loose) V'.counit))
      (gatherSidesIso (looseId x) P'.loose m Q.loose (looseId y)).inv
      (vcomp (rightUnitor _) (leftUnitor _) (Category.id_comp _) (Category.id_comp _))
      (f₁₂ := u) (g₁₂ := v) (f₂₃ := 𝟙 _) (g₂₃ := 𝟙 _),
    gatherSidesIso_inv_vcomp_unitor P'.loose m Q.loose]
  erw [← PseudoDoubleCategory.interchange (hf := Category.comp_id u) (hg := Category.comp_id (𝟙 b))
      (hh := Category.comp_id v),
    ← PseudoDoubleCategory.interchange (hf := Category.comp_id u) (hg := Category.comp_id (𝟙 a))
      (hh := Category.comp_id (𝟙 b)),
    PseudoDoubleCategory.vcomp_id (cellId m),
    ← Restriction.ofCompanionLeft_cell U P'.loose,
    ← Restriction.ofConjointRight_cell Q.loose V']
  rfl

private theorem restrictCell_vcomp_extendCell_eq (m : Loose a b) :
    vcomp (restrictCell h m k) (extendCell p m q) rfl rfl =
      vcomp (hcomp (hcomp (Companion.choose h).counit (cellId m)) (Conjoint.choose k).counit)
        (hcomp (hcomp (Conjoint.choose p).unit (cellId m)) (Companion.choose q).unit) rfl rfl := by
  let H := Companion.choose h; let K' := Conjoint.choose k
  let P' := Conjoint.choose p; let Q := Companion.choose q
  rw [restrictCell_eq, extendCell_eq]
  dsimp only [restrict, extend]
  rw [PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp H.counit (cellId m)) K'.counit)
      (rightUnitor (looseId a ⊙ m)) (leftUnitor m)
      (f₁₂ := h) (g₁₂ := k) (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b),
    PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp H.counit (cellId m)) K'.counit) _ _
      (f₁₂ := h) (g₁₂ := k) (f₂₃ := p) (g₂₃ := q)]
  rw [← PseudoDoubleCategory.vcomp_assoc
      (vcomp (rightUnitor (looseId a ⊙ m)) (leftUnitor m) (Category.id_comp _) (Category.id_comp _))
      _ (hcomp (hcomp P'.unit (cellId m)) Q.unit)
      (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b) (f₂₃ := p) (g₂₃ := q),
    PseudoDoubleCategory.vcomp_assoc (rightUnitor (looseId a ⊙ m)) (leftUnitor m)
      (vcomp (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m))
        (Category.id_comp _) (Category.id_comp _))
      (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b) (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b),
    ← PseudoDoubleCategory.vcomp_assoc (leftUnitor m) (leftUnitorInv m)
      (rightUnitorInv (looseId a ⊙ m)) (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b),
    PseudoDoubleCategory.leftUnitor_vcomp_inv, PseudoDoubleCategory.id_vcomp,
    PseudoDoubleCategory.rightUnitor_vcomp_inv, PseudoDoubleCategory.id_vcomp]

/-- Express `IsEquipment.beckChevalley` via horizontal composition of the single-square
comparisons `commSqComparison s`, `cellId m`, and `commSqComparison t.flip`. -/
theorem beckChevalley_eq_hcomp (s : CommSq h f p u) (t : CommSq k g q v) (m : LooseHom a b) :
    beckChevalley s t m =
      vcomp
        (vcomp
          (gatherSidesIso (Conjoint.choose f).loose (Companion.choose h).loose m
            (Conjoint.choose k).loose (Companion.choose g).loose).hom
          (hcomp (hcomp (commSqComparison s) (cellId m)) (commSqComparison t.flip))
          (Category.id_comp _) (Category.id_comp _))
        (gatherSidesIso (Companion.choose u).loose (Conjoint.choose p).loose m
          (Companion.choose q).loose (Conjoint.choose v).loose).inv
        (Category.id_comp _) (Category.id_comp _) := by
  symm
  apply beckChevalley_unique s t m
  let H := Companion.choose h; let K' := Conjoint.choose k
  let F' := Conjoint.choose f; let G := Companion.choose g
  let P' := Conjoint.choose p; let Q := Companion.choose q
  let U := Companion.choose u; let V' := Conjoint.choose v
  erw [PseudoDoubleCategory.vcomp_assoc
      (vcomp (gatherSidesIso F'.loose H.loose m K'.loose G.loose).hom
        (hcomp (hcomp (commSqComparison s) (cellId m)) (commSqComparison t.flip))
        (Category.id_comp _) (Category.id_comp _))
      (gatherSidesIso U.loose P'.loose m Q.loose V'.loose).inv
      (restrictCell u (extend p m q) v) (f₁₂ := 𝟙 x') (g₁₂ := 𝟙 y') (f₂₃ := u) (g₂₃ := v),
    gatherSidesIso_inv_vcomp_restrictCell,
    PseudoDoubleCategory.vcomp_assoc
      (gatherSidesIso F'.loose H.loose m K'.loose G.loose).hom
      (hcomp (hcomp (commSqComparison s) (cellId m)) (commSqComparison t.flip)) _
      (f₁₂ := 𝟙 x') (g₁₂ := 𝟙 y') (f₂₃ := u) (g₂₃ := v),
    ← PseudoDoubleCategory.vcomp_assoc (extendCell f (restrict h m k) g)
      (gatherSidesIso F'.loose H.loose m K'.loose G.loose).hom _
      (f₁₂ := f) (g₁₂ := g) (f₂₃ := u) (g₂₃ := v)
      (hf := s.w.symm) (hg := t.w.symm) (hf' := s.w.symm) (hg' := t.w.symm),
    extendCell_vcomp_gatherSidesIso_hom]
  erw [← PseudoDoubleCategory.interchange (hf := Category.id_comp u)
      (hg := Category.id_comp (𝟙 b)) (hh := Category.id_comp v),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp u) (hg := Category.id_comp (𝟙 a))
      (hh := Category.id_comp (𝟙 b)),
    PseudoDoubleCategory.id_vcomp (cellId m),
    ← PseudoDoubleCategory.interchange (hf := s.w.symm) (hg := Category.id_comp (𝟙 b))
      (hh := t.w.symm),
    ← PseudoDoubleCategory.interchange (hf := s.w.symm) (hg := rfl) (hh := Category.id_comp (𝟙 b)),
    extension_vcomp_commSqComparison_vcomp_restriction s H F' P' U,
    extensionRight_vcomp_commSqComparison_flip_vcomp_restrictionRight t G K' V' Q]
  have hinter :
      hcomp (hcomp (vcomp H.counit P'.unit rfl rfl)
          (vcomp (cellId m) (cellId m) rfl (Category.id_comp (𝟙 b))))
        (vcomp K'.counit Q.unit (Category.id_comp (𝟙 b)) rfl) =
      vcomp (hcomp (hcomp H.counit (cellId m)) K'.counit)
        (hcomp (hcomp P'.unit (cellId m)) Q.unit) rfl rfl := by
    rw [PseudoDoubleCategory.interchange (hf := rfl) (hg := rfl)
        (hh := Category.id_comp (𝟙 b)),
      PseudoDoubleCategory.interchange (hf := rfl) (hg := Category.id_comp (𝟙 b)) (hh := rfl)]
  exact hinter.trans (restrictCell_vcomp_extendCell_eq m).symm

end CommSq

end IsEquipment

end TauCeti
