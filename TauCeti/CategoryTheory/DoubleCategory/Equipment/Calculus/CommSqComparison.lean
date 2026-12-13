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
companion composition isomorphism
`Companion.commSqCompIso s H F P U : H.loose ⊙ P.loose ≅ F.loose ⊙ U.loose`.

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
theorem ofConjointLeft_cell_vcomp_commSqComparison_vcomp_ofCompanionLeft_cell (s : CommSq h f p u)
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
    vcomp (hcomp (Companion.commSqCompIso s H F P U).hom (cellId P'.loose))
        (Restriction.ofCompanionLeft (F.comp U) P'.loose).cell
        ((Category.id_comp (f ≫ u)).trans s.w.symm) (Category.id_comp (𝟙 a)) =
      (Restriction.ofCompanionLeft (H.comp P) P'.loose).cell := by
  rw [Restriction.ofCompanionLeft_cell, Restriction.ofCompanionLeft_cell]
  -- Interchange the companion comparison with `cellId P'.loose`, then cancel via
  -- `Companion.commSqCompIso_hom_vcomp_counit`.
  have hmid :
      (vcomp (hcomp (Companion.commSqCompIso s H F P U).hom (cellId P'.loose))
          (hcomp (F.comp U).counit (cellId P'.loose))
          ((Category.id_comp (f ≫ u)).trans s.w.symm) (Category.id_comp (𝟙 a)) :
        Cell ((H.loose ⊙ P.loose) ⊙ P'.loose) (looseId x ⊙ P'.loose) (h ≫ p) (𝟙 a)) =
        hcomp (H.comp P).counit (cellId P'.loose) := by
    refine (PseudoDoubleCategory.interchange (Companion.commSqCompIso s H F P U).hom
        (F.comp U).counit (cellId P'.loose) (cellId P'.loose)
        (g'' := 𝟙 x) (hf := (Category.id_comp (f ≫ u)).trans s.w.symm)
        (hg := by simp) (hh := Category.id_comp (𝟙 a))).symm.trans ?_
    rw [PseudoDoubleCategory.id_vcomp, Companion.commSqCompIso_hom_vcomp_counit]
    rfl
  exact (PseudoDoubleCategory.vcomp_vcomp_globular
      (hcomp (Companion.commSqCompIso s H F P U).hom (cellId P'.loose))
      (hcomp (F.comp U).counit (cellId P'.loose)) (leftUnitor P'.loose)
      (f₁₂ := h ≫ p) (g₁₂ := 𝟙 a)
      (hf₁₂ := (Category.id_comp (f ≫ u)).trans s.w.symm) (hg₁₂ := Category.id_comp _)).symm.trans
    (congrArg (vcomp · (leftUnitor P'.loose) (Category.comp_id (h ≫ p)) (Category.comp_id (𝟙 a)))
      hmid)

private theorem homEquiv₂_vcomp_ofCompanionLeft_comp_counit_mid {a' a x' x : D}
    {h : a' ⟶ a} {f : a' ⟶ x'} {p : a ⟶ x} {u : x' ⟶ x}
    (s : CommSq h f p u) (H : Companion h) (F : Companion f)
    (P : Companion p) (P' : Conjoint p) (U : Companion u) :
    vcomp
        (vcomp (associatorInv H.loose P.loose P'.loose)
          (hcomp (Companion.commSqCompIso s H F P U).hom (cellId P'.loose))
          (Category.id_comp _) (Category.id_comp _))
        (Restriction.ofCompanionLeft (F.comp U) P'.loose).cell
        ((Category.id_comp (f ≫ u)).trans s.w.symm) (Category.id_comp _) =
      vcomp (associatorInv H.loose P.loose P'.loose)
        (Restriction.ofCompanionLeft (H.comp P) P'.loose).cell
        (Category.id_comp _) (Category.id_comp _) :=
  (PseudoDoubleCategory.globular_vcomp_vcomp (associatorInv H.loose P.loose P'.loose) _ _
      ((Category.id_comp (f ≫ u)).trans s.w.symm) (Category.id_comp _)).trans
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
            (hcomp (Companion.commSqCompIso s H F P U).hom (cellId P'.loose))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Restriction.ofCompanionLeft (F.comp U) P'.loose).cell
        ((Category.id_comp (f ≫ u)).trans s.w.symm) (Category.id_comp _) =
      vcomp (rightUnitor H.loose) (vcomp H.counit P'.unit rfl (Category.comp_id (𝟙 a)))
        (Category.id_comp (h ≫ p)) (Category.id_comp _) := by
  -- Reduce the right-hand comparison to `H.comp P`, cancel `associatorInv`/`associator`,
  -- slide `P.adjunction.unit` past `ofCompanionLeft`, and cancel with `P'.unit`.
  refine (PseudoDoubleCategory.globular_vcomp_vcomp
      (hcomp (cellId H.loose) (P.adjunction P').unit) _ _
      ((Category.id_comp (f ≫ u)).trans s.w.symm) (Category.id_comp _)).trans ?_
  rw [homEquiv₂_vcomp_ofCompanionLeft_comp_counit_mid s H F P P' U,
    ← associator_vcomp_ofCompanionLeft_vcomp_ofCompanionLeft H P P'.loose,
    ← PseudoDoubleCategory.globular_vcomp_vcomp (associatorInv H.loose P.loose P'.loose),
    PseudoDoubleCategory.associatorInv_vcomp, PseudoDoubleCategory.id_vcomp,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId H.loose) (P.adjunction P').unit)
      (Restriction.ofCompanionLeft H (P.loose ⊙ P'.loose)).cell
      (Restriction.ofCompanionLeft P P'.loose).cell (f₁₂ := h) (g₁₂ := 𝟙 a)]
  -- `erw` unfolds `Restriction.ofCompanionLeft.loose` across `vcomp_assoc` and
  -- `adjunction_unit_vcomp_ofCompanionLeft_cell`.
  erw [Restriction.hcomp_vcomp_ofCompanionLeft_cell,
    PseudoDoubleCategory.vcomp_assoc _ (P.adjunction P').unit
      (Restriction.ofCompanionLeft P P'.loose).cell
      (f₁₂ := h) (g₁₂ := 𝟙 a) (f₂₃ := p) (g₂₃ := 𝟙 a)
      (hf₁₂ := Category.comp_id h) (hg₁₂ := Category.comp_id (𝟙 a))
      (hf₂₃ := Category.id_comp p) (hg₂₃ := Category.id_comp (𝟙 a))
      (hf := rfl) (hg := Category.id_comp (𝟙 a))
      (hf' := rfl) (hg' := Category.comp_id (𝟙 a)),
    adjunction_unit_vcomp_ofCompanionLeft_cell P P',
    Restriction.ofCompanionLeft_looseId_cell H,
    PseudoDoubleCategory.vcomp_assoc (rightUnitor H.loose) H.counit P'.unit
      (f₁₂ := h) (g₁₂ := 𝟙 a) (f₂₃ := h ≫ p) (g₂₃ := 𝟙 a)]

private theorem homEquiv₂_vcomp_ofCompanionLeft_comp_counit {a' a x' x : D}
    {h : a' ⟶ a} {f : a' ⟶ x'} {p : a ⟶ x} {u : x' ⟶ x}
    (s : CommSq h f p u) (H : Companion h) (F : Companion f)
    (P : Companion p) (P' : Conjoint p) (U : Companion u) :
    vcomp ((P.adjunction P').homEquiv₂ (Companion.commSqCompIso s H F P U).hom)
        (Restriction.ofCompanionLeft (F.comp U) P'.loose).cell
        ((Category.id_comp (f ≫ u)).trans s.w.symm) (Category.id_comp (𝟙 a)) =
      vcomp H.counit P'.unit rfl (Category.comp_id (𝟙 a)) := by
  rw [Bicategory.Adjunction.homEquiv₂_apply]
  simp only [LooseBicat.hom_comp_def, LooseBicat.rightUnitor_inv, LooseBicat.associator_inv,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def]
  refine (PseudoDoubleCategory.globular_vcomp_vcomp (rightUnitorInv H.loose) _ _
      ((Category.id_comp (f ≫ u)).trans s.w.symm) (Category.id_comp _)).trans ?_
  rw [homEquiv₂_vcomp_ofCompanionLeft_comp_counit_inner s H F P P' U,
    ← PseudoDoubleCategory.globular_vcomp_vcomp,
    PseudoDoubleCategory.rightUnitorInv_vcomp, PseudoDoubleCategory.id_vcomp]

/-- `commSqComparison s H F' P' U` is the bicategorical mate in `LooseBicat D` of the
companion composition isomorphism `Companion.commSqCompIso s H F P U`. -/
theorem commSqComparison_eq_mateEquiv (s : CommSq h f p u)
    (H : Companion h) (F : Companion f) (F' : Conjoint f)
    (P : Companion p) (P' : Conjoint p) (U : Companion u) :
    commSqComparison s H F' P' U =
      Bicategory.mateEquiv (B := LooseBicat D) (F.adjunction F') (P.adjunction P')
        (Companion.commSqCompIso s H F P U).hom := by
  symm
  apply commSqComparison_unique s H F' P' U
  let β : Globular H.loose (F.loose ⊙ (U.loose ⊙ P'.loose)) :=
    vcomp ((P.adjunction P').homEquiv₂ (Companion.commSqCompIso s H F P U).hom)
      (associator F.loose U.loose P'.loose) (Category.id_comp _) (Category.id_comp _)
  let α : Globular (F'.loose ⊙ H.loose) (U.loose ⊙ P'.loose) := (F.adjunction F').homEquiv₁ β
  have hme :
      Bicategory.mateEquiv (B := LooseBicat D) (F.adjunction F') (P.adjunction P')
        (Companion.commSqCompIso s H F P U).hom = α := by
    rw [Bicategory.mateEquiv_apply]
    simp only [LooseBicat.hom_comp_def, LooseBicat.associator_hom]
    rfl
  rw [hme]
  refine (PseudoDoubleCategory.vcomp_globular_vcomp
      (Extension.ofConjointLeft F' H.loose).cell α
      (Restriction.ofCompanionLeft U P'.loose).cell
      (hf := s.w.symm) (hg := rfl)).symm.trans ?_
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
      ((P.adjunction P').homEquiv₂ (Companion.commSqCompIso s H F P U).hom)
      (associator F.loose U.loose P'.loose) _
      (f₁₂ := 𝟙 a') (g₁₂ := 𝟙 a) (f₂₃ := f ≫ u) (g₂₃ := 𝟙 a)
      (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _)
      (hf₂₃ := Category.id_comp (f ≫ u)) (hg₂₃ := Category.comp_id (𝟙 a))
      (hf := (Category.id_comp (f ≫ u)).trans s.w.symm) (hg := rfl)
      (hf' := (Category.id_comp (f ≫ u)).trans s.w.symm) (hg' := rfl)).trans ?_
  rw [associator_vcomp_ofCompanionLeft_vcomp_ofCompanionLeft F U P'.loose]
  have hc := congrArg (Cell.cast · rfl (Category.id_comp (𝟙 a)).symm)
    (homEquiv₂_vcomp_ofCompanionLeft_comp_counit s H F P P' U)
  -- `((F.adjunction F').homEquiv₂ ...)` and `vcomp` endpoints match `cast_vcomp` on `erw`.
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

private theorem ofCompanionRight_cell_vcomp_ofConjointRight_cell_counit {b' b y' y : D}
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
  -- `erw` unfolds `Restriction.ofConjointRight.loose` / `Restriction.ofCompanionLeft.loose`.
  erw [PseudoDoubleCategory.globular_vcomp_vcomp,
    ofConjointRight_cell_vcomp_companion_counit Q V',
    ← PseudoDoubleCategory.globular_vcomp_vcomp]

private theorem ofCompanionRight_cell_vcomp_commSqComparison_flip_reduce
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
  rw [ofConjointLeft_cell_vcomp_commSqComparison_vcomp_ofCompanionLeft_cell t.flip G K' V' Q] at h2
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
theorem ofCompanionRight_cell_vcomp_commSqComparison_flip_vcomp_ofConjointRight_cell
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
  rw [hrhs, ofCompanionRight_cell_vcomp_ofConjointRight_cell_counit t G K' V' Q]
  refine (ofCompanionRight_cell_vcomp_commSqComparison_flip_reduce t G K' V' Q).trans ?_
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

private theorem gatherSidesIso_symm_trans_unitor {v₁ v₂ v₃ v₄ : D}
    (b : Loose v₁ v₂) (m : Loose v₂ v₃) (c : Loose v₃ v₄) :
    ((gatherSidesIso (looseId v₁) b m c (looseId v₄)).symm.trans
        ((rightUnitorIso (looseId v₁ ⊙ ((b ⊙ m) ⊙ c))).trans (leftUnitorIso ((b ⊙ m) ⊙ c)) :
          GlobularIso _ _) : GlobularIso _ _) =
      (((leftUnitorIso b).hcomp (CellIso.refl m) : GlobularIso _ _).hcomp (rightUnitorIso c) :
        GlobularIso _ _) := by
  apply CellIso.ext_hom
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
  simp only [CellIso.trans_hom, CellIso.symm_hom, CellIso.hcomp_hom, CellIso.refl_hom,
    leftUnitorIso_hom, rightUnitorIso_hom, gatherSidesIso_inv]
  rw [Globular.hcomp_eq_whiskerLeft_comp_whiskerRight (hcomp (leftUnitor b) (cellId m))
      (rightUnitor c),
    Globular.hcomp_eq_whiskerLeft_comp_whiskerRight (leftUnitor b) (cellId m)]
  simp only [LooseBicat.hom_comp_def, LooseBicat.associator_hom, LooseBicat.associator_inv,
    LooseBicat.leftUnitor_hom, LooseBicat.rightUnitor_hom, LooseBicat.whiskerLeft_def,
    LooseBicat.whiskerRight_def, LooseBicat.hom_id_def, Globular.comp_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def, v₁', v₂', v₃', v₄', b', m', c']
    at hbicat ⊢
  exact hbicat

private theorem unitorInv_vcomp_gatherSidesIso_hom {v₁ v₂ v₃ v₄ : D}
    (b : Loose v₁ v₂) (m : Loose v₂ v₃) (c : Loose v₃ v₄) :
    vcomp
        (vcomp (leftUnitorInv ((b ⊙ m) ⊙ c)) (rightUnitorInv (looseId v₁ ⊙ ((b ⊙ m) ⊙ c)))
          (Category.id_comp _) (Category.id_comp _))
        (gatherSidesIso (looseId v₁) b m c (looseId v₄)).hom
        (Category.id_comp _) (Category.id_comp _) =
      hcomp (hcomp (leftUnitorInv b) (cellId m)) (rightUnitorInv c) := by
  simpa only [CellIso.trans_inv, CellIso.symm_inv, CellIso.hcomp_inv, CellIso.refl_inv,
    leftUnitorIso_inv, rightUnitorIso_inv] using
    congrArg CellIso.inv (gatherSidesIso_symm_trans_unitor b m c)

private theorem gatherSidesIso_inv_vcomp_unitor {v₁ v₂ v₃ v₄ : D}
    (b : Loose v₁ v₂) (m : Loose v₂ v₃) (c : Loose v₃ v₄) :
    vcomp (gatherSidesIso (looseId v₁) b m c (looseId v₄)).inv
        (vcomp (rightUnitor (looseId v₁ ⊙ ((b ⊙ m) ⊙ c))) (leftUnitor ((b ⊙ m) ⊙ c))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) =
      hcomp (hcomp (leftUnitor b) (cellId m)) (rightUnitor c) := by
  simpa only [CellIso.trans_hom, CellIso.symm_hom, CellIso.hcomp_hom, CellIso.refl_hom,
    leftUnitorIso_hom, rightUnitorIso_hom] using
    congrArg CellIso.hom (gatherSidesIso_symm_trans_unitor b m c)

private theorem vcomp_hcomp_cellId_eq_of_vcomp_eq {v₀ v₀' v₄ v₅ v₅' : D}
    {f : v₀ ⟶ v₀'} {g : v₅ ⟶ v₅'}
    {u₁ u₂ : Loose v₀ v₄} {u₁' u₃ : Loose v₀' v₄}
    {X : Cell u₁ u₁' f (𝟙 v₄)} {Y : Cell u₁' u₃ (𝟙 v₀') (𝟙 v₄)}
    {X' : Globular u₁ u₂} {Y' : Cell u₂ u₃ f (𝟙 v₄)}
    {d : Loose v₄ v₅} {d' : Loose v₄ v₅'} (δ : Cell d d' (𝟙 v₄) g)
    (h : vcomp X Y (Category.comp_id f) (Category.comp_id (𝟙 v₄)) =
      vcomp X' Y' (Category.id_comp f) (Category.id_comp (𝟙 v₄))) :
    vcomp (hcomp X δ) (hcomp Y (cellId d')) (Category.comp_id f) (Category.comp_id g) =
      vcomp (hcomp X' (cellId d)) (hcomp Y' δ) (Category.id_comp f) (Category.id_comp g) := by
  rw [← PseudoDoubleCategory.interchange X Y δ (cellId d') (Category.comp_id f)
      (Category.comp_id (𝟙 v₄)) (Category.comp_id g),
    ← PseudoDoubleCategory.interchange X' Y' (cellId d) δ (Category.id_comp f)
      (Category.id_comp (𝟙 v₄)) (Category.id_comp g),
    PseudoDoubleCategory.vcomp_id δ, PseudoDoubleCategory.id_vcomp δ, h]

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
  -- Slide `α` and `δ` past the three associators of `gatherSidesIso.hom`:
  -- first `associatorInv a' (b ⊙ m) c`, then `associatorInv a' b m`, then `associator _ c d'`.
  have h₁ :
      vcomp (hcomp (hcomp α (cellId ((b ⊙ m) ⊙ c))) δ)
          (hcomp (associatorInv a' (b ⊙ m) c) (cellId d'))
          (Category.comp_id f) (Category.comp_id g) =
        vcomp (hcomp (associatorInv a (b ⊙ m) c) (cellId d))
          (hcomp (hcomp (hcomp α (cellId (b ⊙ m))) (cellId c)) δ)
          (Category.id_comp f) (Category.id_comp g) :=
    vcomp_hcomp_cellId_eq_of_vcomp_eq δ (by
      rw [← PseudoDoubleCategory.hcomp_cellId (b ⊙ m) c]
      exact PseudoDoubleCategory.associatorInv_naturality α (cellId (b ⊙ m)) (cellId c))
  have h₂ :
      vcomp (hcomp (hcomp (hcomp α (cellId (b ⊙ m))) (cellId c)) δ)
          (hcomp (hcomp (associatorInv a' b m) (cellId c)) (cellId d'))
          (Category.comp_id f) (Category.comp_id g) =
        vcomp (hcomp (hcomp (associatorInv a b m) (cellId c)) (cellId d))
          (hcomp (hcomp (hcomp (hcomp α (cellId b)) (cellId m)) (cellId c)) δ)
          (Category.id_comp f) (Category.id_comp g) :=
    vcomp_hcomp_cellId_eq_of_vcomp_eq δ (vcomp_hcomp_cellId_eq_of_vcomp_eq (cellId c) (by
      rw [← PseudoDoubleCategory.hcomp_cellId b m]
      exact PseudoDoubleCategory.associatorInv_naturality α (cellId b) (cellId m)))
  rw [gatherSidesIso_hom, gatherSidesIso_hom,
    ← PseudoDoubleCategory.vcomp_vcomp_globular (hcomp (hcomp α (cellId ((b ⊙ m) ⊙ c))) δ), h₁,
    PseudoDoubleCategory.globular_vcomp_vcomp (hcomp (associatorInv a (b ⊙ m) c) (cellId d)),
    ← PseudoDoubleCategory.vcomp_vcomp_globular
      (hcomp (hcomp (hcomp α (cellId (b ⊙ m))) (cellId c)) δ), h₂,
    PseudoDoubleCategory.globular_vcomp_vcomp
      (hcomp (hcomp (associatorInv a b m) (cellId c)) (cellId d)),
    PseudoDoubleCategory.associator_naturality (hcomp (hcomp α (cellId b)) (cellId m)) (cellId c) δ,
    ← PseudoDoubleCategory.globular_vcomp_vcomp
      (hcomp (hcomp (associatorInv a b m) (cellId c)) (cellId d)),
    ← PseudoDoubleCategory.globular_vcomp_vcomp (hcomp (associatorInv a (b ⊙ m) c) (cellId d))]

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
        (Category.comp_id f) (Category.comp_id g) :=
  (GlobularIso.inv_naturality (gatherSidesIso a b m c d) (gatherSidesIso a' b m c d')
    _ _ (hcomp_vcomp_gatherSidesIso_hom α b m c δ)).symm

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
    (s : CommSq h f p u) (t : CommSq k g q v) (n : LooseHom x y)
    (cou : Globular (extend p (restrict p n q) q) n)
    (hcou : vcomp (extendCell p (restrict p n q) q) cou (Category.comp_id p) (Category.comp_id q) =
      restrictCell p n q) :
    vcomp (vcomp (extendCell f (restrict h (restrict p n q) k) g)
        (vcomp (beckChevalley s t (restrict p n q)) (restrictMap u v cou)
          (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id f) (Category.comp_id g))
      (restrictCell u n v) rfl rfl =
    (vcomp (restrictCell h (restrict p n q) k) (restrictCell p n q) rfl rfl).cast s.w t.w := by
  rw [PseudoDoubleCategory.vcomp_assoc (extendCell f _ g) _ (restrictCell u n v)
      (f₁₂ := f) (g₁₂ := g) (f₂₃ := u) (g₂₃ := v),
    globular_vcomp_vcomp, restrictMap_vcomp_restrictCell,
    ← globular_vcomp_vcomp (beckChevalley s t _),
    ← PseudoDoubleCategory.vcomp_assoc (extendCell f _ g)
      (vcomp (beckChevalley s t _) (restrictCell u _ v) (Category.id_comp u) (Category.id_comp v))
      cou (f₁₂ := h ≫ p) (g₁₂ := k ≫ q) (hf₁₂ := s.w.symm) (hg₁₂ := t.w.symm)
      (hf := (Category.comp_id _).trans s.w) (hg := (Category.comp_id _).trans t.w),
    extendCell_vcomp_beckChevalley_vcomp_restrictCell,
    PseudoDoubleCategory.vcomp_assoc (restrictCell h _ k) (extendCell p _ q) cou
      (f₁₂ := h ≫ p) (g₁₂ := k ≫ q) (hf := (Category.comp_id _).trans s.w)
      (hg := (Category.comp_id _).trans t.w) (hf' := s.w) (hg' := t.w),
    hcou]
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
  -- `erw` unfolds `extensionRestrictionHomEquiv_eq_iff` across `LooseHom.comp_def` /
  -- `beckChevalleyNatTrans`.
  erw [extensionRestrictionHomEquiv_eq_iff, beckChevalleyNatTrans_app, LooseHom.comp_def]
  apply IsCartesianCell.vcomp_ext (restrictCell u n v) rfl rfl
  refine (PseudoDoubleCategory.vcomp_assoc ((restrictCommSqIso s t).hom.app n)
      (restrictCell f (restrict u n v) g) (restrictCell u n v)
      (f₁₂ := f) (g₁₂ := g) (f₂₃ := f ≫ u) (g₂₃ := g ≫ v)).trans ?_
  rw [restrictCommSqIso_hom_app_vcomp s t n, restrictFunctor_map]
  exact (mateEquiv_beckChevalleyNatTrans_aux s t n
    ((extensionRestrictionAdjunction p q).counit.app n)
    (extendCell_vcomp_extensionRestrictionAdjunction_counit_app p q n)).symm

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
  -- `erw` unfolds `Functor.comp_obj`, `LooseHom.comp_def`, and `LooseHom.id_def` across
  -- the globular composition.
  erw [vcomp_vcomp_globular, ← LooseHom.comp_def, hi, LooseHom.id_def,
    PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.vcomp_cast_left] at hc
  apply (Cell.cast_inj s.w.symm t.w.symm).mp
  refine (PseudoDoubleCategory.cast_vcomp
      (vcomp (extendCell f m g) (extendCell u (extend f m g) v) rfl rfl)
      ((extendCommSqIso s t).inv.app m) (Category.comp_id _) (Category.comp_id _)
      s.w.symm t.w.symm).trans ?_
  exact hc.symm.trans ((Cell.cast_cast _ _ _ _ _).trans (Cell.cast_rfl _)).symm

private theorem mateEquiv_extendCommSqIso_inv_tail
    (h : a' ⟶ a) (k : b' ⟶ b) (p : a ⟶ x) (q : b ⟶ y) (m : LooseHom a b)
    (cou : Globular (extend h (restrict h m k) k) m)
    (hcou : vcomp (extendCell h (restrict h m k) k) cou (Category.comp_id h) (Category.comp_id k) =
      restrictCell h m k) :
    vcomp (vcomp (extendCell h (restrict h m k) k)
        (extendCell p (extend h (restrict h m k) k) q) rfl rfl)
      (extendMap p q cou) (Category.comp_id _) (Category.comp_id _) =
    vcomp (restrictCell h m k) (extendCell p m q) rfl rfl := by
  rw [PseudoDoubleCategory.vcomp_assoc (extendCell h (restrict h m k) k)
      (extendCell p _ q) (extendMap p q cou)
      (f₁₂ := h ≫ p) (g₁₂ := k ≫ q) (f₂₃ := p) (g₂₃ := q),
    extendCell_vcomp_extendMap p q cou, ← vcomp_globular_vcomp, hcou]

private theorem mateEquiv_extendCommSqIso_inv_aux
    (s : CommSq h f p u) (t : CommSq k g q v) (m : LooseHom a b)
    (cou : Globular (extend h (restrict h m k) k) m)
    (hcou : vcomp (extendCell h (restrict h m k) k) cou (Category.comp_id h) (Category.comp_id k) =
      restrictCell h m k) :
    vcomp (extendCell f (restrict h m k) g)
        (vcomp (extendCell u (extend f (restrict h m k) g) v)
          (vcomp ((extendCommSqIso s t).inv.app (restrict h m k)) (extendMap p q cou)
            (Category.id_comp _) (Category.id_comp _))
          (Category.comp_id u) (Category.comp_id v))
        s.w.symm t.w.symm =
      vcomp (restrictCell h m k) (extendCell p m q) rfl rfl := by
  -- `erw` unfolds `Functor.comp_obj` / `extendFunctor_obj` around `vcomp_assoc` on the nested
  -- cells.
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
  exact mateEquiv_extendCommSqIso_inv_tail h k p q m cou hcou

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
  -- `erw` unfolds `extensionRestrictionHomEquiv_vcomp` across `LooseHom.comp_def`.
  erw [extensionRestrictionHomEquiv_vcomp, LooseHom.comp_def]
  rw [extendFunctor_map]
  exact mateEquiv_extendCommSqIso_inv_aux s t m ((extensionRestrictionAdjunction h k).counit.app m)
    (extendCell_vcomp_extensionRestrictionAdjunction_counit_app h k m)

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
  rw [extendCell_eq]
  dsimp only [restrict, extend]
  rw [vcomp_vcomp_globular,
    hcomp_vcomp_gatherSidesIso_hom F'.unit H.loose m K'.loose G.unit,
    ← globular_vcomp_vcomp
      (vcomp (leftUnitorInv _) (rightUnitorInv _) (Category.id_comp _) (Category.id_comp _))
      (gatherSidesIso (looseId a') H.loose m K'.loose (looseId b')).hom _,
    unitorInv_vcomp_gatherSidesIso_hom H.loose m K'.loose,
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.id_comp (𝟙 b))
      (hh := Category.id_comp g),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.id_comp (𝟙 a))
      (hh := Category.id_comp (𝟙 b)),
    PseudoDoubleCategory.id_vcomp (cellId m)]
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
  rw [Restriction.ofCompanionLeft_cell, Restriction.ofConjointRight_cell, restrictCell_eq]
  dsimp only [restrict, extend]
  rw [vcomp_vcomp_globular (hcomp (hcomp U.counit (cellId ((P'.loose ⊙ m) ⊙ Q.loose))) V'.counit)
      (rightUnitor _) (leftUnitor _),
    ← globular_vcomp_vcomp (gatherSidesIso U.loose P'.loose m Q.loose V'.loose).inv,
    gatherSidesIso_inv_vcomp_hcomp U.counit P'.loose m Q.loose V'.counit,
    vcomp_globular_vcomp,
    gatherSidesIso_inv_vcomp_unitor P'.loose m Q.loose,
    ← PseudoDoubleCategory.interchange (hf := Category.comp_id u) (hg := Category.comp_id (𝟙 b))
      (hh := Category.comp_id v),
    ← PseudoDoubleCategory.interchange (hf := Category.comp_id u) (hg := Category.comp_id (𝟙 a))
      (hh := Category.comp_id (𝟙 b)),
    PseudoDoubleCategory.vcomp_id (cellId m)]
  rfl

private theorem restrictCell_vcomp_extendCell_eq (m : Loose a b) :
    vcomp (restrictCell h m k) (extendCell p m q) rfl rfl =
      vcomp (hcomp (hcomp (Companion.choose h).counit (cellId m)) (Conjoint.choose k).counit)
        (hcomp (hcomp (Conjoint.choose p).unit (cellId m)) (Companion.choose q).unit) rfl rfl := by
  rw [restrictCell_eq, extendCell_eq]
  dsimp only [restrict, extend]
  rw [vcomp_globular_vcomp, vcomp_globular_vcomp,
    ← globular_vcomp_vcomp (leftUnitor m)
      (vcomp (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m))
        (Category.id_comp _) (Category.id_comp _)),
    ← globular_vcomp_vcomp (leftUnitor m) (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m)),
    PseudoDoubleCategory.leftUnitor_vcomp_inv, PseudoDoubleCategory.id_vcomp,
    ← globular_vcomp_vcomp (rightUnitor (looseId a ⊙ m)) (rightUnitorInv (looseId a ⊙ m)),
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
  -- First absorb the outer `gatherSidesIso` cells into `extendCell` and `restrictCell`.
  -- `erw` unfolds `LooseHom` / `Loose` aliases on `restrict` and `extend` across `vcomp_assoc`.
  erw [PseudoDoubleCategory.vcomp_assoc
      (vcomp (gatherSidesIso F'.loose H.loose m K'.loose G.loose).hom
        (hcomp (hcomp (commSqComparison s) (cellId m)) (commSqComparison t.flip))
        (Category.id_comp _) (Category.id_comp _))
      (gatherSidesIso U.loose P'.loose m Q.loose V'.loose).inv
      (restrictCell u (extend p m q) v) (f₁₂ := 𝟙 x') (g₁₂ := 𝟙 y') (f₂₃ := u) (g₂₃ := v),
    gatherSidesIso_inv_vcomp_restrictCell,
    vcomp_globular_vcomp,
    ← PseudoDoubleCategory.vcomp_assoc (extendCell f (restrict h m k) g)
      (gatherSidesIso F'.loose H.loose m K'.loose G.loose).hom _
      (f₁₂ := f) (g₁₂ := g) (f₂₃ := u) (g₂₃ := v)
      (hf := s.w.symm) (hg := t.w.symm) (hf' := s.w.symm) (hg' := t.w.symm),
    extendCell_vcomp_gatherSidesIso_hom]
  -- Next apply interchange twice and reduce the left and right square comparisons.
  -- `erw` reduces `LooseHom` / `Loose` boundary identifications inside `interchange`.
  erw [← PseudoDoubleCategory.interchange (hf := Category.id_comp u)
      (hg := Category.id_comp (𝟙 b)) (hh := Category.id_comp v),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp u) (hg := Category.id_comp (𝟙 a))
      (hh := Category.id_comp (𝟙 b)),
    PseudoDoubleCategory.id_vcomp (cellId m),
    ← PseudoDoubleCategory.interchange (hf := s.w.symm) (hg := Category.id_comp (𝟙 b))
      (hh := t.w.symm),
    ← PseudoDoubleCategory.interchange (hf := s.w.symm) (hg := rfl) (hh := Category.id_comp (𝟙 b)),
    ofConjointLeft_cell_vcomp_commSqComparison_vcomp_ofCompanionLeft_cell s H F' P' U,
    ofCompanionRight_cell_vcomp_commSqComparison_flip_vcomp_ofConjointRight_cell t G K' V' Q]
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
