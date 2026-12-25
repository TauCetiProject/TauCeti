/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.BeckChevalley
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Comp
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Sliding.Mate

/-!
# Square comparison cells and loose-composite Beck–Chevalley factorization

For a commuting square `s : CommSq h f p u` (`h ≫ p = f ≫ u`) of tight arrows in a pseudo double
category `D` equipped with companions `H : Companion h`, `U : Companion u` and conjoints
`F' : Conjoint f`, `P' : Conjoint p`, `TauCeti.commSqComparison` defines the canonical globular
comparison cell

```text
F'.loose ⊙ H.loose ⟶ U.loose ⊙ P'.loose
```

as the Beck–Chevalley comparison of the one-sided companion/conjoint restrictions and extensions.
It is characterized by both its left-sided and right-sided universal pasting equations, is invariant
under changing the chosen companions and conjoints via `uniqueUpToIso`, reduces to the identity cell
on the identity square with canonical identity companions and conjoints, and equals the mate under
the companion–conjoint adjunctions `F.adjunction F'` and `P.adjunction P'` of the canonical
comparison isomorphism `((H.comp P).cast s.w).uniqueUpToIso (F.comp U)`.

Given two commuting squares `s : CommSq h f p u` and `t : CommSq k g q v` and a loose arrow
`m : Loose a b`, `Restriction.beckChevalley_ofCompanionConjoint_eq_conj_hcomp` shows that for
restrictions and extensions built from companions and conjoints, `Restriction.beckChevalley` equals
(after conjugating by `looseCompFiveIso`) the loose composite of `commSqComparison` for `s`,
`cellId m`, and `commSqComparison` for `t.flip`. `IsEquipment.commSqComparison` and
`IsEquipment.beckChevalley_eq_conj_hcomp` specialize these results to the chosen equipment
calculus.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Theorem 4.1 and §5.
* M. Lambert, *Quantification in double-categorical database schemas*,
  [arXiv:2608.00913v2](https://arxiv.org/abs/2608.00913v2), Discussion 5.4.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

private theorem globular_iso_hom_comp_inv_comp_hom_comp_inv
    {a b : D} {m₁ m₂ n₁ n₂ : Loose a b}
    (eL : Iso (C := LooseHom a b) m₁ m₂) (eR : Iso (C := LooseHom a b) n₁ n₂)
    (φ : Globular m₁ n₁) :
    Globular.comp eL.hom (Globular.comp (Globular.comp eL.inv (Globular.comp φ eR.hom)) eR.inv) =
      φ := by
  have h1 : vcomp eL.hom eL.inv (Category.id_comp _) (Category.id_comp _) = cellId _ := by
    simpa only [LooseHom.comp_def, LooseHom.id_def] using eL.hom_inv_id
  have h2 : vcomp eR.hom eR.inv (Category.id_comp _) (Category.id_comp _) = cellId _ := by
    simpa only [LooseHom.comp_def, LooseHom.id_def] using eR.hom_inv_id
  simp only [Globular.comp_def]
  rw [PseudoDoubleCategory.vcomp_assoc eL.inv _ eR.inv (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b),
    ← PseudoDoubleCategory.vcomp_assoc eL.hom eL.inv _ (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b),
    h1, PseudoDoubleCategory.id_vcomp,
    PseudoDoubleCategory.vcomp_assoc φ eR.hom eR.inv (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b),
    h2, PseudoDoubleCategory.vcomp_id]

/-! ### Choice-free square comparison cells -/

section CommSqComparison

variable {a' a x' x : D} {h : a' ⟶ a} {f : a' ⟶ x'} {p : a ⟶ x} {u : x' ⟶ x}

/-- The canonical square comparison cell `F'.loose ⊙ H.loose ⟶ U.loose ⊙ P'.loose` for a
commutative square `h ≫ p = f ≫ u`, defined as the Beck–Chevalley comparison of the one-sided
companion/conjoint restrictions and extensions. -/
noncomputable def commSqComparison (H : Companion h) (F' : Conjoint f)
    (U : Companion u) (P' : Conjoint p) (s : CommSq h f p u) :
    Globular (F'.loose ⊙ H.loose) (U.loose ⊙ P'.loose) :=
  (Restriction.ofCompanion H).beckChevalley (Extension.ofConjoint P')
    (Extension.ofConjointLeft F' H.loose) (Restriction.ofCompanionLeft U P'.loose)
    s ⟨rfl⟩

/-- Definitional unfolding of `commSqComparison` as a one-sided `Restriction.beckChevalley`. -/
theorem commSqComparison_def (H : Companion h) (F' : Conjoint f)
    (U : Companion u) (P' : Conjoint p) (s : CommSq h f p u) :
    commSqComparison H F' U P' s =
      (Restriction.ofCompanion H).beckChevalley (Extension.ofConjoint P')
        (Extension.ofConjointLeft F' H.loose) (Restriction.ofCompanionLeft U P'.loose)
        s ⟨rfl⟩ := (rfl)

/-- Left-sided pasting equation characterizing `commSqComparison`. -/
@[simp↓]
theorem ofConjointLeft_cell_vcomp_commSqComparison_vcomp_ofCompanionLeft_cell
    (H : Companion h) (F' : Conjoint f) (U : Companion u) (P' : Conjoint p)
    (s : CommSq h f p u) :
    vcomp (Extension.ofConjointLeft F' H.loose).cell
        (vcomp (commSqComparison H F' U P' s) (Restriction.ofCompanionLeft U P'.loose).cell
          (Category.id_comp u) (Category.id_comp (𝟙 a)))
        s.w.symm (Category.comp_id (𝟙 a)) =
      vcomp H.counit P'.unit rfl (Category.id_comp (𝟙 a)) := by
  rw [commSqComparison_def]
  apply (Cell.cast_inj rfl (Category.id_comp (𝟙 a)).symm).mp
  simp only [PseudoDoubleCategory.cast_vcomp]
  have hbc := Restriction.cell_vcomp_beckChevalley_vcomp_cell
    (Restriction.ofCompanion H) (Extension.ofConjoint P')
    (Extension.ofConjointLeft F' H.loose) (Restriction.ofCompanionLeft U P'.loose)
    s ⟨rfl⟩
  rw [Restriction.ofCompanion_cell, Extension.ofConjoint_cell] at hbc
  exact hbc

/-- The left-sided pasting equation uniquely determines `commSqComparison`. -/
theorem commSqComparison_unique
    (H : Companion h) (F' : Conjoint f) (U : Companion u) (P' : Conjoint p)
    (s : CommSq h f p u) (β : Globular (F'.loose ⊙ H.loose) (U.loose ⊙ P'.loose))
    (hβ : vcomp (Extension.ofConjointLeft F' H.loose).cell
        (vcomp β (Restriction.ofCompanionLeft U P'.loose).cell
          (Category.id_comp u) (Category.id_comp (𝟙 a)))
        s.w.symm (Category.comp_id (𝟙 a)) =
      vcomp H.counit P'.unit rfl (Category.id_comp (𝟙 a))) :
    β = commSqComparison H F' U P' s := by
  refine Restriction.beckChevalley_unique
    (Restriction.ofCompanion H) (Extension.ofConjoint P')
    (Extension.ofConjointLeft F' H.loose) (Restriction.ofCompanionLeft U P'.loose)
    s ⟨rfl⟩ β ?_
  rw [Restriction.ofCompanion_cell, Extension.ofConjoint_cell]
  have hcast := congrArg (fun z => z.cast rfl (Category.id_comp (𝟙 a)).symm) hβ
  simp only [PseudoDoubleCategory.cast_vcomp] at hcast
  exact hcast

/-- `commSqComparison` is the conjoint slide of the lift of `vcomp H.counit (unitCell p)` through
`Restriction.ofCompanion U`. -/
theorem commSqComparison_eq_slideConjointEquiv
    (H : Companion h) (F' : Conjoint f) (U : Companion u) (P' : Conjoint p)
    (s : CommSq h f p u) :
    commSqComparison H F' U P' s =
      slideConjointEquiv F' P'
        ((Restriction.ofCompanion U).lift
          (vcomp H.counit (unitCell p) s.w (Category.id_comp p))
          rfl (Category.comp_id p)) := by
  let α := (Restriction.ofCompanion U).lift
    (vcomp H.counit (unitCell p) s.w (Category.id_comp p)) rfl (Category.comp_id p)
  refine (commSqComparison_unique H F' U P' s (slideConjointEquiv F' P' α) ?_).symm
  refine IsCartesianCell.vcomp_ext P'.counit ((Category.comp_id (h ≫ p)).trans s.w)
    (Category.id_comp p) ?_
  have hrhs : vcomp (vcomp H.counit P'.unit rfl (Category.id_comp (𝟙 a))) P'.counit
        ((Category.comp_id (h ≫ p)).trans s.w) (Category.id_comp p) =
      vcomp H.counit (unitCell p) s.w (Category.id_comp p) := by
    refine (PseudoDoubleCategory.vcomp_assoc H.counit P'.unit P'.counit (f₁₂ := h ≫ p)
        (g₁₂ := 𝟙 a) (f₂₃ := p) (g₂₃ := p) (hf₂₃ := Category.comp_id p)
        (hg₂₃ := Category.id_comp p) (hf := (Category.comp_id (h ≫ p)).trans s.w)
        (hf' := s.w) (hg' := Category.id_comp p)).trans ?_
    rw [P'.unit_vcomp_counit]
  refine (PseudoDoubleCategory.vcomp_assoc (Extension.ofConjointLeft F' H.loose).cell _ P'.counit
      (f₁₂ := h ≫ p) (g₁₂ := 𝟙 a) (f₂₃ := u) (g₂₃ := p) (hf₁₂ := s.w.symm)
      (hg₁₂ := Category.comp_id (𝟙 a)) (hf₂₃ := Category.comp_id u) (hg₂₃ := Category.id_comp p)
      (hf := (Category.comp_id (h ≫ p)).trans s.w) (hg := Category.id_comp p)
      (hf' := rfl) (hg' := Category.id_comp p)).trans ?_
  refine (congrArg (vcomp (Extension.ofConjointLeft F' H.loose).cell · _ _)
      (PseudoDoubleCategory.vcomp_assoc (slideConjointEquiv F' P' α)
        (Restriction.ofCompanionLeft U P'.loose).cell P'.counit (f₂₃ := u) (g₂₃ := p))).trans ?_
  refine (congrArg (fun z => vcomp (Extension.ofConjointLeft F' H.loose).cell
        (vcomp (slideConjointEquiv F' P' α) z (Category.id_comp u) (Category.id_comp p))
        rfl (Category.id_comp p))
      (Restriction.ofCompanionLeft_cell_vcomp_conjoint_counit U P')).trans ?_
  refine (congrArg (vcomp (Extension.ofConjointLeft F' H.loose).cell · rfl (Category.id_comp p))
      (PseudoDoubleCategory.vcomp_assoc (slideConjointEquiv F' P' α)
        (Restriction.ofConjointRight U.loose P').cell U.counit
        (f₁₂ := 𝟙 x') (g₁₂ := p) (f₂₃ := u) (g₂₃ := p)
        (hf₁₂ := Category.id_comp (𝟙 x')) (hg₁₂ := Category.id_comp p)
        (hf₂₃ := Category.id_comp u) (hg₂₃ := Category.comp_id p)
        (hf := Category.id_comp u) (hg := Category.comp_id p)
        (hf' := Category.id_comp u) (hg' := Category.id_comp p)).symm).trans ?_
  refine (PseudoDoubleCategory.vcomp_assoc (Extension.ofConjointLeft F' H.loose).cell _ U.counit
      (f₁₂ := f) (g₁₂ := p) (f₂₃ := u) (g₂₃ := p)
      (hf₁₂ := Category.comp_id f) (hg₁₂ := Category.id_comp p)
      (hf₂₃ := Category.id_comp u) (hg₂₃ := Category.comp_id p)
      (hf := rfl) (hg := Category.comp_id p) (hf' := rfl) (hg' := Category.id_comp p)).symm.trans ?_
  refine (congrArg (vcomp · U.counit _ _)
      (PseudoDoubleCategory.vcomp_assoc (Extension.ofConjointLeft F' H.loose).cell
        (slideConjointEquiv F' P' α) (Restriction.ofConjointRight U.loose P').cell
        (f₁₂ := f) (g₁₂ := 𝟙 a) (f₂₃ := 𝟙 x') (g₂₃ := p)
        (hf₁₂ := Category.comp_id f) (hg₁₂ := Category.comp_id (𝟙 a))
        (hf₂₃ := Category.id_comp (𝟙 x')) (hg₂₃ := Category.id_comp p)
        (hf := Category.comp_id f) (hg := Category.id_comp p)
        (hf' := Category.comp_id f) (hg' := Category.id_comp p)).symm).trans ?_
  have hslide := slideConjointEquiv_symm_apply F' P' (slideConjointEquiv F' P' α)
  rw [Equiv.symm_apply_apply] at hslide
  refine (congrArg (vcomp · U.counit _ _) hslide.symm).trans ?_
  exact ((Restriction.ofCompanion U).lift_vcomp _ rfl (Category.comp_id p)).trans hrhs.symm

private theorem slideConjointEquiv_vcomp_ofConjointRight_cell_vcomp_counit
    (F' : Conjoint f) (U : Companion u) (P' : Conjoint p) {m : Loose a' a}
    (α : Cell m U.loose f p) :
    vcomp (vcomp (slideConjointEquiv F' P' α) (Restriction.ofConjointRight U.loose P').cell
        (Category.id_comp (𝟙 x')) (Category.id_comp p))
        U.counit (Category.id_comp u) (Category.comp_id p) =
      vcomp (hcomp (vcomp F'.counit (unitCell u) (Category.id_comp u) rfl)
          (vcomp α U.counit rfl (Category.comp_id p)))
        (leftUnitor (looseId x)) (Category.comp_id u) (Category.comp_id p) := by
  refine (congrArg (vcomp · U.counit (Category.id_comp u) (Category.comp_id p))
      (slideConjointEquiv_vcomp_ofConjointRight_cell F' P' α)).trans ?_
  refine (PseudoDoubleCategory.vcomp_assoc (hcomp F'.counit α) (leftUnitor U.loose) U.counit
      (f₂₃ := u) (g₂₃ := 𝟙 x)).trans ?_
  rw [← PseudoDoubleCategory.leftUnitor_naturality U.counit,
    ← PseudoDoubleCategory.vcomp_assoc _ (hcomp (unitCell u) U.counit)
      (leftUnitor (looseId x)) (f₁₂ := u) (g₁₂ := p),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp u)
      (hg := rfl) (hh := Category.comp_id p)]

/-- Right-sided pasting equation characterizing `commSqComparison`. -/
@[simp↓]
theorem ofCompanionRight_cell_vcomp_commSqComparison_vcomp_ofConjointRight_cell
    (H : Companion h) (F' : Conjoint f) (U : Companion u) (P' : Conjoint p)
    (s : CommSq h f p u) :
    vcomp (Extension.ofCompanionRight F'.loose H).cell
        (vcomp (commSqComparison H F' U P' s) (Restriction.ofConjointRight U.loose P').cell
          (Category.id_comp (𝟙 x')) (Category.id_comp p))
        (Category.id_comp (𝟙 x')) s.w =
      vcomp F'.counit U.unit (Category.id_comp (𝟙 x')) rfl := by
  let α : Cell H.loose (Restriction.ofCompanion U).loose f p :=
    (Restriction.ofCompanion U).lift
      (vcomp H.counit (unitCell p) s.w (Category.id_comp p)) rfl (Category.comp_id p)
  rw [commSqComparison_eq_slideConjointEquiv]
  refine IsCartesianCell.vcomp_ext U.counit (Category.id_comp u) (Category.comp_id (f ≫ u)) ?_
  have hrhs : vcomp (vcomp F'.counit U.unit (Category.id_comp (𝟙 x')) rfl) U.counit
        (Category.id_comp u) (Category.comp_id (f ≫ u)) =
      vcomp F'.counit (unitCell u) (Category.id_comp u) rfl := by
    rw [PseudoDoubleCategory.vcomp_assoc F'.counit U.unit U.counit (f₂₃ := u) (g₂₃ := u),
      U.unit_vcomp_counit]
  refine (PseudoDoubleCategory.vcomp_assoc (Extension.ofCompanionRight F'.loose H).cell _ U.counit
      (f₁₂ := 𝟙 x') (g₁₂ := f ≫ u) (f₂₃ := u) (g₂₃ := p) (hf₁₂ := Category.id_comp (𝟙 x'))
      (hg₁₂ := s.w) (hf' := Category.id_comp u) (hg' := s.w)).trans ?_
  refine (congrArg (vcomp (Extension.ofCompanionRight F'.loose H).cell · _ _)
      (slideConjointEquiv_vcomp_ofConjointRight_cell_vcomp_counit F' U P' α)).trans ?_
  refine (congrArg (fun z => vcomp (Extension.ofCompanionRight F'.loose H).cell
        (vcomp (hcomp (vcomp F'.counit (unitCell u) (Category.id_comp u) rfl) z)
          (leftUnitor (looseId x)) (Category.comp_id u) (Category.comp_id p))
        (Category.id_comp u) s.w)
      ((Restriction.ofCompanion U).lift_vcomp
        (vcomp H.counit (unitCell p) s.w (Category.id_comp p)) rfl (Category.comp_id p))).trans ?_
  suffices hcell :
      vcomp (vcomp (rightUnitorInv F'.loose) (hcomp (cellId F'.loose) H.unit)
          (Category.id_comp (𝟙 x')) (Category.id_comp h))
        (vcomp (hcomp (vcomp F'.counit (unitCell u) (Category.id_comp u) rfl)
            (vcomp H.counit (unitCell p) s.w (Category.id_comp p)))
          (leftUnitor (looseId x)) (Category.comp_id u) (Category.comp_id p))
        (Category.id_comp u) s.w =
      vcomp F'.counit (unitCell u) (Category.id_comp u) rfl by
    rw [Extension.ofCompanionRight_cell]; exact hcell.trans hrhs.symm
  rw [PseudoDoubleCategory.vcomp_assoc (rightUnitorInv F'.loose) (hcomp (cellId F'.loose) H.unit) _
      (f₁₂ := 𝟙 x') (g₁₂ := h) (f₂₃ := u) (g₂₃ := f ≫ u) (hg₂₃ := s.w) (hg := s.w)
      (hg' := Category.id_comp (f ≫ u)),
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId F'.loose) H.unit) _ (leftUnitor (looseId x))
      (f₁₂ := u) (g₁₂ := f ≫ u) (hg₁₂ := s.w) (hg := Category.comp_id (f ≫ u)) (hg' := s.w),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp u)
      (hg := Category.id_comp (f ≫ u)) (hh := s.w),
    PseudoDoubleCategory.id_vcomp,
    ← PseudoDoubleCategory.vcomp_assoc H.unit H.counit (unitCell p) (f₁₂ := h) (g₁₂ := h)
      (hf₂₃ := s.w) (hf := s.w) (hg := s.w) (hf' := Category.id_comp (f ≫ u)) (hg' := s.w),
    H.unit_vcomp_counit, PseudoDoubleCategory.unitCell_comp h p (fg := f ≫ u) s.w,
    PseudoDoubleCategory.leftUnitor_looseId_eq_rightUnitor_looseId]
  refine (congrArg
      (vcomp (rightUnitorInv F'.loose) · (Category.id_comp u) (Category.id_comp (f ≫ u)))
      (PseudoDoubleCategory.rightUnitor_naturality
        (vcomp F'.counit (unitCell u) (Category.id_comp u) rfl))).trans ?_
  rw [← PseudoDoubleCategory.vcomp_assoc (rightUnitorInv F'.loose) (rightUnitor F'.loose) _
      (f₁₂ := 𝟙 x') (g₁₂ := 𝟙 a'),
    PseudoDoubleCategory.rightUnitorInv_vcomp, PseudoDoubleCategory.id_vcomp]

/-- The right-sided pasting equation uniquely determines `commSqComparison`. -/
theorem commSqComparison_unique_right
    (H : Companion h) (F' : Conjoint f) (U : Companion u) (P' : Conjoint p)
    (s : CommSq h f p u) (β : Globular (F'.loose ⊙ H.loose) (U.loose ⊙ P'.loose))
    (hβ : vcomp (Extension.ofCompanionRight F'.loose H).cell
        (vcomp β (Restriction.ofConjointRight U.loose P').cell
          (Category.id_comp (𝟙 x')) (Category.id_comp p))
        (Category.id_comp (𝟙 x')) s.w =
      vcomp F'.counit U.unit (Category.id_comp (𝟙 x')) rfl) :
    β = commSqComparison H F' U P' s := by
  apply IsCartesianCell.vcomp_ext (Restriction.ofConjointRight U.loose P').cell
    (Category.id_comp (𝟙 x')) (Category.id_comp p)
  apply IsOpcartesianCell.vcomp_ext (Extension.ofCompanionRight F'.loose H).cell
    (Category.id_comp (𝟙 x')) s.w
  exact hβ.trans (ofCompanionRight_cell_vcomp_commSqComparison_vcomp_ofConjointRight_cell
    H F' U P' s).symm

/-- When `f` and `p` also have companions `F` and `P`, `commSqComparison` is the mate under
`F.adjunction F'` and `P.adjunction P'` of the canonical comparison isomorphism
`((H.comp P).cast s.w).uniqueUpToIso (F.comp U)`. -/
theorem commSqComparison_eq_mateEquiv
    (H : Companion h) (F : Companion f) (F' : Conjoint f)
    (U : Companion u) (P : Companion p) (P' : Conjoint p) (s : CommSq h f p u) :
    commSqComparison H F' U P' s =
      Bicategory.mateEquiv (F.adjunction F') (P.adjunction P')
        (((H.comp P).cast s.w).uniqueUpToIso (F.comp U)).hom := by
  rw [commSqComparison_eq_slideConjointEquiv, slideConjointEquiv_eq_mateEquiv F F' P P']
  exact congrArg (Bicategory.mateEquiv (F.adjunction F') (P.adjunction P'))
    (slideCompanionEquiv_eq_uniqueUpToIso_of_counit H U F P s.w _
      ((Restriction.ofCompanion U).lift_vcomp _ rfl (Category.comp_id p)))

private theorem ofConjointLeft_cell_vcomp_hcomp_uniqueUpToIso_hom
    (H₁ H₂ : Companion h) (F₁' F₂' : Conjoint f) :
    vcomp (Extension.ofConjointLeft F₂' H₂.loose).cell
        (hcomp (F₂'.uniqueUpToIso F₁').hom (H₂.uniqueUpToIso H₁).hom)
        (Category.comp_id f) (Category.comp_id (𝟙 a)) =
      vcomp (H₂.uniqueUpToIso H₁).hom (Extension.ofConjointLeft F₁' H₁.loose).cell
        (Category.id_comp f) (Category.id_comp (𝟙 a)) := by
  suffices hcell :
      vcomp (vcomp (leftUnitorInv H₂.loose) (hcomp F₂'.unit (cellId H₂.loose))
          (Category.id_comp f) (Category.id_comp (𝟙 a)))
        (hcomp (F₂'.uniqueUpToIso F₁').hom (H₂.uniqueUpToIso H₁).hom)
        (Category.comp_id f) (Category.comp_id (𝟙 a)) =
      vcomp (H₂.uniqueUpToIso H₁).hom
        (vcomp (leftUnitorInv H₁.loose) (hcomp F₁'.unit (cellId H₁.loose))
          (Category.id_comp f) (Category.id_comp (𝟙 a)))
        (Category.id_comp f) (Category.id_comp (𝟙 a)) by
    rw [Extension.ofConjointLeft_cell, Extension.ofConjointLeft_cell]
    exact hcell
  have hsplit : hcomp F₁'.unit (H₂.uniqueUpToIso H₁).hom =
      vcomp (hcomp (unitCell (𝟙 a')) (H₂.uniqueUpToIso H₁).hom)
        (hcomp F₁'.unit (cellId H₁.loose))
        (Category.id_comp f) (Category.comp_id (𝟙 a)) := by
    rw [PseudoDoubleCategory.unitCell_id a',
      ← PseudoDoubleCategory.interchange (hf := Category.id_comp f)
        (hg := Category.id_comp (𝟙 a')) (hh := Category.comp_id (𝟙 a)),
      PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id]
  have hnat := PseudoDoubleCategory.leftUnitorInv_naturality (H₂.uniqueUpToIso H₁).hom
  simp only [Iso.refl_hom] at hnat
  rw [PseudoDoubleCategory.vcomp_assoc (leftUnitorInv H₂.loose) _ _ (f₂₃ := f) (g₂₃ := 𝟙 a),
    ← PseudoDoubleCategory.interchange (hf := Category.comp_id f)
      (hg := Category.comp_id (𝟙 a')) (hh := Category.comp_id (𝟙 a)),
    Conjoint.unit_vcomp_uniqueUpToIso_hom, PseudoDoubleCategory.id_vcomp,
    hsplit,
    ← PseudoDoubleCategory.vcomp_assoc (leftUnitorInv H₂.loose) _ _ (f₁₂ := 𝟙 a') (g₁₂ := 𝟙 a),
    ← hnat,
    PseudoDoubleCategory.vcomp_assoc (H₂.uniqueUpToIso H₁).hom (leftUnitorInv H₁.loose) _
      (f₂₃ := f) (g₂₃ := 𝟙 a)]

private theorem hcomp_uniqueUpToIso_hom_vcomp_ofCompanionLeft_cell
    (U₁ U₂ : Companion u) (P₁' P₂' : Conjoint p) :
    vcomp (hcomp (U₁.uniqueUpToIso U₂).hom (P₁'.uniqueUpToIso P₂').hom)
        (Restriction.ofCompanionLeft U₂ P₂'.loose).cell
        (Category.id_comp u) (Category.id_comp (𝟙 a)) =
      vcomp (Restriction.ofCompanionLeft U₁ P₁'.loose).cell (P₁'.uniqueUpToIso P₂').hom
        (Category.comp_id u) (Category.comp_id (𝟙 a)) := by
  suffices hcell :
      vcomp (hcomp (U₁.uniqueUpToIso U₂).hom (P₁'.uniqueUpToIso P₂').hom)
        (vcomp (hcomp U₂.counit (cellId P₂'.loose)) (leftUnitor P₂'.loose)
          (Category.comp_id u) (Category.comp_id (𝟙 a)))
        (Category.id_comp u) (Category.id_comp (𝟙 a)) =
      vcomp (vcomp (hcomp U₁.counit (cellId P₁'.loose)) (leftUnitor P₁'.loose)
          (Category.comp_id u) (Category.comp_id (𝟙 a)))
        (P₁'.uniqueUpToIso P₂').hom (Category.comp_id u) (Category.comp_id (𝟙 a)) by
    rw [Restriction.ofCompanionLeft_cell, Restriction.ofCompanionLeft_cell]
    exact hcell
  have hsplit : hcomp U₁.counit (P₁'.uniqueUpToIso P₂').hom =
      vcomp (hcomp U₁.counit (cellId P₁'.loose))
        (hcomp (unitCell (𝟙 x)) (P₁'.uniqueUpToIso P₂').hom)
        (Category.comp_id u) (Category.id_comp (𝟙 a)) := by
    rw [PseudoDoubleCategory.unitCell_id x,
      ← PseudoDoubleCategory.interchange (hf := Category.comp_id u)
        (hg := Category.id_comp (𝟙 x)) (hh := Category.id_comp (𝟙 a)),
      PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp]
  have hnat := PseudoDoubleCategory.leftUnitor_naturality (P₁'.uniqueUpToIso P₂').hom
  simp only [Iso.refl_hom] at hnat
  rw [← PseudoDoubleCategory.vcomp_assoc _ _ (leftUnitor P₂'.loose) (f₁₂ := u) (g₁₂ := 𝟙 a),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp u)
      (hg := Category.id_comp (𝟙 x)) (hh := Category.id_comp (𝟙 a)),
    Companion.uniqueUpToIso_hom_vcomp_counit,
    PseudoDoubleCategory.vcomp_id (P₁'.uniqueUpToIso P₂').hom,
    hsplit,
    PseudoDoubleCategory.vcomp_assoc (hcomp U₁.counit (cellId P₁'.loose)) _ _
      (f₂₃ := 𝟙 x) (g₂₃ := 𝟙 a),
    hnat,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp U₁.counit (cellId P₁'.loose))
      (leftUnitor P₁'.loose) _ (f₁₂ := u) (g₁₂ := 𝟙 a)]

/-- Changing the chosen companions and conjoints conjugates `commSqComparison` by their canonical
`uniqueUpToIso` comparisons. -/
theorem commSqComparison_congr
    (H₁ H₂ : Companion h) (F₁' F₂' : Conjoint f)
    (U₁ U₂ : Companion u) (P₁' P₂' : Conjoint p) (s : CommSq h f p u) :
    commSqComparison H₂ F₂' U₂ P₂' s =
      Globular.comp (hcomp (F₂'.uniqueUpToIso F₁').hom (H₂.uniqueUpToIso H₁).hom)
        (Globular.comp (commSqComparison H₁ F₁' U₁ P₁' s)
          (hcomp (U₁.uniqueUpToIso U₂).hom (P₁'.uniqueUpToIso P₂').hom)) := by
  symm
  apply commSqComparison_unique
  simp only [Globular.comp_def]
  refine (congrArg (vcomp (Extension.ofConjointLeft F₂' H₂.loose).cell · _ _)
      (PseudoDoubleCategory.vcomp_assoc
        (hcomp (F₂'.uniqueUpToIso F₁').hom (H₂.uniqueUpToIso H₁).hom) _
        (Restriction.ofCompanionLeft U₂ P₂'.loose).cell (f₂₃ := u) (g₂₃ := 𝟙 a))).trans ?_
  refine (congrArg (fun z => vcomp (Extension.ofConjointLeft F₂' H₂.loose).cell
        (vcomp (hcomp (F₂'.uniqueUpToIso F₁').hom (H₂.uniqueUpToIso H₁).hom) z
          (Category.id_comp u) (Category.id_comp (𝟙 a)))
        s.w.symm (Category.comp_id (𝟙 a)))
      (PseudoDoubleCategory.vcomp_assoc (commSqComparison H₁ F₁' U₁ P₁' s)
        (hcomp (U₁.uniqueUpToIso U₂).hom (P₁'.uniqueUpToIso P₂').hom)
        (Restriction.ofCompanionLeft U₂ P₂'.loose).cell (f₂₃ := u) (g₂₃ := 𝟙 a))).trans ?_
  rw [hcomp_uniqueUpToIso_hom_vcomp_ofCompanionLeft_cell U₁ U₂ P₁' P₂']
  refine (PseudoDoubleCategory.vcomp_assoc (Extension.ofConjointLeft F₂' H₂.loose).cell
      (hcomp (F₂'.uniqueUpToIso F₁').hom (H₂.uniqueUpToIso H₁).hom) _
      (f₁₂ := f) (g₁₂ := 𝟙 a) (hf₁₂ := Category.comp_id f) (hg₁₂ := Category.comp_id (𝟙 a))
      (hf₂₃ := Category.id_comp u) (hg₂₃ := Category.id_comp (𝟙 a)) (hf := s.w.symm)
      (hg := Category.comp_id (𝟙 a)) (hf' := s.w.symm)
      (hg' := Category.comp_id (𝟙 a))).symm.trans ?_
  rw [ofConjointLeft_cell_vcomp_hcomp_uniqueUpToIso_hom H₁ H₂ F₁' F₂']
  refine (PseudoDoubleCategory.vcomp_assoc (H₂.uniqueUpToIso H₁).hom
      (Extension.ofConjointLeft F₁' H₁.loose).cell _ (f₁₂ := f) (g₁₂ := 𝟙 a)
      (f₂₃ := h ≫ p) (g₂₃ := 𝟙 a) (hf₁₂ := Category.id_comp f) (hg₁₂ := Category.id_comp (𝟙 a))
      (hf₂₃ := s.w.symm) (hg₂₃ := Category.comp_id (𝟙 a)) (hf := s.w.symm)
      (hg := Category.comp_id (𝟙 a)) (hf' := Category.id_comp (h ≫ p))
      (hg' := Category.id_comp (𝟙 a))).trans ?_
  refine (congrArg
      (vcomp (H₂.uniqueUpToIso H₁).hom · (Category.id_comp (h ≫ p)) (Category.id_comp (𝟙 a)))
      ((congrArg (vcomp (Extension.ofConjointLeft F₁' H₁.loose).cell ·
            s.w.symm (Category.comp_id (𝟙 a)))
          (PseudoDoubleCategory.vcomp_assoc (commSqComparison H₁ F₁' U₁ P₁' s)
            (Restriction.ofCompanionLeft U₁ P₁'.loose).cell (P₁'.uniqueUpToIso P₂').hom
            (f₁₂ := u) (g₁₂ := 𝟙 a)).symm).trans
        (PseudoDoubleCategory.vcomp_assoc (Extension.ofConjointLeft F₁' H₁.loose).cell _
          (P₁'.uniqueUpToIso P₂').hom (f₁₂ := h ≫ p) (g₁₂ := 𝟙 a) (f₂₃ := u) (g₂₃ := 𝟙 a)
          (hf₁₂ := s.w.symm) (hg₁₂ := Category.comp_id (𝟙 a)) (hf₂₃ := Category.comp_id u)
          (hg₂₃ := Category.comp_id (𝟙 a)) (hf := Category.comp_id (h ≫ p))
          (hg := Category.comp_id (𝟙 a)) (hf' := s.w.symm)
          (hg' := Category.comp_id (𝟙 a))).symm)).trans ?_
  refine (congrArg (fun z => vcomp (H₂.uniqueUpToIso H₁).hom
        (vcomp z (P₁'.uniqueUpToIso P₂').hom (Category.comp_id (h ≫ p)) (Category.comp_id (𝟙 a)))
        (Category.id_comp (h ≫ p)) (Category.id_comp (𝟙 a)))
      (ofConjointLeft_cell_vcomp_commSqComparison_vcomp_ofCompanionLeft_cell
        H₁ F₁' U₁ P₁' s)).trans ?_
  rw [PseudoDoubleCategory.vcomp_assoc H₁.counit P₁'.unit (P₁'.uniqueUpToIso P₂').hom
      (f₂₃ := p) (g₂₃ := 𝟙 a), Conjoint.unit_vcomp_uniqueUpToIso_hom,
    ← PseudoDoubleCategory.vcomp_assoc (H₂.uniqueUpToIso H₁).hom H₁.counit P₂'.unit
      (f₁₂ := h) (g₁₂ := 𝟙 a), Companion.uniqueUpToIso_hom_vcomp_counit]

/-- On the identity square with canonical identity companions and conjoints, `commSqComparison` is
the identity cell. -/
@[simp]
theorem commSqComparison_id (a : D) :
    commSqComparison (Companion.id a) (Conjoint.id a) (Companion.id a) (Conjoint.id a) ⟨rfl⟩ =
      cellId (looseId a ⊙ looseId a) := by
  refine (commSqComparison_unique (Companion.id a) (Conjoint.id a)
    (Companion.id a) (Conjoint.id a) ⟨rfl⟩ (cellId (looseId a ⊙ looseId a)) ?_).symm
  have hL : (Extension.ofConjointLeft (Conjoint.id a) (Companion.id a).loose).cell =
      leftUnitorInv (looseId a) := by
    rw [Extension.ofConjointLeft_cell]
    simp only [Conjoint.id_loose, Conjoint.id_unit, Companion.id_loose]
    rw [PseudoDoubleCategory.hcomp_cellId, PseudoDoubleCategory.vcomp_id]
  have hR : (Restriction.ofCompanionLeft (Companion.id a) (Conjoint.id a).loose).cell =
      leftUnitor (looseId a) := by
    rw [Restriction.ofCompanionLeft_cell]
    simp only [Conjoint.id_loose, Companion.id_loose, Companion.id_counit]
    rw [PseudoDoubleCategory.hcomp_cellId, PseudoDoubleCategory.id_vcomp]
  have hbody :
      vcomp (leftUnitorInv (looseId a))
        (vcomp (cellId (looseId a ⊙ looseId a)) (leftUnitor (looseId a))
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 a)))
        rfl (Category.comp_id (𝟙 a)) =
      vcomp (cellId (looseId a)) (cellId (looseId a)) rfl (Category.id_comp (𝟙 a)) := by
    apply (Cell.cast_inj (Category.id_comp (𝟙 a)) rfl).mp
    simp only [PseudoDoubleCategory.cast_vcomp]
    rw [PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.leftUnitorInv_vcomp,
      PseudoDoubleCategory.id_vcomp]
  rw [hL, hR, Companion.id_counit, Conjoint.id_unit]
  exact hbody

end CommSqComparison

/-! ### Loose-composite Beck–Chevalley factorization -/

namespace Restriction

variable {a' b' a b x' y' x y : D}
  {h : a' ⟶ a} {k : b' ⟶ b} {f : a' ⟶ x'} {g : b' ⟶ y'}
  {p : a ⟶ x} {q : b ⟶ y} {u : x' ⟶ x} {v : y' ⟶ y}

private theorem looseCompFiveIso_inv_vcomp_hcomp_vcomp_ofCompanionConjoint_cell
    (H : Companion h) (K' : Conjoint k) (P' : Conjoint p) (Q : Companion q)
    (F' : Conjoint f) (G : Companion g) (U : Companion u) (V' : Conjoint v)
    (s : CommSq h f p u) (t : CommSq k g q v) (m : Loose a b) :
    vcomp
        (vcomp (looseCompFiveIso F'.loose H.loose m K'.loose G.loose).inv
          (vcomp
            (hcomp (hcomp (commSqComparison H F' U P' s) (cellId m))
              (commSqComparison G K' Q V' t.flip))
            (looseCompFiveIso U.loose P'.loose m Q.loose V'.loose).hom
            (Category.id_comp (𝟙 x')) (Category.id_comp (𝟙 y')))
          (Category.id_comp (𝟙 x')) (Category.id_comp (𝟙 y')))
        (Restriction.ofCompanionConjoint U ((P'.loose ⊙ m) ⊙ Q.loose) V').cell
        (Category.id_comp u) (Category.id_comp v) =
      vcomp (looseCompFiveIso F'.loose H.loose m K'.loose G.loose).inv
        (vcomp
          (hcomp (hcomp (commSqComparison H F' U P' s) (cellId m))
            (commSqComparison G K' Q V' t.flip))
          (hcomp (hcomp (Restriction.ofCompanionLeft U P'.loose).cell (cellId m))
            (Restriction.ofConjointRight Q.loose V').cell)
          (Category.id_comp u) (Category.id_comp v))
        (Category.id_comp u) (Category.id_comp v) := by
  refine (PseudoDoubleCategory.vcomp_assoc
      (looseCompFiveIso F'.loose H.loose m K'.loose G.loose).inv _
      (Restriction.ofCompanionConjoint U ((P'.loose ⊙ m) ⊙ Q.loose) V').cell
      (f₂₃ := u) (g₂₃ := v)).trans ?_
  refine congrArg (vcomp (looseCompFiveIso F'.loose H.loose m K'.loose G.loose).inv · _ _) ?_
  refine (PseudoDoubleCategory.vcomp_assoc
      (hcomp (hcomp (commSqComparison H F' U P' s) (cellId m))
        (commSqComparison G K' Q V' t.flip))
      (looseCompFiveIso U.loose P'.loose m Q.loose V'.loose).hom
      (Restriction.ofCompanionConjoint U ((P'.loose ⊙ m) ⊙ Q.loose) V').cell
      (f₂₃ := u) (g₂₃ := v)).trans ?_
  rw [Restriction.looseCompFiveIso_hom_vcomp_ofCompanionConjoint_cell]
  rfl

/-- For restrictions and extensions built from companions and conjoints, the Beck–Chevalley
comparison is the conjugate by `looseCompFiveIso` of the loose composite of `commSqComparison s`,
`cellId m`, and `commSqComparison t.flip`. -/
theorem beckChevalley_ofCompanionConjoint_eq_conj_hcomp
    (H : Companion h) (K' : Conjoint k) (P' : Conjoint p) (Q : Companion q)
    (F' : Conjoint f) (G : Companion g) (U : Companion u) (V' : Conjoint v)
    (s : CommSq h f p u) (t : CommSq k g q v) (m : Loose a b) :
    (Restriction.ofCompanionConjoint H m K').beckChevalley
        (Extension.ofConjointCompanion P' m Q)
        (Extension.ofConjointCompanion F' ((H.loose ⊙ m) ⊙ K'.loose) G)
        (Restriction.ofCompanionConjoint U ((P'.loose ⊙ m) ⊙ Q.loose) V') s t =
      Globular.comp (looseCompFiveIso F'.loose H.loose m K'.loose G.loose).inv
        (Globular.comp
          (hcomp (hcomp (commSqComparison H F' U P' s) (cellId m))
            (commSqComparison G K' Q V' t.flip))
          (looseCompFiveIso U.loose P'.loose m Q.loose V'.loose).hom) := by
  symm
  refine Restriction.beckChevalley_unique
    (Restriction.ofCompanionConjoint H m K')
    (Extension.ofConjointCompanion P' m Q)
    (Extension.ofConjointCompanion F' ((H.loose ⊙ m) ⊙ K'.loose) G)
    (Restriction.ofCompanionConjoint U ((P'.loose ⊙ m) ⊙ Q.loose) V') s t _ ?_
  refine (congrArg
      (vcomp (Extension.ofConjointCompanion F' ((H.loose ⊙ m) ⊙ K'.loose) G).cell ·
        s.w.symm t.w.symm)
      ((congrArg (vcomp ·
          (Restriction.ofCompanionConjoint U ((P'.loose ⊙ m) ⊙ Q.loose) V').cell
          (Category.id_comp u) (Category.id_comp v))
        (by simp only [Globular.comp_def]; rfl)).trans
        (looseCompFiveIso_inv_vcomp_hcomp_vcomp_ofCompanionConjoint_cell
          H K' P' Q F' G U V' s t m))).trans ?_
  refine (PseudoDoubleCategory.vcomp_assoc
      (Extension.ofConjointCompanion F' ((H.loose ⊙ m) ⊙ K'.loose) G).cell
      (looseCompFiveIso F'.loose H.loose m K'.loose G.loose).inv _
      (f₁₂ := f) (g₁₂ := g) (hf := s.w.symm) (hg := t.w.symm)
      (hf' := s.w.symm) (hg' := t.w.symm)).symm.trans ?_
  rw [Extension.ofConjointCompanion_cell_vcomp_looseCompFiveIso_inv]
  refine (congrArg (vcomp _ · s.w.symm t.w.symm)
      ((PseudoDoubleCategory.interchange _ _ _ _
          (hf := Category.id_comp u) (hg := Category.id_comp (𝟙 b))
          (hh := Category.id_comp v)).symm.trans
        (congrArg (hcomp · _)
          ((PseudoDoubleCategory.interchange _ _ _ _
              (hf := Category.id_comp u) (hg := Category.id_comp (𝟙 a))
              (hh := Category.id_comp (𝟙 b))).symm.trans
            (congrArg (hcomp _ ·) (PseudoDoubleCategory.id_vcomp (cellId m))))))).trans ?_
  refine ((PseudoDoubleCategory.interchange _ _ _ _
      (hf := s.w.symm) (hg := Category.comp_id (𝟙 b)) (hh := t.w.symm)).symm.trans ?_).trans
    (Restriction.ofCompanionConjoint_cell_vcomp_ofConjointCompanion_cell H K' P' Q m).symm
  refine (congrArg (hcomp · _)
      ((PseudoDoubleCategory.interchange _ _ _ _
          (hf := s.w.symm) (hg := Category.comp_id (𝟙 a)) (hh := Category.comp_id (𝟙 b))).symm.trans
        (congrArg (hcomp _ ·) (PseudoDoubleCategory.id_vcomp (cellId m))))).trans ?_
  rw [ofConjointLeft_cell_vcomp_commSqComparison_vcomp_ofCompanionLeft_cell H F' U P' s,
    ofCompanionRight_cell_vcomp_commSqComparison_vcomp_ofConjointRight_cell G K' Q V' t.flip]
  refine (congrArg (hcomp · _)
      ((congrArg (hcomp _ ·) (PseudoDoubleCategory.id_vcomp (cellId m)).symm).trans
        (PseudoDoubleCategory.interchange H.counit P'.unit (cellId m) (cellId m)
          (hf := rfl) (hg := Category.id_comp (𝟙 a)) (hh := Category.id_comp (𝟙 b))))).trans ?_
  refine (PseudoDoubleCategory.interchange (hcomp H.counit (cellId m)) (hcomp P'.unit (cellId m))
      K'.counit Q.unit (hf := rfl) (hg := Category.id_comp (𝟙 b)) (hh := rfl)).trans ?_
  rfl

/-- Conjugating the companion–conjoint Beck–Chevalley comparison by `looseCompFiveIso` recovers
the loose composite of `commSqComparison s`, `cellId m`, and `commSqComparison t.flip`. -/
theorem looseCompFiveIso_hom_comp_beckChevalley_comp_inv
    (H : Companion h) (K' : Conjoint k) (P' : Conjoint p) (Q : Companion q)
    (F' : Conjoint f) (G : Companion g) (U : Companion u) (V' : Conjoint v)
    (s : CommSq h f p u) (t : CommSq k g q v) (m : Loose a b) :
    Globular.comp (looseCompFiveIso F'.loose H.loose m K'.loose G.loose).hom
        (Globular.comp
          ((Restriction.ofCompanionConjoint H m K').beckChevalley
            (Extension.ofConjointCompanion P' m Q)
            (Extension.ofConjointCompanion F' ((H.loose ⊙ m) ⊙ K'.loose) G)
            (Restriction.ofCompanionConjoint U ((P'.loose ⊙ m) ⊙ Q.loose) V') s t)
          (looseCompFiveIso U.loose P'.loose m Q.loose V'.loose).inv) =
      hcomp (hcomp (commSqComparison H F' U P' s) (cellId m))
        (commSqComparison G K' Q V' t.flip) :=
  (congrArg (fun z => Globular.comp (looseCompFiveIso F'.loose H.loose m K'.loose G.loose).hom
      (Globular.comp z (looseCompFiveIso U.loose P'.loose m Q.loose V'.loose).inv))
    (beckChevalley_ofCompanionConjoint_eq_conj_hcomp H K' P' Q F' G U V' s t m)).trans
    (globular_iso_hom_comp_inv_comp_hom_comp_inv _ _ _)

end Restriction

/-! ### Equipment specialization -/

namespace IsEquipment

variable [IsEquipment D]

section CommSq

variable {a' a x' x : D} {h : a' ⟶ a} {f : a' ⟶ x'} {p : a ⟶ x} {u : x' ⟶ x}

/-- The chosen square comparison cell `f^* ⊙ h_! ⟶ u_! ⊙ p^*` for a commutative square in an
equipment. -/
noncomputable def commSqComparison (s : CommSq h f p u) :
    Globular ((Conjoint.choose f).loose ⊙ (Companion.choose h).loose)
      ((Companion.choose u).loose ⊙ (Conjoint.choose p).loose) :=
  TauCeti.commSqComparison (Companion.choose h) (Conjoint.choose f)
    (Companion.choose u) (Conjoint.choose p) s

/-- `IsEquipment.commSqComparison` is `TauCeti.commSqComparison` on the chosen companions and
conjoints. -/
theorem commSqComparison_def (s : CommSq h f p u) :
    commSqComparison s =
      TauCeti.commSqComparison (Companion.choose h) (Conjoint.choose f)
        (Companion.choose u) (Conjoint.choose p) s := (rfl)

/-- Left-sided pasting equation characterizing `IsEquipment.commSqComparison`. -/
@[simp↓]
theorem ofConjointLeft_cell_vcomp_commSqComparison_vcomp_ofCompanionLeft_cell
    (s : CommSq h f p u) :
    vcomp (Extension.ofConjointLeft (Conjoint.choose f) (Companion.choose h).loose).cell
        (vcomp (commSqComparison s)
          (Restriction.ofCompanionLeft (Companion.choose u) (Conjoint.choose p).loose).cell
          (Category.id_comp u) (Category.id_comp (𝟙 a)))
        s.w.symm (Category.comp_id (𝟙 a)) =
      vcomp (Companion.choose h).counit (Conjoint.choose p).unit rfl (Category.id_comp (𝟙 a)) :=
  TauCeti.ofConjointLeft_cell_vcomp_commSqComparison_vcomp_ofCompanionLeft_cell
    (Companion.choose h) (Conjoint.choose f) (Companion.choose u) (Conjoint.choose p) s

/-- The left-sided pasting equation uniquely determines `IsEquipment.commSqComparison`. -/
theorem commSqComparison_unique (s : CommSq h f p u)
    (β : Globular ((Conjoint.choose f).loose ⊙ (Companion.choose h).loose)
      ((Companion.choose u).loose ⊙ (Conjoint.choose p).loose))
    (hβ : vcomp (Extension.ofConjointLeft (Conjoint.choose f) (Companion.choose h).loose).cell
        (vcomp β (Restriction.ofCompanionLeft (Companion.choose u) (Conjoint.choose p).loose).cell
          (Category.id_comp u) (Category.id_comp (𝟙 a)))
        s.w.symm (Category.comp_id (𝟙 a)) =
      vcomp (Companion.choose h).counit (Conjoint.choose p).unit rfl (Category.id_comp (𝟙 a))) :
    β = commSqComparison s :=
  TauCeti.commSqComparison_unique
    (Companion.choose h) (Conjoint.choose f) (Companion.choose u) (Conjoint.choose p) s β hβ

/-- Right-sided pasting equation characterizing `IsEquipment.commSqComparison`. -/
@[simp↓]
theorem ofCompanionRight_cell_vcomp_commSqComparison_vcomp_ofConjointRight_cell
    (s : CommSq h f p u) :
    vcomp (Extension.ofCompanionRight (Conjoint.choose f).loose (Companion.choose h)).cell
        (vcomp (commSqComparison s)
          (Restriction.ofConjointRight (Companion.choose u).loose (Conjoint.choose p)).cell
          (Category.id_comp (𝟙 x')) (Category.id_comp p))
        (Category.id_comp (𝟙 x')) s.w =
      vcomp (Conjoint.choose f).counit (Companion.choose u).unit (Category.id_comp (𝟙 x')) rfl :=
  TauCeti.ofCompanionRight_cell_vcomp_commSqComparison_vcomp_ofConjointRight_cell
    (Companion.choose h) (Conjoint.choose f) (Companion.choose u) (Conjoint.choose p) s

/-- The right-sided pasting equation uniquely determines `IsEquipment.commSqComparison`. -/
theorem commSqComparison_unique_right (s : CommSq h f p u)
    (β : Globular ((Conjoint.choose f).loose ⊙ (Companion.choose h).loose)
      ((Companion.choose u).loose ⊙ (Conjoint.choose p).loose))
    (hβ : vcomp (Extension.ofCompanionRight (Conjoint.choose f).loose (Companion.choose h)).cell
        (vcomp β (Restriction.ofConjointRight (Companion.choose u).loose (Conjoint.choose p)).cell
          (Category.id_comp (𝟙 x')) (Category.id_comp p))
        (Category.id_comp (𝟙 x')) s.w =
      vcomp (Conjoint.choose f).counit (Companion.choose u).unit (Category.id_comp (𝟙 x')) rfl) :
    β = commSqComparison s :=
  TauCeti.commSqComparison_unique_right
    (Companion.choose h) (Conjoint.choose f) (Companion.choose u) (Conjoint.choose p) s β hβ

/-- `IsEquipment.commSqComparison` is the mate under the chosen companion–conjoint adjunctions of
the canonical comparison isomorphism `(((h_!).comp (p_!)).cast s.w).uniqueUpToIso ((f_!).comp u_!)`.
-/
theorem commSqComparison_eq_mateEquiv (s : CommSq h f p u) :
    commSqComparison s =
      Bicategory.mateEquiv
        ((Companion.choose f).adjunction (Conjoint.choose f))
        ((Companion.choose p).adjunction (Conjoint.choose p))
        ((((Companion.choose h).comp (Companion.choose p)).cast s.w).uniqueUpToIso
          ((Companion.choose f).comp (Companion.choose u))).hom :=
  TauCeti.commSqComparison_eq_mateEquiv
    (Companion.choose h) (Companion.choose f) (Conjoint.choose f)
    (Companion.choose u) (Companion.choose p) (Conjoint.choose p) s

end CommSq

section BeckChevalley

variable {a' b' a b x' y' x y : D}
  {h : a' ⟶ a} {k : b' ⟶ b} {f : a' ⟶ x'} {g : b' ⟶ y'}
  {p : a ⟶ x} {q : b ⟶ y} {u : x' ⟶ x} {v : y' ⟶ y}

/-- In an equipment, the chosen Beck–Chevalley comparison equals the conjugate by
`looseCompFiveIso` of the loose composite of `commSqComparison s`, `cellId m`, and
`commSqComparison t.flip`. -/
theorem beckChevalley_eq_conj_hcomp (s : CommSq h f p u) (t : CommSq k g q v) (m : Loose a b) :
    beckChevalley s t m =
      Globular.comp
        (looseCompFiveIso (Conjoint.choose f).loose (Companion.choose h).loose m
          (Conjoint.choose k).loose (Companion.choose g).loose).inv
        (Globular.comp
          (hcomp (hcomp (commSqComparison s) (cellId m)) (commSqComparison t.flip))
          (looseCompFiveIso (Companion.choose u).loose (Conjoint.choose p).loose m
            (Companion.choose q).loose (Conjoint.choose v).loose).hom) := by
  symm
  apply beckChevalley_unique
  have h := Restriction.cell_vcomp_beckChevalley_vcomp_cell
    (Restriction.ofCompanionConjoint (Companion.choose h) m (Conjoint.choose k))
    (Extension.ofConjointCompanion (Conjoint.choose p) m (Companion.choose q))
    (Extension.ofConjointCompanion (Conjoint.choose f)
      (((Companion.choose h).loose ⊙ m) ⊙ (Conjoint.choose k).loose) (Companion.choose g))
    (Restriction.ofCompanionConjoint (Companion.choose u)
      (((Conjoint.choose p).loose ⊙ m) ⊙ (Companion.choose q).loose) (Conjoint.choose v))
    s t
  rw [Restriction.beckChevalley_ofCompanionConjoint_eq_conj_hcomp] at h
  rw [restrictCell_eq_ofCompanionConjoint, extendCell_eq_ofConjointCompanion,
    extendCell_eq_ofConjointCompanion, restrictCell_eq_ofCompanionConjoint]
  exact h

/-- Conjugating the chosen Beck–Chevalley comparison by `looseCompFiveIso` recovers the loose
composite of `commSqComparison s`, `cellId m`, and `commSqComparison t.flip`. -/
theorem looseCompFiveIso_hom_comp_beckChevalley_comp_inv
    (s : CommSq h f p u) (t : CommSq k g q v) (m : Loose a b) :
    Globular.comp
        (looseCompFiveIso (Conjoint.choose f).loose (Companion.choose h).loose m
          (Conjoint.choose k).loose (Companion.choose g).loose).hom
        (Globular.comp (beckChevalley s t m)
          (looseCompFiveIso (Companion.choose u).loose (Conjoint.choose p).loose m
            (Companion.choose q).loose (Conjoint.choose v).loose).inv) =
      hcomp (hcomp (commSqComparison s) (cellId m)) (commSqComparison t.flip) :=
  (congrArg (fun z => Globular.comp
      (looseCompFiveIso (Conjoint.choose f).loose (Companion.choose h).loose m
        (Conjoint.choose k).loose (Companion.choose g).loose).hom
      (Globular.comp z
        (looseCompFiveIso (Companion.choose u).loose (Conjoint.choose p).loose m
          (Companion.choose q).loose (Conjoint.choose v).loose).inv))
    (beckChevalley_eq_conj_hcomp s t m)).trans
    (globular_iso_hom_comp_inv_comp_hom_comp_inv _ _ _)

end BeckChevalley

end IsEquipment

end TauCeti
