/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Sliding cells past companions and conjoints

For tight arrows `f : a ⟶ c` and `g : b ⟶ d` equipped with companions `f_!`, `g_!` and
conjoints `f^*`, `g^*`, any cell `α : Cell m n f g` corresponds bijectively to globular cells in
four ways:

```text
Cell m n f g  ≃  Globular (m ⊙ g_!) (f_! ⊙ n)
              ≃  Globular m ((f_! ⊙ n) ⊙ g^*)
              ≃  Globular ((f^* ⊙ m) ⊙ g_!) n
              ≃  Globular (f^* ⊙ m) (n ⊙ g^*).
```

These four equivalences (`TauCeti.slideCompanions`, `TauCeti.slideRestrict`, `TauCeti.slideExtend`,
and `TauCeti.slideConjoints`) are related to one another via the bicategorical adjunctions
`f_! ⊣ f^*` and `g_! ⊣ g^*` in `LooseBicat D`, with the composite bijection from the first to
the fourth being `CategoryTheory.Bicategory.mateEquiv`.

## Main declarations

* `TauCeti.slideCompanions`: `Cell m n f g ≃ Globular (m ⊙ G.loose) (F.loose ⊙ n)`.
* `TauCeti.slideRestrict`: `Cell m n f g ≃ Globular m ((F.loose ⊙ n) ⊙ G.loose)`.
* `TauCeti.slideExtend`: `Cell m n f g ≃ Globular ((F.loose ⊙ m) ⊙ G.loose) n`.
* `TauCeti.slideConjoints`: `Cell m n f g ≃ Globular (F.loose ⊙ m) (n ⊙ G.loose)`.
* `TauCeti.slideRestrict_eq_homEquiv₂_slideCompanions`,
  `TauCeti.slideConjoints_eq_homEquiv₂_slideExtend`,
  `TauCeti.slideExtend_eq_associator_comp_homEquiv₁_slideCompanions`,
  `TauCeti.slideConjoints_eq_homEquiv₁_slideRestrict`,
  `TauCeti.slideConjoints_eq_mateEquiv_slideCompanions`: identifications with the adjunction
  bijections and `Bicategory.mateEquiv` in `LooseBicat D`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Proposition 5.5 and Appendix C.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory Opposite PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct CategoryTheory.Bicategory

section

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-! ### The four sliding bijections -/

section Bijections

/-- Slide a cell `Cell m n f g` into a globular cell `m ⊙ G.loose ⇒ F.loose ⊙ n` using
companions `F` of `f` and `G` of `g`. -/
def slideCompanions {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Companion g) (m : Loose a b) (n : Loose c d) :
    Cell m n f g ≃ Globular (m ⊙ G.loose) (F.loose ⊙ n) where
  toFun α :=
    (Extension.ofCompanionRight m G).desc
      ((Restriction.ofCompanionLeft F n).lift α (Category.id_comp f) (Category.comp_id g))
      (Category.id_comp _) (Category.comp_id _)
  invFun β :=
    vcomp
      (vcomp
        (vcomp (rightUnitorInv m) (hcomp (cellId m) G.unit)
          (Category.id_comp (𝟙 a)) (Category.id_comp g))
        β (Category.comp_id (𝟙 a)) (Category.comp_id g))
      (vcomp (hcomp F.counit (cellId n)) (leftUnitor n)
        (Category.comp_id f) (Category.comp_id (𝟙 d)))
      (Category.id_comp f) (Category.comp_id g)
  left_inv α := by
    have h1 :
        vcomp
            (vcomp
              (vcomp (rightUnitorInv m) (hcomp (cellId m) G.unit)
                (Category.id_comp (𝟙 a)) (Category.id_comp g))
              ((Extension.ofCompanionRight m G).desc
                ((Restriction.ofCompanionLeft F n).lift α (Category.id_comp f) (Category.comp_id g))
                (Category.id_comp _) (Category.comp_id _))
              (Category.comp_id (𝟙 a)) (Category.comp_id g))
            (vcomp (hcomp F.counit (cellId n)) (leftUnitor n)
              (Category.comp_id f) (Category.comp_id (𝟙 d)))
            (Category.id_comp f) (Category.comp_id g) =
          vcomp
            ((Restriction.ofCompanionLeft F n).lift α (Category.id_comp f) (Category.comp_id g))
            (Restriction.ofCompanionLeft F n).cell (Category.id_comp f) (Category.comp_id g) :=
      congrArg (fun x => vcomp x (Restriction.ofCompanionLeft F n).cell _ _)
        ((Extension.ofCompanionRight m G).vcomp_desc _ (Category.id_comp _) (Category.comp_id _))
    exact h1.trans ((Restriction.ofCompanionLeft F n).lift_vcomp α _ _)
  right_inv β := by
    have h1 :
        (Restriction.ofCompanionLeft F n).lift
            (vcomp
              (vcomp
                (vcomp (rightUnitorInv m) (hcomp (cellId m) G.unit)
                  (Category.id_comp (𝟙 a)) (Category.id_comp g))
                β (Category.comp_id (𝟙 a)) (Category.comp_id g))
              (vcomp (hcomp F.counit (cellId n)) (leftUnitor n)
                (Category.comp_id f) (Category.comp_id (𝟙 d)))
              (Category.id_comp f) (Category.comp_id g))
            (Category.id_comp f) (Category.comp_id g) =
          vcomp (Extension.ofCompanionRight m G).cell β
            (Category.comp_id (𝟙 a)) (Category.comp_id g) :=
      (Restriction.ofCompanionLeft F n).lift_vcomp_self _ _ _
    exact (congrArg (fun x => (Extension.ofCompanionRight m G).desc x _ _) h1).trans
      ((Extension.ofCompanionRight m G).desc_vcomp_self β _ _)

@[simp]
theorem slideCompanions_symm_apply {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Companion g) (m : Loose a b) (n : Loose c d)
    (β : Globular (m ⊙ G.loose) (F.loose ⊙ n)) :
    (slideCompanions F G m n).symm β =
      vcomp
        (vcomp
          (vcomp (rightUnitorInv m) (hcomp (cellId m) G.unit)
            (Category.id_comp (𝟙 a)) (Category.id_comp g))
          β (Category.comp_id (𝟙 a)) (Category.comp_id g))
        (vcomp (hcomp F.counit (cellId n)) (leftUnitor n)
          (Category.comp_id f) (Category.comp_id (𝟙 d)))
        (Category.id_comp f) (Category.comp_id g) :=
  (rfl)

theorem slideCompanions_eq_iff {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Companion g) (m : Loose a b) (n : Loose c d)
    (α : Cell m n f g) (β : Globular (m ⊙ G.loose) (F.loose ⊙ n)) :
    slideCompanions F G m n α = β ↔
      vcomp
          (vcomp
            (vcomp (rightUnitorInv m) (hcomp (cellId m) G.unit)
              (Category.id_comp (𝟙 a)) (Category.id_comp g))
            β (Category.comp_id (𝟙 a)) (Category.comp_id g))
          (vcomp (hcomp F.counit (cellId n)) (leftUnitor n)
            (Category.comp_id f) (Category.comp_id (𝟙 d)))
          (Category.id_comp f) (Category.comp_id g) = α := by
  rw [← Equiv.eq_symm_apply, slideCompanions_symm_apply, eq_comm]

theorem slideCompanions_apply {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Companion g) (m : Loose a b) (n : Loose c d) (α : Cell m n f g) :
    slideCompanions F G m n α =
      vcomp (hcomp (vcomp (leftUnitorInv m) (hcomp F.unit α)
            (Category.id_comp (𝟙 a)) (Category.id_comp g)) G.counit)
        (rightUnitor (F.loose ⊙ n)) (Category.comp_id (𝟙 a)) (Category.comp_id (𝟙 d)) := by
  dsimp only [slideCompanions]
  simp [PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.id_vcomp,
    PseudoDoubleCategory.vcomp_id]

/-- Slide a cell `Cell m n f g` into a globular cell `m ⇒ (F.loose ⊙ n) ⊙ G.loose` using a
companion `F` of `f` and a conjoint `G` of `g`. -/
def slideRestrict {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Conjoint g) (m : Loose a b) (n : Loose c d) :
    Cell m n f g ≃ Globular m ((F.loose ⊙ n) ⊙ G.loose) where
  toFun α :=
    (Restriction.ofCompanionConjoint F n G).lift α (Category.id_comp f) (Category.id_comp g)
  invFun φ :=
    vcomp φ
      (vcomp
        (vcomp (hcomp (hcomp F.counit (cellId n)) G.counit) (rightUnitor (looseId c ⊙ n))
          (Category.comp_id f) (Category.comp_id g))
        (leftUnitor n) (Category.comp_id f) (Category.comp_id g))
      (Category.id_comp f) (Category.id_comp g)
  left_inv α :=
    (congrArg (vcomp _ · (Category.id_comp f) (Category.id_comp g))
      (Restriction.ofCompanionConjoint_cell_eq F n G).symm).trans
      ((Restriction.ofCompanionConjoint F n G).lift_vcomp α _ _)
  right_inv φ :=
    (congrArg (fun x =>
        (Restriction.ofCompanionConjoint F n G).lift x (Category.id_comp f) (Category.id_comp g))
      (congrArg (vcomp φ · (Category.id_comp f) (Category.id_comp g))
        (Restriction.ofCompanionConjoint_cell_eq F n G).symm)).trans
      ((Restriction.ofCompanionConjoint F n G).lift_vcomp_self φ _ _)

@[simp]
theorem slideRestrict_symm_apply {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Conjoint g) (m : Loose a b) (n : Loose c d)
    (φ : Globular m ((F.loose ⊙ n) ⊙ G.loose)) :
    (slideRestrict F G m n).symm φ =
      vcomp φ
        (vcomp
          (vcomp (hcomp (hcomp F.counit (cellId n)) G.counit) (rightUnitor (looseId c ⊙ n))
            (Category.comp_id f) (Category.comp_id g))
          (leftUnitor n) (Category.comp_id f) (Category.comp_id g))
        (Category.id_comp f) (Category.id_comp g) :=
  (rfl)

theorem slideRestrict_eq_iff {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Conjoint g) (m : Loose a b) (n : Loose c d)
    (α : Cell m n f g) (φ : Globular m ((F.loose ⊙ n) ⊙ G.loose)) :
    slideRestrict F G m n α = φ ↔
      vcomp φ
          (vcomp
            (vcomp (hcomp (hcomp F.counit (cellId n)) G.counit) (rightUnitor (looseId c ⊙ n))
              (Category.comp_id f) (Category.comp_id g))
            (leftUnitor n) (Category.comp_id f) (Category.comp_id g))
          (Category.id_comp f) (Category.id_comp g) = α := by
  rw [← Equiv.eq_symm_apply, slideRestrict_symm_apply, eq_comm]

theorem slideRestrict_apply {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Conjoint g) (m : Loose a b) (n : Loose c d) (α : Cell m n f g) :
    slideRestrict F G m n α =
      (Restriction.ofCompanionConjoint F n G).lift α (Category.id_comp f) (Category.id_comp g) :=
  (rfl)

/-- Slide a cell `Cell m n f g` into a globular cell `(F.loose ⊙ m) ⊙ G.loose ⇒ n` using a
conjoint `F` of `f` and a companion `G` of `g`. -/
def slideExtend {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Companion g) (m : Loose a b) (n : Loose c d) :
    Cell m n f g ≃ Globular ((F.loose ⊙ m) ⊙ G.loose) n where
  toFun α :=
    (Extension.ofConjointCompanion F m G).desc α (Category.comp_id f) (Category.comp_id g)
  invFun ψ :=
    vcomp
      (vcomp
        (vcomp (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m))
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
        (hcomp (hcomp F.unit (cellId m)) G.unit)
        (Category.id_comp f) (Category.id_comp g))
      ψ (Category.comp_id f) (Category.comp_id g)
  left_inv α :=
    (congrArg (vcomp · _ (Category.comp_id f) (Category.comp_id g))
      (Extension.ofConjointCompanion_cell_eq F m G).symm).trans
      ((Extension.ofConjointCompanion F m G).vcomp_desc α _ _)
  right_inv ψ :=
    (congrArg (fun x =>
        (Extension.ofConjointCompanion F m G).desc x (Category.comp_id f) (Category.comp_id g))
      (congrArg (vcomp · ψ (Category.comp_id f) (Category.comp_id g))
        (Extension.ofConjointCompanion_cell_eq F m G).symm)).trans
      ((Extension.ofConjointCompanion F m G).desc_vcomp_self ψ _ _)

@[simp]
theorem slideExtend_symm_apply {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Companion g) (m : Loose a b) (n : Loose c d)
    (ψ : Globular ((F.loose ⊙ m) ⊙ G.loose) n) :
    (slideExtend F G m n).symm ψ =
      vcomp
        (vcomp
          (vcomp (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m))
            (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
          (hcomp (hcomp F.unit (cellId m)) G.unit)
          (Category.id_comp f) (Category.id_comp g))
        ψ (Category.comp_id f) (Category.comp_id g) :=
  (rfl)

theorem slideExtend_eq_iff {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Companion g) (m : Loose a b) (n : Loose c d)
    (α : Cell m n f g) (ψ : Globular ((F.loose ⊙ m) ⊙ G.loose) n) :
    slideExtend F G m n α = ψ ↔
      vcomp
          (vcomp
            (vcomp (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m))
              (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
            (hcomp (hcomp F.unit (cellId m)) G.unit)
            (Category.id_comp f) (Category.id_comp g))
          ψ (Category.comp_id f) (Category.comp_id g) = α := by
  rw [← Equiv.eq_symm_apply, slideExtend_symm_apply, eq_comm]

theorem slideExtend_apply {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Companion g) (m : Loose a b) (n : Loose c d) (α : Cell m n f g) :
    slideExtend F G m n α =
      (Extension.ofConjointCompanion F m G).desc α (Category.comp_id f) (Category.comp_id g) :=
  (rfl)

private theorem unop_slideRestrict_symm_general {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F₀ : Companion f.op) (G₀ : Conjoint g.op)
    (m₀ : Loose (op c) (op d)) (n₀ : Loose (op a) (op b))
    (ψ₀ : Globular m₀ ((F₀.loose ⊙ n₀) ⊙ G₀.loose)) :
    ((slideRestrict F₀ G₀ m₀ n₀).symm ψ₀).unop =
      vcomp
        (vcomp
          (vcomp (leftUnitorInv n₀.unop) (rightUnitorInv (looseId a ⊙ n₀.unop))
            (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
          (hcomp (hcomp F₀.counit.unop (cellId n₀.unop)) G₀.counit.unop)
          (Category.id_comp f) (Category.id_comp g))
        ψ₀.unop (Category.comp_id f) (Category.comp_id g) := by
  rw [slideRestrict_symm_apply]
  simp only [TightOp.unop_vcomp, TightOp.unop_leftUnitor, TightOp.unop_rightUnitor,
    TightOp.unop_hcomp, TightOp.unop_cellId]
  rw [← PseudoDoubleCategory.vcomp_assoc (leftUnitorInv n₀.unop)
      (rightUnitorInv (looseId (op a) ⊙ n₀).unop)
      (hcomp (hcomp F₀.counit.unop (cellId n₀.unop)) G₀.counit.unop)
      (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b)]
  rfl

/-- Tight duality identifies the inverse of `slideRestrict` in `Dᵒᵖ` with the inverse of
`slideExtend`. -/
theorem unop_slideRestrict_symm_eq_slideExtend_symm {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Companion g) (m : Loose a b) (n : Loose c d)
    (ψ : Globular ((F.loose ⊙ m) ⊙ G.loose) n) :
    ((slideRestrict ((Companion.tightOpEquivConjoint f).symm F)
        ((Conjoint.tightOpEquivCompanion g).symm G)
        (TightOp.opLoose n) (TightOp.opLoose m)).symm (TightOp.opCell ψ)).unop =
      (slideExtend F G m n).symm ψ := by
  let Fop := (Companion.tightOpEquivConjoint f).symm F
  let Gop := (Conjoint.tightOpEquivCompanion g).symm G
  have h := unop_slideRestrict_symm_general Fop Gop (TightOp.opLoose n) (TightOp.opLoose m)
    (TightOp.opCell ψ)
  erw [TightOp.unop_opCell] at h
  exact h

/-- Tight duality identifies `slideExtend` with `slideRestrict` in `Dᵒᵖ`. -/
theorem unop_slideRestrict_eq_slideExtend {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Companion g) (m : Loose a b) (n : Loose c d) (α : Cell m n f g) :
    (slideRestrict ((Companion.tightOpEquivConjoint f).symm F)
        ((Conjoint.tightOpEquivCompanion g).symm G)
        (TightOp.opLoose n) (TightOp.opLoose m) (TightOp.opCell α)).unop =
      slideExtend F G m n α := by
  let Fop := (Companion.tightOpEquivConjoint f).symm F
  let Gop := (Conjoint.tightOpEquivCompanion g).symm G
  let res : Globular ((F.loose ⊙ m) ⊙ G.loose) n :=
    (slideRestrict Fop Gop (TightOp.opLoose n) (TightOp.opLoose m) (TightOp.opCell α)).unop
  refine ((slideExtend_eq_iff F G m n α res).mpr ?_).symm
  have h1 := congrArg TightOp.Cell.unop
    ((slideRestrict Fop Gop (TightOp.opLoose n) (TightOp.opLoose m)).symm_apply_apply
      (TightOp.opCell α))
  rw [TightOp.unop_opCell] at h1
  have h2 := unop_slideRestrict_symm_eq_slideExtend_symm F G m n res
  have hres : TightOp.opCell res =
      slideRestrict Fop Gop (TightOp.opLoose n) (TightOp.opLoose m) (TightOp.opCell α) :=
    TightOp.opCell_unop _
  exact ((slideExtend_symm_apply F G m n res).symm.trans h2.symm).trans
    ((congrArg (fun x => ((slideRestrict Fop Gop _ _).symm x).unop) hres).trans h1)

/-- Slide a cell `Cell m n f g` into a globular cell `F.loose ⊙ m ⇒ n ⊙ G.loose` using
conjoints `F` of `f` and `G` of `g`. -/
def slideConjoints {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Conjoint g) (m : Loose a b) (n : Loose c d) :
    Cell m n f g ≃ Globular (F.loose ⊙ m) (n ⊙ G.loose) where
  toFun α :=
    (Extension.ofConjointLeft F m).desc
      ((Restriction.ofConjointRight n G).lift α (Category.comp_id f) (Category.id_comp g))
      (Category.comp_id _) (Category.id_comp _)
  invFun γ :=
    vcomp
      (vcomp
        (vcomp (leftUnitorInv m) (hcomp F.unit (cellId m))
          (Category.id_comp f) (Category.id_comp (𝟙 b)))
        γ (Category.comp_id f) (Category.comp_id (𝟙 b)))
      (vcomp (hcomp (cellId n) G.counit) (rightUnitor n)
        (Category.comp_id (𝟙 c)) (Category.comp_id g))
      (Category.comp_id f) (Category.id_comp g)
  left_inv α := by
    have h1 :
        vcomp
            (vcomp
              (vcomp (leftUnitorInv m) (hcomp F.unit (cellId m))
                (Category.id_comp f) (Category.id_comp (𝟙 b)))
              ((Extension.ofConjointLeft F m).desc
                ((Restriction.ofConjointRight n G).lift α (Category.comp_id f) (Category.id_comp g))
                (Category.comp_id _) (Category.id_comp _))
              (Category.comp_id f) (Category.comp_id (𝟙 b)))
            (vcomp (hcomp (cellId n) G.counit) (rightUnitor n)
              (Category.comp_id (𝟙 c)) (Category.comp_id g))
            (Category.comp_id f) (Category.id_comp g) =
          vcomp
            ((Restriction.ofConjointRight n G).lift α (Category.comp_id f) (Category.id_comp g))
            (Restriction.ofConjointRight n G).cell (Category.comp_id f) (Category.id_comp g) :=
      congrArg (fun x => vcomp x (Restriction.ofConjointRight n G).cell _ _)
        ((Extension.ofConjointLeft F m).vcomp_desc _ (Category.comp_id _) (Category.id_comp _))
    exact h1.trans ((Restriction.ofConjointRight n G).lift_vcomp α _ _)
  right_inv γ := by
    have h1 :
        (Restriction.ofConjointRight n G).lift
            (vcomp
              (vcomp
                (vcomp (leftUnitorInv m) (hcomp F.unit (cellId m))
                  (Category.id_comp f) (Category.id_comp (𝟙 b)))
                γ (Category.comp_id f) (Category.comp_id (𝟙 b)))
              (vcomp (hcomp (cellId n) G.counit) (rightUnitor n)
                (Category.comp_id (𝟙 c)) (Category.comp_id g))
              (Category.comp_id f) (Category.id_comp g))
            (Category.comp_id f) (Category.id_comp g) =
          vcomp (Extension.ofConjointLeft F m).cell γ
            (Category.comp_id f) (Category.comp_id (𝟙 b)) :=
      (Restriction.ofConjointRight n G).lift_vcomp_self _ _ _
    exact (congrArg (fun x => (Extension.ofConjointLeft F m).desc x _ _) h1).trans
      ((Extension.ofConjointLeft F m).desc_vcomp_self γ _ _)

@[simp]
theorem slideConjoints_symm_apply {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Conjoint g) (m : Loose a b) (n : Loose c d)
    (γ : Globular (F.loose ⊙ m) (n ⊙ G.loose)) :
    (slideConjoints F G m n).symm γ =
      vcomp
        (vcomp
          (vcomp (leftUnitorInv m) (hcomp F.unit (cellId m))
            (Category.id_comp f) (Category.id_comp (𝟙 b)))
          γ (Category.comp_id f) (Category.comp_id (𝟙 b)))
        (vcomp (hcomp (cellId n) G.counit) (rightUnitor n)
          (Category.comp_id (𝟙 c)) (Category.comp_id g))
        (Category.comp_id f) (Category.id_comp g) :=
  (rfl)

theorem slideConjoints_eq_iff {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Conjoint g) (m : Loose a b) (n : Loose c d)
    (α : Cell m n f g) (γ : Globular (F.loose ⊙ m) (n ⊙ G.loose)) :
    slideConjoints F G m n α = γ ↔
      vcomp
          (vcomp
            (vcomp (leftUnitorInv m) (hcomp F.unit (cellId m))
              (Category.id_comp f) (Category.id_comp (𝟙 b)))
            γ (Category.comp_id f) (Category.comp_id (𝟙 b)))
          (vcomp (hcomp (cellId n) G.counit) (rightUnitor n)
            (Category.comp_id (𝟙 c)) (Category.comp_id g))
          (Category.comp_id f) (Category.id_comp g) = α := by
  rw [← Equiv.eq_symm_apply, slideConjoints_symm_apply, eq_comm]

private theorem unlop_slideCompanions_symm_general {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F₀ : Companion (LooseOp.lopHom f)) (G₀ : Companion (LooseOp.lopHom g))
    (m₀ : Loose (LooseOp.lop b) (LooseOp.lop a)) (n₀ : Loose (LooseOp.lop d) (LooseOp.lop c))
    (γ₀ : Globular (m₀ ⊙ F₀.loose) (G₀.loose ⊙ n₀)) :
    ((slideCompanions G₀ F₀ m₀ n₀).symm γ₀).unlop =
      vcomp
        (vcomp
          (vcomp (leftUnitorInv m₀.unlop) (hcomp F₀.unit.unlop (cellId m₀.unlop))
            (Category.id_comp f) (Category.id_comp (𝟙 b)))
          γ₀.unlop (Category.comp_id f) (Category.comp_id (𝟙 b)))
        (vcomp (hcomp (cellId n₀.unlop) G₀.counit.unlop) (rightUnitor n₀.unlop)
          (Category.comp_id (𝟙 c)) (Category.comp_id g))
        (Category.comp_id f) (Category.id_comp g) := by
  rw [slideCompanions_symm_apply]
  simp only [LooseOp.unlop_vcomp, LooseOp.unlop_rightUnitorInv, LooseOp.unlop_leftUnitor,
    LooseOp.unlop_hcomp, LooseOp.unlop_cellId]
  rfl

/-- Loose duality identifies the inverse of `slideCompanions` in `LooseOp D` with the inverse of
`slideConjoints`. -/
theorem unlop_slideCompanions_symm_eq_slideConjoints_symm {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Conjoint g) (m : Loose a b) (n : Loose c d)
    (γ : Globular (F.loose ⊙ m) (n ⊙ G.loose)) :
    ((slideCompanions ((Companion.looseOpEquivConjoint g).symm G)
        ((Companion.looseOpEquivConjoint f).symm F)
        (LooseOp.lopLoose m) (LooseOp.lopLoose n)).symm (LooseOp.lopCell γ)).unlop =
      (slideConjoints F G m n).symm γ := by
  let Flop := (Companion.looseOpEquivConjoint f).symm F
  let Glop := (Companion.looseOpEquivConjoint g).symm G
  have h := unlop_slideCompanions_symm_general Flop Glop (LooseOp.lopLoose m) (LooseOp.lopLoose n)
    (LooseOp.lopCell γ)
  erw [LooseOp.unlop_lopCell] at h
  exact h

/-- Loose duality identifies `slideConjoints` with `slideCompanions` in `LooseOp D`. -/
theorem unlop_slideCompanions_eq_slideConjoints {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Conjoint g) (m : Loose a b) (n : Loose c d) (α : Cell m n f g) :
    (slideCompanions ((Companion.looseOpEquivConjoint g).symm G)
        ((Companion.looseOpEquivConjoint f).symm F)
        (LooseOp.lopLoose m) (LooseOp.lopLoose n) (LooseOp.lopCell α)).unlop =
      slideConjoints F G m n α := by
  let Flop := (Companion.looseOpEquivConjoint f).symm F
  let Glop := (Companion.looseOpEquivConjoint g).symm G
  let res : Globular (F.loose ⊙ m) (n ⊙ G.loose) :=
    (slideCompanions Glop Flop (LooseOp.lopLoose m) (LooseOp.lopLoose n) (LooseOp.lopCell α)).unlop
  refine ((slideConjoints_eq_iff F G m n α res).mpr ?_).symm
  have h1 := congrArg LooseOp.Cell.unlop
    ((slideCompanions Glop Flop (LooseOp.lopLoose m) (LooseOp.lopLoose n)).symm_apply_apply
      (LooseOp.lopCell α))
  rw [LooseOp.unlop_lopCell] at h1
  have h2 := unlop_slideCompanions_symm_eq_slideConjoints_symm F G m n res
  have hres : LooseOp.lopCell res =
      slideCompanions Glop Flop (LooseOp.lopLoose m) (LooseOp.lopLoose n) (LooseOp.lopCell α) :=
    LooseOp.lopCell_unlop _
  exact ((slideConjoints_symm_apply F G m n res).symm.trans h2.symm).trans
    ((congrArg (fun x => ((slideCompanions Glop Flop _ _).symm x).unlop) hres).trans h1)

theorem slideConjoints_apply {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Conjoint g) (m : Loose a b) (n : Loose c d) (α : Cell m n f g) :
    slideConjoints F G m n α =
      vcomp (hcomp F.counit (vcomp (rightUnitorInv m) (hcomp α G.unit)
            (Category.id_comp f) (Category.id_comp (𝟙 b))))
        (leftUnitor (n ⊙ G.loose)) (Category.comp_id (𝟙 c)) (Category.comp_id (𝟙 b)) := by
  let Flop := (Companion.looseOpEquivConjoint f).symm F
  let Glop := (Companion.looseOpEquivConjoint g).symm G
  have h := congrArg LooseOp.Cell.unlop
    (slideCompanions_apply Glop Flop (LooseOp.lopLoose m) (LooseOp.lopLoose n) (LooseOp.lopCell α))
  simp only [LooseOp.unlop_vcomp, LooseOp.unlop_hcomp, LooseOp.unlop_leftUnitorInv,
    LooseOp.unlop_rightUnitor] at h
  dsimp only [Flop, Glop] at h
  erw [LooseOp.unlop_lopCell] at h
  exact (unlop_slideCompanions_eq_slideConjoints F G m n α).symm.trans h

end Bijections

/-! ### Helper sliding identities -/

section Helpers

theorem rightUnitorInv_hcomp_unit_vcomp_whiskerRight
    {a b d : D} {g : b ⟶ d} (G : Companion g) {m' m : Loose a b} (η : Globular m' m) :
    vcomp (vcomp (rightUnitorInv m') (hcomp (cellId m') G.unit)
          (Category.id_comp (𝟙 a)) (Category.id_comp g))
        (hcomp η (cellId G.loose)) (Category.comp_id (𝟙 a)) (Category.comp_id g) =
      vcomp η (vcomp (rightUnitorInv m) (hcomp (cellId m) G.unit)
          (Category.id_comp (𝟙 a)) (Category.id_comp g))
        (Category.id_comp (𝟙 a)) (Category.id_comp g) := by
  conv_lhs =>
    rw [PseudoDoubleCategory.vcomp_assoc (rightUnitorInv m') (hcomp (cellId m') G.unit)
        (hcomp η (cellId G.loose)) (f₁₂ := 𝟙 a) (g₁₂ := g) (f₂₃ := 𝟙 a) (g₂₃ := g),
      ← PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
        (hh := Category.comp_id _),
      PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id,
      ← PseudoDoubleCategory.vcomp_id η, ← PseudoDoubleCategory.id_vcomp G.unit,
      PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
        (hh := Category.id_comp _),
      ← PseudoDoubleCategory.unitCell_id b,
      ← PseudoDoubleCategory.vcomp_assoc (rightUnitorInv m') (hcomp η (unitCell (𝟙 b)))
        (hcomp (cellId m) G.unit) (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b) (f₂₃ := 𝟙 a) (g₂₃ := g),
      ← PseudoDoubleCategory.rightUnitorInv_naturality η,
      PseudoDoubleCategory.vcomp_assoc η (rightUnitorInv m) (hcomp (cellId m) G.unit)
        (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b) (f₂₃ := 𝟙 a) (g₂₃ := g)]

theorem whiskerLeft_vcomp_hcomp_counit_leftUnitor
    {a c d : D} {f : a ⟶ c} (F : Companion f) {n n' : Loose c d} (θ : Globular n n') :
    vcomp (hcomp (cellId F.loose) θ)
        (vcomp (hcomp F.counit (cellId n')) (leftUnitor n')
          (Category.comp_id f) (Category.comp_id (𝟙 d)))
        (Category.id_comp f) (Category.id_comp (𝟙 d)) =
      vcomp (vcomp (hcomp F.counit (cellId n)) (leftUnitor n)
          (Category.comp_id f) (Category.comp_id (𝟙 d)))
        θ (Category.comp_id f) (Category.comp_id (𝟙 d)) := by
  conv_lhs =>
    rw [← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId F.loose) θ)
        (hcomp F.counit (cellId n')) (leftUnitor n') (f₁₂ := f) (g₁₂ := 𝟙 d),
      ← PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.id_comp _)
        (hh := Category.id_comp _),
      PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id,
      ← PseudoDoubleCategory.vcomp_id F.counit, ← PseudoDoubleCategory.id_vcomp θ,
      PseudoDoubleCategory.interchange (hf := Category.comp_id f) (hg := Category.id_comp _)
        (hh := Category.id_comp _),
      PseudoDoubleCategory.vcomp_assoc (hcomp F.counit (cellId n)) (hcomp (cellId (looseId c)) θ)
        (leftUnitor n') (f₂₃ := 𝟙 c) (g₂₃ := 𝟙 d),
      ← PseudoDoubleCategory.unitCell_id c, PseudoDoubleCategory.leftUnitor_naturality θ,
      ← PseudoDoubleCategory.vcomp_assoc (hcomp F.counit (cellId n)) (leftUnitor n) θ
        (f₁₂ := f) (g₁₂ := 𝟙 d)]

theorem whiskerRight_vcomp_hcomp_counit_rightUnitor
    {a b d : D} {g : b ⟶ d} (G' : Conjoint g) {m m' : Loose a d}
    (η : Cell m m' (𝟙 a) (𝟙 d)) :
    vcomp (hcomp η (cellId G'.loose))
        (vcomp (hcomp (cellId m') G'.counit) (rightUnitor m')
          (Category.comp_id (𝟙 a)) (Category.comp_id g))
        (Category.id_comp (𝟙 a)) (Category.id_comp g) =
      vcomp (vcomp (hcomp (cellId m) G'.counit) (rightUnitor m)
          (Category.comp_id (𝟙 a)) (Category.comp_id g))
        η (Category.comp_id (𝟙 a)) (Category.comp_id g) := by
  conv_lhs =>
    rw [← PseudoDoubleCategory.vcomp_assoc (hcomp η (cellId G'.loose))
        (hcomp (cellId m') G'.counit) (rightUnitor m') (f₁₂ := 𝟙 a) (g₁₂ := g),
      ← PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
        (hh := Category.id_comp g),
      PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id,
      ← PseudoDoubleCategory.id_vcomp η, ← PseudoDoubleCategory.vcomp_id G'.counit,
      PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
        (hh := Category.comp_id g),
      PseudoDoubleCategory.vcomp_assoc (hcomp (cellId m) G'.counit) (hcomp η (cellId (looseId d)))
        (rightUnitor m') (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 d),
      ← PseudoDoubleCategory.unitCell_id d, PseudoDoubleCategory.rightUnitor_naturality η,
      ← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId m) G'.counit) (rightUnitor m) η
        (f₁₂ := 𝟙 a) (g₁₂ := g)]

theorem rightUnitorInv_vcomp_hcomp_counit_leftUnitor
    {a c : D} {f : a ⟶ c} (F : Companion f) :
    vcomp (rightUnitorInv F.loose)
        (vcomp (hcomp F.counit (cellId (looseId c))) (leftUnitor (looseId c))
          (Category.comp_id f) (Category.comp_id (𝟙 c)))
        (Category.id_comp f) (Category.id_comp (𝟙 c)) = F.counit := by
  rw [leftUnitor_looseId_eq_rightUnitor_looseId, ← PseudoDoubleCategory.unitCell_id c,
    PseudoDoubleCategory.rightUnitor_naturality F.counit,
    ← PseudoDoubleCategory.vcomp_assoc (rightUnitorInv F.loose) (rightUnitor F.loose)
      F.counit (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 c),
    PseudoDoubleCategory.rightUnitorInv_vcomp, PseudoDoubleCategory.id_vcomp]

theorem vcomp_hcomp_counit_rightUnitor_vcomp_leftUnitor
    {a b c d : D} {f : a ⟶ c} {g : b ⟶ d} (F : Companion f) (G : Conjoint g) (n : Loose c d) :
    vcomp
        (vcomp (hcomp (cellId (F.loose ⊙ n)) G.counit) (rightUnitor (F.loose ⊙ n))
          (Category.comp_id (𝟙 a)) (Category.comp_id g))
        (vcomp (hcomp F.counit (cellId n)) (leftUnitor n)
          (Category.comp_id f) (Category.comp_id (𝟙 d)))
        (Category.id_comp f) (Category.comp_id g) =
      vcomp
        (vcomp (hcomp (hcomp F.counit (cellId n)) G.counit) (rightUnitor (looseId c ⊙ n))
          (Category.comp_id f) (Category.comp_id g))
        (leftUnitor n) (Category.comp_id f) (Category.comp_id g) :=
  Restriction.ofCompanionConjoint_cell_eq F n G

end Helpers

/-! ### Relations via `Companion.adjunction` and `Bicategory.mateEquiv` -/

section MateRelations

private theorem rightUnitorInv_vcomp_hcomp_unit_counit
    {b d : D} {g : b ⟶ d} (G : Companion g) (G' : Conjoint g) :
    vcomp
        (vcomp (rightUnitorInv G'.loose) (hcomp (cellId G'.loose) G.unit)
          (Category.id_comp (𝟙 d)) (Category.id_comp g))
        (vcomp (hcomp G'.counit G.counit) (rightUnitor (looseId d))
          (Category.comp_id (𝟙 d)) (Category.comp_id (𝟙 d)))
        (Category.comp_id (𝟙 d)) (Category.comp_id g) =
      G'.counit := by
  rw [globular_vcomp_vcomp (rightUnitorInv G'.loose) (hcomp (cellId G'.loose) G.unit) _,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId G'.loose) G.unit)
      (hcomp G'.counit G.counit) (rightUnitor (looseId d))
      (f₁₂ := 𝟙 d) (g₁₂ := g) (f₂₃ := 𝟙 d) (g₂₃ := 𝟙 d),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp g)
      (hh := Category.comp_id g),
    PseudoDoubleCategory.id_vcomp, G.unit_vcomp_counit,
    PseudoDoubleCategory.rightUnitor_naturality G'.counit,
    ← globular_vcomp_vcomp (rightUnitorInv G'.loose) (rightUnitor G'.loose) G'.counit,
    PseudoDoubleCategory.rightUnitorInv_vcomp, PseudoDoubleCategory.id_vcomp]

private theorem hcomp_rightUnitorInv_vcomp_hcomp_unit_counit
    {a b d : D} {g : b ⟶ d} (G : Companion g) (G' : Conjoint g) (p : Loose a d) :
    vcomp (hcomp (cellId p) (rightUnitorInv G'.loose))
        (vcomp (hcomp (cellId p) (hcomp (cellId G'.loose) G.unit))
          (hcomp (cellId p) (vcomp (hcomp G'.counit G.counit) (rightUnitor (looseId d))
            (Category.comp_id (𝟙 d)) (Category.comp_id (𝟙 d))))
          (Category.id_comp (𝟙 a)) (Category.comp_id g))
        (Category.id_comp (𝟙 a)) (Category.id_comp g) =
      hcomp (cellId p) G'.counit := by
  rw [← PseudoDoubleCategory.interchange (cellId p) (cellId p) (hcomp (cellId G'.loose) G.unit) _
      (hf := Category.id_comp _) (hg := Category.id_comp _) (hh := Category.comp_id g),
    PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.interchange (cellId p) (cellId p) (rightUnitorInv G'.loose) _
      (hf := Category.id_comp _) (hg := Category.id_comp _) (hh := Category.id_comp g),
    PseudoDoubleCategory.vcomp_id,
    ← globular_vcomp_vcomp (rightUnitorInv G'.loose) (hcomp (cellId G'.loose) G.unit) _,
    rightUnitorInv_vcomp_hcomp_unit_counit G G']

private theorem extensionRight_vcomp_homEquiv₂_symm
    {a b d : D} {g : b ⟶ d} (G : Companion g) (G' : Conjoint g)
    {m : Loose a b} {p : Loose a d} (φ : Globular m (p ⊙ G'.loose)) :
    vcomp
        (vcomp (rightUnitorInv m) (hcomp (cellId m) G.unit)
          (Category.id_comp (𝟙 a)) (Category.id_comp g))
        ((G.adjunction G').homEquiv₂.symm φ)
        (Category.comp_id (𝟙 a)) (Category.comp_id g) =
      vcomp φ
        (vcomp (hcomp (cellId p) G'.counit) (rightUnitor p)
          (Category.comp_id (𝟙 a)) (Category.comp_id g))
        (Category.id_comp (𝟙 a)) (Category.id_comp g) := by
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩; let d' : LooseBicat D := ⟨d⟩
  let m' : a' ⟶ b' := m; let p' : a' ⟶ d' := p
  have hhom : (G.adjunction G').homEquiv₂.symm (φ : m' ⟶ p' ≫ G'.loose) =
      (φ ▷ G.loose) ≫ (α_ p' G'.loose G.loose).hom ≫
        p' ◁ (G.adjunction G').counit ≫ (ρ_ p').hom :=
    Bicategory.Adjunction.homEquiv₂_symm_apply (G.adjunction G') φ
  rw [hhom]
  dsimp only [a', b', d', m', p']
  simp only [Companion.adjunction_counit, LooseBicat.hom_comp_def, LooseBicat.whiskerLeft_def,
    LooseBicat.whiskerRight_def, LooseBicat.associator_hom, LooseBicat.rightUnitor_hom,
    Globular.whiskerLeft_def, Globular.whiskerRight_def]
  rw [← globular_vcomp_vcomp (associator p G'.loose G.loose) _ (rightUnitor p),
    ← globular_vcomp_vcomp (hcomp φ (cellId G.loose)) _ (rightUnitor p),
    ← vcomp_vcomp_globular (vcomp (rightUnitorInv m) (hcomp (cellId m) G.unit) _ _)
      (vcomp (hcomp φ (cellId G.loose)) _ _ _) (rightUnitor p),
    ← vcomp_vcomp_globular (vcomp (rightUnitorInv m) (hcomp (cellId m) G.unit) _ _)
      (hcomp φ (cellId G.loose)) _,
    rightUnitorInv_hcomp_unit_vcomp_whiskerRight G φ,
    globular_vcomp_vcomp φ (vcomp (rightUnitorInv (p ⊙ G'.loose))
      (hcomp (cellId (p ⊙ G'.loose)) G.unit) _ _) _,
    ← vcomp_globular_vcomp (vcomp (rightUnitorInv (p ⊙ G'.loose))
        (hcomp (cellId (p ⊙ G'.loose)) G.unit) _ _)
      (associator p G'.loose G.loose) _,
    vcomp_vcomp_globular (rightUnitorInv (p ⊙ G'.loose)) (hcomp (cellId (p ⊙ G'.loose)) G.unit)
      (associator p G'.loose G.loose),
    ← PseudoDoubleCategory.hcomp_cellId p G'.loose,
    PseudoDoubleCategory.associator_naturality (cellId p) (cellId G'.loose) G.unit,
    ← globular_vcomp_vcomp (rightUnitorInv (p ⊙ G'.loose)) (associator p G'.loose (looseId b)) _,
    rightUnitorInv_vcomp_associator,
    globular_vcomp_vcomp (hcomp (cellId p) (rightUnitorInv G'.loose))
      (hcomp (cellId p) (hcomp (cellId G'.loose) G.unit)) _,
    hcomp_rightUnitorInv_vcomp_hcomp_unit_counit G G' p,
    globular_vcomp_vcomp φ (hcomp (cellId p) G'.counit) (rightUnitor p)]

private theorem homEquiv₁_symm_vcomp_companionLeft_cancel
    {a c d : D} {f : a ⟶ c} (F : Companion f) (F' : Conjoint f) (m : Loose a d) :
    vcomp
        (hcomp
          (vcomp (rightUnitorInv (looseId a)) (hcomp F.unit F'.unit)
            (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 a)))
          (cellId m))
        (vcomp (hcomp (hcomp F.counit (cellId F'.loose)) (cellId m))
          (associator (looseId c) F'.loose m) (Category.comp_id f) (Category.comp_id (𝟙 d)))
        (Category.id_comp f) (Category.id_comp (𝟙 d)) =
      vcomp (hcomp F'.unit (cellId m)) (leftUnitorInv (F'.loose ⊙ m))
        (Category.comp_id f) (Category.comp_id (𝟙 d)) := by
  rw [← vcomp_vcomp_globular
      (hcomp (vcomp (rightUnitorInv (looseId a)) (hcomp F.unit F'.unit) _ _) (cellId m))
      (hcomp (hcomp F.counit (cellId F'.loose)) (cellId m)) _,
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
      (hh := Category.id_comp _),
    PseudoDoubleCategory.vcomp_id,
    PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (looseId a)) (hcomp F.unit F'.unit)
      (hcomp F.counit (cellId F'.loose)) (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 a) (f₂₃ := f) (g₂₃ := 𝟙 a),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.comp_id _)
      (hh := Category.id_comp _),
    PseudoDoubleCategory.vcomp_id, F.unit_vcomp_counit,
    ← leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
    ← PseudoDoubleCategory.leftUnitorInv_naturality F'.unit,
    ← PseudoDoubleCategory.vcomp_id (cellId m),
    PseudoDoubleCategory.interchange (hf := Category.comp_id f) (hg := Category.id_comp _)
      (hh := Category.id_comp _),
    PseudoDoubleCategory.vcomp_id,
    vcomp_vcomp_globular (hcomp F'.unit (cellId m))
      (hcomp (leftUnitorInv F'.loose) (cellId m)) _,
    ← leftUnitorInv_vcomp_associatorInv F'.loose m,
    globular_vcomp_vcomp (leftUnitorInv (F'.loose ⊙ m))
      (associatorInv (looseId c) F'.loose m) (associator (looseId c) F'.loose m),
    PseudoDoubleCategory.associatorInv_vcomp, PseudoDoubleCategory.vcomp_id]

private theorem homEquiv₁_symm_vcomp_companionLeft
    {a c d : D} {f : a ⟶ c} (F : Companion f) (F' : Conjoint f)
    {m : Loose a d} {p : Loose c d} (ψ : Globular (F'.loose ⊙ m) p) :
    vcomp ((F.adjunction F').homEquiv₁.symm ψ)
        (vcomp (hcomp F.counit (cellId p)) (leftUnitor p)
          (Category.comp_id f) (Category.comp_id (𝟙 d)))
        (Category.id_comp f) (Category.comp_id (𝟙 d)) =
      vcomp
        (vcomp (leftUnitorInv m) (hcomp F'.unit (cellId m))
          (Category.id_comp f) (Category.id_comp (𝟙 d)))
        ψ (Category.comp_id f) (Category.comp_id (𝟙 d)) := by
  let a' : LooseBicat D := ⟨a⟩; let c' : LooseBicat D := ⟨c⟩; let d' : LooseBicat D := ⟨d⟩
  let m' : a' ⟶ d' := m; let p' : c' ⟶ d' := p
  have hhom : (F.adjunction F').homEquiv₁.symm (ψ : F'.loose ≫ m' ⟶ p') =
      (λ_ m').inv ≫ (F.adjunction F').unit ▷ m' ≫
        (α_ F.loose F'.loose m').hom ≫ F.loose ◁ ψ :=
    Bicategory.Adjunction.homEquiv₁_symm_apply (F.adjunction F') ψ
  rw [hhom]
  dsimp only [a', c', d', m', p']
  simp only [Companion.adjunction_unit, LooseBicat.hom_comp_def, LooseBicat.whiskerLeft_def,
    LooseBicat.whiskerRight_def, LooseBicat.associator_hom, LooseBicat.leftUnitor_inv,
    Globular.whiskerLeft_def, Globular.whiskerRight_def]
  rw [globular_vcomp_vcomp (leftUnitorInv m) _ _,
    globular_vcomp_vcomp (hcomp (vcomp (rightUnitorInv (looseId a)) (hcomp F.unit F'.unit)
        (Category.id_comp _) (Category.id_comp _)) (cellId m)) _ _,
    globular_vcomp_vcomp (associator F.loose F'.loose m) _ _,
    whiskerLeft_vcomp_hcomp_counit_leftUnitor F ψ,
    ← vcomp_vcomp_globular (associator F.loose F'.loose m)
      (vcomp (hcomp F.counit (cellId (F'.loose ⊙ m))) (leftUnitor (F'.loose ⊙ m)) _ _) ψ,
    ← vcomp_vcomp_globular (associator F.loose F'.loose m) (hcomp F.counit (cellId (F'.loose ⊙ m)))
      (leftUnitor (F'.loose ⊙ m)),
    ← vcomp_vcomp_globular (hcomp (vcomp (rightUnitorInv (looseId a)) (hcomp F.unit F'.unit)
        (Category.id_comp _) (Category.id_comp _)) (cellId m))
      (vcomp (vcomp (associator F.loose F'.loose m) (hcomp F.counit (cellId (F'.loose ⊙ m))) _ _)
        (leftUnitor (F'.loose ⊙ m)) _ _) ψ,
    ← vcomp_vcomp_globular (hcomp (vcomp (rightUnitorInv (looseId a)) (hcomp F.unit F'.unit)
        (Category.id_comp _) (Category.id_comp _)) (cellId m))
      (vcomp (associator F.loose F'.loose m) (hcomp F.counit (cellId (F'.loose ⊙ m))) _ _)
      (leftUnitor (F'.loose ⊙ m)),
    ← PseudoDoubleCategory.hcomp_cellId F'.loose m,
    ← PseudoDoubleCategory.associator_naturality F.counit (cellId F'.loose) (cellId m),
    homEquiv₁_symm_vcomp_companionLeft_cancel F F' m,
    vcomp_globular_vcomp (hcomp F'.unit (cellId m)) (leftUnitorInv (F'.loose ⊙ m))
      (leftUnitor (F'.loose ⊙ m)),
    PseudoDoubleCategory.leftUnitorInv_vcomp, PseudoDoubleCategory.vcomp_id,
    ← globular_vcomp_vcomp (leftUnitorInv m) (hcomp F'.unit (cellId m)) ψ]

private theorem leftUnitorInv_rightUnitorInv_vcomp_associator {a b : D} (m : Loose a b) :
    vcomp (vcomp (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m))
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
      (associator (looseId a) m (looseId b))
      (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)) =
    vcomp (rightUnitorInv m) (leftUnitorInv (m ⊙ looseId b))
      (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)) := by
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩
  let m' : a' ⟶ b' := m
  have hbicat :
      ((λ_ m').inv ≫ (ρ_ (𝟙 a' ≫ m')).inv) ≫ (α_ (𝟙 a') m' (𝟙 b')).hom =
        (ρ_ m').inv ≫ (λ_ (m' ≫ 𝟙 b')).inv := by
    bicategory
  simp only [a', b', m', LooseBicat.hom_comp_def, LooseBicat.leftUnitor_inv,
    LooseBicat.rightUnitor_inv, LooseBicat.associator_hom] at hbicat
  exact hbicat

private theorem extendCell_vcomp_associator
    {a b c d : D} {f : a ⟶ c} {g : b ⟶ d} (F' : Conjoint f) (m : Loose a b) (G : Companion g) :
    vcomp
        (vcomp
          (vcomp (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m))
            (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
          (hcomp (hcomp F'.unit (cellId m)) G.unit) (Category.id_comp f) (Category.id_comp g))
        (associator F'.loose m G.loose) (Category.comp_id f) (Category.comp_id g) =
      vcomp
        (vcomp (rightUnitorInv m) (hcomp (cellId m) G.unit)
          (Category.id_comp (𝟙 a)) (Category.id_comp g))
        (vcomp (leftUnitorInv (m ⊙ G.loose)) (hcomp F'.unit (cellId (m ⊙ G.loose)))
          (Category.id_comp f) (Category.id_comp (𝟙 d)))
        (Category.id_comp f) (Category.comp_id g) := by
  rw [PseudoDoubleCategory.vcomp_assoc
      (vcomp (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m)) _ _) _ _
      (f₁₂ := f) (g₁₂ := g) (f₂₃ := f) (g₂₃ := g),
    PseudoDoubleCategory.associator_naturality F'.unit (cellId m) G.unit,
    ← PseudoDoubleCategory.vcomp_assoc _ (associator (looseId a) m (looseId b)) _
      (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b) (f₂₃ := f) (g₂₃ := g),
    leftUnitorInv_rightUnitorInv_vcomp_associator m,
    PseudoDoubleCategory.vcomp_assoc (rightUnitorInv m) (leftUnitorInv (m ⊙ looseId b)) _
      (f₂₃ := f) (g₂₃ := g)]
  conv_lhs =>
    rw [← PseudoDoubleCategory.id_vcomp F'.unit,
      ← PseudoDoubleCategory.vcomp_id (hcomp (cellId m) G.unit),
      ← PseudoDoubleCategory.unitCell_id a,
      PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.id_comp _)
        (hh := Category.comp_id g),
      ← PseudoDoubleCategory.vcomp_assoc (leftUnitorInv (m ⊙ looseId b))
        (hcomp (unitCell (𝟙 a)) (hcomp (cellId m) G.unit)) _ (f₁₂ := 𝟙 a) (g₁₂ := g)
        (f₂₃ := f) (g₂₃ := g),
      ← PseudoDoubleCategory.leftUnitorInv_naturality (hcomp (cellId m) G.unit),
      vcomp_globular_vcomp (hcomp (cellId m) G.unit) (leftUnitorInv (m ⊙ G.loose))
        (hcomp F'.unit (cellId (m ⊙ G.loose))),
      ← globular_vcomp_vcomp (rightUnitorInv m) (hcomp (cellId m) G.unit) _]

private theorem associatorInv_vcomp_rightUnitor_leftUnitor {c d : D} (n : Loose c d) :
    vcomp (associatorInv (looseId c) n (looseId d))
        (vcomp (rightUnitor (looseId c ⊙ n)) (leftUnitor n)
          (Category.comp_id (𝟙 c)) (Category.comp_id (𝟙 d)))
        (Category.id_comp (𝟙 c)) (Category.id_comp (𝟙 d)) =
      vcomp (leftUnitor (n ⊙ looseId d)) (rightUnitor n)
        (Category.comp_id (𝟙 c)) (Category.id_comp (𝟙 d)) := by
  let c' : LooseBicat D := ⟨c⟩; let d' : LooseBicat D := ⟨d⟩
  let n' : c' ⟶ d' := n
  have hbicat :
      (α_ (𝟙 c') n' (𝟙 d')).inv ≫ ((ρ_ (𝟙 c' ≫ n')).hom ≫ (λ_ n').hom) =
        (λ_ (n' ≫ 𝟙 d')).hom ≫ (ρ_ n').hom := by
    bicategory
  simp only [c', d', n', LooseBicat.hom_comp_def, LooseBicat.leftUnitor_hom,
    LooseBicat.rightUnitor_hom, LooseBicat.associator_inv] at hbicat
  exact hbicat

private theorem associatorInv_vcomp_restrictCell
    {a b c d : D} {f : a ⟶ c} {g : b ⟶ d} (F : Companion f) (n : Loose c d) (G' : Conjoint g) :
    vcomp (associatorInv F.loose n G'.loose)
        (vcomp
          (vcomp (hcomp (hcomp F.counit (cellId n)) G'.counit) (rightUnitor (looseId c ⊙ n))
            (Category.comp_id f) (Category.comp_id g))
          (leftUnitor n) (Category.comp_id f) (Category.comp_id g))
        (Category.id_comp f) (Category.id_comp g) =
      vcomp
        (vcomp (hcomp F.counit (cellId (n ⊙ G'.loose))) (leftUnitor (n ⊙ G'.loose))
          (Category.comp_id f) (Category.comp_id (𝟙 b)))
        (vcomp (hcomp (cellId n) G'.counit) (rightUnitor n)
          (Category.comp_id (𝟙 c)) (Category.comp_id g))
        (Category.comp_id f) (Category.id_comp g) := by
  rw [← globular_vcomp_vcomp (associatorInv F.loose n G'.loose) _ (leftUnitor n),
    ← globular_vcomp_vcomp (associatorInv F.loose n G'.loose)
      (hcomp (hcomp F.counit (cellId n)) G'.counit) _,
    ← PseudoDoubleCategory.associatorInv_naturality F.counit (cellId n) G'.counit,
    PseudoDoubleCategory.vcomp_assoc (hcomp F.counit (hcomp (cellId n) G'.counit))
      (associatorInv (looseId c) n (looseId d)) _
      (f₁₂ := f) (g₁₂ := g) (f₂₃ := 𝟙 c) (g₂₃ := 𝟙 d),
    vcomp_vcomp_globular (hcomp F.counit (hcomp (cellId n) G'.counit))
      (vcomp (associatorInv (looseId c) n (looseId d)) (rightUnitor (looseId c ⊙ n)) _ _)
      (leftUnitor n),
    globular_vcomp_vcomp (associatorInv (looseId c) n (looseId d))
      (rightUnitor (looseId c ⊙ n)) (leftUnitor n),
    associatorInv_vcomp_rightUnitor_leftUnitor n,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp F.counit (hcomp (cellId n) G'.counit))
      (leftUnitor (n ⊙ looseId d)) (rightUnitor n) (f₁₂ := f) (g₁₂ := g)]
  conv_lhs =>
    rw [← PseudoDoubleCategory.vcomp_id F.counit,
      ← PseudoDoubleCategory.id_vcomp (hcomp (cellId n) G'.counit),
      ← PseudoDoubleCategory.unitCell_id c,
      PseudoDoubleCategory.interchange (hf := Category.comp_id f) (hg := Category.id_comp _)
        (hh := Category.id_comp g),
      PseudoDoubleCategory.vcomp_assoc (hcomp F.counit (cellId (n ⊙ G'.loose)))
        (hcomp (unitCell (𝟙 c)) (hcomp (cellId n) G'.counit)) _
        (f₁₂ := f) (g₁₂ := g) (f₂₃ := 𝟙 c) (g₂₃ := g),
      PseudoDoubleCategory.leftUnitor_naturality (hcomp (cellId n) G'.counit),
      ← PseudoDoubleCategory.vcomp_assoc (hcomp F.counit (cellId (n ⊙ G'.loose)))
        (leftUnitor (n ⊙ G'.loose)) (hcomp (cellId n) G'.counit)
        (f₁₂ := f) (g₁₂ := 𝟙 b) (f₂₃ := 𝟙 c) (g₂₃ := g),
      PseudoDoubleCategory.vcomp_assoc
        (vcomp (hcomp F.counit (cellId (n ⊙ G'.loose))) (leftUnitor (n ⊙ G'.loose))
          (Category.comp_id f) (Category.comp_id (𝟙 b)))
        (hcomp (cellId n) G'.counit) (rightUnitor n)
        (f₁₂ := f) (g₁₂ := g) (f₂₃ := 𝟙 c) (g₂₃ := g)]

/-- `slideRestrict` is obtained from `slideCompanions` by `homEquiv₂` of `G.adjunction G'`. -/
theorem slideRestrict_eq_homEquiv₂_slideCompanions
    {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Companion g) (G' : Conjoint g)
    (m : Loose a b) (n : Loose c d) (α : Cell m n f g) :
    slideRestrict F G' m n α =
      (G.adjunction G').homEquiv₂ (slideCompanions F G m n α) := by
  rw [eq_comm, ← Equiv.eq_symm_apply, slideCompanions_eq_iff,
    extensionRight_vcomp_homEquiv₂_symm G G',
    PseudoDoubleCategory.vcomp_assoc (slideRestrict F G' m n α)
      (vcomp (hcomp (cellId (F.loose ⊙ n)) G'.counit) (rightUnitor (F.loose ⊙ n)) _ _)
      (vcomp (hcomp F.counit (cellId n)) (leftUnitor n) _ _)
      (f₁₂ := 𝟙 a) (g₁₂ := g) (f₂₃ := f) (g₂₃ := g),
    vcomp_hcomp_counit_rightUnitor_vcomp_leftUnitor F G' n,
    ← slideRestrict_symm_apply F G' m n, Equiv.symm_apply_apply]

/-- `slideConjoints` is obtained from `slideExtend` by `homEquiv₂` of `G.adjunction G'`. -/
theorem slideConjoints_eq_homEquiv₂_slideExtend
    {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F' : Conjoint f) (G : Companion g) (G' : Conjoint g)
    (m : Loose a b) (n : Loose c d) (α : Cell m n f g) :
    slideConjoints F' G' m n α =
      (G.adjunction G').homEquiv₂ (slideExtend F' G m n α) := by
  rw [eq_comm, ← Equiv.eq_symm_apply, slideExtend_eq_iff]
  have hcell :
      vcomp (vcomp (leftUnitorInv m) (hcomp F'.unit (cellId m))
            (Category.id_comp f) (Category.id_comp (𝟙 b)))
          (vcomp (rightUnitorInv (F'.loose ⊙ m)) (hcomp (cellId (F'.loose ⊙ m)) G.unit)
            (Category.id_comp (𝟙 c)) (Category.id_comp g))
          (Category.comp_id f) (Category.id_comp g) =
        vcomp (vcomp (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m))
            (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
          (hcomp (hcomp F'.unit (cellId m)) G.unit)
          (Category.id_comp f) (Category.id_comp g) := by
    rw [PseudoDoubleCategory.vcomp_assoc (leftUnitorInv m) (hcomp F'.unit (cellId m)) _
        (f₁₂ := f) (g₁₂ := 𝟙 b) (f₂₃ := f) (g₂₃ := g),
      ← PseudoDoubleCategory.vcomp_assoc (hcomp F'.unit (cellId m))
        (rightUnitorInv (F'.loose ⊙ m)) (hcomp (cellId (F'.loose ⊙ m)) G.unit)
        (f₁₂ := f) (g₁₂ := 𝟙 b) (f₂₃ := 𝟙 c) (g₂₃ := g),
      PseudoDoubleCategory.rightUnitorInv_naturality (hcomp F'.unit (cellId m)),
      PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (looseId a ⊙ m))
        (hcomp (hcomp F'.unit (cellId m)) (unitCell (𝟙 b))) (hcomp (cellId (F'.loose ⊙ m)) G.unit)
        (f₁₂ := f) (g₁₂ := 𝟙 b) (f₂₃ := f) (g₂₃ := g),
      ← globular_vcomp_vcomp (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m)) _,
      ← PseudoDoubleCategory.interchange (hf := Category.comp_id f) (hg := Category.id_comp _)
        (hh := Category.id_comp g)]
    simp [PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.vcomp_id,
      PseudoDoubleCategory.id_vcomp]
  rw [← hcell,
    PseudoDoubleCategory.vcomp_assoc
      (vcomp (leftUnitorInv m) (hcomp F'.unit (cellId m)) _ _)
      (vcomp (rightUnitorInv (F'.loose ⊙ m)) (hcomp (cellId (F'.loose ⊙ m)) G.unit) _ _) _
      (f₁₂ := f) (g₁₂ := g) (f₂₃ := 𝟙 c) (g₂₃ := g),
    extensionRight_vcomp_homEquiv₂_symm G G' (φ := slideConjoints F' G' m n α),
    ← PseudoDoubleCategory.vcomp_assoc
      (vcomp (leftUnitorInv m) (hcomp F'.unit (cellId m)) _ _)
      ((slideConjoints F' G' m n) α)
      (vcomp (hcomp (cellId n) G'.counit) (rightUnitor n) _ _)
      (f₁₂ := f) (g₁₂ := 𝟙 b) (f₂₃ := 𝟙 c) (g₂₃ := g),
    ← slideConjoints_symm_apply F' G' m n, Equiv.symm_apply_apply]

/-- `slideExtend` is obtained from `slideCompanions` by `homEquiv₁` of `F.adjunction F'` up to
associators. -/
theorem slideExtend_eq_associator_comp_homEquiv₁_slideCompanions
    {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (F' : Conjoint f) (G : Companion g)
    (m : Loose a b) (n : Loose c d) (α : Cell m n f g) :
    slideExtend F' G m n α =
      Globular.comp (associator F'.loose m G.loose)
        ((F.adjunction F').homEquiv₁ (slideCompanions F G m n α)) := by
  rw [slideExtend_eq_iff, Globular.comp_def,
    ← vcomp_vcomp_globular _ (associator F'.loose m G.loose) _,
    extendCell_vcomp_associator,
    PseudoDoubleCategory.vcomp_assoc
      (vcomp (rightUnitorInv m) (hcomp (cellId m) G.unit) _ _)
      (vcomp (leftUnitorInv (m ⊙ G.loose)) (hcomp F'.unit (cellId (m ⊙ G.loose))) _ _) _
      (f₁₂ := f) (g₁₂ := g) (f₂₃ := f) (g₂₃ := 𝟙 d),
    ← homEquiv₁_symm_vcomp_companionLeft F F'
      (ψ := (F.adjunction F').homEquiv₁ (slideCompanions F G m n α)),
    Equiv.symm_apply_apply,
    ← vcomp_globular_vcomp (vcomp (rightUnitorInv m) (hcomp (cellId m) G.unit) _ _)
      (slideCompanions F G m n α) _,
    ← slideCompanions_symm_apply F G m n, Equiv.symm_apply_apply]

/-- `slideConjoints` is obtained from `slideRestrict` by `homEquiv₁` of `F.adjunction F'` up to
associators. -/
theorem slideConjoints_eq_homEquiv₁_slideRestrict
    {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (F' : Conjoint f) (G' : Conjoint g)
    (m : Loose a b) (n : Loose c d) (α : Cell m n f g) :
    slideConjoints F' G' m n α =
      (F.adjunction F').homEquiv₁
        (Globular.comp (slideRestrict F G' m n α) (associator F.loose n G'.loose)) := by
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩; let c' : LooseBicat D := ⟨c⟩
  let d' : LooseBicat D := ⟨d⟩
  let m' : a' ⟶ b' := m; let n' : c' ⟶ d' := n
  have hcompat :
      slideRestrict F G' m n α =
        Globular.comp ((F.adjunction F').homEquiv₁.symm (slideConjoints F' G' m n α))
          (associatorInv F.loose n G'.loose) →
      slideConjoints F' G' m n α =
        (F.adjunction F').homEquiv₁
          (Globular.comp (slideRestrict F G' m n α) (associator F.loose n G'.loose)) := by
    intro h
    rw [← Equiv.symm_apply_eq]
    have hcomp :
        (F.adjunction F').homEquiv₁.symm (slideConjoints F' G' m n α) =
          (slideRestrict F G' m n α : m' ⟶ (F.loose ≫ n') ≫ G'.loose) ≫
            (α_ F.loose n' G'.loose).hom ↔
        ((F.adjunction F').homEquiv₁.symm (slideConjoints F' G' m n α)) ≫
            (α_ F.loose n' G'.loose).inv =
          (slideRestrict F G' m n α : m' ⟶ (F.loose ≫ n') ≫ G'.loose) :=
      (Iso.comp_inv_eq (α_ F.loose n' G'.loose)).symm
    dsimp only [a', b', c', d', m', n'] at hcomp
    simp only [LooseBicat.hom_comp_def, LooseBicat.associator_hom, LooseBicat.associator_inv,
      ← Globular.comp_def] at hcomp
    exact hcomp.mpr h.symm
  refine hcompat ((slideRestrict_eq_iff F G' m n α _).mpr ?_)
  rw [Globular.comp_def,
    globular_vcomp_vcomp ((F.adjunction F').homEquiv₁.symm _)
      (associatorInv F.loose n G'.loose) _,
    associatorInv_vcomp_restrictCell F n G',
    ← PseudoDoubleCategory.vcomp_assoc ((F.adjunction F').homEquiv₁.symm _)
      (vcomp (hcomp F.counit (cellId (n ⊙ G'.loose))) (leftUnitor (n ⊙ G'.loose)) _ _)
      (vcomp (hcomp (cellId n) G'.counit) (rightUnitor n) _ _)
      (f₁₂ := f) (g₁₂ := 𝟙 b) (f₂₃ := f) (g₂₃ := g),
    homEquiv₁_symm_vcomp_companionLeft F F',
    ← slideConjoints_symm_apply F' G' m n, Equiv.symm_apply_apply]

/-- `slideConjoints` is obtained from `slideCompanions` by `Bicategory.mateEquiv` for
`F.adjunction F'` and `G.adjunction G'`. -/
theorem slideConjoints_eq_mateEquiv_slideCompanions
    {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (F' : Conjoint f) (G : Companion g) (G' : Conjoint g)
    (m : Loose a b) (n : Loose c d) (α : Cell m n f g) :
    slideConjoints F' G' m n α =
      Bicategory.mateEquiv (F.adjunction F') (G.adjunction G') (slideCompanions F G m n α) := by
  rw [slideConjoints_eq_homEquiv₁_slideRestrict F F' G',
    slideRestrict_eq_homEquiv₂_slideCompanions F G G']
  simp [Bicategory.mateEquiv_apply, LooseBicat.hom_comp_def, LooseBicat.associator_hom,
    Globular.comp_def]

end MateRelations

end

end TauCeti
