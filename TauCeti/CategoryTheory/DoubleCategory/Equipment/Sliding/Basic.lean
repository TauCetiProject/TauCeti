/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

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
  `TauCeti.slideConjoints_eq_homEquiv₁_slideRestrict_comp_associator`,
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

private theorem restriction_homEquiv_symm_trans_extension_homEquiv_symm_apply
    {a b c d a' b' c' d' : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d}
    (R : Restriction f n g) {p : Loose a' b'} {h : a' ⟶ a} {k : b' ⟶ b}
    {f' : a' ⟶ c} {g' : b' ⟶ d} (hf : h ≫ f = f') (hg : k ≫ g = g')
    {f₀ : a' ⟶ c'} {g₀ : b' ⟶ d'} (E : Extension f₀ p g₀)
    {h' : c' ⟶ a} {k' : d' ⟶ b} (hf' : f₀ ≫ h' = h) (hg' : g₀ ≫ k' = k)
    (β : Cell E.loose R.loose h' k') :
    ((R.homEquiv p h k hf hg).symm.trans (E.homEquiv R.loose h' k' hf' hg').symm).symm β =
      vcomp (vcomp E.cell β hf' hg') R.cell hf hg := by
  rw [Equiv.symm_trans_apply, Equiv.symm_symm_apply, Equiv.symm_symm_apply,
    Restriction.homEquiv_apply, Extension.homEquiv_apply]

/-- Slide a cell `Cell m n f g` into a globular cell `m ⊙ G.loose ⇒ F.loose ⊙ n` using
companions `F` of `f` and `G` of `g`. -/
def slideCompanions {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Companion g) (m : Loose a b) (n : Loose c d) :
    Cell m n f g ≃ Globular (m ⊙ G.loose) (F.loose ⊙ n) :=
  ((Restriction.ofCompanionLeft F n).homEquiv m (𝟙 a) g
      (Category.id_comp f) (Category.comp_id g)).symm.trans
    ((Extension.ofCompanionRight m G).homEquiv (Restriction.ofCompanionLeft F n).loose
      (𝟙 a) (𝟙 d) (Category.id_comp (𝟙 a)) (Category.comp_id g)).symm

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
        (Category.id_comp f) (Category.comp_id g) := by
  have h1 : (slideCompanions F G m n).symm β =
      vcomp
        (vcomp (Extension.ofCompanionRight m G).cell β
          (Category.comp_id (𝟙 a)) (Category.comp_id g))
        (Restriction.ofCompanionLeft F n).cell
        (Category.id_comp f) (Category.comp_id g) :=
    restriction_homEquiv_symm_trans_extension_homEquiv_symm_apply ..
  rw [h1, Restriction.ofCompanionLeft_cell, Extension.ofCompanionRight_cell]
  -- `Extension.ofCompanionRight` and `Restriction.ofCompanionLeft` wrap `m ⊙ G.loose` and
  -- `F.loose ⊙ n`.
  rfl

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

/-- Express `slideCompanions` directly as the pasting of `F.unit`, `α`, and `G.counit` with
unitors. -/
theorem slideCompanions_apply {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Companion g) (m : Loose a b) (n : Loose c d) (α : Cell m n f g) :
    slideCompanions F G m n α =
      vcomp (hcomp (vcomp (leftUnitorInv m) (hcomp F.unit α)
            (Category.id_comp (𝟙 a)) (Category.id_comp g)) G.counit)
        (rightUnitor (F.loose ⊙ n)) (Category.comp_id (𝟙 a)) (Category.comp_id (𝟙 d)) := by
  have h : slideCompanions F G m n α =
      (Extension.ofCompanionRight m G).desc
        ((Restriction.ofCompanionLeft F n).lift α (Category.id_comp f) (Category.comp_id g))
        (Category.id_comp (𝟙 a)) (Category.comp_id g) :=
    (Equiv.trans_apply _ _ α).trans
      ((congrArg _ (Restriction.homEquiv_symm_apply ..)).trans
        (Extension.homEquiv_symm_apply ..))
  rw [h, Extension.ofCompanionRight_desc, Restriction.ofCompanionLeft_lift]
  simp only [PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.id_vcomp,
    PseudoDoubleCategory.vcomp_id]
  -- `(Restriction.ofCompanionLeft F n).loose` is definitionally `F.loose ⊙ n`.
  rfl

/-- Slide a cell `Cell m n f g` into a globular cell `m ⇒ (F.loose ⊙ n) ⊙ G.loose` using a
companion `F` of `f` and a conjoint `G` of `g`. -/
def slideRestrict {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Conjoint g) (m : Loose a b) (n : Loose c d) :
    Cell m n f g ≃ Globular m ((F.loose ⊙ n) ⊙ G.loose) :=
  ((Restriction.ofCompanionConjoint F n G).homEquiv m (𝟙 a) (𝟙 b)
    (Category.id_comp f) (Category.id_comp g)).symm

/-- Express the inverse of `slideRestrict` as vertical composition with the explicit counit pasting
cell. -/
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
        (Category.id_comp f) (Category.id_comp g) := by
  exact (Equiv.symm_symm_apply _ φ).trans
    ((Restriction.homEquiv_apply ..).trans
      (congrArg (vcomp φ · (Category.id_comp f) (Category.id_comp g))
        (Restriction.ofCompanionConjoint_cell_eq F n G)))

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
  Restriction.homEquiv_symm_apply ..

/-- Slide a cell `Cell m n f g` into a globular cell `(F.loose ⊙ m) ⊙ G.loose ⇒ n` using a
conjoint `F` of `f` and a companion `G` of `g`. -/
def slideExtend {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Companion g) (m : Loose a b) (n : Loose c d) :
    Cell m n f g ≃ Globular ((F.loose ⊙ m) ⊙ G.loose) n :=
  ((Extension.ofConjointCompanion F m G).homEquiv n (𝟙 c) (𝟙 d)
    (Category.comp_id f) (Category.comp_id g)).symm

/-- Express the inverse of `slideExtend` as vertical composition with the explicit unit pasting
cell. -/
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
        ψ (Category.comp_id f) (Category.comp_id g) := by
  exact (Equiv.symm_symm_apply _ ψ).trans
    ((Extension.homEquiv_apply ..).trans
      (congrArg (vcomp · ψ (Category.comp_id f) (Category.comp_id g))
        (Extension.ofConjointCompanion_cell_eq F m G)))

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
  Extension.homEquiv_symm_apply ..

/-- Tight duality identifies `slideExtend` with `slideRestrict` in `Dᵒᵖ`. -/
theorem unop_slideRestrict_eq_slideExtend {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Companion g) (m : Loose a b) (n : Loose c d) (α : Cell m n f g) :
    (slideRestrict ((Companion.tightOpEquivConjoint f).symm F)
        ((Conjoint.tightOpEquivCompanion g).symm G)
        (TightOp.opLoose n) (TightOp.opLoose m) (TightOp.opCell α)).unop =
      slideExtend F G m n α := by
  rw [slideRestrict_apply, slideExtend_apply,
    Extension.ofConjointCompanion_desc_eq_unop_lift]

/-- Tight duality identifies the inverse of `slideRestrict` in `Dᵒᵖ` with the inverse of
`slideExtend`. -/
theorem unop_slideRestrict_symm_eq_slideExtend_symm {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Companion g) (m : Loose a b) (n : Loose c d)
    (ψ : Globular ((F.loose ⊙ m) ⊙ G.loose) n) :
    ((slideRestrict ((Companion.tightOpEquivConjoint f).symm F)
        ((Conjoint.tightOpEquivCompanion g).symm G)
        (TightOp.opLoose n) (TightOp.opLoose m)).symm (TightOp.opCell ψ)).unop =
      (slideExtend F G m n).symm ψ := by
  apply (slideExtend F G m n).injective
  rw [Equiv.apply_symm_apply]
  let e := slideRestrict ((Companion.tightOpEquivConjoint f).symm F)
    ((Conjoint.tightOpEquivCompanion g).symm G) (TightOp.opLoose n) (TightOp.opLoose m)
  have h1 := (unop_slideRestrict_eq_slideExtend F G m n (e.symm (TightOp.opCell ψ)).unop).symm
  have h2 := congrArg TightOp.Cell.unop
    ((congrArg e (TightOp.opCell_unop (e.symm (TightOp.opCell ψ)))).trans
      (Equiv.apply_symm_apply e (TightOp.opCell ψ)))
  exact h1.trans (h2.trans (TightOp.unop_opCell ψ))

/-- Slide a cell `Cell m n f g` into a globular cell `F.loose ⊙ m ⇒ n ⊙ G.loose` using
conjoints `F` of `f` and `G` of `g`. -/
def slideConjoints {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Conjoint g) (m : Loose a b) (n : Loose c d) :
    Cell m n f g ≃ Globular (F.loose ⊙ m) (n ⊙ G.loose) :=
  ((Restriction.ofConjointRight n G).homEquiv m f (𝟙 b)
      (Category.comp_id f) (Category.id_comp g)).symm.trans
    ((Extension.ofConjointLeft F m).homEquiv (Restriction.ofConjointRight n G).loose
      (𝟙 c) (𝟙 b) (Category.comp_id f) (Category.id_comp (𝟙 b))).symm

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
        (Category.comp_id f) (Category.id_comp g) := by
  have h1 : (slideConjoints F G m n).symm γ =
      vcomp
        (vcomp (Extension.ofConjointLeft F m).cell γ
          (Category.comp_id f) (Category.comp_id (𝟙 b)))
        (Restriction.ofConjointRight n G).cell
        (Category.comp_id f) (Category.id_comp g) :=
    restriction_homEquiv_symm_trans_extension_homEquiv_symm_apply ..
  rw [h1, Restriction.ofConjointRight_cell, Extension.ofConjointLeft_cell]
  -- `Extension.ofConjointLeft` and `Restriction.ofConjointRight` wrap `F.loose ⊙ m` and
  -- `n ⊙ G.loose`.
  rfl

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

/-- Express `slideConjoints` directly as the pasting of `F.counit`, `α`, and `G.unit` with
unitors. -/
theorem slideConjoints_apply {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Conjoint g) (m : Loose a b) (n : Loose c d) (α : Cell m n f g) :
    slideConjoints F G m n α =
      vcomp (hcomp F.counit (vcomp (rightUnitorInv m) (hcomp α G.unit)
            (Category.id_comp f) (Category.id_comp (𝟙 b))))
        (leftUnitor (n ⊙ G.loose)) (Category.comp_id (𝟙 c)) (Category.comp_id (𝟙 b)) := by
  have h : slideConjoints F G m n α =
      (Extension.ofConjointLeft F m).desc
        ((Restriction.ofConjointRight n G).lift α (Category.comp_id f) (Category.id_comp g))
        (Category.comp_id f) (Category.id_comp (𝟙 b)) :=
    (Equiv.trans_apply _ _ α).trans
      ((congrArg _ (Restriction.homEquiv_symm_apply ..)).trans
        (Extension.homEquiv_symm_apply ..))
  rw [h, Extension.ofConjointLeft_desc, Restriction.ofConjointRight_lift]
  simp only [PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.id_vcomp,
    PseudoDoubleCategory.vcomp_id]
  -- `(Restriction.ofConjointRight n G).loose` is definitionally `n ⊙ G.loose`.
  rfl

/-- Loose duality identifies `slideConjoints` with `slideCompanions` in `LooseOp D`. -/
theorem unlop_slideCompanions_eq_slideConjoints {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Conjoint g) (m : Loose a b) (n : Loose c d) (α : Cell m n f g) :
    (slideCompanions ((Companion.looseOpEquivConjoint g).symm G)
        ((Companion.looseOpEquivConjoint f).symm F)
        (LooseOp.lopLoose m) (LooseOp.lopLoose n) (LooseOp.lopCell α)).unlop =
      slideConjoints F G m n α := by
  have h := congrArg LooseOp.Cell.unlop
    (slideCompanions_apply ((Companion.looseOpEquivConjoint g).symm G)
      ((Companion.looseOpEquivConjoint f).symm F)
      (LooseOp.lopLoose m) (LooseOp.lopLoose n) (LooseOp.lopCell α))
  simp only [LooseOp.unlop_vcomp, LooseOp.unlop_hcomp, LooseOp.unlop_leftUnitorInv,
    LooseOp.unlop_rightUnitor, Companion.looseOpEquivConjoint_symm_unit,
    Companion.looseOpEquivConjoint_symm_counit, LooseOp.unlop_lopCell] at h
  exact h.trans (slideConjoints_apply F G m n α).symm

/-- Loose duality identifies the inverse of `slideCompanions` in `LooseOp D` with the inverse of
`slideConjoints`. -/
theorem unlop_slideCompanions_symm_eq_slideConjoints_symm {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Conjoint g) (m : Loose a b) (n : Loose c d)
    (γ : Globular (F.loose ⊙ m) (n ⊙ G.loose)) :
    ((slideCompanions ((Companion.looseOpEquivConjoint g).symm G)
        ((Companion.looseOpEquivConjoint f).symm F)
        (LooseOp.lopLoose m) (LooseOp.lopLoose n)).symm (LooseOp.lopCell γ)).unlop =
      (slideConjoints F G m n).symm γ := by
  apply (slideConjoints F G m n).injective
  rw [Equiv.apply_symm_apply]
  let e := slideCompanions ((Companion.looseOpEquivConjoint g).symm G)
    ((Companion.looseOpEquivConjoint f).symm F) (LooseOp.lopLoose m) (LooseOp.lopLoose n)
  have h1 :=
    (unlop_slideCompanions_eq_slideConjoints F G m n (e.symm (LooseOp.lopCell γ)).unlop).symm
  have h2 := congrArg LooseOp.Cell.unlop
    ((congrArg e (LooseOp.lopCell_unlop (e.symm (LooseOp.lopCell γ)))).trans
      (Equiv.apply_symm_apply e (LooseOp.lopCell γ)))
  exact h1.trans (h2.trans (LooseOp.unlop_lopCell γ))

end Bijections

/-! ### Relations via `Companion.adjunction` and `Bicategory.mateEquiv` -/

section MateRelations

/-- Explicit cell formula for `(F.adjunction F').homEquiv₁.symm` in `D`. -/
theorem Companion.adjunction_homEquiv₁_symm_apply {a c d : D} {f : a ⟶ c}
    (F : Companion f) (F' : Conjoint f) {m : Loose a d} {p : Loose c d}
    (ψ : Globular (F'.loose ⊙ m) p) :
    (F.adjunction F').homEquiv₁.symm ψ =
      vcomp (leftUnitorInv m)
        (vcomp
          (hcomp
            (vcomp (rightUnitorInv (looseId a)) (hcomp F.unit F'.unit)
              (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 a)))
            (cellId m))
          (vcomp (associator F.loose F'.loose m) (hcomp (cellId F.loose) ψ)
            (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)))
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)))
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)) := by
  have h := Bicategory.Adjunction.homEquiv₁_symm_apply
    (b := (⟨a⟩ : LooseBicat D)) (c := ⟨c⟩) (d := ⟨d⟩) (F.adjunction F') (g := m) (h := p) ψ
  simp only [Companion.adjunction_unit, LooseBicat.hom_comp_def, LooseBicat.whiskerLeft_def,
    LooseBicat.whiskerRight_def, LooseBicat.associator_hom, LooseBicat.leftUnitor_inv,
    Globular.whiskerLeft_def, Globular.whiskerRight_def] at h
  exact h

/-- Explicit cell formula for `(G.adjunction G').homEquiv₂.symm` in `D`. -/
theorem Companion.adjunction_homEquiv₂_symm_apply {a b d : D} {g : b ⟶ d}
    (G : Companion g) (G' : Conjoint g) {m : Loose a b} {p : Loose a d}
    (φ : Globular m (p ⊙ G'.loose)) :
    (G.adjunction G').homEquiv₂.symm φ =
      vcomp (hcomp φ (cellId G.loose))
        (vcomp (associator p G'.loose G.loose)
          (vcomp
            (hcomp (cellId p)
              (vcomp (hcomp G'.counit G.counit) (rightUnitor (looseId d))
                (Category.comp_id (𝟙 d)) (Category.comp_id (𝟙 d))))
            (rightUnitor p)
            (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)))
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)))
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)) := by
  have h := Bicategory.Adjunction.homEquiv₂_symm_apply
    (a := (⟨a⟩ : LooseBicat D)) (b := ⟨b⟩) (c := ⟨d⟩) (G.adjunction G') (g := m) (h := p) φ
  simp only [Companion.adjunction_counit, LooseBicat.hom_comp_def, LooseBicat.whiskerLeft_def,
    LooseBicat.whiskerRight_def, LooseBicat.associator_hom, LooseBicat.rightUnitor_hom,
    Globular.whiskerLeft_def, Globular.whiskerRight_def] at h
  exact h

private theorem rightUnitorInv_vcomp_hcomp_unit_counit
    {b d : D} {g : b ⟶ d} (G : Companion g) (G' : Conjoint g) :
    vcomp
        (vcomp (rightUnitorInv G'.loose) (hcomp (cellId G'.loose) G.unit)
          (Category.id_comp (𝟙 d)) (Category.id_comp g))
        (vcomp (hcomp G'.counit G.counit) (rightUnitor (looseId d))
          (Category.comp_id (𝟙 d)) (Category.comp_id (𝟙 d)))
        (Category.comp_id (𝟙 d)) (Category.comp_id g) =
      G'.counit := by
  rw [globular_vcomp_vcomp (rightUnitorInv G'.loose),
    ← vcomp_vcomp_globular (hcomp (cellId G'.loose) G.unit) (hcomp G'.counit G.counit)
      (rightUnitor (looseId d)),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp g)
      (hh := Category.comp_id g),
    PseudoDoubleCategory.id_vcomp, G.unit_vcomp_counit,
    ← globular_vcomp_vcomp (rightUnitorInv G'.loose),
    PseudoDoubleCategory.rightUnitorInv_vcomp_hcomp_unitCell_vcomp_rightUnitor]

private theorem extensionRight_vcomp_associator_counit
    {a b d : D} {g : b ⟶ d} (G : Companion g) (G' : Conjoint g) (p : Loose a d) :
    vcomp
        (vcomp (rightUnitorInv (p ⊙ G'.loose)) (hcomp (cellId (p ⊙ G'.loose)) G.unit)
          (Category.id_comp (𝟙 a)) (Category.id_comp g))
        (vcomp (associator p G'.loose G.loose)
          (vcomp (hcomp (cellId p) (vcomp (hcomp G'.counit G.counit) (rightUnitor (looseId d))
              (Category.comp_id (𝟙 d)) (Category.comp_id (𝟙 d))))
            (rightUnitor p) (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)))
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)))
        (Category.id_comp (𝟙 a)) (Category.comp_id g) =
      vcomp (hcomp (cellId p) G'.counit) (rightUnitor p)
        (Category.comp_id (𝟙 a)) (Category.comp_id g) := by
  -- Absorb `rightUnitorInv` and `associator` into `G.unit`, then interchange with `G'.counit`.
  rw [← vcomp_globular_vcomp, ← vcomp_vcomp_globular (γ := rightUnitor p),
    rightUnitorInv_hcomp_vcomp_associator p G'.loose G.unit,
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
      (hh := Category.comp_id g),
    PseudoDoubleCategory.vcomp_id, rightUnitorInv_vcomp_hcomp_unit_counit G G']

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
  rw [Companion.adjunction_homEquiv₂_symm_apply G G' φ,
    ← vcomp_vcomp_globular _ (hcomp φ (cellId G.loose)),
    G.rightUnitorInv_hcomp_unit_vcomp_whiskerRight φ,
    globular_vcomp_vcomp φ, extensionRight_vcomp_associator_counit G G' p]

private theorem rightUnitorInv_hcomp_units_vcomp_counit_leftUnitor
    {a c : D} {f : a ⟶ c} (F : Companion f) (F' : Conjoint f) :
    vcomp
        (vcomp (rightUnitorInv (looseId a)) (hcomp F.unit F'.unit)
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 a)))
        (vcomp (hcomp F.counit (cellId F'.loose)) (leftUnitor F'.loose)
          (Category.comp_id f) (Category.comp_id (𝟙 a)))
        (Category.id_comp f) (Category.comp_id (𝟙 a)) =
      F'.unit := by
  rw [← vcomp_vcomp_globular (γ := leftUnitor F'.loose),
    globular_vcomp_vcomp (rightUnitorInv (looseId a)),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.comp_id _)
      (hh := Category.id_comp _),
    PseudoDoubleCategory.vcomp_id, F.unit_vcomp_counit,
    ← leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
    PseudoDoubleCategory.leftUnitorInv_vcomp_hcomp_unitCell_vcomp_leftUnitor]

private theorem unit_vcomp_associator_companionLeft
    {a c d : D} {f : a ⟶ c} (F : Companion f) (F' : Conjoint f) (m : Loose a d) :
    vcomp
        (hcomp
          (vcomp (rightUnitorInv (looseId a)) (hcomp F.unit F'.unit)
            (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 a)))
          (cellId m))
        (vcomp (associator F.loose F'.loose m)
          (vcomp (hcomp F.counit (cellId (F'.loose ⊙ m))) (leftUnitor (F'.loose ⊙ m))
            (Category.comp_id f) (Category.comp_id (𝟙 d)))
          (Category.id_comp f) (Category.id_comp (𝟙 d)))
        (Category.id_comp f) (Category.id_comp (𝟙 d)) =
      hcomp F'.unit (cellId m) := by
  rw [associator_vcomp_hcomp_leftUnitor F.counit F'.loose m,
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.comp_id _)
      (hh := Category.id_comp _),
    PseudoDoubleCategory.vcomp_id, rightUnitorInv_hcomp_units_vcomp_counit_leftUnitor F F']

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
  -- Unfold `homEquiv₁.symm`, slide `F.counit` past `ψ`, absorb the associator, and cancel `F.unit`.
  rw [Companion.adjunction_homEquiv₁_symm_apply F F' ψ,
    globular_vcomp_vcomp (leftUnitorInv m),
    globular_vcomp_vcomp (hcomp (vcomp (rightUnitorInv (looseId a)) (hcomp F.unit F'.unit)
      (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 a))) (cellId m)),
    globular_vcomp_vcomp (associator F.loose F'.loose m),
    F.whiskerLeft_vcomp_hcomp_counit_leftUnitor ψ,
    ← vcomp_vcomp_globular (γ := ψ),
    ← vcomp_vcomp_globular (γ := ψ),
    unit_vcomp_associator_companionLeft F F' m,
    ← globular_vcomp_vcomp (leftUnitorInv m)]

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
  -- Pull the associator past the units, swap the inverse unitors, and slide `F'.unit`.
  rw [vcomp_vcomp_globular (γ := associator F'.loose m G.loose),
    PseudoDoubleCategory.associator_naturality F'.unit (cellId m) G.unit,
    ← vcomp_globular_vcomp (β := associator (looseId a) m (looseId b)),
    leftUnitorInv_rightUnitorInv_vcomp_associator m,
    globular_vcomp_vcomp (rightUnitorInv m),
    F'.leftUnitorInv_vcomp_hcomp_unit (hcomp (cellId m) G.unit),
    ← globular_vcomp_vcomp (rightUnitorInv m)]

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
  -- Pull `associatorInv` past the counits, swap the unitors, and slide `F.counit` past `G'.counit`.
  rw [vcomp_vcomp_globular (hcomp (hcomp F.counit (cellId n)) G'.counit),
    ← globular_vcomp_vcomp (associatorInv F.loose n G'.loose),
    ← PseudoDoubleCategory.associatorInv_naturality F.counit (cellId n) G'.counit,
    vcomp_globular_vcomp (hcomp F.counit (hcomp (cellId n) G'.counit)),
    associatorInv_vcomp_rightUnitor_leftUnitor n,
    ← vcomp_vcomp_globular (γ := rightUnitor n),
    F.hcomp_counit_vcomp_leftUnitor (hcomp (cellId n) G'.counit),
    vcomp_vcomp_globular (γ := rightUnitor n)]

/-- `slideRestrict` is obtained from `slideCompanions` by `homEquiv₂` of `G.adjunction G'`. -/
theorem slideRestrict_eq_homEquiv₂_slideCompanions
    {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Companion g) (G' : Conjoint g)
    (m : Loose a b) (n : Loose c d) (α : Cell m n f g) :
    slideRestrict F G' m n α =
      (G.adjunction G').homEquiv₂ (slideCompanions F G m n α) := by
  rw [eq_comm, ← Equiv.eq_symm_apply, slideCompanions_eq_iff,
    extensionRight_vcomp_homEquiv₂_symm G G',
    globular_vcomp_vcomp (slideRestrict F G' m n α)]
  change vcomp (slideRestrict F G' m n α) (Restriction.ofCompanionConjoint F n G').cell
      (Category.id_comp f) (Category.id_comp g) = α
  rw [slideRestrict_apply]
  exact (Restriction.ofCompanionConjoint F n G').lift_vcomp α _ _

/-- `slideConjoints` is obtained from `slideExtend` by `homEquiv₂` of `G.adjunction G'`. -/
theorem slideConjoints_eq_homEquiv₂_slideExtend
    {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F' : Conjoint f) (G : Companion g) (G' : Conjoint g)
    (m : Loose a b) (n : Loose c d) (α : Cell m n f g) :
    slideConjoints F' G' m n α =
      (G.adjunction G').homEquiv₂ (slideExtend F' G m n α) := by
  have hcell : (Extension.ofConjointCompanion F' m G).cell =
      vcomp
        (vcomp (leftUnitorInv m) (hcomp F'.unit (cellId m))
          (Category.id_comp f) (Category.id_comp (𝟙 b)))
        (vcomp (rightUnitorInv (F'.loose ⊙ m)) (hcomp (cellId (F'.loose ⊙ m)) G.unit)
          (Category.id_comp (𝟙 c)) (Category.id_comp g))
        (Category.comp_id f) (Category.id_comp g) :=
    Extension.ofConjointCompanion_cell F' m G
  rw [eq_comm, ← Equiv.eq_symm_apply, slideExtend_eq_iff,
    ← Extension.ofConjointCompanion_cell_eq F' m G, hcell,
    vcomp_vcomp_globular (vcomp (leftUnitorInv m) (hcomp F'.unit (cellId m)) _ _),
    extensionRight_vcomp_homEquiv₂_symm G G' (φ := slideConjoints F' G' m n α),
    ← vcomp_globular_vcomp (vcomp (leftUnitorInv m) (hcomp F'.unit (cellId m)) _ _),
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
    vcomp_vcomp_globular (vcomp (rightUnitorInv m) (hcomp (cellId m) G.unit) _ _),
    ← homEquiv₁_symm_vcomp_companionLeft F F'
      (ψ := (F.adjunction F').homEquiv₁ (slideCompanions F G m n α)),
    Equiv.symm_apply_apply,
    ← vcomp_globular_vcomp (vcomp (rightUnitorInv m) (hcomp (cellId m) G.unit) _ _)
      (slideCompanions F G m n α) _,
    ← slideCompanions_symm_apply F G m n, Equiv.symm_apply_apply]

/-- `slideConjoints` is obtained from `slideRestrict` by `homEquiv₁` of `F.adjunction F'` up to
associators. -/
theorem slideConjoints_eq_homEquiv₁_slideRestrict_comp_associator
    {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (F' : Conjoint f) (G' : Conjoint g)
    (m : Loose a b) (n : Loose c d) (α : Cell m n f g) :
    slideConjoints F' G' m n α =
      (F.adjunction F').homEquiv₁
        (Globular.comp (slideRestrict F G' m n α) (associator F.loose n G'.loose)) := by
  have h : slideRestrict F G' m n α =
      Globular.comp ((F.adjunction F').homEquiv₁.symm (slideConjoints F' G' m n α))
        (associatorInv F.loose n G'.loose) := by
    refine (slideRestrict_eq_iff F G' m n α _).mpr ?_
    rw [Globular.comp_def,
      globular_vcomp_vcomp ((F.adjunction F').homEquiv₁.symm _)
        (associatorInv F.loose n G'.loose),
      associatorInv_vcomp_restrictCell F n G',
      ← globular_vcomp_vcomp ((F.adjunction F').homEquiv₁.symm _)
        (vcomp (hcomp F.counit (cellId (n ⊙ G'.loose))) (leftUnitor (n ⊙ G'.loose)) _ _),
      homEquiv₁_symm_vcomp_companionLeft F F',
      ← slideConjoints_symm_apply F' G' m n, Equiv.symm_apply_apply]
  rw [← Equiv.symm_apply_eq, h, Globular.comp_assoc,
    Globular.comp_def, Globular.comp_def (associatorInv F.loose n G'.loose),
    PseudoDoubleCategory.associatorInv_vcomp]
  exact (PseudoDoubleCategory.vcomp_id _).symm

/-- `slideConjoints` is obtained from `slideCompanions` by `Bicategory.mateEquiv` for
`F.adjunction F'` and `G.adjunction G'`. -/
theorem slideConjoints_eq_mateEquiv_slideCompanions
    {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (F' : Conjoint f) (G : Companion g) (G' : Conjoint g)
    (m : Loose a b) (n : Loose c d) (α : Cell m n f g) :
    slideConjoints F' G' m n α =
      Bicategory.mateEquiv (F.adjunction F') (G.adjunction G') (slideCompanions F G m n α) := by
  rw [slideConjoints_eq_homEquiv₁_slideRestrict_comp_associator F F' G',
    slideRestrict_eq_homEquiv₂_slideCompanions F G G']
  simp only [Bicategory.mateEquiv_apply, LooseBicat.hom_comp_def, LooseBicat.associator_hom,
    Globular.comp_def]

end MateRelations

end

end TauCeti
