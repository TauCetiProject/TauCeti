/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Sliding.Comp
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Opposite
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Sliding cells across conjoints and the framed mate correspondence

By loose opposite duality (`LooseOp D`), `TauCeti.Companion.slideEquiv` yields the dual sliding
equivalence for conjoints `F : Conjoint f` and `G : Conjoint g`, together with the framed mate
correspondence for adjunctions between loose arrows in `LooseBicat D`:

* `TauCeti.Conjoint.slideEquiv`: `Cell m n f g ≃ Globular (F.loose ⊙ m) (n ⊙ G.loose)`.
* `TauCeti.Conjoint.framedMateEquiv`: for loose adjunctions `m ⊣ m'` and `n ⊣ n'`,
  `Cell m n f g ≃ Globular (n' ⊙ F.loose) (G.loose ⊙ m')`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Proposition 5.5 and Appendix C.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct CategoryTheory.Bicategory

namespace Conjoint

section SlideEquiv

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- Slide a cell `α : Cell m n f g` across conjoints `F : Conjoint f` and `G : Conjoint g` to
obtain a globular cell `Globular (F.loose ⊙ m) (n ⊙ G.loose)`, constructed via `LooseOp` duality
from `Companion.slideEquiv`. -/
def slideEquiv {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Conjoint g) (m : Loose a b) (n : Loose c d) :
    Cell m n f g ≃ Globular (F.loose ⊙ m) (n ⊙ G.loose) where
  toFun α :=
    (Companion.slideEquiv ((Companion.looseOpEquivConjoint g).symm G)
      ((Companion.looseOpEquivConjoint f).symm F) (LooseOp.lopLoose m) (LooseOp.lopLoose n)
      (LooseOp.Cell.lop α)).unlop
  invFun φ :=
    ((Companion.slideEquiv ((Companion.looseOpEquivConjoint g).symm G)
      ((Companion.looseOpEquivConjoint f).symm F) (LooseOp.lopLoose m) (LooseOp.lopLoose n)).symm
      (LooseOp.Cell.lop φ)).unlop
  left_inv α :=
    congrArg LooseOp.Cell.unlop
      ((Companion.slideEquiv ((Companion.looseOpEquivConjoint g).symm G)
        ((Companion.looseOpEquivConjoint f).symm F) (LooseOp.lopLoose m)
        (LooseOp.lopLoose n)).symm_apply_apply (LooseOp.Cell.lop α))
  right_inv φ :=
    congrArg LooseOp.Cell.unlop
      ((Companion.slideEquiv ((Companion.looseOpEquivConjoint g).symm G)
        ((Companion.looseOpEquivConjoint f).symm F) (LooseOp.lopLoose m)
        (LooseOp.lopLoose n)).apply_symm_apply (LooseOp.Cell.lop φ))

private theorem slideEquiv_def_unlop {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Conjoint g)
    (m : LooseOp.Loose (LooseOp.lop b) (LooseOp.lop a))
    (n : LooseOp.Loose (LooseOp.lop d) (LooseOp.lop c))
    (α : LooseOp.Cell m n (LooseOp.lopHom g) (LooseOp.lopHom f)) :
    (Companion.slideEquiv ((Companion.looseOpEquivConjoint g).symm G)
      ((Companion.looseOpEquivConjoint f).symm F) m n α).unlop =
      slideEquiv F G m.unlop n.unlop α.unlop := (rfl)

private theorem slideEquiv_symm_def_unlop {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Conjoint g)
    (m : LooseOp.Loose (LooseOp.lop b) (LooseOp.lop a))
    (n : LooseOp.Loose (LooseOp.lop d) (LooseOp.lop c))
    (φ : Globular (m ⊙ ((Companion.looseOpEquivConjoint f).symm F).loose)
      (((Companion.looseOpEquivConjoint g).symm G).loose ⊙ n)) :
    ((Companion.slideEquiv ((Companion.looseOpEquivConjoint g).symm G)
      ((Companion.looseOpEquivConjoint f).symm F) m n).symm φ).unlop =
      (slideEquiv F G m.unlop n.unlop).symm φ.unlop := (rfl)

private theorem companion_slideEquiv_congr {a b c d : LooseOp D} {f : a ⟶ c} {g : b ⟶ d}
    {F₁ F₂ : Companion f} {G₁ G₂ : Companion g}
    (hF : F₁ = F₂) (hG : G₁ = G₂) {m : Loose a b} {n : Loose c d} (α : Cell m n f g) :
    HEq (Companion.slideEquiv F₁ G₁ m n α).unlop (Companion.slideEquiv F₂ G₂ m n α).unlop := by
  subst hF hG; rfl

private theorem looseOpEquivConjoint_id (a : D) :
    (Companion.looseOpEquivConjoint (𝟙 a)).symm (Conjoint.id a) =
      Companion.id (LooseOp.lop a) :=
  Companion.ext_of_unit rfl HEq.rfl

private theorem looseOpEquivConjoint_comp {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F : Conjoint f) (G : Conjoint g) :
    (Companion.looseOpEquivConjoint (f ≫ g)).symm (F.comp G) =
      ((Companion.looseOpEquivConjoint f).symm F).comp
        ((Companion.looseOpEquivConjoint g).symm G) := by
  refine Companion.ext_of_counit rfl (heq_of_eq ?_)
  apply LooseOp.cell_ext
  simp [Companion.comp_counit, Conjoint.comp_counit]
  rfl

theorem slideEquiv_apply {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Conjoint g) (m : Loose a b) (n : Loose c d) (α : Cell m n f g) :
    slideEquiv F G m n α =
      vcomp
        (vcomp (rightUnitorInv (F.loose ⊙ m)) (hcomp (hcomp F.counit α) G.unit)
          (Category.id_comp (𝟙 c)) (Category.id_comp (𝟙 b)))
        (hcomp (leftUnitor n) (cellId G.loose))
        (Category.id_comp (𝟙 c)) (Category.id_comp (𝟙 b)) :=
  congrArg LooseOp.Cell.unlop
    (Companion.slideEquiv_apply ((Companion.looseOpEquivConjoint g).symm G)
      ((Companion.looseOpEquivConjoint f).symm F) (LooseOp.lopLoose m) (LooseOp.lopLoose n)
      (LooseOp.Cell.lop α))

theorem slideEquiv_symm_apply {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Conjoint g) (m : Loose a b) (n : Loose c d)
    (φ : Globular (F.loose ⊙ m) (n ⊙ G.loose)) :
    (slideEquiv F G m n).symm φ =
      vcomp
        (vcomp
          (vcomp
            (vcomp (leftUnitorInv m) (hcomp F.unit (cellId m))
              (Category.id_comp f) (Category.id_comp (𝟙 b)))
            φ (Category.comp_id f) (Category.comp_id (𝟙 b)))
          (hcomp (cellId n) G.counit) (Category.comp_id f) (Category.id_comp g))
        (rightUnitor n) (Category.comp_id f) (Category.comp_id g) :=
  congrArg LooseOp.Cell.unlop
    (Companion.slideEquiv_symm_apply ((Companion.looseOpEquivConjoint g).symm G)
      ((Companion.looseOpEquivConjoint f).symm F) (LooseOp.lopLoose m) (LooseOp.lopLoose n)
      (LooseOp.Cell.lop φ))

theorem slideEquiv_symm_vcomp_globular_left {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Conjoint g) {m' m : Loose a b} (n : Loose c d)
    (γ : Globular m' m) (φ : Globular (F.loose ⊙ m) (n ⊙ G.loose)) :
    (slideEquiv F G m' n).symm (Globular.comp (Globular.whiskerLeft F.loose γ) φ) =
      vcomp γ ((slideEquiv F G m n).symm φ) (Category.id_comp f) (Category.id_comp g) := by
  have h := congrArg LooseOp.Cell.unlop
    (Companion.slideEquiv_symm_vcomp_globular_left ((Companion.looseOpEquivConjoint g).symm G)
      ((Companion.looseOpEquivConjoint f).symm F) (LooseOp.lopLoose n)
      (LooseOp.Cell.lop γ) (LooseOp.Cell.lop φ))
  simp only [slideEquiv_symm_def_unlop, LooseOp.unlop_globular_comp,
    LooseOp.unlop_globular_whiskerRight, LooseOp.unlop_vcomp] at h
  exact h

theorem slideEquiv_symm_vcomp_globular_right {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Conjoint g) (m : Loose a b) {n n' : Loose c d}
    (φ : Globular (F.loose ⊙ m) (n ⊙ G.loose)) (δ : Globular n n') :
    (slideEquiv F G m n').symm (Globular.comp φ (Globular.whiskerRight δ G.loose)) =
      vcomp ((slideEquiv F G m n).symm φ) δ (Category.comp_id f) (Category.comp_id g) := by
  have h := congrArg LooseOp.Cell.unlop
    (Companion.slideEquiv_symm_vcomp_globular_right ((Companion.looseOpEquivConjoint g).symm G)
      ((Companion.looseOpEquivConjoint f).symm F) (LooseOp.lopLoose m)
      (LooseOp.Cell.lop φ) (LooseOp.Cell.lop δ))
  simp only [slideEquiv_symm_def_unlop, LooseOp.unlop_globular_comp,
    LooseOp.unlop_globular_whiskerLeft, LooseOp.unlop_vcomp] at h
  exact h

/-- Naturality of `Conjoint.slideEquiv` in the source loose arrow `m`. -/
@[simp]
theorem slideEquiv_vcomp_globular_left {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Conjoint g) {m' m : Loose a b} (n : Loose c d)
    (γ : Globular m' m) (α : Cell m n f g) :
    slideEquiv F G m' n (vcomp γ α (Category.id_comp f) (Category.id_comp g)) =
      Globular.comp (Globular.whiskerLeft F.loose γ) (slideEquiv F G m n α) := by
  have h := congrArg LooseOp.Cell.unlop
    (Companion.slideEquiv_vcomp_globular_left ((Companion.looseOpEquivConjoint g).symm G)
      ((Companion.looseOpEquivConjoint f).symm F) (LooseOp.lopLoose n)
      (LooseOp.Cell.lop γ) (LooseOp.Cell.lop α))
  simp only [slideEquiv_def_unlop, LooseOp.unlop_globular_comp,
    LooseOp.unlop_globular_whiskerRight, LooseOp.unlop_vcomp] at h
  exact h

/-- Naturality of `Conjoint.slideEquiv` in the target loose arrow `n`. -/
@[simp]
theorem slideEquiv_vcomp_globular_right {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Conjoint g) (m : Loose a b) {n n' : Loose c d}
    (α : Cell m n f g) (δ : Globular n n') :
    slideEquiv F G m n' (vcomp α δ (Category.comp_id f) (Category.comp_id g)) =
      Globular.comp (slideEquiv F G m n α) (Globular.whiskerRight δ G.loose) := by
  have h := congrArg LooseOp.Cell.unlop
    (Companion.slideEquiv_vcomp_globular_right ((Companion.looseOpEquivConjoint g).symm G)
      ((Companion.looseOpEquivConjoint f).symm F) (LooseOp.lopLoose m)
      (LooseOp.Cell.lop α) (LooseOp.Cell.lop δ))
  simp only [slideEquiv_def_unlop, LooseOp.unlop_globular_comp,
    LooseOp.unlop_globular_whiskerLeft, LooseOp.unlop_vcomp] at h
  exact h

private theorem looseOpEquivConjoint_uniqueUpToIso_hom {a b : D} {f : a ⟶ b} (G₁ G₂ : Conjoint f) :
    LooseOp.Cell.lop (G₁.uniqueUpToIso G₂).hom =
      (((Companion.looseOpEquivConjoint f).symm G₁).uniqueUpToIso
        ((Companion.looseOpEquivConjoint f).symm G₂)).hom := by
  refine Companion.eq_uniqueUpToIso_hom_of_unit (D := LooseOp D) _ _ _ ?_
  exact LooseOp.cell_ext (G₁.unit_vcomp_uniqueUpToIso_hom G₂)

/-- Varying the conjoints replaces `Conjoint.slideEquiv` by conjugation with
`Conjoint.uniqueUpToIso`. -/
theorem slideEquiv_uniqueUpToIso {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F₁ F₂ : Conjoint f) (G₁ G₂ : Conjoint g) (m : Loose a b) (n : Loose c d)
    (α : Cell m n f g) :
    slideEquiv F₂ G₂ m n α =
      Globular.comp (Globular.whiskerRight (F₂.uniqueUpToIso F₁).hom m)
        (Globular.comp (slideEquiv F₁ G₁ m n α)
          (Globular.whiskerLeft n (G₁.uniqueUpToIso G₂).hom)) := by
  have h := congrArg LooseOp.Cell.unlop
    (Companion.slideEquiv_uniqueUpToIso ((Companion.looseOpEquivConjoint g).symm G₁)
      ((Companion.looseOpEquivConjoint g).symm G₂) ((Companion.looseOpEquivConjoint f).symm F₁)
      ((Companion.looseOpEquivConjoint f).symm F₂) (LooseOp.lopLoose m) (LooseOp.lopLoose n)
      (LooseOp.Cell.lop α))
  simp only [slideEquiv_def_unlop, ← looseOpEquivConjoint_uniqueUpToIso_hom,
    LooseOp.unlop_globular_comp, LooseOp.unlop_globular_whiskerLeft,
    LooseOp.unlop_globular_whiskerRight] at h
  exact h

/-- Sliding a globular cell across identity conjoints conjugates by unitors. -/
theorem slideEquiv_globular {a b : D} (m n : Loose a b) (α : Globular m n) :
    slideEquiv (Conjoint.id a) (Conjoint.id b) m n α =
      Globular.comp (leftUnitor m) (Globular.comp α (rightUnitorInv n)) := by
  have h := congrArg LooseOp.Cell.unlop
    (Companion.slideEquiv_globular (LooseOp.lopLoose m) (LooseOp.lopLoose n) (LooseOp.Cell.lop α))
  rw [LooseOp.unlop_globular_comp, LooseOp.unlop_globular_comp, LooseOp.unlop_rightUnitor,
    LooseOp.unlop_leftUnitorInv] at h
  exact eq_of_heq ((companion_slideEquiv_congr (looseOpEquivConjoint_id b)
    (looseOpEquivConjoint_id a) (LooseOp.Cell.lop α)).trans (heq_of_eq h))

/-- Sliding an identity cell across identity conjoints gives the composite of unitors. -/
theorem slideEquiv_cellId {a b : D} (m : Loose a b) :
    slideEquiv (Conjoint.id a) (Conjoint.id b) m m (cellId m) =
      Globular.comp (leftUnitor m) (rightUnitorInv m) := by
  rw [slideEquiv_globular, ← Globular.id_def m, Globular.id_comp]

/-- Under `Conjoint.slideEquiv F F`, `unitCell f` corresponds to the composite unitor
`F.loose ⊙ looseId a ⟶ looseId c ⊙ F.loose`. -/
@[simp]
theorem slideEquiv_unitCell {a c : D} {f : a ⟶ c} (F : Conjoint f) :
    slideEquiv F F (looseId a) (looseId c) (unitCell f) =
      Globular.comp (rightUnitor F.loose) (leftUnitorInv F.loose) := by
  have h := congrArg LooseOp.Cell.unlop
    (Companion.slideEquiv_unitCell ((Companion.looseOpEquivConjoint f).symm F))
  simp only [slideEquiv_def_unlop, LooseOp.unlop_unitCell, LooseOp.unlop_globular_comp,
    LooseOp.unlop_leftUnitor, LooseOp.unlop_rightUnitorInv] at h
  exact h

/-- The image of `unitCell f` under `Conjoint.slideEquiv F F` is the canonical unitor
isomorphism `(rightUnitor F.loose).trans (leftUnitor F.loose).symm` in `LooseBicat D`. -/
theorem slideEquiv_unitCell_eq_iso {a c : D} {f : a ⟶ c} (F : Conjoint f) :
    slideEquiv F F (looseId a) (looseId c) (unitCell f) =
      ((CategoryTheory.Bicategory.rightUnitor (a := (⟨c⟩ : LooseBicat D)) (b := ⟨a⟩)
          F.loose).trans
        (CategoryTheory.Bicategory.leftUnitor (a := (⟨c⟩ : LooseBicat D)) (b := ⟨a⟩)
          F.loose).symm).hom := by
  rw [slideEquiv_unitCell]
  simp only [Iso.trans_hom, Iso.symm_hom, LooseBicat.rightUnitor_hom, LooseBicat.leftUnitor_inv,
    LooseBicat.comp₂_def]

/-- `Conjoint.slideEquiv` sends tight vertical composition of cells to vertical composition of
left-adjoint squares (with the second cell's square first in Mathlib's pasting order). -/
theorem slideEquiv_vcomp {a b c d e f' : D}
    {f₁ : a ⟶ c} {f₂ : c ⟶ e} {g₁ : b ⟶ d} {g₂ : d ⟶ f'}
    (F₁ : Conjoint f₁) (F₂ : Conjoint f₂) (G₁ : Conjoint g₁) (G₂ : Conjoint g₂)
    {m : Loose a b} {n : Loose c d} {p : Loose e f'}
    (α : Cell m n f₁ g₁) (β : Cell n p f₂ g₂) :
    slideEquiv (F₁.comp F₂) (G₁.comp G₂) m p (vcomp α β rfl rfl) =
      CategoryTheory.Bicategory.leftAdjointSquare.vcomp
        (a := (⟨e⟩ : LooseBicat D)) (b := ⟨f'⟩) (c := ⟨c⟩) (d := ⟨d⟩) (e := ⟨a⟩) (f := ⟨b⟩)
        (g₁ := F₂.loose) (g₂ := F₁.loose) (h₁ := G₂.loose) (h₂ := G₁.loose)
        (l₁ := p) (l₂ := n) (l₃ := m)
        (slideEquiv F₂ G₂ n p β) (slideEquiv F₁ G₁ m n α) := by
  have h := congrArg LooseOp.Cell.unlop
    (Companion.slideEquiv_vcomp
      ((Companion.looseOpEquivConjoint g₁).symm G₁)
      ((Companion.looseOpEquivConjoint g₂).symm G₂)
      ((Companion.looseOpEquivConjoint f₁).symm F₁)
      ((Companion.looseOpEquivConjoint f₂).symm F₂)
      (LooseOp.Cell.lop α) (LooseOp.Cell.lop β))
  have h' : slideEquiv (F₁.comp F₂) (G₁.comp G₂) m p (vcomp α β rfl rfl) = _ :=
    eq_of_heq ((companion_slideEquiv_congr (looseOpEquivConjoint_comp G₁ G₂)
      (looseOpEquivConjoint_comp F₁ F₂)
      (vcomp (LooseOp.Cell.lop α) (LooseOp.Cell.lop β) rfl rfl)).trans (heq_of_eq h))
  simp only [slideEquiv_def_unlop, CategoryTheory.Bicategory.rightAdjointSquare.vcomp,
    LooseOp.unlop_vcomp, LooseOp.unlop_associator, LooseOp.unlop_associatorInv,
    LooseOp.unlop_globular_whiskerLeft, LooseOp.unlop_globular_whiskerRight,
    LooseBicat.associator_inv, LooseBicat.associator_hom,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def, LooseBicat.hom_comp_def] at h'
  simp only [CategoryTheory.Bicategory.leftAdjointSquare.vcomp,
    LooseBicat.associator_inv, LooseBicat.associator_hom,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def, LooseBicat.hom_comp_def]
  exact h'

/-- `Conjoint.slideEquiv` sends loose horizontal composition of cells to horizontal composition of
left-adjoint squares. -/
theorem slideEquiv_hcomp {a b c a' b' c' : D}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (F : Conjoint f) (G : Conjoint g) (H : Conjoint h)
    {m₁ : Loose a b} {m₂ : Loose b c} {n₁ : Loose a' b'} {n₂ : Loose b' c'}
    (α : Cell m₁ n₁ f g) (β : Cell m₂ n₂ g h) :
    slideEquiv F H (m₁ ⊙ m₂) (n₁ ⊙ n₂) (hcomp α β) =
      CategoryTheory.Bicategory.leftAdjointSquare.hcomp
        (a := (⟨a'⟩ : LooseBicat D)) (b := ⟨b'⟩) (c := ⟨c'⟩)
        (d := ⟨a⟩) (e := ⟨b⟩) (f := ⟨c⟩)
        (g := F.loose) (h := G.loose) (k := H.loose)
        (l₁ := n₁) (l₂ := m₁) (l₃ := n₂) (l₄ := m₂)
        (slideEquiv F G m₁ n₁ α) (slideEquiv G H m₂ n₂ β) := by
  have h' := congrArg LooseOp.Cell.unlop
    (Companion.slideEquiv_hcomp
      ((Companion.looseOpEquivConjoint h).symm H)
      ((Companion.looseOpEquivConjoint g).symm G)
      ((Companion.looseOpEquivConjoint f).symm F)
      (LooseOp.Cell.lop β) (LooseOp.Cell.lop α))
  simp only [slideEquiv_def_unlop, CategoryTheory.Bicategory.rightAdjointSquare.hcomp,
    LooseOp.unlop_hcomp, LooseOp.unlop_vcomp, LooseOp.unlop_associator, LooseOp.unlop_associatorInv,
    LooseOp.unlop_globular_whiskerLeft, LooseOp.unlop_globular_whiskerRight,
    LooseBicat.associator_inv, LooseBicat.associator_hom,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def, LooseBicat.hom_comp_def] at h'
  simp only [CategoryTheory.Bicategory.leftAdjointSquare.hcomp,
    LooseBicat.associator_inv, LooseBicat.associator_hom,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def, LooseBicat.hom_comp_def]
  exact h'

end SlideEquiv

section FramedMate

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- The framed mate correspondence: for conjoints `F : Conjoint f`, `G : Conjoint g` and loose
adjunctions `adjM : m ⊣ m'`, `adjN : n ⊣ n'` in `LooseBicat D`, cells `Cell m n f g` correspond
bijectively to globular cells `n' ⊙ F.loose ⟶ G.loose ⊙ m'`. -/
def framedMateEquiv {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Conjoint g)
    {m : (⟨a⟩ : LooseBicat D) ⟶ ⟨b⟩} {m' : (⟨b⟩ : LooseBicat D) ⟶ ⟨a⟩}
    (adjM : m ⊣ m')
    {n : (⟨c⟩ : LooseBicat D) ⟶ ⟨d⟩} {n' : (⟨d⟩ : LooseBicat D) ⟶ ⟨c⟩}
    (adjN : n ⊣ n') :
    Cell m n f g ≃ Globular (n' ⊙ F.loose) (G.loose ⊙ m') :=
  (slideEquiv F G m n).trans (CategoryTheory.Bicategory.mateEquiv adjN adjM)

@[simp]
theorem framedMateEquiv_apply {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Conjoint g)
    {m : (⟨a⟩ : LooseBicat D) ⟶ ⟨b⟩} {m' : (⟨b⟩ : LooseBicat D) ⟶ ⟨a⟩}
    (adjM : m ⊣ m')
    {n : (⟨c⟩ : LooseBicat D) ⟶ ⟨d⟩} {n' : (⟨d⟩ : LooseBicat D) ⟶ ⟨c⟩}
    (adjN : n ⊣ n') (α : Cell m n f g) :
    framedMateEquiv F G adjM adjN α =
      CategoryTheory.Bicategory.mateEquiv adjN adjM (slideEquiv F G m n α) := (rfl)

@[simp]
theorem framedMateEquiv_symm_apply {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Conjoint g)
    {m : (⟨a⟩ : LooseBicat D) ⟶ ⟨b⟩} {m' : (⟨b⟩ : LooseBicat D) ⟶ ⟨a⟩}
    (adjM : m ⊣ m')
    {n : (⟨c⟩ : LooseBicat D) ⟶ ⟨d⟩} {n' : (⟨d⟩ : LooseBicat D) ⟶ ⟨c⟩}
    (adjN : n ⊣ n') (ψ : Globular (n' ⊙ F.loose) (G.loose ⊙ m')) :
    (framedMateEquiv F G adjM adjN).symm ψ =
      (slideEquiv F G m n).symm ((CategoryTheory.Bicategory.mateEquiv adjN adjM).symm ψ) := (rfl)

/-- `Conjoint.framedMateEquiv` sends tight vertical composition of cells to vertical composition
of right-adjoint squares (with the second cell's square first in Mathlib's pasting order). -/
theorem framedMateEquiv_vcomp {a b c d e f' : D}
    {f₁ : a ⟶ c} {f₂ : c ⟶ e} {g₁ : b ⟶ d} {g₂ : d ⟶ f'}
    (F₁ : Conjoint f₁) (F₂ : Conjoint f₂) (G₁ : Conjoint g₁) (G₂ : Conjoint g₂)
    {m : (⟨a⟩ : LooseBicat D) ⟶ ⟨b⟩} {m' : (⟨b⟩ : LooseBicat D) ⟶ ⟨a⟩} (adjM : m ⊣ m')
    {n : (⟨c⟩ : LooseBicat D) ⟶ ⟨d⟩} {n' : (⟨d⟩ : LooseBicat D) ⟶ ⟨c⟩} (adjN : n ⊣ n')
    {p : (⟨e⟩ : LooseBicat D) ⟶ ⟨f'⟩} {p' : (⟨f'⟩ : LooseBicat D) ⟶ ⟨e⟩} (adjP : p ⊣ p')
    (α : Cell m n f₁ g₁) (β : Cell n p f₂ g₂) :
    framedMateEquiv (F₁.comp F₂) (G₁.comp G₂) adjM adjP (vcomp α β rfl rfl) =
      CategoryTheory.Bicategory.rightAdjointSquare.vcomp
        (a := (⟨e⟩ : LooseBicat D)) (b := ⟨f'⟩) (c := ⟨c⟩) (d := ⟨d⟩) (e := ⟨a⟩) (f := ⟨b⟩)
        (r₁ := p') (g₁ := F₂.loose) (h₁ := G₂.loose) (r₂ := n')
        (g₂ := F₁.loose) (h₂ := G₁.loose) (r₃ := m')
        (framedMateEquiv F₂ G₂ adjN adjP β) (framedMateEquiv F₁ G₁ adjM adjN α) := by
  rw [framedMateEquiv_apply, slideEquiv_vcomp]
  exact CategoryTheory.Bicategory.mateEquiv_vcomp adjP adjN adjM _ _

/-- `Conjoint.framedMateEquiv` sends loose horizontal composition of cells to horizontal composition
of right-adjoint squares between the composed adjunctions. -/
theorem framedMateEquiv_hcomp {a b c a' b' c' : D}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (F : Conjoint f) (G : Conjoint g) (H : Conjoint h)
    {m₁ : (⟨a⟩ : LooseBicat D) ⟶ ⟨b⟩} {m₁' : (⟨b⟩ : LooseBicat D) ⟶ ⟨a⟩} (adjM₁ : m₁ ⊣ m₁')
    {m₂ : (⟨b⟩ : LooseBicat D) ⟶ ⟨c⟩} {m₂' : (⟨c⟩ : LooseBicat D) ⟶ ⟨b⟩} (adjM₂ : m₂ ⊣ m₂')
    {n₁ : (⟨a'⟩ : LooseBicat D) ⟶ ⟨b'⟩} {n₁' : (⟨b'⟩ : LooseBicat D) ⟶ ⟨a'⟩} (adjN₁ : n₁ ⊣ n₁')
    {n₂ : (⟨b'⟩ : LooseBicat D) ⟶ ⟨c'⟩} {n₂' : (⟨c'⟩ : LooseBicat D) ⟶ ⟨b'⟩} (adjN₂ : n₂ ⊣ n₂')
    (α : Cell m₁ n₁ f g) (β : Cell m₂ n₂ g h) :
    framedMateEquiv F H (adjM₁.comp adjM₂) (adjN₁.comp adjN₂) (hcomp α β) =
      CategoryTheory.Bicategory.rightAdjointSquare.hcomp
        (a := (⟨a'⟩ : LooseBicat D)) (b := ⟨b'⟩) (c := ⟨c'⟩)
        (d := ⟨a⟩) (e := ⟨b⟩) (f := ⟨c⟩)
        (r₁ := n₁') (g := F.loose) (h := G.loose) (r₂ := m₁')
        (r₃ := n₂') (k := H.loose) (r₄ := m₂')
        (framedMateEquiv F G adjM₁ adjN₁ α) (framedMateEquiv G H adjM₂ adjN₂ β) := by
  rw [framedMateEquiv_apply]
  change (CategoryTheory.Bicategory.mateEquiv (adjN₁.comp adjN₂) (adjM₁.comp adjM₂))
      (slideEquiv F H (m₁ ⊙ m₂) (n₁ ⊙ n₂) (hcomp α β)) = _
  rw [slideEquiv_hcomp]
  exact CategoryTheory.Bicategory.mateEquiv_hcomp adjN₁ adjM₁ adjN₂ adjM₂ _ _

/-- For identity tight frames, `Conjoint.framedMateEquiv` reduces to `Bicategory.conjugateEquiv`
up to unitors. -/
theorem framedMateEquiv_id {a b : D}
    {m : (⟨a⟩ : LooseBicat D) ⟶ ⟨b⟩} {m' : (⟨b⟩ : LooseBicat D) ⟶ ⟨a⟩} (adjM : m ⊣ m')
    {n : (⟨a⟩ : LooseBicat D) ⟶ ⟨b⟩} {n' : (⟨b⟩ : LooseBicat D) ⟶ ⟨a⟩} (adjN : n ⊣ n')
    (α : Globular m n) :
    framedMateEquiv (Conjoint.id a) (Conjoint.id b) adjM adjN α =
      Globular.comp (rightUnitor n')
        (Globular.comp (CategoryTheory.Bicategory.conjugateEquiv adjN adjM α)
          (leftUnitorInv m')) := by
  rw [framedMateEquiv_apply, slideEquiv_globular]
  have h :
      (CategoryTheory.Bicategory.rightUnitor n').hom ≫
        (CategoryTheory.Bicategory.conjugateEquiv adjN adjM
          (α : (m : (⟨a⟩ : LooseBicat D) ⟶ ⟨b⟩) ⟶ n) ≫
        (CategoryTheory.Bicategory.leftUnitor m').inv) =
      CategoryTheory.Bicategory.mateEquiv adjN adjM
        ((CategoryTheory.Bicategory.leftUnitor m).hom ≫
          (α : (m : (⟨a⟩ : LooseBicat D) ⟶ ⟨b⟩) ⟶ n) ≫
          (CategoryTheory.Bicategory.rightUnitor n).inv) := by
    rw [CategoryTheory.Bicategory.conjugateEquiv_apply]
    bicategory
  simp only [LooseBicat.rightUnitor_hom, LooseBicat.rightUnitor_inv, LooseBicat.leftUnitor_hom,
    LooseBicat.leftUnitor_inv, LooseBicat.comp₂_def] at h
  exact h.symm

/-- For an identity cell across identity conjoints, `Conjoint.framedMateEquiv` is the composite of
unitors on `m'`. -/
theorem framedMateEquiv_cellId {a b : D}
    {m : (⟨a⟩ : LooseBicat D) ⟶ ⟨b⟩} {m' : (⟨b⟩ : LooseBicat D) ⟶ ⟨a⟩} (adjM : m ⊣ m') :
    framedMateEquiv (Conjoint.id a) (Conjoint.id b) adjM adjM (cellId m) =
      Globular.comp (rightUnitor m') (leftUnitorInv m') := by
  have hid :
      CategoryTheory.Bicategory.conjugateEquiv adjM adjM
          (cellId m : (m : (⟨a⟩ : LooseBicat D) ⟶ ⟨b⟩) ⟶ m) =
        Globular.id m' := by
    rw [← LooseBicat.hom_id_def, CategoryTheory.Bicategory.conjugateEquiv_id, LooseBicat.id₂_def]
  rw [framedMateEquiv_id, hid, Globular.id_comp]

end FramedMate

end Conjoint

end TauCeti
