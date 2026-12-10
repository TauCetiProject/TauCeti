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
    Cell m n f g ≃ Globular (F.loose ⊙ m) (n ⊙ G.loose) :=
  (LooseOp.cellEquivLop m n f g).trans
    ((Companion.slideEquiv ((Companion.looseOpEquivConjoint g).symm G)
      ((Companion.looseOpEquivConjoint f).symm F) (LooseOp.lopLoose m) (LooseOp.lopLoose n)).trans
      (LooseOp.cellEquivLop (F.loose ⊙ m) (n ⊙ G.loose) (𝟙 c) (𝟙 b)).symm)

private theorem slideEquiv_def_unlop {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Conjoint g)
    (m : Loose (LooseOp.lop b) (LooseOp.lop a))
    (n : Loose (LooseOp.lop d) (LooseOp.lop c))
    (α : Cell m n (LooseOp.lopHom g) (LooseOp.lopHom f)) :
    (Companion.slideEquiv ((Companion.looseOpEquivConjoint g).symm G)
      ((Companion.looseOpEquivConjoint f).symm F) m n α).unlop =
      slideEquiv F G m.unlop n.unlop α.unlop := by
  have htransport : ∀ {m' : Loose a b} {n' : Loose c d}
      {m₀ : Loose (LooseOp.lop b) (LooseOp.lop a)}
      {n₀ : Loose (LooseOp.lop d) (LooseOp.lop c)},
      LooseOp.lopLoose m' = m₀ → LooseOp.lopLoose n' = n₀ →
      ∀ (α' : Cell m' n' f g) (α₀ : Cell m₀ n₀ (LooseOp.lopHom g) (LooseOp.lopHom f)),
      HEq (LooseOp.lopCell α') α₀ →
      HEq (Companion.slideEquiv ((Companion.looseOpEquivConjoint g).symm G)
        ((Companion.looseOpEquivConjoint f).symm F) m₀ n₀ α₀).unlop
        (slideEquiv F G m' n' α') := by
    rintro m' n' _ _ rfl rfl α' α₀ hα
    cases eq_of_heq hα
    refine heq_of_eq ?_
    let e₁ := LooseOp.cellEquivLop m' n' f g
    let e₂ := Companion.slideEquiv ((Companion.looseOpEquivConjoint g).symm G)
      ((Companion.looseOpEquivConjoint f).symm F) (LooseOp.lopLoose m') (LooseOp.lopLoose n')
    let e₃ := (LooseOp.cellEquivLop (F.loose ⊙ m') (n' ⊙ G.loose) (𝟙 c) (𝟙 b)).symm
    have h1 : slideEquiv F G m' n' α' = (e₂.trans e₃) (e₁ α') :=
      Equiv.trans_apply e₁ (e₂.trans e₃) α'
    have h2 : (e₂.trans e₃) (LooseOp.lopCell α') = e₃ (e₂ (LooseOp.lopCell α')) :=
      Equiv.trans_apply e₂ e₃ (LooseOp.lopCell α')
    have h3 : e₃ (e₂ (LooseOp.lopCell α')) = (e₂ (LooseOp.lopCell α')).unlop :=
      LooseOp.cellEquivLop_symm_apply _
    exact (h1.trans (congrArg (e₂.trans e₃) (LooseOp.cellEquivLop_apply α')) |>.trans
      (h2.trans h3)).symm
  exact eq_of_heq (htransport (LooseOp.lopLoose_unlop m) (LooseOp.lopLoose_unlop n) α.unlop α
    (heq_of_eq (LooseOp.lopCell_unlop α)))

private theorem slideEquiv_symm_def_unlop {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Conjoint g)
    (m : Loose (LooseOp.lop b) (LooseOp.lop a))
    (n : Loose (LooseOp.lop d) (LooseOp.lop c))
    (φ : Globular (m ⊙ ((Companion.looseOpEquivConjoint f).symm F).loose)
      (((Companion.looseOpEquivConjoint g).symm G).loose ⊙ n)) :
    ((Companion.slideEquiv ((Companion.looseOpEquivConjoint g).symm G)
      ((Companion.looseOpEquivConjoint f).symm F) m n).symm φ).unlop =
      (slideEquiv F G m.unlop n.unlop).symm φ.unlop := by
  have htransport : ∀ {m' : Loose a b} {n' : Loose c d}
      {m₀ : Loose (LooseOp.lop b) (LooseOp.lop a)}
      {n₀ : Loose (LooseOp.lop d) (LooseOp.lop c)},
      LooseOp.lopLoose m' = m₀ → LooseOp.lopLoose n' = n₀ →
      ∀ (φ' : Globular (F.loose ⊙ m') (n' ⊙ G.loose))
        (φ₀ : Globular (m₀ ⊙ ((Companion.looseOpEquivConjoint f).symm F).loose)
          (((Companion.looseOpEquivConjoint g).symm G).loose ⊙ n₀)),
      HEq (LooseOp.lopCell φ') φ₀ →
      HEq ((Companion.slideEquiv ((Companion.looseOpEquivConjoint g).symm G)
        ((Companion.looseOpEquivConjoint f).symm F) m₀ n₀).symm φ₀).unlop
        ((slideEquiv F G m' n').symm φ') := by
    rintro m' n' _ _ rfl rfl φ' φ₀ hφ
    cases eq_of_heq hφ
    refine heq_of_eq ?_
    let e₁ := LooseOp.cellEquivLop m' n' f g
    let e₂ := Companion.slideEquiv ((Companion.looseOpEquivConjoint g).symm G)
      ((Companion.looseOpEquivConjoint f).symm F) (LooseOp.lopLoose m') (LooseOp.lopLoose n')
    let e₃ := (LooseOp.cellEquivLop (F.loose ⊙ m') (n' ⊙ G.loose) (𝟙 c) (𝟙 b)).symm
    have h1 : (slideEquiv F G m' n').symm φ' = e₁.symm ((e₂.trans e₃).symm φ') :=
      Equiv.symm_trans_apply e₁ (e₂.trans e₃) φ'
    have h2 : (e₂.trans e₃).symm φ' = e₂.symm (e₃.symm φ') :=
      Equiv.symm_trans_apply e₂ e₃ φ'
    have h3 : e₃.symm φ' = LooseOp.lopCell φ' :=
      (congrFun (congrArg DFunLike.coe (Equiv.symm_symm
        (LooseOp.cellEquivLop (F.loose ⊙ m') (n' ⊙ G.loose) (𝟙 c) (𝟙 b)))) φ').trans
        (LooseOp.cellEquivLop_apply φ')
    have h4 : e₁.symm (e₂.symm (LooseOp.lopCell φ')) = (e₂.symm (LooseOp.lopCell φ')).unlop :=
      LooseOp.cellEquivLop_symm_apply _
    exact (h1.trans ((congrArg e₁.symm (h2.trans (congrArg e₂.symm h3))).trans h4)).symm
  exact eq_of_heq (htransport (LooseOp.lopLoose_unlop m) (LooseOp.lopLoose_unlop n) φ.unlop φ
    (heq_of_eq (LooseOp.lopCell_unlop φ)))

private theorem companion_slideEquiv_congr {a b c d : LooseOp D} {f : a ⟶ c} {g : b ⟶ d}
    {F₁ F₂ : Companion f} {G₁ G₂ : Companion g}
    (hF : F₁ = F₂) (hG : G₁ = G₂) {m : Loose a b} {n : Loose c d} (α : Cell m n f g) :
    HEq (Companion.slideEquiv F₁ G₁ m n α).unlop (Companion.slideEquiv F₂ G₂ m n α).unlop := by
  subst hF hG; rfl

theorem slideEquiv_apply {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Conjoint g) (m : Loose a b) (n : Loose c d) (α : Cell m n f g) :
    slideEquiv F G m n α =
      vcomp
        (vcomp (rightUnitorInv (F.loose ⊙ m)) (hcomp (hcomp F.counit α) G.unit)
          (Category.id_comp (𝟙 c)) (Category.id_comp (𝟙 b)))
        (hcomp (leftUnitor n) (cellId G.loose))
        (Category.id_comp (𝟙 c)) (Category.id_comp (𝟙 b)) := by
  have h := congrArg LooseOp.Cell.unlop
    (Companion.slideEquiv_apply ((Companion.looseOpEquivConjoint g).symm G)
      ((Companion.looseOpEquivConjoint f).symm F) (LooseOp.lopLoose m) (LooseOp.lopLoose n)
      (LooseOp.Cell.lop α))
  simp only [slideEquiv_def_unlop, LooseOp.unlop_vcomp, LooseOp.unlop_hcomp,
    LooseOp.unlop_leftUnitorInv, LooseOp.unlop_rightUnitor, LooseOp.unlop_cellId,
    Companion.looseOpEquivConjoint_symm_unit, Companion.looseOpEquivConjoint_symm_counit] at h
  exact h

theorem slideEquiv_symm_apply {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Conjoint g) (m : Loose a b) (n : Loose c d)
    (φ : Globular (F.loose ⊙ m) (n ⊙ G.loose)) :
    (slideEquiv F G m n).symm φ =
      vcomp
        (vcomp
          (vcomp (leftUnitorInv m) (hcomp F.unit (cellId m))
            (Category.id_comp f) (Category.id_comp (𝟙 b)))
          φ (Category.comp_id f) (Category.comp_id (𝟙 b)))
        (vcomp (hcomp (cellId n) G.counit) (rightUnitor n)
          (Category.comp_id (𝟙 c)) (Category.comp_id g))
        (Category.comp_id f) (Category.id_comp g) := by
  have h := congrArg LooseOp.Cell.unlop
    (Companion.slideEquiv_symm_apply ((Companion.looseOpEquivConjoint g).symm G)
      ((Companion.looseOpEquivConjoint f).symm F) (LooseOp.lopLoose m) (LooseOp.lopLoose n)
      (LooseOp.Cell.lop φ))
  simp only [slideEquiv_symm_def_unlop, Companion.bendTop_def, Companion.bendBot_def,
    LooseOp.unlop_vcomp, LooseOp.unlop_hcomp, LooseOp.unlop_rightUnitorInv,
    LooseOp.unlop_leftUnitor, LooseOp.unlop_cellId,
    Companion.looseOpEquivConjoint_symm_unit, Companion.looseOpEquivConjoint_symm_counit] at h
  exact h

/-- Naturality of `(Conjoint.slideEquiv F G m n).symm` under precomposition
with a globular cell. -/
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

/-- Naturality of `(Conjoint.slideEquiv F G m n).symm` under postcomposition
with a globular cell. -/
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
  simp only [slideEquiv_def_unlop, ← Companion.looseOpEquivConjoint_symm_uniqueUpToIso_hom,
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
  have h' := eq_of_heq
    ((companion_slideEquiv_congr (Companion.looseOpEquivConjoint_symm_id b)
      (Companion.looseOpEquivConjoint_symm_id a) (LooseOp.Cell.lop α)).trans (heq_of_eq h))
  rw [slideEquiv_def_unlop] at h'
  exact h'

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
  have h' := eq_of_heq ((companion_slideEquiv_congr (Companion.looseOpEquivConjoint_symm_comp G₁ G₂)
      (Companion.looseOpEquivConjoint_symm_comp F₁ F₂)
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

/-- Inverse conjoint sliding sends a vertical pasting of arbitrary left-adjoint squares to
tight vertical composition of the corresponding framed cells. The second square comes first
in Mathlib's pasting order. -/
theorem slideEquiv_symm_vcomp {a b c d e f' : D}
    {f₁ : a ⟶ c} {f₂ : c ⟶ e} {g₁ : b ⟶ d} {g₂ : d ⟶ f'}
    (F₁ : Conjoint f₁) (F₂ : Conjoint f₂) (G₁ : Conjoint g₁) (G₂ : Conjoint g₂)
    {m : Loose a b} {n : Loose c d} {p : Loose e f'}
    (φ₁ : Globular (F₁.loose ⊙ m) (n ⊙ G₁.loose))
    (φ₂ : Globular (F₂.loose ⊙ n) (p ⊙ G₂.loose)) :
    (slideEquiv (F₁.comp F₂) (G₁.comp G₂) m p).symm
        (CategoryTheory.Bicategory.leftAdjointSquare.vcomp
          (a := (⟨e⟩ : LooseBicat D)) (b := ⟨f'⟩) (c := ⟨c⟩) (d := ⟨d⟩) (e := ⟨a⟩) (f := ⟨b⟩)
          (g₁ := F₂.loose) (g₂ := F₁.loose) (h₁ := G₂.loose) (h₂ := G₁.loose)
          (l₁ := p) (l₂ := n) (l₃ := m) φ₂ φ₁) =
      vcomp ((slideEquiv F₁ G₁ m n).symm φ₁) ((slideEquiv F₂ G₂ n p).symm φ₂) rfl rfl := by
  have h := slideEquiv_vcomp F₁ F₂ G₁ G₂
    ((slideEquiv F₁ G₁ m n).symm φ₁) ((slideEquiv F₂ G₂ n p).symm φ₂)
  simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] using
    (congrArg (slideEquiv (F₁.comp F₂) (G₁.comp G₂) m p).symm h).symm

/-- Inverse conjoint sliding sends a horizontal pasting of arbitrary left-adjoint squares to
loose horizontal composition of the corresponding framed cells. -/
theorem slideEquiv_symm_hcomp {a b c a' b' c' : D}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (F : Conjoint f) (G : Conjoint g) (H : Conjoint h)
    {m₁ : Loose a b} {m₂ : Loose b c} {n₁ : Loose a' b'} {n₂ : Loose b' c'}
    (φ₁ : Globular (F.loose ⊙ m₁) (n₁ ⊙ G.loose))
    (φ₂ : Globular (G.loose ⊙ m₂) (n₂ ⊙ H.loose)) :
    (slideEquiv F H (m₁ ⊙ m₂) (n₁ ⊙ n₂)).symm
        (CategoryTheory.Bicategory.leftAdjointSquare.hcomp
          (a := (⟨a'⟩ : LooseBicat D)) (b := ⟨b'⟩) (c := ⟨c'⟩)
          (d := ⟨a⟩) (e := ⟨b⟩) (f := ⟨c⟩)
          (g := F.loose) (h := G.loose) (k := H.loose)
          (l₁ := n₁) (l₂ := m₁) (l₃ := n₂) (l₄ := m₂) φ₁ φ₂) =
      hcomp ((slideEquiv F G m₁ n₁).symm φ₁) ((slideEquiv G H m₂ n₂).symm φ₂) := by
  have h := slideEquiv_hcomp F G H
    ((slideEquiv F G m₁ n₁).symm φ₁) ((slideEquiv G H m₂ n₂).symm φ₂)
  simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] using
    (congrArg (slideEquiv F H (m₁ ⊙ m₂) (n₁ ⊙ n₂)).symm h).symm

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
  -- Rewriting composition also changes the dependent adjunction types, so only retype the
  -- sliding input from bicategory composition to loose composition here.
  change (CategoryTheory.Bicategory.mateEquiv (adjN₁.comp adjN₂) (adjM₁.comp adjM₂))
      (slideEquiv F H (m₁ ⊙ m₂) (n₁ ⊙ n₂) (hcomp α β)) = _
  rw [slideEquiv_hcomp]
  exact CategoryTheory.Bicategory.mateEquiv_hcomp adjN₁ adjM₁ adjN₂ adjM₂ _ _

/-- For identity tight frames, `Conjoint.framedMateEquiv` reduces to `Bicategory.conjugateEquiv`
up to unitors. -/
theorem framedMateEquiv_globular {a b : D}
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
  rw [framedMateEquiv_globular, hid, Globular.id_comp]

end FramedMate

end Conjoint

end TauCeti
