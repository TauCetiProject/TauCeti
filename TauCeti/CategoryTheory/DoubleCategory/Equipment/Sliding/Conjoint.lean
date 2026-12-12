/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Sliding.Mate

/-!
# Pasting conjoint slides

Sliding a framed cell along two conjoints gives a square in the loose bicategory with the
conjoints pointing against the tight frames. Tight pasting becomes horizontal pasting of these
squares, with the composite conjoints in contravariant order. Loose pasting becomes vertical
pasting. The tight-pasting law is given both for composite conjoints and for independently
chosen conjoints of the composite frames, inserting their canonical comparison isomorphisms.

The proofs use the companion pasting laws in the loose opposite, so the two pasting calculi
share the same coherence argument.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738, Proposition 5.5 and Appendix C (arXiv numbering).
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct CategoryTheory.Bicategory

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- Sliding a tight composite along composite conjoints is horizontal pasting of squares
between the contravariantly composed loose arrows. -/
theorem slideConjointEquiv_vcomp_comp {a b c d e e' : D}
    {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'}
    (F : Conjoint f) (F' : Conjoint f') (G : Conjoint g) (G' : Conjoint g')
    (α : Cell m n f g) (β : Cell n p f' g') :
    let a₀ : LooseBicat D := ⟨a⟩; let b₀ : LooseBicat D := ⟨b⟩
    let c₀ : LooseBicat D := ⟨c⟩; let d₀ : LooseBicat D := ⟨d⟩
    let e₀ : LooseBicat D := ⟨e⟩; let e₀' : LooseBicat D := ⟨e'⟩
    let m₁ : a₀ ⟶ b₀ := m; let n₁ : c₀ ⟶ d₀ := n; let p₁ : e₀ ⟶ e₀' := p
    let fl : c₀ ⟶ a₀ := F.loose; let fl' : e₀ ⟶ c₀ := F'.loose
    let gl : d₀ ⟶ b₀ := G.loose; let gl' : e₀' ⟶ d₀ := G'.loose
    slideConjointEquiv (F.comp F') (G.comp G') (vcomp α β rfl rfl) =
      Bicategory.rightAdjointSquare.hcomp (B := LooseBicat D)
        (slideConjointEquiv F G α : fl ≫ m₁ ⟶ n₁ ≫ gl)
        (slideConjointEquiv F' G' β : fl' ≫ n₁ ⟶ p₁ ≫ gl') := by
  intro a₀ b₀ c₀ d₀ e₀ e₀' m₁ n₁ p₁ _ _ _ _
  -- Fix the codomain before dualizing: the raw unlop projection retains opposite frame indices.
  have hs := congrArg
    (fun z ↦ (LooseOp.Cell.unlop z :
      Globular ((F.comp F').loose ⊙ m) (p ⊙ (G.comp G').loose)))
    (slideCompanionEquiv_vcomp_comp
      ((Companion.looseOpEquivConjoint g).symm G)
      ((Companion.looseOpEquivConjoint g').symm G')
      ((Companion.looseOpEquivConjoint f).symm F)
      ((Companion.looseOpEquivConjoint f').symm F')
      (LooseOp.Cell.lop α) (LooseOp.Cell.lop β))
  -- Expand the bicategory projections to globular pasting before unwrapping the loose opposite.
  simp only [Bicategory.leftAdjointSquare.hcomp, LooseBicat.hom_comp_def,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def, LooseBicat.associator_hom,
    LooseBicat.associator_inv, Globular.whiskerLeft_def, Globular.whiskerRight_def,
    LooseOp.unlop_vcomp, LooseOp.unlop_hcomp, LooseOp.unlop_cellId,
    LooseOp.unlop_associator, LooseOp.unlop_associatorInv,
    ← slideConjointEquiv_eq_unlop_slideCompanionEquiv] at hs
  -- Composite binding cells are definitionally dual; `erw` also normalizes the wrapped frames.
  erw [← slideConjointEquiv_eq_unlop_slideCompanionEquiv
    (F.comp F') (G.comp G') (vcomp α β rfl rfl)] at hs
  -- Reduce the inverse equivalence's wrapped loose-arrow projection in dependent cell types.
  dsimp only [Companion.looseOpEquivConjoint, Equiv.symm, Equiv.coe_fn_mk,
    LooseOp.lopLoose] at hs
  simpa only [Conjoint.comp_loose, Bicategory.rightAdjointSquare.hcomp, LooseBicat.hom_comp_def,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def, LooseBicat.associator_hom,
    LooseBicat.associator_inv, Globular.whiskerLeft_def, Globular.whiskerRight_def] using hs

/-- Sliding a tight composite along arbitrary conjoints inserts their canonical comparison
isomorphisms on the left and right boundaries. -/
theorem slideConjointEquiv_vcomp {a b c d e e' : D}
    {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'}
    (F : Conjoint f) (F' : Conjoint f') (F'' : Conjoint (f ≫ f'))
    (G : Conjoint g) (G' : Conjoint g') (G'' : Conjoint (g ≫ g'))
    (α : Cell m n f g) (β : Cell n p f' g') :
    let a₀ : LooseBicat D := ⟨a⟩; let b₀ : LooseBicat D := ⟨b⟩
    let c₀ : LooseBicat D := ⟨c⟩; let d₀ : LooseBicat D := ⟨d⟩
    let e₀ : LooseBicat D := ⟨e⟩; let e₀' : LooseBicat D := ⟨e'⟩
    let m₁ : a₀ ⟶ b₀ := m; let n₁ : c₀ ⟶ d₀ := n; let p₁ : e₀ ⟶ e₀' := p
    let fl : c₀ ⟶ a₀ := F.loose; let fl' : e₀ ⟶ c₀ := F'.loose
    let fl'' : e₀ ⟶ a₀ := F''.loose
    let gl : d₀ ⟶ b₀ := G.loose; let gl' : e₀' ⟶ d₀ := G'.loose
    let gl'' : e₀' ⟶ b₀ := G''.loose
    (slideConjointEquiv F'' G'' (vcomp α β rfl rfl) : fl'' ≫ m₁ ⟶ p₁ ≫ gl'') =
      ((Conjoint.compIso F'' F F').hom : fl'' ⟶ fl' ≫ fl) ▷ m₁ ≫
        Bicategory.rightAdjointSquare.hcomp (B := LooseBicat D)
          (slideConjointEquiv F G α : fl ≫ m₁ ⟶ n₁ ≫ gl)
          (slideConjointEquiv F' G' β : fl' ≫ n₁ ⟶ p₁ ≫ gl') ≫
        p₁ ◁ ((Conjoint.compIso G'' G G').inv : gl' ≫ gl ⟶ gl'') := by
  intro a₀ b₀ c₀ d₀ e₀ e₀' m₁ n₁ p₁ fl fl' fl'' gl gl' gl''
  rw [slideConjointEquiv_congr (F.comp F') F'' (G.comp G') G'' (vcomp α β rfl rfl),
    slideConjointEquiv_vcomp_comp]
  -- Normalize hom-category projections before identifying the comparison whiskers.
  dsimp only [Quiver.Hom, CategoryStruct.comp, Bicategory.homCategory, LooseHom.category,
    a₀, b₀, c₀, d₀, e₀, e₀', m₁, n₁, p₁, fl, fl', fl'', gl, gl', gl'']
  simp only [Conjoint.comp_loose, Conjoint.compIso_hom, Conjoint.compIso_inv,
    Conjoint.uniqueUpToIso_inv, LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.comp_def]

/-- Sliding a loose composite along conjoints is vertical pasting of the resulting squares. -/
theorem slideConjointEquiv_hcomp {a b c a' b' c' : D}
    {m : Loose a b} {m' : Loose b c} {n : Loose a' b'} {n' : Loose b' c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (F : Conjoint f) (G : Conjoint g) (H : Conjoint h)
    (α : Cell m n f g) (β : Cell m' n' g h) :
    let a₀ : LooseBicat D := ⟨a⟩; let b₀ : LooseBicat D := ⟨b⟩; let c₀ : LooseBicat D := ⟨c⟩
    let a₀' : LooseBicat D := ⟨a'⟩; let b₀' : LooseBicat D := ⟨b'⟩; let c₀' : LooseBicat D := ⟨c'⟩
    let m₁ : a₀ ⟶ b₀ := m; let m₁' : b₀ ⟶ c₀ := m'
    let n₁ : a₀' ⟶ b₀' := n; let n₁' : b₀' ⟶ c₀' := n'
    let fl : a₀' ⟶ a₀ := F.loose; let gl : b₀' ⟶ b₀ := G.loose; let hl : c₀' ⟶ c₀ := H.loose
    slideConjointEquiv F H (hcomp α β) =
      Bicategory.rightAdjointSquare.vcomp (B := LooseBicat D)
        (slideConjointEquiv F G α : fl ≫ m₁ ⟶ n₁ ≫ gl)
        (slideConjointEquiv G H β : gl ≫ m₁' ⟶ n₁' ≫ hl) := by
  intro a₀ b₀ c₀ a₀' b₀' c₀' m₁ m₁' n₁ n₁' _ _ _
  have hs := congrArg
    (fun z ↦ (LooseOp.Cell.unlop z : Globular (F.loose ⊙ (m ⊙ m')) ((n ⊙ n') ⊙ H.loose)))
    (slideCompanionEquiv_hcomp
      ((Companion.looseOpEquivConjoint h).symm H)
      ((Companion.looseOpEquivConjoint g).symm G)
      ((Companion.looseOpEquivConjoint f).symm F)
      (LooseOp.Cell.lop β) (LooseOp.Cell.lop α))
  -- Loose duality reverses the order of the two cells and of each loose composite.
  simp only [Bicategory.leftAdjointSquare.vcomp, LooseBicat.hom_comp_def,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def, LooseBicat.associator_hom,
    LooseBicat.associator_inv, Globular.whiskerLeft_def, Globular.whiskerRight_def,
    LooseOp.unlop_vcomp, LooseOp.unlop_hcomp, LooseOp.unlop_cellId,
    LooseOp.unlop_associator, LooseOp.unlop_associatorInv,
    ← slideConjointEquiv_eq_unlop_slideCompanionEquiv] at hs
  -- Normalize the reversed horizontal composite before applying the sliding correspondence.
  erw [← slideConjointEquiv_eq_unlop_slideCompanionEquiv F H (hcomp α β)] at hs
  -- Reduce the inverse equivalence's wrapped loose-arrow projection in dependent cell types.
  dsimp only [Companion.looseOpEquivConjoint, Equiv.symm, Equiv.coe_fn_mk,
    LooseOp.lopLoose] at hs
  simpa only [Bicategory.rightAdjointSquare.vcomp, LooseBicat.hom_comp_def,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def, LooseBicat.associator_hom,
    LooseBicat.associator_inv, Globular.whiskerLeft_def, Globular.whiskerRight_def] using hs

end TauCeti
