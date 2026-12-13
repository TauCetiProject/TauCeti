/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Basic

/-!
# Sliding bijections for companions and conjoints

Given tight arrows `f : a ⟶ c` and `g : b ⟶ d` equipped with companions or conjoints in a pseudo
double category `D`, cells `Cell m n f g` correspond bijectively to globular cells obtained by
sliding `f` and `g` to the top or bottom via their companions and conjoints:

* `TauCeti.slideCompanionEquiv`:
  `Cell m n f g ≃ Globular (m ⊙ G.loose) (F.loose ⊙ n)` for companions `F : Companion f` and
  `G : Companion g`.
* `TauCeti.slideRestrictionEquiv`:
  `Cell m n f g ≃ Globular m ((F.loose ⊙ n) ⊙ G'.loose)` for `F : Companion f` and
  `G' : Conjoint g`.
* `TauCeti.slideExtensionEquiv`:
  `Cell m n f g ≃ Globular ((F'.loose ⊙ m) ⊙ G.loose) n` for `F' : Conjoint f` and
  `G : Companion g`.
* `TauCeti.slideConjointEquiv`:
  `Cell m n f g ≃ Globular (F'.loose ⊙ m) (n ⊙ G'.loose)` for conjoints `F' : Conjoint f` and
  `G' : Conjoint g`.

All four bijections are natural in `m` and `n` with respect to globular cells. On the canonical
identity companions and conjoints they recover the original globular cell up to unitors.
On arbitrary identity companions, `TauCeti.slideCompanionEquiv_globular` inserts the canonical
comparisons `Companion.idIso`.
On `unitCell f`, the two-companion and two-conjoint slides give the canonical comparison
`uniqueUpToIso` between the chosen companions (resp. conjoints), framed by unitors;
the mixed slides give the adjunction unit and counit up to unitors, as proved in
`TauCeti.CategoryTheory.DoubleCategory.Equipment.Sliding.Mate`.
They respect `Companion.uniqueUpToIso`, `Conjoint.uniqueUpToIso`, and frame `cast`.
Their adjunction/mate interrelations and the framed mate correspondence live in that mate module.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Proposition 5.5 and Appendix C.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory Opposite PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

section

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-! ### Sliding with two companions -/

section SlideCompanion

/-- Slide a cell `Cell m n f g` along companions `F` of `f` and `G` of `g` to a globular cell
`m ⊙ G.loose ⟶ F.loose ⊙ n`. -/
def slideCompanionEquiv {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F : Companion f) (G : Companion g) :
    Cell m n f g ≃ Globular (m ⊙ G.loose) (F.loose ⊙ n) :=
  ((Restriction.ofCompanionLeft F n).homEquiv m (𝟙 a) g
      (Category.id_comp f) (Category.comp_id g)).symm.trans
    ((Extension.ofCompanionRight m G).homEquiv (F.loose ⊙ n) (𝟙 a) (𝟙 d)
      (Category.id_comp (𝟙 a)) (Category.comp_id g)).symm

theorem slideCompanionEquiv_apply {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F : Companion f) (G : Companion g) (α : Cell m n f g) :
    slideCompanionEquiv F G α =
      (Extension.ofCompanionRight m G).desc
        ((Restriction.ofCompanionLeft F n).lift α (Category.id_comp f) (Category.comp_id g))
        (Category.id_comp (𝟙 a)) (Category.comp_id g) := by
  exact (Extension.homEquiv_symm_apply (Extension.ofCompanionRight m G) (F.loose ⊙ n)
      (𝟙 a) (𝟙 d) (Category.id_comp (𝟙 a)) (Category.comp_id g) _).trans
    (congrArg (fun z => (Extension.ofCompanionRight m G).desc z
        (Category.id_comp (𝟙 a)) (Category.comp_id g))
      (Restriction.homEquiv_symm_apply (Restriction.ofCompanionLeft F n) m (𝟙 a) g
        (Category.id_comp f) (Category.comp_id g) α))

theorem slideCompanionEquiv_symm_apply {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F : Companion f) (G : Companion g)
    (β : Globular (m ⊙ G.loose) (F.loose ⊙ n)) :
    (slideCompanionEquiv F G).symm β =
      vcomp
        (vcomp (Extension.ofCompanionRight m G).cell β
          (Category.id_comp (𝟙 a)) (Category.comp_id g))
        (Restriction.ofCompanionLeft F n).cell
        (Category.id_comp f) (Category.comp_id g) := by
  exact (Restriction.homEquiv_apply (Restriction.ofCompanionLeft F n) m (𝟙 a) g
      (Category.id_comp f) (Category.comp_id g) _).trans
    (congrArg (fun z => vcomp z (Restriction.ofCompanionLeft F n).cell
        (Category.id_comp f) (Category.comp_id g))
      (Extension.homEquiv_apply (Extension.ofCompanionRight m G) (F.loose ⊙ n) (𝟙 a) (𝟙 d)
        (Category.id_comp (𝟙 a)) (Category.comp_id g) β))

/-- A globular cell `β : Globular (m ⊙ G.loose) (F.loose ⊙ n)` corresponds under
`slideCompanionEquiv F G` to `α : Cell m n f g` iff composing `β` below with the left companion
restriction cell equals `hcomp α G.counit` followed by `rightUnitor n`. -/
theorem slideCompanionEquiv_eq_iff {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F : Companion f) (G : Companion g)
    (α : Cell m n f g) (β : Globular (m ⊙ G.loose) (F.loose ⊙ n)) :
    slideCompanionEquiv F G α = β ↔
      vcomp β (Restriction.ofCompanionLeft F n).cell
          (Category.id_comp f) (Category.id_comp (𝟙 d)) =
        vcomp (hcomp α G.counit) (rightUnitor n)
          (Category.comp_id f) (Category.comp_id (𝟙 d)) := by
  constructor
  · intro h
    subst h
    rw [slideCompanionEquiv_apply]
    have h := (Extension.ofCompanionRight m G).desc_vcomp
      ((Restriction.ofCompanionLeft F n).lift α (Category.id_comp f) (Category.comp_id g))
      (Restriction.ofCompanionLeft F n).cell
      (h := 𝟙 a) (k := 𝟙 d) (h'' := f) (k'' := 𝟙 d) (f'' := f) (g'' := g)
    rw [Restriction.lift_vcomp] at h
    exact h.trans (by
      rw [Extension.ofCompanionRight_desc, PseudoDoubleCategory.unitCell_id,
        PseudoDoubleCategory.vcomp_id])
  · intro h
    refine ((slideCompanionEquiv F G).eq_symm_apply).mp (Eq.symm ?_)
    rw [slideCompanionEquiv_symm_apply]
    refine (PseudoDoubleCategory.vcomp_assoc (Extension.ofCompanionRight m G).cell β
        (Restriction.ofCompanionLeft F n).cell (Category.id_comp (𝟙 a)) (Category.comp_id g)
        (Category.id_comp f) (Category.id_comp (𝟙 d)) (Category.id_comp f) (Category.comp_id g)
        (Category.id_comp f) (Category.comp_id g)).trans ?_
    exact (congrArg (vcomp (Extension.ofCompanionRight m G).cell ·
        (Category.id_comp f) (Category.comp_id g)) h).trans
      (Extension.ofCompanionRight_cell_vcomp_hcomp_counit G α)

-- Apply the pasting rules before simp expands their binding-cell arguments.
/-- The companion slide pasted with the left companion restriction cell gives
`hcomp α G.counit` followed by `rightUnitor n`. -/
@[simp↓]
theorem slideCompanionEquiv_vcomp_ofCompanionLeft_cell {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F : Companion f) (G : Companion g) (α : Cell m n f g) :
    vcomp (slideCompanionEquiv F G α) (Restriction.ofCompanionLeft F n).cell
        (Category.id_comp f) (Category.id_comp (𝟙 d)) =
      vcomp (hcomp α G.counit) (rightUnitor n) (Category.comp_id f) (Category.comp_id (𝟙 d)) :=
  (slideCompanionEquiv_eq_iff F G α _).mp rfl

/-- The right companion extension cell followed by the companion slide equals the
left companion restriction lift of the original cell. -/
@[simp↓]
theorem Extension.ofCompanionRight_cell_vcomp_slideCompanionEquiv {a b c d : D}
    {f : a ⟶ c} {g : b ⟶ d} {m : Loose a b} {n : Loose c d}
    (F : Companion f) (G : Companion g) (α : Cell m n f g) :
    vcomp (Extension.ofCompanionRight m G).cell (slideCompanionEquiv F G α)
        (Category.id_comp (𝟙 a)) (Category.comp_id g) =
      (Restriction.ofCompanionLeft F n).lift α (Category.id_comp f) (Category.comp_id g) :=
  (congrArg (vcomp (Extension.ofCompanionRight m G).cell · _ _)
    (slideCompanionEquiv_apply F G α)).trans
    ((Extension.ofCompanionRight m G).vcomp_desc _ _ _)

end SlideCompanion

/-! ### Sliding with companion on the left and conjoint on the right -/

section SlideRestriction

/-- Slide a cell `Cell m n f g` along a companion `F` of `f` and a conjoint `G'` of `g` to a
globular cell `m ⟶ (F.loose ⊙ n) ⊙ G'.loose`. -/
def slideRestrictionEquiv {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F : Companion f) (G' : Conjoint g) :
    Cell m n f g ≃ Globular m ((F.loose ⊙ n) ⊙ G'.loose) :=
  ((Restriction.ofCompanionConjoint F n G').homEquiv m (𝟙 a) (𝟙 b)
    (Category.id_comp f) (Category.id_comp g)).symm

theorem slideRestrictionEquiv_apply {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F : Companion f) (G' : Conjoint g) (α : Cell m n f g) :
    slideRestrictionEquiv F G' α =
      (Restriction.ofCompanionConjoint F n G').lift α
        (Category.id_comp f) (Category.id_comp g) := by
  exact Restriction.homEquiv_symm_apply (Restriction.ofCompanionConjoint F n G') m (𝟙 a) (𝟙 b)
    (Category.id_comp f) (Category.id_comp g) α

theorem slideRestrictionEquiv_symm_apply {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F : Companion f) (G' : Conjoint g)
    (β : Globular m ((F.loose ⊙ n) ⊙ G'.loose)) :
    (slideRestrictionEquiv F G').symm β =
      vcomp β (Restriction.ofCompanionConjoint F n G').cell
        (Category.id_comp f) (Category.id_comp g) :=
  Restriction.homEquiv_apply (Restriction.ofCompanionConjoint F n G') m (𝟙 a) (𝟙 b)
    (Category.id_comp f) (Category.id_comp g) β

/-- Recognize a restriction slide by composing the candidate globular cell before the
two-sided restriction cell: the composite must recover `α`. -/
theorem slideRestrictionEquiv_eq_iff {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F : Companion f) (G' : Conjoint g)
    (α : Cell m n f g) (β : Globular m ((F.loose ⊙ n) ⊙ G'.loose)) :
    slideRestrictionEquiv F G' α = β ↔
      vcomp β (Restriction.ofCompanionConjoint F n G').cell
        (Category.id_comp f) (Category.id_comp g) = α := by
  rw [← (slideRestrictionEquiv F G').eq_symm_apply, slideRestrictionEquiv_symm_apply, eq_comm]

/-- Pasting the restriction slide with the two-sided restriction cell recovers the
original cell. -/
@[simp↓]
theorem slideRestrictionEquiv_vcomp_ofCompanionConjoint_cell {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F : Companion f) (G' : Conjoint g) (α : Cell m n f g) :
    vcomp (slideRestrictionEquiv F G' α) (Restriction.ofCompanionConjoint F n G').cell
        (Category.id_comp f) (Category.id_comp g) = α := by
  rw [slideRestrictionEquiv_apply]
  exact (Restriction.ofCompanionConjoint F n G').lift_vcomp α _ _

end SlideRestriction

/-! ### Sliding with conjoint on the left and companion on the right -/

section SlideExtension

/-- Slide a cell `Cell m n f g` along a conjoint `F'` of `f` and a companion `G` of `g` to a
globular cell `(F'.loose ⊙ m) ⊙ G.loose ⟶ n`. -/
def slideExtensionEquiv {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F' : Conjoint f) (G : Companion g) :
    Cell m n f g ≃ Globular ((F'.loose ⊙ m) ⊙ G.loose) n :=
  ((Extension.ofConjointCompanion F' m G).homEquiv n (𝟙 c) (𝟙 d)
    (Category.comp_id f) (Category.comp_id g)).symm

theorem slideExtensionEquiv_apply {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F' : Conjoint f) (G : Companion g) (α : Cell m n f g) :
    slideExtensionEquiv F' G α =
      (Extension.ofConjointCompanion F' m G).desc α (Category.comp_id f) (Category.comp_id g) := by
  exact Extension.homEquiv_symm_apply (Extension.ofConjointCompanion F' m G) n (𝟙 c) (𝟙 d)
    (Category.comp_id f) (Category.comp_id g) α

theorem slideExtensionEquiv_symm_apply {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F' : Conjoint f) (G : Companion g)
    (β : Globular ((F'.loose ⊙ m) ⊙ G.loose) n) :
    (slideExtensionEquiv F' G).symm β =
      vcomp (Extension.ofConjointCompanion F' m G).cell β
        (Category.comp_id f) (Category.comp_id g) :=
  Extension.homEquiv_apply (Extension.ofConjointCompanion F' m G) n (𝟙 c) (𝟙 d)
    (Category.comp_id f) (Category.comp_id g) β

/-- Recognize an extension slide by composing the two-sided extension cell before the
candidate globular cell: the composite must recover `α`. -/
theorem slideExtensionEquiv_eq_iff {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F' : Conjoint f) (G : Companion g)
    (α : Cell m n f g) (β : Globular ((F'.loose ⊙ m) ⊙ G.loose) n) :
    slideExtensionEquiv F' G α = β ↔
      vcomp (Extension.ofConjointCompanion F' m G).cell β
        (Category.comp_id f) (Category.comp_id g) = α := by
  rw [← (slideExtensionEquiv F' G).eq_symm_apply, slideExtensionEquiv_symm_apply, eq_comm]

/-- The two-sided extension cell followed by the extension slide recovers the
original cell. -/
@[simp↓]
theorem Extension.ofConjointCompanion_cell_vcomp_slideExtensionEquiv {a b c d : D}
    {f : a ⟶ c} {g : b ⟶ d} {m : Loose a b} {n : Loose c d}
    (F' : Conjoint f) (G : Companion g) (α : Cell m n f g) :
    vcomp (Extension.ofConjointCompanion F' m G).cell (slideExtensionEquiv F' G α)
        (Category.comp_id f) (Category.comp_id g) = α :=
  (congrArg (vcomp (Extension.ofConjointCompanion F' m G).cell · _ _)
    (slideExtensionEquiv_apply F' G α)).trans
    ((Extension.ofConjointCompanion F' m G).vcomp_desc α _ _)

/-- Tight duality exchanges `slideExtensionEquiv` in `D` with `slideRestrictionEquiv` in `Dᵒᵖ`. -/
theorem slideExtensionEquiv_eq_unop_slideRestrictionEquiv {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F' : Conjoint f) (G : Companion g) (α : Cell m n f g) :
    slideExtensionEquiv F' G α =
      (slideRestrictionEquiv ((Companion.tightOpEquivConjoint f).symm F')
        ((Conjoint.tightOpEquivCompanion g).symm G) (TightOp.Cell.op α)).unop := by
  refine (slideExtensionEquiv_eq_iff F' G α _).mpr ?_
  exact congrArg TightOp.Cell.unop
    (slideRestrictionEquiv_vcomp_ofCompanionConjoint_cell
      ((Companion.tightOpEquivConjoint f).symm F')
      ((Conjoint.tightOpEquivCompanion g).symm G) (TightOp.Cell.op α))

end SlideExtension

/-! ### Sliding with two conjoints -/

section SlideConjoint

/-- Slide a cell `Cell m n f g` along conjoints `F'` of `f` and `G'` of `g` to a globular cell
`F'.loose ⊙ m ⟶ n ⊙ G'.loose`. -/
def slideConjointEquiv {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F' : Conjoint f) (G' : Conjoint g) :
    Cell m n f g ≃ Globular (F'.loose ⊙ m) (n ⊙ G'.loose) :=
  ((Restriction.ofConjointRight n G').homEquiv m f (𝟙 b)
      (Category.comp_id f) (Category.id_comp g)).symm.trans
    ((Extension.ofConjointLeft F' m).homEquiv (n ⊙ G'.loose) (𝟙 c) (𝟙 b)
      (Category.comp_id f) (Category.id_comp (𝟙 b))).symm

theorem slideConjointEquiv_apply {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F' : Conjoint f) (G' : Conjoint g) (α : Cell m n f g) :
    slideConjointEquiv F' G' α =
      (Extension.ofConjointLeft F' m).desc
        ((Restriction.ofConjointRight n G').lift α (Category.comp_id f) (Category.id_comp g))
        (Category.comp_id f) (Category.id_comp (𝟙 b)) := by
  exact (Extension.homEquiv_symm_apply (Extension.ofConjointLeft F' m) (n ⊙ G'.loose)
      (𝟙 c) (𝟙 b) (Category.comp_id f) (Category.id_comp (𝟙 b)) _).trans
    (congrArg (fun z => (Extension.ofConjointLeft F' m).desc z
        (Category.comp_id f) (Category.id_comp (𝟙 b)))
      (Restriction.homEquiv_symm_apply (Restriction.ofConjointRight n G') m f (𝟙 b)
        (Category.comp_id f) (Category.id_comp g) α))

theorem slideConjointEquiv_symm_apply {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F' : Conjoint f) (G' : Conjoint g)
    (β : Globular (F'.loose ⊙ m) (n ⊙ G'.loose)) :
    (slideConjointEquiv F' G').symm β =
      vcomp
        (vcomp (Extension.ofConjointLeft F' m).cell β
          (Category.comp_id f) (Category.id_comp (𝟙 b)))
        (Restriction.ofConjointRight n G').cell
        (Category.comp_id f) (Category.id_comp g) := by
  exact (Restriction.homEquiv_apply (Restriction.ofConjointRight n G') m f (𝟙 b)
      (Category.comp_id f) (Category.id_comp g) _).trans
    (congrArg (fun z => vcomp z (Restriction.ofConjointRight n G').cell
        (Category.comp_id f) (Category.id_comp g))
      (Extension.homEquiv_apply (Extension.ofConjointLeft F' m) (n ⊙ G'.loose) (𝟙 c) (𝟙 b)
        (Category.comp_id f) (Category.id_comp (𝟙 b)) β))

/-- Loose duality exchanges `slideConjointEquiv` in `D` with `slideCompanionEquiv` in
`LooseOp D`. -/
theorem slideConjointEquiv_eq_unlop_slideCompanionEquiv {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F' : Conjoint f) (G' : Conjoint g) (α : Cell m n f g) :
    slideConjointEquiv F' G' α =
      (slideCompanionEquiv ((Companion.looseOpEquivConjoint g).symm G')
        ((Companion.looseOpEquivConjoint f).symm F') (LooseOp.Cell.lop α)).unlop := by
  apply (slideConjointEquiv F' G').symm.injective
  rw [Equiv.symm_apply_apply]
  -- The dual companions have loose arrows wrapped by lop/unlop; `erw` reduces
  -- these wrappers to match the globular endpoints of the conjoint inverse formula.
  erw [slideConjointEquiv_symm_apply]
  have h := (slideCompanionEquiv ((Companion.looseOpEquivConjoint g).symm G')
    ((Companion.looseOpEquivConjoint f).symm F')).symm_apply_apply (LooseOp.Cell.lop α)
  rw [slideCompanionEquiv_symm_apply] at h
  exact (congrArg LooseOp.Cell.unlop h).symm

/-- A globular cell `β : Globular (F'.loose ⊙ m) (n ⊙ G'.loose)` corresponds under
`slideConjointEquiv F' G'` to `α : Cell m n f g` iff composing `β` below with the right conjoint
restriction cell equals `hcomp F'.counit α` followed by `leftUnitor n`. -/
theorem slideConjointEquiv_eq_iff {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F' : Conjoint f) (G' : Conjoint g)
    (α : Cell m n f g) (β : Globular (F'.loose ⊙ m) (n ⊙ G'.loose)) :
    slideConjointEquiv F' G' α = β ↔
      vcomp β (Restriction.ofConjointRight n G').cell
          (Category.id_comp (𝟙 c)) (Category.id_comp g) =
        vcomp (hcomp F'.counit α) (leftUnitor n)
          (Category.comp_id (𝟙 c)) (Category.comp_id g) := by
  rw [slideConjointEquiv_eq_unlop_slideCompanionEquiv]
  have h := slideCompanionEquiv_eq_iff ((Companion.looseOpEquivConjoint g).symm G')
    ((Companion.looseOpEquivConjoint f).symm F') (LooseOp.Cell.lop α) (LooseOp.Cell.lop β)
  constructor
  · intro hβ
    have he : slideCompanionEquiv ((Companion.looseOpEquivConjoint g).symm G')
        ((Companion.looseOpEquivConjoint f).symm F') (LooseOp.Cell.lop α) =
          LooseOp.Cell.lop β := by
      exact congrArg LooseOp.Cell.lop hβ
    exact congrArg LooseOp.Cell.unlop (h.mp he)
  · intro hβ
    have he := h.mpr (congrArg LooseOp.Cell.lop hβ)
    exact congrArg LooseOp.Cell.unlop he

/-- The conjoint slide pasted with the right conjoint restriction cell gives
`hcomp F'.counit α` followed by `leftUnitor n`. -/
@[simp↓]
theorem slideConjointEquiv_vcomp_ofConjointRight_cell {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F' : Conjoint f) (G' : Conjoint g) (α : Cell m n f g) :
    vcomp (slideConjointEquiv F' G' α) (Restriction.ofConjointRight n G').cell
        (Category.id_comp (𝟙 c)) (Category.id_comp g) =
      vcomp (hcomp F'.counit α) (leftUnitor n) (Category.comp_id (𝟙 c)) (Category.comp_id g) :=
  (slideConjointEquiv_eq_iff F' G' α _).mp rfl

/-- The left conjoint extension cell followed by the conjoint slide equals the
right conjoint restriction lift of the original cell. -/
@[simp↓]
theorem Extension.ofConjointLeft_cell_vcomp_slideConjointEquiv {a b c d : D}
    {f : a ⟶ c} {g : b ⟶ d} {m : Loose a b} {n : Loose c d}
    (F' : Conjoint f) (G' : Conjoint g) (α : Cell m n f g) :
    vcomp (Extension.ofConjointLeft F' m).cell (slideConjointEquiv F' G' α)
        (Category.comp_id f) (Category.id_comp (𝟙 b)) =
      (Restriction.ofConjointRight n G').lift α (Category.comp_id f) (Category.id_comp g) :=
  (congrArg (vcomp (Extension.ofConjointLeft F' m).cell · _ _)
    (slideConjointEquiv_apply F' G' α)).trans
    ((Extension.ofConjointLeft F' m).vcomp_desc _ _ _)

end SlideConjoint

/-! ### Naturality with respect to globular cells -/

section Naturality

/-- Source naturality: precomposing by `φ` precomposes the companion slide by `φ`
right-whiskered by `G.loose`. -/
@[simp]
theorem slideCompanionEquiv_vcomp_left {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m' m : Loose a b} {n : Loose c d} (F : Companion f) (G : Companion g)
    (φ : Globular m' m) (α : Cell m n f g) :
    slideCompanionEquiv F G (vcomp φ α (Category.id_comp f) (Category.id_comp g)) =
      Globular.comp (Globular.whiskerRight φ G.loose) (slideCompanionEquiv F G α) := by
  refine (slideCompanionEquiv_eq_iff F G _ _).mpr ?_
  rw [Globular.comp_def, Globular.whiskerRight_def]
  refine (PseudoDoubleCategory.vcomp_assoc_right_globular_left (hcomp φ (cellId G.loose))
      (slideCompanionEquiv F G α) (Restriction.ofCompanionLeft F n).cell
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)).trans ?_
  rw [slideCompanionEquiv_vcomp_ofCompanionLeft_cell,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp φ (cellId G.loose)) (hcomp α G.counit)
      (rightUnitor n) (f₁₂ := f) (g₁₂ := 𝟙 d),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.id_comp g)
      (hh := Category.id_comp (𝟙 d)),
    PseudoDoubleCategory.id_vcomp]

/-- Target naturality: postcomposing by `ψ` postcomposes the companion slide by `ψ`
left-whiskered by `F.loose`. -/
@[simp]
theorem slideCompanionEquiv_vcomp_right {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n n' : Loose c d} (F : Companion f) (G : Companion g)
    (α : Cell m n f g) (ψ : Globular n n') :
    slideCompanionEquiv F G (vcomp α ψ (Category.comp_id f) (Category.comp_id g)) =
      Globular.comp (slideCompanionEquiv F G α) (Globular.whiskerLeft F.loose ψ) := by
  refine (slideCompanionEquiv_eq_iff F G _ _).mpr ?_
  rw [Globular.comp_def, Globular.whiskerLeft_def]
  refine (PseudoDoubleCategory.vcomp_assoc_right_globular_middle (slideCompanionEquiv F G α)
      (hcomp (cellId F.loose) ψ) (Restriction.ofCompanionLeft F n').cell
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)).trans ?_
  rw [Restriction.hcomp_vcomp_ofCompanionLeft_cell F ψ]
  refine (PseudoDoubleCategory.vcomp_assoc (slideCompanionEquiv F G α)
      (Restriction.ofCompanionLeft F n).cell ψ (f₁₂ := f) (g₁₂ := 𝟙 d)
      (f₂₃ := f) (g₂₃ := 𝟙 d)).symm.trans ?_
  rw [slideCompanionEquiv_vcomp_ofCompanionLeft_cell,
    PseudoDoubleCategory.vcomp_assoc (hcomp α G.counit) (rightUnitor n) ψ
      (f₂₃ := 𝟙 c) (g₂₃ := 𝟙 d),
    ← PseudoDoubleCategory.rightUnitor_naturality ψ,
    PseudoDoubleCategory.unitCell_id d,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp α G.counit) (hcomp ψ (cellId (looseId d)))
      (rightUnitor n') (f₁₂ := f) (g₁₂ := 𝟙 d),
    ← PseudoDoubleCategory.interchange (hf := Category.comp_id f) (hg := Category.comp_id g)
      (hh := Category.id_comp (𝟙 d)),
    PseudoDoubleCategory.vcomp_id]

/-- Source naturality: precomposing by `φ` precomposes the restriction slide by `φ`. -/
@[simp]
theorem slideRestrictionEquiv_vcomp_left {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m' m : Loose a b} {n : Loose c d} (F : Companion f) (G' : Conjoint g)
    (φ : Globular m' m) (α : Cell m n f g) :
    slideRestrictionEquiv F G' (vcomp φ α (Category.id_comp f) (Category.id_comp g)) =
      Globular.comp φ (slideRestrictionEquiv F G' α) := by
  rw [Globular.comp_def, slideRestrictionEquiv_apply, slideRestrictionEquiv_apply]
  exact (Restriction.vcomp_lift (Restriction.ofCompanionConjoint F n G') φ α
    (h := 𝟙 a) (k := 𝟙 b) (h'' := 𝟙 a) (k'' := 𝟙 b) (f'' := f) (g'' := g)).symm

/-- Target naturality: postcomposing by `ψ` postcomposes the restriction slide by `ψ`
left-whiskered by `F.loose` and then right-whiskered by `G'.loose`. -/
@[simp]
theorem slideRestrictionEquiv_vcomp_right {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n n' : Loose c d} (F : Companion f) (G' : Conjoint g)
    (α : Cell m n f g) (ψ : Globular n n') :
    slideRestrictionEquiv F G' (vcomp α ψ (Category.comp_id f) (Category.comp_id g)) =
      Globular.comp (slideRestrictionEquiv F G' α)
        (Globular.whiskerRight (Globular.whiskerLeft F.loose ψ) G'.loose) := by
  refine (slideRestrictionEquiv_eq_iff F G' _ _).mpr ?_
  rw [Globular.comp_def, Globular.whiskerRight_def, Globular.whiskerLeft_def]
  refine (PseudoDoubleCategory.vcomp_assoc_right_globular_middle (slideRestrictionEquiv F G' α)
      (hcomp (hcomp (cellId F.loose) ψ) (cellId G'.loose))
      (Restriction.ofCompanionConjoint F n' G').cell
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)).trans ?_
  rw [Restriction.hcomp_vcomp_ofCompanionConjoint_cell F G' ψ]
  refine (PseudoDoubleCategory.vcomp_assoc (slideRestrictionEquiv F G' α)
      (Restriction.ofCompanionConjoint F n G').cell ψ (f₁₂ := f) (g₁₂ := g)
      (f₂₃ := f) (g₂₃ := g)).symm.trans ?_
  rw [slideRestrictionEquiv_vcomp_ofCompanionConjoint_cell]

/-- Source naturality: precomposing by `φ` precomposes the extension slide by `φ`
left-whiskered by `F'.loose` and then right-whiskered by `G.loose`. -/
@[simp]
theorem slideExtensionEquiv_vcomp_left {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m' m : Loose a b} {n : Loose c d} (F' : Conjoint f) (G : Companion g)
    (φ : Globular m' m) (α : Cell m n f g) :
    slideExtensionEquiv F' G (vcomp φ α (Category.id_comp f) (Category.id_comp g)) =
      Globular.comp (Globular.whiskerRight (Globular.whiskerLeft F'.loose φ) G.loose)
        (slideExtensionEquiv F' G α) := by
  rw [slideExtensionEquiv_eq_unop_slideRestrictionEquiv]
  have h := congrArg TightOp.Cell.unop
    (slideRestrictionEquiv_vcomp_right ((Companion.tightOpEquivConjoint f).symm F')
      ((Conjoint.tightOpEquivCompanion g).symm G) (TightOp.Cell.op α) (TightOp.Cell.op φ))
  simp only [TightOp.unop_globular_comp, TightOp.unop_globular_whiskerLeft,
    TightOp.unop_globular_whiskerRight, ← slideExtensionEquiv_eq_unop_slideRestrictionEquiv] at h
  exact h

/-- Target naturality: postcomposing by `ψ` postcomposes the extension slide by `ψ`. -/
@[simp]
theorem slideExtensionEquiv_vcomp_right {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n n' : Loose c d} (F' : Conjoint f) (G : Companion g)
    (α : Cell m n f g) (ψ : Globular n n') :
    slideExtensionEquiv F' G (vcomp α ψ (Category.comp_id f) (Category.comp_id g)) =
      Globular.comp (slideExtensionEquiv F' G α) ψ := by
  rw [slideExtensionEquiv_eq_unop_slideRestrictionEquiv]
  have h := congrArg TightOp.Cell.unop
    (slideRestrictionEquiv_vcomp_left ((Companion.tightOpEquivConjoint f).symm F')
      ((Conjoint.tightOpEquivCompanion g).symm G) (TightOp.Cell.op ψ) (TightOp.Cell.op α))
  simp only [TightOp.unop_globular_comp, ← slideExtensionEquiv_eq_unop_slideRestrictionEquiv] at h
  exact h

/-- Source naturality: precomposing by `φ` precomposes the conjoint slide by `φ`
left-whiskered by `F'.loose`. -/
@[simp]
theorem slideConjointEquiv_vcomp_left {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m' m : Loose a b} {n : Loose c d} (F' : Conjoint f) (G' : Conjoint g)
    (φ : Globular m' m) (α : Cell m n f g) :
    slideConjointEquiv F' G' (vcomp φ α (Category.id_comp f) (Category.id_comp g)) =
      Globular.comp (Globular.whiskerLeft F'.loose φ) (slideConjointEquiv F' G' α) := by
  rw [slideConjointEquiv_eq_unlop_slideCompanionEquiv]
  have h := congrArg LooseOp.Cell.unlop
    (slideCompanionEquiv_vcomp_left ((Companion.looseOpEquivConjoint g).symm G')
      ((Companion.looseOpEquivConjoint f).symm F') (LooseOp.Cell.lop φ) (LooseOp.Cell.lop α))
  simp only [LooseOp.unlop_globular_comp, LooseOp.unlop_globular_whiskerRight,
    ← slideConjointEquiv_eq_unlop_slideCompanionEquiv] at h
  exact h

/-- Target naturality: postcomposing by `ψ` postcomposes the conjoint slide by `ψ`
right-whiskered by `G'.loose`. -/
@[simp]
theorem slideConjointEquiv_vcomp_right {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n n' : Loose c d} (F' : Conjoint f) (G' : Conjoint g)
    (α : Cell m n f g) (ψ : Globular n n') :
    slideConjointEquiv F' G' (vcomp α ψ (Category.comp_id f) (Category.comp_id g)) =
      Globular.comp (slideConjointEquiv F' G' α) (Globular.whiskerRight ψ G'.loose) := by
  rw [slideConjointEquiv_eq_unlop_slideCompanionEquiv]
  have h := congrArg LooseOp.Cell.unlop
    (slideCompanionEquiv_vcomp_right ((Companion.looseOpEquivConjoint g).symm G')
      ((Companion.looseOpEquivConjoint f).symm F') (LooseOp.Cell.lop α) (LooseOp.Cell.lop ψ))
  simp only [LooseOp.unlop_globular_comp, LooseOp.unlop_globular_whiskerLeft,
    ← slideConjointEquiv_eq_unlop_slideCompanionEquiv] at h
  exact h

end Naturality

/-! ### Identities, unit cells, congruences, and frame casts -/

section Specializations

/-- For the canonical `Companion.id` choices, the slide is `α` preceded by the right
unitor and followed by the inverse left unitor. -/
theorem slideCompanionEquiv_id_globular {a b : D} {m n : Loose a b} (α : Globular m n) :
    slideCompanionEquiv (Companion.id a) (Companion.id b) α =
      Globular.comp (rightUnitor m) (Globular.comp α (leftUnitorInv n)) := by
  refine (slideCompanionEquiv_eq_iff (Companion.id a) (Companion.id b) α _).mpr ?_
  rw [Globular.comp_def, Globular.comp_def]
  refine (congrArg (vcomp _ · (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
      (Restriction.ofCompanionLeft_cell (Companion.id a) n)).trans ?_
  simp only [Companion.id_loose, Companion.id_counit]
  -- Align the explicit identity-frame proofs after the named cell formulas above.
  change vcomp (vcomp (rightUnitor m)
        (vcomp α (leftUnitorInv n) (Category.comp_id (𝟙 a)) (Category.comp_id (𝟙 b)))
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
      (vcomp (hcomp (cellId (looseId a)) (cellId n)) (leftUnitor n)
        (Category.comp_id (𝟙 a)) (Category.comp_id (𝟙 b)))
      (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)) =
    vcomp (hcomp α (cellId (looseId b))) (rightUnitor n)
      (Category.comp_id (𝟙 a)) (Category.comp_id (𝟙 b))
  rw [← PseudoDoubleCategory.unitCell_id a, ← PseudoDoubleCategory.unitCell_id b,
    PseudoDoubleCategory.vcomp_assoc (rightUnitor m)
      (vcomp α (leftUnitorInv n) (Category.comp_id _) (Category.comp_id _)) _
      (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b),
    PseudoDoubleCategory.vcomp_assoc α (leftUnitorInv n) _ (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b),
    ← PseudoDoubleCategory.vcomp_assoc (leftUnitorInv n) (hcomp (unitCell (𝟙 a)) (cellId n))
      (leftUnitor n) (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b),
    PseudoDoubleCategory.leftUnitorInv_vcomp_hcomp_unitCell_vcomp_leftUnitor,
    PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.rightUnitor_naturality α]

/-- For the canonical `Companion.id` and `Conjoint.id` choices, the slide is `α` followed
by the inverse left unitor and the inverse right unitor. -/
theorem slideRestrictionEquiv_id_globular {a b : D} {m n : Loose a b} (α : Globular m n) :
    slideRestrictionEquiv (Companion.id a) (Conjoint.id b) α =
      Globular.comp α
        (Globular.comp (leftUnitorInv n) (rightUnitorInv (looseId a ⊙ n))) := by
  refine (slideRestrictionEquiv_eq_iff (Companion.id a) (Conjoint.id b) α _).mpr ?_
  rw [Globular.comp_def, Globular.comp_def]
  refine (congrArg (vcomp _ · (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
      (Restriction.ofCompanionConjoint_cell_eq (Companion.id a) n (Conjoint.id b))).trans ?_
  simp only [Companion.id_loose, Companion.id_counit, Conjoint.id_loose, Conjoint.id_counit]
  -- Align the explicit identity-frame proofs after the named cell formulas above.
  change vcomp
      (vcomp α (vcomp (leftUnitorInv n) (rightUnitorInv (looseId a ⊙ n))
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
        (Category.comp_id (𝟙 a)) (Category.comp_id (𝟙 b)))
      (vcomp (vcomp (hcomp (hcomp (cellId (looseId a)) (cellId n)) (cellId (looseId b)))
          (rightUnitor (looseId a ⊙ n)) (Category.comp_id (𝟙 a)) (Category.comp_id (𝟙 b)))
        (leftUnitor n) (Category.comp_id (𝟙 a)) (Category.comp_id (𝟙 b)))
      (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)) = α
  rw [PseudoDoubleCategory.hcomp_cellId, PseudoDoubleCategory.hcomp_cellId,
    PseudoDoubleCategory.id_vcomp,
    PseudoDoubleCategory.vcomp_assoc α
      (vcomp (leftUnitorInv n) (rightUnitorInv (looseId a ⊙ n)) _ _) _
      (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b),
    PseudoDoubleCategory.vcomp_assoc (leftUnitorInv n) (rightUnitorInv (looseId a ⊙ n)) _
      (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b),
    ← PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (looseId a ⊙ n))
      (rightUnitor (looseId a ⊙ n)) (leftUnitor n) (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b),
    PseudoDoubleCategory.rightUnitorInv_vcomp, PseudoDoubleCategory.id_vcomp,
    PseudoDoubleCategory.leftUnitorInv_vcomp, PseudoDoubleCategory.vcomp_id]

/-- For the canonical `Conjoint.id` and `Companion.id` choices, the slide is the right
unitor followed by the left unitor and then `α`. -/
theorem slideExtensionEquiv_id_globular {a b : D} {m n : Loose a b} (α : Globular m n) :
    slideExtensionEquiv (Conjoint.id a) (Companion.id b) α =
      Globular.comp (Globular.comp (rightUnitor (looseId a ⊙ m)) (leftUnitor m)) α := by
  rw [slideExtensionEquiv_eq_unop_slideRestrictionEquiv]
  have h := congrArg TightOp.Cell.unop
    (slideRestrictionEquiv_id_globular (D := Dᵒᵖ) (TightOp.Cell.op α))
  simp only [TightOp.unop_globular_comp, TightOp.unop_leftUnitorInv,
    TightOp.unop_rightUnitorInv] at h
  exact h

/-- For the canonical `Conjoint.id` choices, the slide is `α` preceded by the left
unitor and followed by the inverse right unitor. -/
theorem slideConjointEquiv_id_globular {a b : D} {m n : Loose a b} (α : Globular m n) :
    slideConjointEquiv (Conjoint.id a) (Conjoint.id b) α =
      Globular.comp (leftUnitor m) (Globular.comp α (rightUnitorInv n)) := by
  rw [slideConjointEquiv_eq_unlop_slideCompanionEquiv]
  have h := congrArg LooseOp.Cell.unlop
    (slideCompanionEquiv_id_globular (D := LooseOp D) (LooseOp.Cell.lop α))
  simp only [LooseOp.unlop_globular_comp, LooseOp.unlop_leftUnitorInv,
    LooseOp.unlop_rightUnitor] at h
  exact h

/-- Sliding `unitCell f` along independently chosen companions inserts their canonical
comparison between the left unitor and the inverse right unitor. -/
@[simp]
theorem slideCompanionEquiv_unitCell {a c : D} {f : a ⟶ c} (F G : Companion f) :
    slideCompanionEquiv F G (unitCell f) =
      Globular.comp (leftUnitor G.loose)
        (Globular.comp (G.uniqueUpToIso F).hom (rightUnitorInv F.loose)) := by
  have hR : vcomp (rightUnitorInv F.loose)
      (Restriction.ofCompanionLeft F (looseId c)).cell
      (Category.id_comp f) (Category.id_comp (𝟙 c)) = F.counit := by
    rw [Restriction.ofCompanionLeft_cell,
      ← PseudoDoubleCategory.vcomp_assoc (rightUnitorInv F.loose)
        (hcomp F.counit (cellId (looseId c))) (leftUnitor (looseId c))
        (f₁₂ := f) (g₁₂ := 𝟙 c),
      ← PseudoDoubleCategory.unitCell_id c,
      ← PseudoDoubleCategory.rightUnitorInv_naturality F.counit,
      PseudoDoubleCategory.vcomp_assoc F.counit (rightUnitorInv (looseId c))
        (leftUnitor (looseId c)) (f₂₃ := 𝟙 c) (g₂₃ := 𝟙 c),
      ← leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
      PseudoDoubleCategory.leftUnitorInv_vcomp, PseudoDoubleCategory.vcomp_id]
  refine (slideCompanionEquiv_eq_iff F G (unitCell f) _).mpr ?_
  rw [Globular.comp_def, Globular.comp_def]
  refine (PseudoDoubleCategory.vcomp_assoc (leftUnitor G.loose)
    (vcomp (G.uniqueUpToIso F).hom (rightUnitorInv F.loose)
      (Category.comp_id _) (Category.comp_id _))
    (Restriction.ofCompanionLeft F (looseId c)).cell
    (f₂₃ := f) (g₂₃ := 𝟙 c)).trans ?_
  refine (congrArg (vcomp (leftUnitor G.loose) · (Category.id_comp f) (Category.id_comp (𝟙 c)))
    (PseudoDoubleCategory.vcomp_assoc (G.uniqueUpToIso F).hom (rightUnitorInv F.loose)
      (Restriction.ofCompanionLeft F (looseId c)).cell
      (f₂₃ := f) (g₂₃ := 𝟙 c))).trans ?_
  rw [hR, Companion.uniqueUpToIso_hom_vcomp_counit,
    ← PseudoDoubleCategory.leftUnitor_naturality G.counit,
    leftUnitor_looseId_eq_rightUnitor_looseId]

/-- Sliding `unitCell f` along independently chosen conjoints inserts their canonical
comparison between the right unitor and the inverse left unitor. -/
@[simp]
theorem slideConjointEquiv_unitCell {a c : D} {f : a ⟶ c} (F' G' : Conjoint f) :
    slideConjointEquiv F' G' (unitCell f) =
      Globular.comp (rightUnitor F'.loose)
        (Globular.comp (F'.uniqueUpToIso G').hom (leftUnitorInv G'.loose)) := by
  rw [slideConjointEquiv_eq_unlop_slideCompanionEquiv]
  have h := congrArg LooseOp.Cell.unlop
    (slideCompanionEquiv_unitCell ((Companion.looseOpEquivConjoint f).symm G')
      ((Companion.looseOpEquivConjoint f).symm F'))
  simp only [LooseOp.unlop_globular_comp, LooseOp.unlop_leftUnitor,
    LooseOp.unlop_rightUnitorInv] at h
  simp only [Companion.uniqueUpToIso_hom_def, Conjoint.uniqueUpToIso_hom_def,
    LooseOp.unlop_vcomp, LooseOp.unlop_hcomp, LooseOp.unlop_leftUnitorInv,
    LooseOp.unlop_rightUnitor, Companion.looseOpEquivConjoint_symm_unit,
    Companion.looseOpEquivConjoint_symm_counit] at h ⊢
  exact h

/-- Changing companions along `uniqueUpToIso` transforms `slideCompanionEquiv` by whiskering. -/
theorem slideCompanionEquiv_congr {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F₁ F₂ : Companion f) (G₁ G₂ : Companion g)
    (α : Cell m n f g) :
    slideCompanionEquiv F₂ G₂ α =
      Globular.comp (Globular.whiskerLeft m (G₂.uniqueUpToIso G₁).hom)
        (Globular.comp (slideCompanionEquiv F₁ G₁ α)
          (Globular.whiskerRight (F₁.uniqueUpToIso F₂).hom n)) := by
  refine (slideCompanionEquiv_eq_iff F₂ G₂ α _).mpr ?_
  have h1 :
      vcomp (hcomp (F₁.uniqueUpToIso F₂).hom (cellId n)) (Restriction.ofCompanionLeft F₂ n).cell
          (Category.id_comp f) (Category.id_comp (𝟙 d)) =
        (Restriction.ofCompanionLeft F₁ n).cell := by
    rw [Restriction.ofCompanionLeft_cell, Restriction.ofCompanionLeft_cell,
      ← PseudoDoubleCategory.vcomp_assoc _ (hcomp F₂.counit (cellId n)) (leftUnitor n)
        (f₁₂ := f) (g₁₂ := 𝟙 d),
      ← PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.id_comp (𝟙 c))
        (hh := Category.id_comp (𝟙 d)),
      Companion.uniqueUpToIso_hom_vcomp_counit, PseudoDoubleCategory.id_vcomp]
  have h2 :
      vcomp (vcomp (slideCompanionEquiv F₁ G₁ α) (hcomp (F₁.uniqueUpToIso F₂).hom (cellId n))
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)))
        (Restriction.ofCompanionLeft F₂ n).cell (Category.id_comp f) (Category.id_comp (𝟙 d)) =
        vcomp (hcomp α G₁.counit) (rightUnitor n)
          (Category.comp_id f) (Category.comp_id (𝟙 d)) := by
    refine (PseudoDoubleCategory.vcomp_assoc_right_globular_middle (slideCompanionEquiv F₁ G₁ α)
        (hcomp (F₁.uniqueUpToIso F₂).hom (cellId n))
        (Restriction.ofCompanionLeft F₂ n).cell _ _ _ _).trans ?_
    rw [h1, slideCompanionEquiv_vcomp_ofCompanionLeft_cell]
  rw [Globular.comp_def, Globular.comp_def, Globular.whiskerLeft_def, Globular.whiskerRight_def]
  refine (PseudoDoubleCategory.vcomp_assoc_right_globular_left
      (hcomp (cellId m) (G₂.uniqueUpToIso G₁).hom) _
      (Restriction.ofCompanionLeft F₂ n).cell _ _ _ _).trans ?_
  refine (congrArg (vcomp (hcomp (cellId m) (G₂.uniqueUpToIso G₁).hom) ·
      (Category.id_comp f) (Category.id_comp (𝟙 d))) h2).trans ?_
  rw [← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId m) (G₂.uniqueUpToIso G₁).hom)
      (hcomp α G₁.counit) (rightUnitor n) (f₁₂ := f) (g₁₂ := 𝟙 d),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.id_comp g)
      (hh := Category.id_comp (𝟙 d)),
    PseudoDoubleCategory.id_vcomp, Companion.uniqueUpToIso_hom_vcomp_counit]

section

open scoped CategoryTheory.Bicategory

/-- Sliding along arbitrary identity companions inserts their canonical comparisons. -/
theorem slideCompanionEquiv_globular {a b : D} {m n : Loose a b}
    (F₀ : Companion (𝟙 a)) (G₀ : Companion (𝟙 b)) (φ : Globular m n) :
    let a' : LooseBicat D := ⟨a⟩
    let b' : LooseBicat D := ⟨b⟩
    let m' : a' ⟶ b' := m
    let n' : a' ⟶ b' := n
    let f₀ : a' ⟶ a' := F₀.loose
    let g₀ : b' ⟶ b' := G₀.loose
    (slideCompanionEquiv F₀ G₀ φ : m' ≫ g₀ ⟶ f₀ ≫ n') =
      m' ◁ (Companion.idIso G₀).hom ≫ (ρ_ m').hom ≫ φ ≫ (λ_ n').inv ≫
        (Companion.idIso F₀).inv ▷ n' := by
  intro a' b' m' n'
  have hs := slideCompanionEquiv_id_globular φ
  rw [slideCompanionEquiv_congr (Companion.id a) F₀ (Companion.id b) G₀ φ, hs,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def]
  -- Unfold `LooseBicat` hom projections to `Globular` cells before simplifying unitors.
  dsimp only [Quiver.Hom, CategoryStruct.comp, Bicategory.homCategory, LooseHom.category,
    a', b', m', n']
  simp only [Companion.id_loose, LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_hom,
    Globular.comp_def, Globular.whiskerLeft_def, Globular.whiskerRight_def, Companion.idIso_hom,
    Companion.idIso_inv, Companion.uniqueUpToIso_inv]
  simp only [PseudoDoubleCategory.globular_vcomp_vcomp]

end

/-- Changing companion and conjoint along `uniqueUpToIso` transforms `slideRestrictionEquiv`. -/
theorem slideRestrictionEquiv_congr {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F₁ F₂ : Companion f) (G₁' G₂' : Conjoint g)
    (α : Cell m n f g) :
    slideRestrictionEquiv F₂ G₂' α =
      Globular.comp (slideRestrictionEquiv F₁ G₁' α)
        (hcomp (hcomp (F₁.uniqueUpToIso F₂).hom (cellId n)) (G₁'.uniqueUpToIso G₂').hom) := by
  refine (slideRestrictionEquiv_eq_iff F₂ G₂' α _).mpr ?_
  rw [Globular.comp_def]
  refine (PseudoDoubleCategory.vcomp_assoc_right_globular_middle (slideRestrictionEquiv F₁ G₁' α)
      (hcomp (hcomp (F₁.uniqueUpToIso F₂).hom (cellId n)) (G₁'.uniqueUpToIso G₂').hom)
      (Restriction.ofCompanionConjoint F₂ n G₂').cell _ _ _ _).trans ?_
  refine (congrArg (vcomp (slideRestrictionEquiv F₁ G₁' α) ·
      (Category.id_comp f) (Category.id_comp g)) ?_).trans
    (slideRestrictionEquiv_vcomp_ofCompanionConjoint_cell F₁ G₁' α)
  rw [Restriction.ofCompanionConjoint_cell_eq F₂ n G₂',
    ← PseudoDoubleCategory.vcomp_assoc _ _ (leftUnitor n) (f₁₂ := f) (g₁₂ := g),
    ← PseudoDoubleCategory.vcomp_assoc _ (hcomp (hcomp F₂.counit (cellId n)) G₂'.counit)
      (rightUnitor (looseId c ⊙ n)) (f₁₂ := f) (g₁₂ := g),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.id_comp (𝟙 d))
      (hh := Category.id_comp g),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.id_comp (𝟙 c))
      (hh := Category.id_comp (𝟙 d)),
    Companion.uniqueUpToIso_hom_vcomp_counit, Conjoint.uniqueUpToIso_hom_vcomp_counit,
    PseudoDoubleCategory.id_vcomp, Restriction.ofCompanionConjoint_cell_eq F₁ n G₁']

/-- Changing conjoint and companion along `uniqueUpToIso` transforms `slideExtensionEquiv`. -/
theorem slideExtensionEquiv_congr {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F₁' F₂' : Conjoint f) (G₁ G₂ : Companion g)
    (α : Cell m n f g) :
    slideExtensionEquiv F₂' G₂ α =
      Globular.comp
        (hcomp (hcomp (F₂'.uniqueUpToIso F₁').hom (cellId m)) (G₂.uniqueUpToIso G₁).hom)
        (slideExtensionEquiv F₁' G₁ α) := by
  have h := congrArg TightOp.Cell.unop
    (slideRestrictionEquiv_congr ((Companion.tightOpEquivConjoint f).symm F₁')
      ((Companion.tightOpEquivConjoint f).symm F₂')
      ((Conjoint.tightOpEquivCompanion g).symm G₁)
      ((Conjoint.tightOpEquivCompanion g).symm G₂) (TightOp.Cell.op α))
  simp only [TightOp.unop_globular_comp, TightOp.unop_hcomp, TightOp.unop_cellId,
    ← slideExtensionEquiv_eq_unop_slideRestrictionEquiv] at h
  rw [Companion.tightOpEquivConjoint_symm_uniqueUpToIso_hom,
    Conjoint.tightOpEquivCompanion_symm_uniqueUpToIso_hom] at h
  exact h

/-- Changing conjoints along `uniqueUpToIso` transforms `slideConjointEquiv` by whiskering. -/
theorem slideConjointEquiv_congr {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F₁' F₂' : Conjoint f) (G₁' G₂' : Conjoint g)
    (α : Cell m n f g) :
    slideConjointEquiv F₂' G₂' α =
      Globular.comp (Globular.whiskerRight (F₂'.uniqueUpToIso F₁').hom m)
        (Globular.comp (slideConjointEquiv F₁' G₁' α)
          (Globular.whiskerLeft n (G₁'.uniqueUpToIso G₂').hom)) := by
  have h := congrArg LooseOp.Cell.unlop
    (slideCompanionEquiv_congr ((Companion.looseOpEquivConjoint g).symm G₁')
      ((Companion.looseOpEquivConjoint g).symm G₂')
      ((Companion.looseOpEquivConjoint f).symm F₁')
      ((Companion.looseOpEquivConjoint f).symm F₂') (LooseOp.Cell.lop α))
  simp only [LooseOp.unlop_globular_comp, LooseOp.unlop_globular_whiskerLeft,
    LooseOp.unlop_globular_whiskerRight, ← slideConjointEquiv_eq_unlop_slideCompanionEquiv] at h
  simp only [Companion.uniqueUpToIso_hom_def, Conjoint.uniqueUpToIso_hom_def,
    LooseOp.unlop_vcomp, LooseOp.unlop_hcomp, LooseOp.unlop_leftUnitorInv,
    LooseOp.unlop_rightUnitor, Companion.looseOpEquivConjoint_symm_unit,
    Companion.looseOpEquivConjoint_symm_counit] at h ⊢
  exact h

/-- Transporting the input cell and both chosen companions or conjoints along the same
tight-boundary equalities leaves the globular slide unchanged. -/
theorem slideCompanionEquiv_cast {a b c d : D} {f f' : a ⟶ c} {g g' : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F : Companion f) (G : Companion g)
    (hf : f = f') (hg : g = g') (α : Cell m n f g) :
    slideCompanionEquiv (F.cast hf) (G.cast hg) (α.cast hf hg) =
      slideCompanionEquiv F G α := by
  cases hf; cases hg
  refine (slideCompanionEquiv_eq_iff (F.cast rfl) (G.cast rfl) (α.cast rfl rfl) _).mpr ?_
  rw [Restriction.ofCompanionLeft_cell]
  simp only [Companion.cast_counit, Cell.cast_rfl]
  have h := slideCompanionEquiv_vcomp_ofCompanionLeft_cell F G α
  rw [Restriction.ofCompanionLeft_cell] at h
  exact h

/-- Transporting the input cell and both chosen companions or conjoints along the same
tight-boundary equalities leaves the globular slide unchanged. -/
theorem slideRestrictionEquiv_cast {a b c d : D} {f f' : a ⟶ c} {g g' : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F : Companion f) (G' : Conjoint g)
    (hf : f = f') (hg : g = g') (α : Cell m n f g) :
    slideRestrictionEquiv (F.cast hf) (G'.cast hg) (α.cast hf hg) =
      slideRestrictionEquiv F G' α := by
  cases hf; cases hg
  refine (slideRestrictionEquiv_eq_iff (F.cast rfl) (G'.cast rfl) (α.cast rfl rfl) _).mpr ?_
  refine (congrArg (vcomp _ · (Category.id_comp f) (Category.id_comp g))
      (Restriction.ofCompanionConjoint_cell_eq (F.cast rfl) n (G'.cast rfl))).trans ?_
  simp only [Companion.cast_counit, Conjoint.cast_counit, Cell.cast_rfl]
  exact Eq.trans
    (congrArg (vcomp _ · (Category.id_comp f) (Category.id_comp g))
      (Restriction.ofCompanionConjoint_cell_eq F n G').symm)
    (slideRestrictionEquiv_vcomp_ofCompanionConjoint_cell F G' α)

/-- Transporting the input cell and both chosen companions or conjoints along the same
tight-boundary equalities leaves the globular slide unchanged. -/
theorem slideExtensionEquiv_cast {a b c d : D} {f f' : a ⟶ c} {g g' : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F' : Conjoint f) (G : Companion g)
    (hf : f = f') (hg : g = g') (α : Cell m n f g) :
    slideExtensionEquiv (F'.cast hf) (G.cast hg) (α.cast hf hg) =
      slideExtensionEquiv F' G α := by
  cases hf; cases hg
  refine (slideExtensionEquiv_eq_iff (F'.cast rfl) (G.cast rfl) (α.cast rfl rfl) _).mpr ?_
  refine (congrArg (vcomp · _ (Category.comp_id f) (Category.comp_id g))
      (Extension.ofConjointCompanion_cell_eq (F'.cast rfl) m (G.cast rfl))).trans ?_
  simp only [Conjoint.cast_unit, Companion.cast_unit, Cell.cast_rfl]
  exact Eq.trans
    (congrArg (vcomp · (slideExtensionEquiv F' G α) (Category.comp_id f) (Category.comp_id g))
      (Extension.ofConjointCompanion_cell_eq F' m G).symm)
    (Extension.ofConjointCompanion_cell_vcomp_slideExtensionEquiv F' G α)

/-- Transporting the input cell and both chosen companions or conjoints along the same
tight-boundary equalities leaves the globular slide unchanged. -/
theorem slideConjointEquiv_cast {a b c d : D} {f f' : a ⟶ c} {g g' : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F' : Conjoint f) (G' : Conjoint g)
    (hf : f = f') (hg : g = g') (α : Cell m n f g) :
    slideConjointEquiv (F'.cast hf) (G'.cast hg) (α.cast hf hg) =
      slideConjointEquiv F' G' α := by
  cases hf; cases hg
  refine (slideConjointEquiv_eq_iff (F'.cast rfl) (G'.cast rfl) (α.cast rfl rfl) _).mpr ?_
  rw [Restriction.ofConjointRight_cell]
  simp only [Conjoint.cast_counit, Cell.cast_rfl]
  have h := slideConjointEquiv_vcomp_ofConjointRight_cell F' G' α
  rw [Restriction.ofConjointRight_cell] at h
  exact h

/-- Any cell between companions `F₁ : Companion f` and `F₂ : Companion g` whose counit pasting
satisfies `vcomp α F₂.counit = vcomp F₁.counit (unitCell v)` slides under `slideCompanionEquiv`
to the canonical comparison `((F₁.comp Tb).cast hsq).uniqueUpToIso (Ta.comp F₂)`. -/
theorem slideCompanionEquiv_eq_uniqueUpToIso_of_counit
    {a b c d : D} {f : a ⟶ c} {g : b ⟶ d} {u : a ⟶ b} {v : c ⟶ d}
    (F₁ : Companion f) (F₂ : Companion g) (Ta : Companion u) (Tb : Companion v)
    (hsq : f ≫ v = u ≫ g) (α : Cell F₁.loose F₂.loose u v)
    (hα : vcomp α F₂.counit rfl (Category.comp_id v) =
      vcomp F₁.counit (unitCell v) hsq (Category.id_comp v)) :
    slideCompanionEquiv Ta Tb α =
      (((F₁.comp Tb).cast hsq).uniqueUpToIso (Ta.comp F₂)).hom := by
  refine Companion.eq_uniqueUpToIso_hom_of_counit ((F₁.comp Tb).cast hsq) (Ta.comp F₂) _ ?_
  dsimp only [Companion.cast, Companion.comp]
  rw [PseudoDoubleCategory.cast_vcomp]
  calc
    vcomp (slideCompanionEquiv Ta Tb α) (vcomp (vcomp (hcomp Ta.counit (cellId F₂.loose))
        (leftUnitor F₂.loose) (Category.comp_id u) (Category.comp_id (𝟙 d))) F₂.counit rfl
        (Category.id_comp (𝟙 d))) (Category.id_comp (u ≫ g)) (Category.id_comp (𝟙 d))
      = vcomp (vcomp (hcomp α Tb.counit) (rightUnitor F₂.loose) (Category.comp_id u)
          (Category.comp_id (𝟙 d))) F₂.counit rfl (Category.id_comp (𝟙 d)) := by
        rw [← PseudoDoubleCategory.vcomp_assoc _ (vcomp (hcomp Ta.counit (cellId F₂.loose))
            (leftUnitor F₂.loose) (Category.comp_id u) (Category.comp_id (𝟙 d))) F₂.counit
            (f₁₂ := u) (g₁₂ := 𝟙 d), ← Restriction.ofCompanionLeft_cell Ta F₂.loose,
          slideCompanionEquiv_vcomp_ofCompanionLeft_cell]
    _ = vcomp (hcomp α Tb.counit) (vcomp (hcomp F₂.counit (cellId (looseId d)))
          (rightUnitor (looseId d)) (Category.comp_id g) (Category.comp_id (𝟙 d)))
          rfl (Category.comp_id (𝟙 d)) := by
        rw [PseudoDoubleCategory.vcomp_assoc _ (rightUnitor F₂.loose) F₂.counit
            (f₂₃ := g) (g₂₃ := 𝟙 d), ← PseudoDoubleCategory.rightUnitor_naturality F₂.counit,
          PseudoDoubleCategory.unitCell_id d]
    _ = vcomp (vcomp (hcomp α Tb.counit) (hcomp F₂.counit (cellId (looseId d))) rfl
          (Category.comp_id (𝟙 d))) (rightUnitor (looseId d)) (Category.comp_id (u ≫ g))
          (Category.comp_id (𝟙 d)) := by
        rw [← PseudoDoubleCategory.vcomp_assoc _ (hcomp F₂.counit (cellId (looseId d)))
          (rightUnitor (looseId d)) (f₁₂ := u ≫ g) (g₁₂ := 𝟙 d)]
    _ = vcomp (vcomp (hcomp F₁.counit (cellId Tb.loose)) (hcomp (unitCell v) Tb.counit) hsq
          (Category.comp_id (𝟙 d))) (rightUnitor (looseId d)) (Category.comp_id (u ≫ g))
          (Category.comp_id (𝟙 d)) := by
        rw [← PseudoDoubleCategory.interchange (hf := rfl) (hg := Category.comp_id v)
            (hh := Category.id_comp (𝟙 d)), PseudoDoubleCategory.vcomp_id, hα]
        nth_rw 1 [← PseudoDoubleCategory.id_vcomp Tb.counit]
        rw [PseudoDoubleCategory.interchange (hf := hsq) (hg := Category.id_comp v)
          (hh := Category.id_comp (𝟙 d))]
    _ = vcomp (hcomp F₁.counit (cellId Tb.loose)) (vcomp (leftUnitor Tb.loose) Tb.counit
          (Category.id_comp v) (Category.id_comp (𝟙 d))) hsq (Category.comp_id (𝟙 d)) := by
        rw [PseudoDoubleCategory.vcomp_assoc _ (hcomp (unitCell v) Tb.counit)
            (rightUnitor (looseId d)) (f₂₃ := v) (g₂₃ := 𝟙 d),
          ← leftUnitor_looseId_eq_rightUnitor_looseId,
          PseudoDoubleCategory.leftUnitor_naturality Tb.counit]
    _ = _ := by
        rw [← PseudoDoubleCategory.vcomp_assoc (hcomp F₁.counit (cellId Tb.loose))
          (leftUnitor Tb.loose) Tb.counit (f₁₂ := f) (g₁₂ := 𝟙 d)]

/-- Under sliding along companions `Ta : Companion u` and `Tb : Companion v`, a cell
`α : Cell F₁.loose F₂.loose u v` corresponds to the canonical comparison
`((F₁.comp Tb).cast hsq).uniqueUpToIso (Ta.comp F₂)` iff it commutes with the counits. -/
theorem slideCompanionEquiv_eq_uniqueUpToIso_iff
    {a b c d : D} {f : a ⟶ c} {g : b ⟶ d} {u : a ⟶ b} {v : c ⟶ d}
    (F₁ : Companion f) (F₂ : Companion g) (Ta : Companion u) (Tb : Companion v)
    (hsq : f ≫ v = u ≫ g) (α : Cell F₁.loose F₂.loose u v) :
    slideCompanionEquiv Ta Tb α =
        (((F₁.comp Tb).cast hsq).uniqueUpToIso (Ta.comp F₂)).hom ↔
      vcomp α F₂.counit rfl (Category.comp_id v) =
        vcomp F₁.counit (unitCell v) hsq (Category.id_comp v) := by
  constructor
  · intro hs
    let α₀ : Cell F₁.loose F₂.loose u v :=
      IsCartesianCell.lift F₂.counit (vcomp F₁.counit (unitCell v) hsq (Category.id_comp v))
        rfl (Category.comp_id v)
    have h₀ : vcomp α₀ F₂.counit rfl (Category.comp_id v) =
        vcomp F₁.counit (unitCell v) hsq (Category.id_comp v) :=
      IsCartesianCell.lift_vcomp F₂.counit _ _ _
    have hs₀ : slideCompanionEquiv Ta Tb α₀ =
        (((F₁.comp Tb).cast hsq).uniqueUpToIso (Ta.comp F₂)).hom :=
      slideCompanionEquiv_eq_uniqueUpToIso_of_counit F₁ F₂ Ta Tb hsq α₀ h₀
    obtain rfl : α = α₀ := (slideCompanionEquiv Ta Tb).injective (hs.trans hs₀.symm)
    exact h₀
  · exact slideCompanionEquiv_eq_uniqueUpToIso_of_counit F₁ F₂ Ta Tb hsq α

/-- Any cell between conjoints `F₁ : Conjoint f` and `F₂ : Conjoint g` whose counit pasting
satisfies `vcomp α F₂.counit = vcomp F₁.counit (unitCell v)` slides under `slideConjointEquiv`
to the canonical comparison `((F₁.comp Tb).cast hsq).uniqueUpToIso (Ta.comp F₂)`. -/
theorem slideConjointEquiv_eq_uniqueUpToIso_of_counit
    {a b c d : D} {f : a ⟶ c} {g : b ⟶ d} {u : a ⟶ b} {v : c ⟶ d}
    (F₁ : Conjoint f) (F₂ : Conjoint g) (Ta : Conjoint u) (Tb : Conjoint v)
    (hsq : f ≫ v = u ≫ g) (α : Cell F₁.loose F₂.loose v u)
    (hα : vcomp α F₂.counit (Category.comp_id v) rfl =
      vcomp F₁.counit (unitCell v) (Category.id_comp v) hsq) :
    slideConjointEquiv Tb Ta α =
      (((F₁.comp Tb).cast hsq).uniqueUpToIso (Ta.comp F₂)).hom := by
  refine Conjoint.eq_uniqueUpToIso_hom_of_counit ((F₁.comp Tb).cast hsq) (Ta.comp F₂) _ ?_
  dsimp only [Conjoint.cast, Conjoint.comp]
  rw [PseudoDoubleCategory.cast_vcomp]
  calc
    vcomp (slideConjointEquiv Tb Ta α) (vcomp (vcomp (hcomp (cellId F₂.loose) Ta.counit)
        (rightUnitor F₂.loose) (Category.comp_id (𝟙 d)) (Category.comp_id u)) F₂.counit
        (Category.id_comp (𝟙 d)) rfl) (Category.id_comp (𝟙 d)) (Category.id_comp (u ≫ g))
      = vcomp (vcomp (hcomp Tb.counit α) (leftUnitor F₂.loose) (Category.comp_id (𝟙 d))
          (Category.comp_id u)) F₂.counit (Category.id_comp (𝟙 d)) rfl := by
        rw [← PseudoDoubleCategory.vcomp_assoc _ (vcomp (hcomp (cellId F₂.loose) Ta.counit)
            (rightUnitor F₂.loose) (Category.comp_id (𝟙 d)) (Category.comp_id u)) F₂.counit
            (f₁₂ := 𝟙 d) (g₁₂ := u), ← Restriction.ofConjointRight_cell F₂.loose Ta,
          slideConjointEquiv_vcomp_ofConjointRight_cell]
    _ = vcomp (hcomp Tb.counit α) (vcomp (hcomp (cellId (looseId d)) F₂.counit)
          (leftUnitor (looseId d)) (Category.comp_id (𝟙 d)) (Category.comp_id g))
          (Category.comp_id (𝟙 d)) rfl := by
        rw [PseudoDoubleCategory.vcomp_assoc _ (leftUnitor F₂.loose) F₂.counit
            (f₂₃ := 𝟙 d) (g₂₃ := g), ← PseudoDoubleCategory.leftUnitor_naturality F₂.counit,
          PseudoDoubleCategory.unitCell_id d]
    _ = vcomp (vcomp (hcomp Tb.counit α) (hcomp (cellId (looseId d)) F₂.counit)
          (Category.comp_id (𝟙 d)) rfl) (leftUnitor (looseId d)) (Category.comp_id (𝟙 d))
          (Category.comp_id (u ≫ g)) := by
        rw [← PseudoDoubleCategory.vcomp_assoc _ (hcomp (cellId (looseId d)) F₂.counit)
          (leftUnitor (looseId d)) (f₁₂ := 𝟙 d) (g₁₂ := u ≫ g)]
    _ = vcomp (vcomp (hcomp (cellId Tb.loose) F₁.counit) (hcomp Tb.counit (unitCell v))
          (Category.comp_id (𝟙 d)) hsq) (leftUnitor (looseId d)) (Category.comp_id (𝟙 d))
          (Category.comp_id (u ≫ g)) := by
        rw [← PseudoDoubleCategory.interchange (hf := Category.id_comp (𝟙 d))
            (hg := Category.comp_id v) (hh := rfl), PseudoDoubleCategory.vcomp_id, hα]
        nth_rw 1 [← PseudoDoubleCategory.id_vcomp Tb.counit]
        rw [PseudoDoubleCategory.interchange (hf := Category.id_comp (𝟙 d))
          (hg := Category.id_comp v) (hh := hsq)]
    _ = vcomp (hcomp (cellId Tb.loose) F₁.counit) (vcomp (rightUnitor Tb.loose) Tb.counit
          (Category.id_comp (𝟙 d)) (Category.id_comp v)) (Category.comp_id (𝟙 d)) hsq := by
        rw [PseudoDoubleCategory.vcomp_assoc _ (hcomp Tb.counit (unitCell v))
            (leftUnitor (looseId d)) (f₂₃ := 𝟙 d) (g₂₃ := v),
          leftUnitor_looseId_eq_rightUnitor_looseId,
          PseudoDoubleCategory.rightUnitor_naturality Tb.counit]
    _ = _ := by
        rw [← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId Tb.loose) F₁.counit)
          (rightUnitor Tb.loose) Tb.counit (f₁₂ := 𝟙 d) (g₁₂ := f)]

/-- Under sliding along conjoints `Tb : Conjoint v` and `Ta : Conjoint u`, a cell
`α : Cell F₁.loose F₂.loose v u` corresponds to the canonical comparison
`((F₁.comp Tb).cast hsq).uniqueUpToIso (Ta.comp F₂)` iff it commutes with the counits. -/
theorem slideConjointEquiv_eq_uniqueUpToIso_iff
    {a b c d : D} {f : a ⟶ c} {g : b ⟶ d} {u : a ⟶ b} {v : c ⟶ d}
    (F₁ : Conjoint f) (F₂ : Conjoint g) (Ta : Conjoint u) (Tb : Conjoint v)
    (hsq : f ≫ v = u ≫ g) (α : Cell F₁.loose F₂.loose v u) :
    slideConjointEquiv Tb Ta α =
        (((F₁.comp Tb).cast hsq).uniqueUpToIso (Ta.comp F₂)).hom ↔
      vcomp α F₂.counit (Category.comp_id v) rfl =
        vcomp F₁.counit (unitCell v) (Category.id_comp v) hsq := by
  have hsq_lop : LooseOp.lopHom f ≫ LooseOp.lopHom v = LooseOp.lopHom u ≫ LooseOp.lopHom g :=
    congrArg LooseOp.lopHom hsq
  have h := slideCompanionEquiv_eq_uniqueUpToIso_iff
    ((Companion.looseOpEquivConjoint f).symm F₁)
    ((Companion.looseOpEquivConjoint g).symm F₂)
    ((Companion.looseOpEquivConjoint u).symm Ta)
    ((Companion.looseOpEquivConjoint v).symm Tb)
    hsq_lop (LooseOp.Cell.lop α)
  have hcmp :
      ((((Companion.looseOpEquivConjoint f).symm F₁).comp
            ((Companion.looseOpEquivConjoint v).symm Tb)).cast hsq_lop
        |>.uniqueUpToIso (((Companion.looseOpEquivConjoint u).symm Ta).comp
          ((Companion.looseOpEquivConjoint g).symm F₂))).hom.unlop =
        (((F₁.comp Tb).cast hsq).uniqueUpToIso (Ta.comp F₂)).hom := by
    refine Conjoint.eq_uniqueUpToIso_hom_of_counit ((F₁.comp Tb).cast hsq) (Ta.comp F₂) _ ?_
    have hc := congrArg LooseOp.Cell.unlop (Companion.uniqueUpToIso_hom_vcomp_counit
      ((((Companion.looseOpEquivConjoint f).symm F₁).comp
        ((Companion.looseOpEquivConjoint v).symm Tb)).cast hsq_lop)
      (((Companion.looseOpEquivConjoint u).symm Ta).comp
        ((Companion.looseOpEquivConjoint g).symm F₂)))
    rw [LooseOp.unlop_vcomp, Companion.cast_counit, LooseOp.unlop_cast,
      Companion.comp_counit, Companion.comp_counit,
      LooseOp.unlop_vcomp, LooseOp.unlop_vcomp, LooseOp.unlop_vcomp, LooseOp.unlop_vcomp,
      LooseOp.unlop_hcomp, LooseOp.unlop_hcomp, LooseOp.unlop_cellId, LooseOp.unlop_cellId,
      LooseOp.unlop_leftUnitor, LooseOp.unlop_leftUnitor] at hc
    rw [Conjoint.cast_counit, Conjoint.comp_counit, Conjoint.comp_counit]
    exact hc
  rw [slideConjointEquiv_eq_unlop_slideCompanionEquiv, ← hcmp]
  exact ⟨fun hs => congrArg LooseOp.Cell.unlop (h.mp (LooseOp.cell_ext hs)),
    fun hc => congrArg LooseOp.Cell.unlop (h.mpr (LooseOp.cell_ext hc))⟩

end Specializations

end

end TauCeti
