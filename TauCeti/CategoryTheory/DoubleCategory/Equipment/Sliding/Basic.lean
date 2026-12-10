/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Basic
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

All four bijections are natural in `m` and `n` with respect to globular cells, reduce to unitors
on identity companions/conjoints and on `unitCell f`, and respect `Companion.uniqueUpToIso`,
`Conjoint.uniqueUpToIso`, and frame `cast`. Their adjunction/mate interrelations and the framed
mate correspondence live in `TauCeti.CategoryTheory.DoubleCategory.Equipment.Sliding.Mate`.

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

@[simp]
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

/-- Composing `(Extension.ofCompanionRight m G).cell` with `α ▷ G.loose` and `G.counit`
recovers `α` up to right unitors. -/
theorem Extension.ofCompanionRight_cell_vcomp_hcomp_counit {a b c d : D}
    {f : a ⟶ c} {g : b ⟶ d} {m : Loose a b} {n : Loose c d}
    (G : Companion g) (α : Cell m n f g) :
    vcomp (Extension.ofCompanionRight m G).cell
        (vcomp (hcomp α G.counit) (rightUnitor n) (Category.comp_id f) (Category.comp_id (𝟙 d)))
        (Category.id_comp f) (Category.comp_id g) = α := by
  change vcomp (vcomp (rightUnitorInv m) (hcomp (cellId m) G.unit)
      (Category.id_comp (𝟙 a)) (Category.id_comp g))
    (vcomp (hcomp α G.counit) (rightUnitor n)
      (Category.comp_id f) (Category.comp_id (𝟙 d)))
    (Category.id_comp f) (Category.comp_id g) = α
  rw [← PseudoDoubleCategory.vcomp_assoc (vcomp (rightUnitorInv m) (hcomp (cellId m) G.unit)
        (Category.id_comp (𝟙 a)) (Category.id_comp g))
      (hcomp α G.counit) (rightUnitor n) (f₁₂ := f) (g₁₂ := g),
    PseudoDoubleCategory.vcomp_assoc (rightUnitorInv m) (hcomp (cellId m) G.unit)
      (hcomp α G.counit) (f₂₃ := f) (g₂₃ := g),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.id_comp g)
      (hh := Category.comp_id g),
    PseudoDoubleCategory.id_vcomp, G.unit_vcomp_counit,
    PseudoDoubleCategory.rightUnitorInv_vcomp_hcomp_unitCell_vcomp_rightUnitor]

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
    rw [slideCompanionEquiv_apply, Extension.ofCompanionRight_desc,
      PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.vcomp_id G.counit]
    change vcomp
        (vcomp (hcomp ((Restriction.ofCompanionLeft F n).lift α _ _) G.counit)
          (rightUnitor (F.loose ⊙ n)) (Category.comp_id (𝟙 a)) (Category.comp_id (𝟙 d)))
        (Restriction.ofCompanionLeft F n).cell (Category.id_comp f) (Category.id_comp (𝟙 d)) = _
    refine (PseudoDoubleCategory.vcomp_assoc _ (rightUnitor (F.loose ⊙ n))
        (Restriction.ofCompanionLeft F n).cell (Category.comp_id (𝟙 a)) (Category.comp_id (𝟙 d))
        (Category.id_comp f) (Category.id_comp (𝟙 d)) (Category.id_comp f)
        (Category.id_comp (𝟙 d)) (Category.id_comp f) (Category.id_comp (𝟙 d))).trans ?_
    have hr := PseudoDoubleCategory.rightUnitor_naturality (Restriction.ofCompanionLeft F n).cell
    change _ = vcomp (rightUnitor (F.loose ⊙ n)) (Restriction.ofCompanionLeft F n).cell _ _ at hr
    rw [← hr, PseudoDoubleCategory.unitCell_id d]
    refine (PseudoDoubleCategory.vcomp_assoc
        (hcomp ((Restriction.ofCompanionLeft F n).lift α (Category.id_comp f) (Category.comp_id g))
          G.counit)
        (hcomp (Restriction.ofCompanionLeft F n).cell (cellId (looseId d)))
        (rightUnitor n) (f₁₂ := f) (g₁₂ := 𝟙 d) (f₂₃ := f) (g₂₃ := 𝟙 d)).symm.trans ?_
    rw [← PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.comp_id g)
        (hh := Category.comp_id (𝟙 d)),
      PseudoDoubleCategory.vcomp_id]
    exact congrArg (vcomp · (rightUnitor n) (Category.comp_id f) (Category.comp_id (𝟙 d)))
      (congrArg (hcomp · G.counit) (Restriction.lift_vcomp _ _ _ _))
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

theorem slideCompanionEquiv_vcomp_ofCompanionLeft {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F : Companion f) (G : Companion g) (α : Cell m n f g) :
    vcomp (slideCompanionEquiv F G α) (Restriction.ofCompanionLeft F n).cell
        (Category.id_comp f) (Category.id_comp (𝟙 d)) =
      vcomp (hcomp α G.counit) (rightUnitor n) (Category.comp_id f) (Category.comp_id (𝟙 d)) :=
  (slideCompanionEquiv_eq_iff F G α _).mp rfl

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

@[simp]
theorem slideRestrictionEquiv_symm_apply {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F : Companion f) (G' : Conjoint g)
    (β : Globular m ((F.loose ⊙ n) ⊙ G'.loose)) :
    (slideRestrictionEquiv F G').symm β =
      vcomp β (Restriction.ofCompanionConjoint F n G').cell
        (Category.id_comp f) (Category.id_comp g) :=
  Restriction.homEquiv_apply (Restriction.ofCompanionConjoint F n G') m (𝟙 a) (𝟙 b)
    (Category.id_comp f) (Category.id_comp g) β

theorem slideRestrictionEquiv_eq_iff {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F : Companion f) (G' : Conjoint g)
    (α : Cell m n f g) (β : Globular m ((F.loose ⊙ n) ⊙ G'.loose)) :
    slideRestrictionEquiv F G' α = β ↔
      vcomp β (Restriction.ofCompanionConjoint F n G').cell
        (Category.id_comp f) (Category.id_comp g) = α := by
  rw [← (slideRestrictionEquiv F G').eq_symm_apply, slideRestrictionEquiv_symm_apply, eq_comm]

theorem slideRestrictionEquiv_vcomp_cell {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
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

@[simp]
theorem slideExtensionEquiv_symm_apply {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F' : Conjoint f) (G : Companion g)
    (β : Globular ((F'.loose ⊙ m) ⊙ G.loose) n) :
    (slideExtensionEquiv F' G).symm β =
      vcomp (Extension.ofConjointCompanion F' m G).cell β
        (Category.comp_id f) (Category.comp_id g) :=
  Extension.homEquiv_apply (Extension.ofConjointCompanion F' m G) n (𝟙 c) (𝟙 d)
    (Category.comp_id f) (Category.comp_id g) β

theorem slideExtensionEquiv_eq_iff {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F' : Conjoint f) (G : Companion g)
    (α : Cell m n f g) (β : Globular ((F'.loose ⊙ m) ⊙ G.loose) n) :
    slideExtensionEquiv F' G α = β ↔
      vcomp (Extension.ofConjointCompanion F' m G).cell β
        (Category.comp_id f) (Category.comp_id g) = α := by
  rw [← (slideExtensionEquiv F' G).eq_symm_apply, slideExtensionEquiv_symm_apply, eq_comm]

@[simp]
theorem cell_vcomp_slideExtensionEquiv {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F' : Conjoint f) (G : Companion g) (α : Cell m n f g) :
    vcomp (Extension.ofConjointCompanion F' m G).cell (slideExtensionEquiv F' G α)
        (Category.comp_id f) (Category.comp_id g) = α :=
  (congrArg (vcomp (Extension.ofConjointCompanion F' m G).cell · _ _)
    (slideExtensionEquiv_apply F' G α)).trans
    ((Extension.ofConjointCompanion F' m G).vcomp_desc α _ _)

/-- Tight duality exchanges `slideExtensionEquiv` in `D` with `slideRestrictionEquiv` in `Dᵒᵖ`. -/
theorem slideExtensionEquiv_eq_tightOp {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F' : Conjoint f) (G : Companion g) (α : Cell m n f g) :
    slideExtensionEquiv F' G α =
      (slideRestrictionEquiv ((Companion.tightOpEquivConjoint f).symm F')
        ((Conjoint.tightOpEquivCompanion g).symm G) (TightOp.Cell.op α)).unop := by
  refine (slideExtensionEquiv_eq_iff F' G α _).mpr ?_
  exact congrArg TightOp.Cell.unop
    (slideRestrictionEquiv_vcomp_cell ((Companion.tightOpEquivConjoint f).symm F')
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

@[simp]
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

private theorem extension_ofConjointLeft_cell_vcomp_hcomp_counit {a b c d : D}
    {f : a ⟶ c} {g : b ⟶ d} {m : Loose a b} {n : Loose c d}
    (F' : Conjoint f) (α : Cell m n f g) :
    vcomp (Extension.ofConjointLeft F' m).cell
        (vcomp (hcomp F'.counit α) (leftUnitor n) (Category.comp_id (𝟙 c)) (Category.comp_id g))
        (Category.comp_id f) (Category.id_comp g) = α := by
  change vcomp (vcomp (leftUnitorInv m) (hcomp F'.unit (cellId m))
      (Category.id_comp f) (Category.id_comp (𝟙 b)))
    (vcomp (hcomp F'.counit α) (leftUnitor n) (Category.comp_id (𝟙 c)) (Category.comp_id g))
    (Category.comp_id f) (Category.id_comp g) = α
  rw [← PseudoDoubleCategory.vcomp_assoc (vcomp (leftUnitorInv m) (hcomp F'.unit (cellId m))
        (Category.id_comp f) (Category.id_comp (𝟙 b)))
      (hcomp F'.counit α) (leftUnitor n) (f₁₂ := f) (g₁₂ := g),
    PseudoDoubleCategory.vcomp_assoc (leftUnitorInv m) (hcomp F'.unit (cellId m))
      (hcomp F'.counit α) (f₂₃ := f) (g₂₃ := g),
    ← PseudoDoubleCategory.interchange (hf := Category.comp_id f) (hg := Category.id_comp f)
      (hh := Category.id_comp g),
    PseudoDoubleCategory.id_vcomp, F'.unit_vcomp_counit,
    PseudoDoubleCategory.leftUnitorInv_vcomp_hcomp_unitCell_vcomp_leftUnitor]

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
  constructor
  · intro h
    subst h
    rw [slideConjointEquiv_apply, Extension.ofConjointLeft_desc,
      PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.vcomp_id F'.counit]
    change vcomp
        (vcomp (hcomp F'.counit ((Restriction.ofConjointRight n G').lift α _ _))
          (leftUnitor (n ⊙ G'.loose)) (Category.comp_id (𝟙 c)) (Category.comp_id (𝟙 b)))
        (Restriction.ofConjointRight n G').cell (Category.id_comp (𝟙 c)) (Category.id_comp g) = _
    refine (PseudoDoubleCategory.vcomp_assoc _ (leftUnitor (n ⊙ G'.loose))
        (Restriction.ofConjointRight n G').cell (Category.comp_id (𝟙 c)) (Category.comp_id (𝟙 b))
        (Category.id_comp (𝟙 c)) (Category.id_comp g) (Category.id_comp (𝟙 c)) (Category.id_comp g)
        (Category.id_comp (𝟙 c)) (Category.id_comp g)).trans ?_
    have hl := PseudoDoubleCategory.leftUnitor_naturality (Restriction.ofConjointRight n G').cell
    change _ = vcomp (leftUnitor (n ⊙ G'.loose)) (Restriction.ofConjointRight n G').cell _ _ at hl
    rw [← hl, PseudoDoubleCategory.unitCell_id c]
    refine (PseudoDoubleCategory.vcomp_assoc
        (hcomp F'.counit
          ((Restriction.ofConjointRight n G').lift α (Category.comp_id f) (Category.id_comp g)))
        (hcomp (cellId (looseId c)) (Restriction.ofConjointRight n G').cell)
        (leftUnitor n) (f₁₂ := 𝟙 c) (g₁₂ := g) (f₂₃ := 𝟙 c) (g₂₃ := g)).symm.trans ?_
    rw [← PseudoDoubleCategory.interchange (hf := Category.comp_id (𝟙 c)) (hg := Category.comp_id f)
        (hh := Category.id_comp g),
      PseudoDoubleCategory.vcomp_id]
    exact congrArg (vcomp · (leftUnitor n) (Category.comp_id (𝟙 c)) (Category.comp_id g))
      (congrArg (hcomp F'.counit ·) (Restriction.lift_vcomp _ _ _ _))
  · intro h
    refine ((slideConjointEquiv F' G').eq_symm_apply).mp (Eq.symm ?_)
    rw [slideConjointEquiv_symm_apply]
    refine (PseudoDoubleCategory.vcomp_assoc (Extension.ofConjointLeft F' m).cell β
        (Restriction.ofConjointRight n G').cell (Category.comp_id f) (Category.id_comp (𝟙 b))
        (Category.id_comp (𝟙 c)) (Category.id_comp g) (Category.comp_id f) (Category.id_comp g)
        (Category.comp_id f) (Category.id_comp g)).trans ?_
    exact (congrArg (vcomp (Extension.ofConjointLeft F' m).cell ·
        (Category.comp_id f) (Category.id_comp g)) h).trans
      (extension_ofConjointLeft_cell_vcomp_hcomp_counit F' α)

/-- Loose duality exchanges `slideConjointEquiv` in `D` with `slideCompanionEquiv` in
`LooseOp D`. -/
theorem slideConjointEquiv_eq_looseOp {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F' : Conjoint f) (G' : Conjoint g) (α : Cell m n f g) :
    slideConjointEquiv F' G' α =
      (slideCompanionEquiv ((Companion.looseOpEquivConjoint g).symm G')
        ((Companion.looseOpEquivConjoint f).symm F') (LooseOp.Cell.lop α)).unlop := by
  refine (slideConjointEquiv_eq_iff F' G' α _).mpr ?_
  exact congrArg LooseOp.Cell.unlop (slideCompanionEquiv_vcomp_ofCompanionLeft
    ((Companion.looseOpEquivConjoint g).symm G')
    ((Companion.looseOpEquivConjoint f).symm F') (LooseOp.Cell.lop α))

theorem slideConjointEquiv_vcomp_ofConjointRight {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F' : Conjoint f) (G' : Conjoint g) (α : Cell m n f g) :
    vcomp (slideConjointEquiv F' G' α) (Restriction.ofConjointRight n G').cell
        (Category.id_comp (𝟙 c)) (Category.id_comp g) =
      vcomp (hcomp F'.counit α) (leftUnitor n) (Category.comp_id (𝟙 c)) (Category.comp_id g) :=
  (slideConjointEquiv_eq_iff F' G' α _).mp rfl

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
  rw [slideCompanionEquiv_vcomp_ofCompanionLeft,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp φ (cellId G.loose)) (hcomp α G.counit)
      (rightUnitor n) (f₁₂ := f) (g₁₂ := 𝟙 d),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.id_comp g)
      (hh := Category.id_comp (𝟙 d)),
    PseudoDoubleCategory.id_vcomp]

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
  rw [slideCompanionEquiv_vcomp_ofCompanionLeft,
    PseudoDoubleCategory.vcomp_assoc (hcomp α G.counit) (rightUnitor n) ψ
      (f₂₃ := 𝟙 c) (g₂₃ := 𝟙 d),
    ← PseudoDoubleCategory.rightUnitor_naturality ψ,
    PseudoDoubleCategory.unitCell_id d,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp α G.counit) (hcomp ψ (cellId (looseId d)))
      (rightUnitor n') (f₁₂ := f) (g₁₂ := 𝟙 d),
    ← PseudoDoubleCategory.interchange (hf := Category.comp_id f) (hg := Category.comp_id g)
      (hh := Category.id_comp (𝟙 d)),
    PseudoDoubleCategory.vcomp_id]

@[simp]
theorem slideRestrictionEquiv_vcomp_left {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m' m : Loose a b} {n : Loose c d} (F : Companion f) (G' : Conjoint g)
    (φ : Globular m' m) (α : Cell m n f g) :
    slideRestrictionEquiv F G' (vcomp φ α (Category.id_comp f) (Category.id_comp g)) =
      Globular.comp φ (slideRestrictionEquiv F G' α) := by
  refine (slideRestrictionEquiv_eq_iff F G' _ _).mpr ?_
  rw [Globular.comp_def]
  refine (PseudoDoubleCategory.vcomp_assoc_right_globular_left φ (slideRestrictionEquiv F G' α)
      (Restriction.ofCompanionConjoint F n G').cell (Category.id_comp _) (Category.id_comp _)
      (Category.id_comp _) (Category.id_comp _)).trans ?_
  rw [slideRestrictionEquiv_vcomp_cell]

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
  rw [slideRestrictionEquiv_vcomp_cell]

@[simp]
theorem slideExtensionEquiv_vcomp_left {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m' m : Loose a b} {n : Loose c d} (F' : Conjoint f) (G : Companion g)
    (φ : Globular m' m) (α : Cell m n f g) :
    slideExtensionEquiv F' G (vcomp φ α (Category.id_comp f) (Category.id_comp g)) =
      Globular.comp (Globular.whiskerRight (Globular.whiskerLeft F'.loose φ) G.loose)
        (slideExtensionEquiv F' G α) := by
  refine (slideExtensionEquiv_eq_iff F' G _ _).mpr ?_
  rw [Globular.comp_def, Globular.whiskerRight_def, Globular.whiskerLeft_def]
  refine (PseudoDoubleCategory.vcomp_assoc_globular_middle
      (Extension.ofConjointCompanion F' m' G).cell
      (hcomp (hcomp (cellId F'.loose) φ) (cellId G.loose))
      (slideExtensionEquiv F' G α) _ _ _ _).trans ?_
  rw [Extension.ofConjointCompanion_cell_vcomp_hcomp F' G φ]
  refine (PseudoDoubleCategory.vcomp_assoc φ (Extension.ofConjointCompanion F' m G).cell
      (slideExtensionEquiv F' G α) (f₁₂ := f) (g₁₂ := g) (f₂₃ := f) (g₂₃ := g)).trans ?_
  rw [cell_vcomp_slideExtensionEquiv]

@[simp]
theorem slideExtensionEquiv_vcomp_right {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n n' : Loose c d} (F' : Conjoint f) (G : Companion g)
    (α : Cell m n f g) (ψ : Globular n n') :
    slideExtensionEquiv F' G (vcomp α ψ (Category.comp_id f) (Category.comp_id g)) =
      Globular.comp (slideExtensionEquiv F' G α) ψ := by
  refine (slideExtensionEquiv_eq_iff F' G _ _).mpr ?_
  rw [Globular.comp_def]
  refine (PseudoDoubleCategory.vcomp_assoc (Extension.ofConjointCompanion F' m G).cell
      (slideExtensionEquiv F' G α) ψ (Category.comp_id f) (Category.comp_id g)
      (Category.id_comp _) (Category.id_comp _) (Category.comp_id f) (Category.comp_id g)
      (Category.comp_id f) (Category.comp_id g)).symm.trans ?_
  rw [cell_vcomp_slideExtensionEquiv]

@[simp]
theorem slideConjointEquiv_vcomp_left {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m' m : Loose a b} {n : Loose c d} (F' : Conjoint f) (G' : Conjoint g)
    (φ : Globular m' m) (α : Cell m n f g) :
    slideConjointEquiv F' G' (vcomp φ α (Category.id_comp f) (Category.id_comp g)) =
      Globular.comp (Globular.whiskerLeft F'.loose φ) (slideConjointEquiv F' G' α) := by
  refine (slideConjointEquiv_eq_iff F' G' _ _).mpr ?_
  rw [Globular.comp_def, Globular.whiskerLeft_def]
  refine (PseudoDoubleCategory.vcomp_assoc_right_globular_left (hcomp (cellId F'.loose) φ)
      (slideConjointEquiv F' G' α) (Restriction.ofConjointRight n G').cell
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)).trans ?_
  rw [slideConjointEquiv_vcomp_ofConjointRight,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId F'.loose) φ) (hcomp F'.counit α)
      (leftUnitor n) (f₁₂ := 𝟙 c) (g₁₂ := g),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp (𝟙 c)) (hg := Category.id_comp f)
      (hh := Category.id_comp g),
    PseudoDoubleCategory.id_vcomp]

@[simp]
theorem slideConjointEquiv_vcomp_right {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n n' : Loose c d} (F' : Conjoint f) (G' : Conjoint g)
    (α : Cell m n f g) (ψ : Globular n n') :
    slideConjointEquiv F' G' (vcomp α ψ (Category.comp_id f) (Category.comp_id g)) =
      Globular.comp (slideConjointEquiv F' G' α) (Globular.whiskerRight ψ G'.loose) := by
  refine (slideConjointEquiv_eq_iff F' G' _ _).mpr ?_
  rw [Globular.comp_def, Globular.whiskerRight_def]
  refine (PseudoDoubleCategory.vcomp_assoc_right_globular_middle (slideConjointEquiv F' G' α)
      (hcomp ψ (cellId G'.loose)) (Restriction.ofConjointRight n' G').cell
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)).trans ?_
  rw [Restriction.hcomp_vcomp_ofConjointRight_cell ψ G']
  refine (PseudoDoubleCategory.vcomp_assoc (slideConjointEquiv F' G' α)
      (Restriction.ofConjointRight n G').cell ψ (f₁₂ := 𝟙 c) (g₁₂ := g)
      (f₂₃ := 𝟙 c) (g₂₃ := g)).symm.trans ?_
  rw [slideConjointEquiv_vcomp_ofConjointRight,
    PseudoDoubleCategory.vcomp_assoc (hcomp F'.counit α) (leftUnitor n) ψ
      (f₂₃ := 𝟙 c) (g₂₃ := 𝟙 d),
    ← PseudoDoubleCategory.leftUnitor_naturality ψ,
    PseudoDoubleCategory.unitCell_id c,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp F'.counit α) (hcomp (cellId (looseId c)) ψ)
      (leftUnitor n') (f₁₂ := 𝟙 c) (g₁₂ := g),
    ← PseudoDoubleCategory.interchange (hf := Category.comp_id (𝟙 c)) (hg := Category.comp_id f)
      (hh := Category.comp_id g),
    PseudoDoubleCategory.vcomp_id]

end Naturality

/-! ### Identities, unit cells, congruences, and frame casts -/

section Specializations

theorem slideCompanionEquiv_id_globular {a b : D} {m n : Loose a b} (α : Globular m n) :
    slideCompanionEquiv (Companion.id a) (Companion.id b) α =
      Globular.comp (rightUnitor m) (Globular.comp α (leftUnitorInv n)) := by
  refine (slideCompanionEquiv_eq_iff (Companion.id a) (Companion.id b) α _).mpr ?_
  rw [Globular.comp_def, Globular.comp_def]
  refine (congrArg (vcomp _ · (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
      (Restriction.ofCompanionLeft_cell (Companion.id a) n)).trans ?_
  simp only [Companion.id_loose, Companion.id_counit]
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

theorem slideRestrictionEquiv_id_globular {a b : D} {m n : Loose a b} (α : Globular m n) :
    slideRestrictionEquiv (Companion.id a) (Conjoint.id b) α =
      Globular.comp α
        (Globular.comp (leftUnitorInv n) (rightUnitorInv (looseId a ⊙ n))) := by
  refine (slideRestrictionEquiv_eq_iff (Companion.id a) (Conjoint.id b) α _).mpr ?_
  rw [Globular.comp_def, Globular.comp_def]
  refine (congrArg (vcomp _ · (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
      (Restriction.ofCompanionConjoint_cell_eq (Companion.id a) n (Conjoint.id b))).trans ?_
  simp only [Companion.id_loose, Companion.id_counit, Conjoint.id_loose, Conjoint.id_counit]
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

theorem slideExtensionEquiv_id_globular {a b : D} {m n : Loose a b} (α : Globular m n) :
    slideExtensionEquiv (Conjoint.id a) (Companion.id b) α =
      Globular.comp (Globular.comp (rightUnitor (looseId a ⊙ m)) (leftUnitor m)) α := by
  refine (slideExtensionEquiv_eq_iff (Conjoint.id a) (Companion.id b) α _).mpr ?_
  rw [Globular.comp_def, Globular.comp_def]
  refine (congrArg (vcomp · _ (Category.comp_id (𝟙 a)) (Category.comp_id (𝟙 b)))
      (Extension.ofConjointCompanion_cell_eq (Conjoint.id a) m (Companion.id b))).trans ?_
  simp only [Conjoint.id_unit, Companion.id_unit]
  change vcomp
      (vcomp (vcomp (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m))
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
        (hcomp (hcomp (cellId (looseId a)) (cellId m)) (cellId (looseId b)))
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
      (vcomp (vcomp (rightUnitor (looseId a ⊙ m)) (leftUnitor m)
          (Category.comp_id (𝟙 a)) (Category.comp_id (𝟙 b)))
        α (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
      (Category.comp_id (𝟙 a)) (Category.comp_id (𝟙 b)) = α
  rw [PseudoDoubleCategory.hcomp_cellId, PseudoDoubleCategory.hcomp_cellId,
    PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.vcomp_assoc
      (vcomp (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m)) _ _) _ α
      (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b),
    PseudoDoubleCategory.vcomp_assoc (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m)) _
      (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b),
    ← PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (looseId a ⊙ m))
      (rightUnitor (looseId a ⊙ m)) (leftUnitor m) (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b),
    PseudoDoubleCategory.rightUnitorInv_vcomp, PseudoDoubleCategory.id_vcomp,
    PseudoDoubleCategory.leftUnitorInv_vcomp, PseudoDoubleCategory.id_vcomp]

theorem slideConjointEquiv_id_globular {a b : D} {m n : Loose a b} (α : Globular m n) :
    slideConjointEquiv (Conjoint.id a) (Conjoint.id b) α =
      Globular.comp (leftUnitor m) (Globular.comp α (rightUnitorInv n)) := by
  refine (slideConjointEquiv_eq_iff (Conjoint.id a) (Conjoint.id b) α _).mpr ?_
  rw [Globular.comp_def, Globular.comp_def]
  refine (congrArg (vcomp _ · (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
      (Restriction.ofConjointRight_cell n (Conjoint.id b))).trans ?_
  simp only [Conjoint.id_loose, Conjoint.id_counit]
  change vcomp (vcomp (leftUnitor m)
        (vcomp α (rightUnitorInv n) (Category.comp_id (𝟙 a)) (Category.comp_id (𝟙 b)))
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
      (vcomp (hcomp (cellId n) (cellId (looseId b))) (rightUnitor n)
        (Category.comp_id (𝟙 a)) (Category.comp_id (𝟙 b)))
      (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)) =
    vcomp (hcomp (cellId (looseId a)) α) (leftUnitor n)
      (Category.comp_id (𝟙 a)) (Category.comp_id (𝟙 b))
  rw [← PseudoDoubleCategory.unitCell_id a, ← PseudoDoubleCategory.unitCell_id b,
    PseudoDoubleCategory.vcomp_assoc (leftUnitor m)
      (vcomp α (rightUnitorInv n) (Category.comp_id _) (Category.comp_id _)) _
      (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b),
    PseudoDoubleCategory.vcomp_assoc α (rightUnitorInv n) _ (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b),
    ← PseudoDoubleCategory.vcomp_assoc (rightUnitorInv n) (hcomp (cellId n) (unitCell (𝟙 b)))
      (rightUnitor n) (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b),
    PseudoDoubleCategory.rightUnitorInv_vcomp_hcomp_unitCell_vcomp_rightUnitor,
    PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.leftUnitor_naturality α]

/-- Under `slideCompanionEquiv F F`, `unitCell f` corresponds to the unitor isomorphism
`looseId a ⊙ F.loose ≅ F.loose ⊙ looseId c`. -/
@[simp]
theorem slideCompanionEquiv_unitCell {a c : D} {f : a ⟶ c} (F : Companion f) :
    slideCompanionEquiv F F (unitCell f) =
      Globular.comp (leftUnitor F.loose) (rightUnitorInv F.loose) := by
  refine (slideCompanionEquiv_eq_iff F F (unitCell f) _).mpr ?_
  rw [Globular.comp_def, Restriction.ofCompanionLeft_cell,
    PseudoDoubleCategory.vcomp_assoc (leftUnitor F.loose) (rightUnitorInv F.loose) _
      (f₂₃ := f) (g₂₃ := 𝟙 c),
    ← PseudoDoubleCategory.vcomp_assoc (rightUnitorInv F.loose)
      (hcomp F.counit (cellId (looseId c))) (leftUnitor (looseId c)) (f₁₂ := f) (g₁₂ := 𝟙 c),
    ← PseudoDoubleCategory.unitCell_id c,
    ← PseudoDoubleCategory.rightUnitorInv_naturality F.counit,
    PseudoDoubleCategory.vcomp_assoc F.counit (rightUnitorInv (looseId c)) (leftUnitor (looseId c))
      (f₂₃ := 𝟙 c) (g₂₃ := 𝟙 c),
    ← leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
    PseudoDoubleCategory.leftUnitorInv_vcomp, PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.leftUnitor_naturality F.counit,
    leftUnitor_looseId_eq_rightUnitor_looseId]

/-- Under `slideConjointEquiv F' F'`, `unitCell f` corresponds to the unitor isomorphism
`F'.loose ⊙ looseId a ≅ looseId c ⊙ F'.loose`. -/
@[simp]
theorem slideConjointEquiv_unitCell {a c : D} {f : a ⟶ c} (F' : Conjoint f) :
    slideConjointEquiv F' F' (unitCell f) =
      Globular.comp (rightUnitor F'.loose) (leftUnitorInv F'.loose) := by
  refine (slideConjointEquiv_eq_iff F' F' (unitCell f) _).mpr ?_
  rw [Globular.comp_def, Restriction.ofConjointRight_cell,
    PseudoDoubleCategory.vcomp_assoc (rightUnitor F'.loose) (leftUnitorInv F'.loose) _
      (f₂₃ := 𝟙 c) (g₂₃ := f),
    ← PseudoDoubleCategory.vcomp_assoc (leftUnitorInv F'.loose)
      (hcomp (cellId (looseId c)) F'.counit) (rightUnitor (looseId c)) (f₁₂ := 𝟙 c) (g₁₂ := f),
    ← PseudoDoubleCategory.unitCell_id c,
    ← PseudoDoubleCategory.leftUnitorInv_naturality F'.counit,
    PseudoDoubleCategory.vcomp_assoc F'.counit (leftUnitorInv (looseId c)) (rightUnitor (looseId c))
      (f₂₃ := 𝟙 c) (g₂₃ := 𝟙 c),
    leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
    PseudoDoubleCategory.rightUnitorInv_vcomp, PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.rightUnitor_naturality F'.counit,
    ← leftUnitor_looseId_eq_rightUnitor_looseId]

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
    rw [h1, slideCompanionEquiv_vcomp_ofCompanionLeft]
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
    (slideRestrictionEquiv_vcomp_cell F₁ G₁' α)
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
  refine (slideExtensionEquiv_eq_iff F₂' G₂ α _).mpr ?_
  rw [Globular.comp_def]
  refine (PseudoDoubleCategory.vcomp_assoc_globular_middle
      (Extension.ofConjointCompanion F₂' m G₂).cell
      (hcomp (hcomp (F₂'.uniqueUpToIso F₁').hom (cellId m)) (G₂.uniqueUpToIso G₁).hom)
      (slideExtensionEquiv F₁' G₁ α) _ _ _ _).trans ?_
  refine (congrArg (vcomp · (slideExtensionEquiv F₁' G₁ α)
      (Category.comp_id f) (Category.comp_id g)) ?_).trans
    (cell_vcomp_slideExtensionEquiv F₁' G₁ α)
  rw [Extension.ofConjointCompanion_cell_eq F₂' m G₂]
  change vcomp
      (vcomp (vcomp (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m))
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
        (hcomp (hcomp F₂'.unit (cellId m)) G₂.unit) (Category.id_comp f) (Category.id_comp g))
      (hcomp (hcomp (F₂'.uniqueUpToIso F₁').hom (cellId m)) (G₂.uniqueUpToIso G₁).hom)
      (Category.comp_id f) (Category.comp_id g) = _
  rw [PseudoDoubleCategory.vcomp_assoc (vcomp (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m))
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
      (hcomp (hcomp F₂'.unit (cellId m)) G₂.unit) _ (f₂₃ := f) (g₂₃ := g),
    ← PseudoDoubleCategory.interchange (hf := Category.comp_id f) (hg := Category.comp_id (𝟙 b))
      (hh := Category.comp_id g),
    ← PseudoDoubleCategory.interchange (hf := Category.comp_id f) (hg := Category.id_comp (𝟙 a))
      (hh := Category.id_comp (𝟙 b)),
    Conjoint.unit_vcomp_uniqueUpToIso_hom, Companion.unit_vcomp_uniqueUpToIso_hom,
    PseudoDoubleCategory.vcomp_id, Extension.ofConjointCompanion_cell_eq F₁' m G₁]

/-- Changing conjoints along `uniqueUpToIso` transforms `slideConjointEquiv` by whiskering. -/
theorem slideConjointEquiv_congr {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F₁' F₂' : Conjoint f) (G₁' G₂' : Conjoint g)
    (α : Cell m n f g) :
    slideConjointEquiv F₂' G₂' α =
      Globular.comp (Globular.whiskerRight (F₂'.uniqueUpToIso F₁').hom m)
        (Globular.comp (slideConjointEquiv F₁' G₁' α)
          (Globular.whiskerLeft n (G₁'.uniqueUpToIso G₂').hom)) := by
  refine (slideConjointEquiv_eq_iff F₂' G₂' α _).mpr ?_
  have h1 :
      vcomp (hcomp (cellId n) (G₁'.uniqueUpToIso G₂').hom)
          (Restriction.ofConjointRight n G₂').cell
          (Category.id_comp (𝟙 c)) (Category.id_comp g) =
        (Restriction.ofConjointRight n G₁').cell := by
    rw [Restriction.ofConjointRight_cell, Restriction.ofConjointRight_cell,
      ← PseudoDoubleCategory.vcomp_assoc _ (hcomp (cellId n) G₂'.counit) (rightUnitor n)
        (f₁₂ := 𝟙 c) (g₁₂ := g),
      ← PseudoDoubleCategory.interchange (hf := Category.id_comp (𝟙 c))
        (hg := Category.id_comp (𝟙 d)) (hh := Category.id_comp g),
      Conjoint.uniqueUpToIso_hom_vcomp_counit, PseudoDoubleCategory.id_vcomp]
  have h2 :
      vcomp (vcomp (slideConjointEquiv F₁' G₁' α) (hcomp (cellId n) (G₁'.uniqueUpToIso G₂').hom)
          (Category.id_comp (𝟙 c)) (Category.id_comp (𝟙 b)))
        (Restriction.ofConjointRight n G₂').cell (Category.id_comp (𝟙 c)) (Category.id_comp g) =
        vcomp (hcomp F₁'.counit α) (leftUnitor n)
          (Category.comp_id (𝟙 c)) (Category.comp_id g) := by
    refine (PseudoDoubleCategory.vcomp_assoc_right_globular_middle (slideConjointEquiv F₁' G₁' α)
        (hcomp (cellId n) (G₁'.uniqueUpToIso G₂').hom)
        (Restriction.ofConjointRight n G₂').cell _ _ _ _).trans ?_
    rw [h1, slideConjointEquiv_vcomp_ofConjointRight]
  rw [Globular.comp_def, Globular.comp_def, Globular.whiskerLeft_def, Globular.whiskerRight_def]
  refine (PseudoDoubleCategory.vcomp_assoc_right_globular_left
      (hcomp (F₂'.uniqueUpToIso F₁').hom (cellId m)) _
      (Restriction.ofConjointRight n G₂').cell _ _ _ _).trans ?_
  refine (congrArg (vcomp (hcomp (F₂'.uniqueUpToIso F₁').hom (cellId m)) ·
      (Category.id_comp (𝟙 c)) (Category.id_comp g)) h2).trans ?_
  rw [← PseudoDoubleCategory.vcomp_assoc (hcomp (F₂'.uniqueUpToIso F₁').hom (cellId m))
      (hcomp F₁'.counit α) (leftUnitor n) (f₁₂ := 𝟙 c) (g₁₂ := g),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp (𝟙 c)) (hg := Category.id_comp f)
      (hh := Category.id_comp g),
    PseudoDoubleCategory.id_vcomp, Conjoint.uniqueUpToIso_hom_vcomp_counit]

theorem slideCompanionEquiv_cast {a b c d : D} {f f' : a ⟶ c} {g g' : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F : Companion f) (G : Companion g)
    (hf : f = f') (hg : g = g') (α : Cell m n f g) :
    slideCompanionEquiv (F.cast hf) (G.cast hg) (α.cast hf hg) =
      slideCompanionEquiv F G α := by
  cases hf; cases hg
  refine (slideCompanionEquiv_eq_iff (F.cast rfl) (G.cast rfl) (α.cast rfl rfl) _).mpr ?_
  rw [Restriction.ofCompanionLeft_cell]
  simp only [Companion.cast_counit, Cell.cast_rfl]
  have h := slideCompanionEquiv_vcomp_ofCompanionLeft F G α
  rw [Restriction.ofCompanionLeft_cell] at h
  exact h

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
    (slideRestrictionEquiv_vcomp_cell F G' α)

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
    (cell_vcomp_slideExtensionEquiv F' G α)

theorem slideConjointEquiv_cast {a b c d : D} {f f' : a ⟶ c} {g g' : b ⟶ d}
    {m : Loose a b} {n : Loose c d} (F' : Conjoint f) (G' : Conjoint g)
    (hf : f = f') (hg : g = g') (α : Cell m n f g) :
    slideConjointEquiv (F'.cast hf) (G'.cast hg) (α.cast hf hg) =
      slideConjointEquiv F' G' α := by
  cases hf; cases hg
  refine (slideConjointEquiv_eq_iff (F'.cast rfl) (G'.cast rfl) (α.cast rfl rfl) _).mpr ?_
  rw [Restriction.ofConjointRight_cell]
  simp only [Conjoint.cast_counit, Cell.cast_rfl]
  have h := slideConjointEquiv_vcomp_ofConjointRight F' G' α
  rw [Restriction.ofConjointRight_cell] at h
  exact h

end Specializations

end

end TauCeti
