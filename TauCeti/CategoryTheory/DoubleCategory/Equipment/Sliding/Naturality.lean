/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Sliding.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Naturality and compatibilities of sliding bijections

This module establishes the naturality of `TauCeti.slideCompanions`, `TauCeti.slideRestrict`,
`TauCeti.slideExtend`, and `TauCeti.slideConjoints` in their loose endpoints with respect to
globular cells, as well as their compatibilities with transporting along tight equalities (`cast`),
canonical comparisons `uniqueUpToIso`, identity companions and conjoints, and unit cells.

## Main results

* `TauCeti.slideCompanions_vcomp_left`, `TauCeti.slideCompanions_vcomp_right`,
  `TauCeti.slideCompanions_symm_comp_left`, `TauCeti.slideCompanions_symm_comp_right` (and
  similarly for `slideRestrict`, `slideExtend`, and `slideConjoints`): naturality in loose
  endpoints.
* `TauCeti.slideCompanions_cast`, `TauCeti.slideRestrict_cast`, `TauCeti.slideExtend_cast`,
  `TauCeti.slideConjoints_cast`: transport along equalities of tight arrows.
* `TauCeti.slideCompanions_uniqueUpToIso`, `TauCeti.slideRestrict_uniqueUpToIso`,
  `TauCeti.slideExtend_uniqueUpToIso`, `TauCeti.slideConjoints_uniqueUpToIso`: compatibility with
  the canonical comparisons between companions and conjoints of the same tight arrow.
* `TauCeti.slideCompanions_id`, `TauCeti.slideRestrict_id`, `TauCeti.slideExtend_id`,
  `TauCeti.slideConjoints_id`: specialization to identity companions and conjoints.
* `TauCeti.slideCompanions_unitCell`, `TauCeti.slideRestrict_unitCell`,
  `TauCeti.slideExtend_unitCell`, `TauCeti.slideConjoints_unitCell`: images of unit cells.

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

section

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-! ### Private interchange helpers -/

private theorem leftUnitorInv_hcomp_unit_vcomp_whiskerLeft
    {a b c : D} {f : a ⟶ c} (F' : Conjoint f) {m' m : Loose a b} (η : Globular m' m) :
    vcomp (vcomp (leftUnitorInv m') (hcomp F'.unit (cellId m'))
          (Category.id_comp f) (Category.id_comp (𝟙 b)))
        (hcomp (cellId F'.loose) η) (Category.comp_id f) (Category.comp_id (𝟙 b)) =
      vcomp η (vcomp (leftUnitorInv m) (hcomp F'.unit (cellId m))
          (Category.id_comp f) (Category.id_comp (𝟙 b)))
        (Category.id_comp f) (Category.id_comp (𝟙 b)) := by
  conv_lhs =>
    rw [PseudoDoubleCategory.vcomp_assoc (leftUnitorInv m') (hcomp F'.unit (cellId m'))
        (hcomp (cellId F'.loose) η) (f₁₂ := f) (g₁₂ := 𝟙 b) (f₂₃ := f) (g₂₃ := 𝟙 b),
      ← PseudoDoubleCategory.interchange (hf := Category.comp_id f) (hg := Category.id_comp _)
        (hh := Category.id_comp _),
      PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp,
      ← PseudoDoubleCategory.id_vcomp F'.unit, ← PseudoDoubleCategory.vcomp_id η,
      PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.id_comp _)
        (hh := Category.id_comp _),
      ← PseudoDoubleCategory.unitCell_id a,
      ← PseudoDoubleCategory.vcomp_assoc (leftUnitorInv m') (hcomp (unitCell (𝟙 a)) η)
        (hcomp F'.unit (cellId m)) (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b) (f₂₃ := f) (g₂₃ := 𝟙 b),
      ← PseudoDoubleCategory.leftUnitorInv_naturality η,
      PseudoDoubleCategory.vcomp_assoc η (leftUnitorInv m) (hcomp F'.unit (cellId m))
        (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b) (f₂₃ := f) (g₂₃ := 𝟙 b)]

private theorem whiskerLeft_whiskerRight_vcomp_restrictCell
    {a b c d : D} {f : a ⟶ c} {g : b ⟶ d} (F : Companion f) (G' : Conjoint g)
    {n n' : Loose c d} (θ : Globular n n') :
    vcomp (hcomp (hcomp (cellId F.loose) θ) (cellId G'.loose))
        (vcomp
          (vcomp (hcomp (hcomp F.counit (cellId n')) G'.counit) (rightUnitor (looseId c ⊙ n'))
            (Category.comp_id f) (Category.comp_id g))
          (leftUnitor n') (Category.comp_id f) (Category.comp_id g))
        (Category.id_comp f) (Category.id_comp g) =
      vcomp
        (vcomp
          (vcomp (hcomp (hcomp F.counit (cellId n)) G'.counit) (rightUnitor (looseId c ⊙ n))
            (Category.comp_id f) (Category.comp_id g))
          (leftUnitor n) (Category.comp_id f) (Category.comp_id g))
        θ (Category.comp_id f) (Category.comp_id g) := by
  conv_lhs =>
    rw [← globular_vcomp_vcomp (hcomp (hcomp (cellId F.loose) θ) (cellId G'.loose)) _
        (leftUnitor n'),
      ← vcomp_vcomp_globular (hcomp (hcomp (cellId F.loose) θ) (cellId G'.loose))
        (hcomp (hcomp F.counit (cellId n')) G'.counit) (rightUnitor (looseId c ⊙ n')),
      ← PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.id_comp (𝟙 d))
        (hh := Category.id_comp g),
      PseudoDoubleCategory.id_vcomp,
      ← PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.id_comp _)
        (hh := Category.id_comp _),
      PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id,
      ← PseudoDoubleCategory.vcomp_id F.counit, ← PseudoDoubleCategory.id_vcomp θ,
      PseudoDoubleCategory.interchange (hf := Category.comp_id f) (hg := Category.id_comp _)
        (hh := Category.id_comp _),
      ← PseudoDoubleCategory.vcomp_id G'.counit,
      PseudoDoubleCategory.interchange (hf := Category.comp_id f) (hg := Category.id_comp _)
        (hh := Category.comp_id g),
      ← PseudoDoubleCategory.unitCell_id c, ← PseudoDoubleCategory.unitCell_id d,
      PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp F.counit (cellId n)) G'.counit)
        (hcomp (hcomp (unitCell (𝟙 c)) θ) (unitCell (𝟙 d))) (rightUnitor (looseId c ⊙ n'))
        (f₂₃ := 𝟙 c) (g₂₃ := 𝟙 d),
      PseudoDoubleCategory.rightUnitor_naturality (hcomp (unitCell (𝟙 c)) θ),
      ← PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp F.counit (cellId n)) G'.counit)
        (rightUnitor (looseId c ⊙ n)) (hcomp (unitCell (𝟙 c)) θ)
        (f₁₂ := f) (g₁₂ := g) (f₂₃ := 𝟙 c) (g₂₃ := 𝟙 d),
      vcomp_globular_vcomp (vcomp (hcomp (hcomp F.counit (cellId n)) G'.counit)
        (rightUnitor (looseId c ⊙ n)) _ _) (hcomp (unitCell (𝟙 c)) θ) (leftUnitor n'),
      PseudoDoubleCategory.leftUnitor_naturality θ,
      ← PseudoDoubleCategory.vcomp_assoc
        (vcomp (hcomp (hcomp F.counit (cellId n)) G'.counit) (rightUnitor (looseId c ⊙ n)) _ _)
        (leftUnitor n) θ (f₁₂ := f) (g₁₂ := g)]

private theorem extendCell_vcomp_whiskerLeft_whiskerRight
    {a b c d : D} {f : a ⟶ c} {g : b ⟶ d} (F' : Conjoint f) (G : Companion g)
    {m' m : Loose a b} (η : Globular m' m) :
    vcomp
        (vcomp
          (vcomp (leftUnitorInv m') (rightUnitorInv (looseId a ⊙ m'))
            (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
          (hcomp (hcomp F'.unit (cellId m')) G.unit) (Category.id_comp f) (Category.id_comp g))
        (hcomp (hcomp (cellId F'.loose) η) (cellId G.loose))
        (Category.comp_id f) (Category.comp_id g) =
      vcomp η
        (vcomp
          (vcomp (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m))
            (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
          (hcomp (hcomp F'.unit (cellId m)) G.unit) (Category.id_comp f) (Category.id_comp g))
        (Category.id_comp f) (Category.id_comp g) := by
  conv_lhs =>
    rw [PseudoDoubleCategory.vcomp_assoc
        (vcomp (leftUnitorInv m') (rightUnitorInv (looseId a ⊙ m')) _ _)
        (hcomp (hcomp F'.unit (cellId m')) G.unit)
        (hcomp (hcomp (cellId F'.loose) η) (cellId G.loose))
        (f₁₂ := f) (g₁₂ := g) (f₂₃ := f) (g₂₃ := g),
      ← PseudoDoubleCategory.interchange (hf := Category.comp_id f) (hg := Category.id_comp _)
        (hh := Category.comp_id g),
      PseudoDoubleCategory.vcomp_id,
      ← PseudoDoubleCategory.interchange (hf := Category.comp_id f) (hg := Category.id_comp _)
        (hh := Category.id_comp _),
      PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp,
      ← PseudoDoubleCategory.id_vcomp F'.unit, ← PseudoDoubleCategory.vcomp_id η,
      PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.id_comp _)
        (hh := Category.id_comp _),
      ← PseudoDoubleCategory.id_vcomp G.unit,
      PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.id_comp _)
        (hh := Category.id_comp g),
      ← PseudoDoubleCategory.unitCell_id a, ← PseudoDoubleCategory.unitCell_id b,
      ← PseudoDoubleCategory.vcomp_assoc
        (vcomp (leftUnitorInv m') (rightUnitorInv (looseId a ⊙ m')) _ _)
        (hcomp (hcomp (unitCell (𝟙 a)) η) (unitCell (𝟙 b)))
        (hcomp (hcomp F'.unit (cellId m)) G.unit)
        (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b) (f₂₃ := f) (g₂₃ := g),
      globular_vcomp_vcomp (leftUnitorInv m') (rightUnitorInv (looseId a ⊙ m'))
        (hcomp (hcomp (unitCell (𝟙 a)) η) (unitCell (𝟙 b))),
      ← PseudoDoubleCategory.rightUnitorInv_naturality (hcomp (unitCell (𝟙 a)) η),
      ← globular_vcomp_vcomp (leftUnitorInv m') (hcomp (unitCell (𝟙 a)) η)
        (rightUnitorInv (looseId a ⊙ m)),
      ← PseudoDoubleCategory.leftUnitorInv_naturality η,
      globular_vcomp_vcomp η (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m)),
      PseudoDoubleCategory.vcomp_assoc η
        (vcomp (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m)) _ _)
        (hcomp (hcomp F'.unit (cellId m)) G.unit)
        (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b) (f₂₃ := f) (g₂₃ := g)]

/-! ### Naturality in loose endpoints -/

section Naturality

/-- `slideCompanions` is natural with respect to globular precomposition on the left. -/
@[simp]
theorem slideCompanions_vcomp_left {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Companion g) {m' m : Loose a b} (n : Loose c d)
    (φ : Globular m' m) (α : Cell m n f g) :
    slideCompanions F G m' n (vcomp φ α (Category.id_comp f) (Category.id_comp g)) =
      Globular.comp (hcomp φ (cellId G.loose)) (slideCompanions F G m n α) := by
  refine (slideCompanions_eq_iff F G m' n _ _).mpr ?_
  rw [Globular.comp_def,
    ← vcomp_vcomp_globular (vcomp (rightUnitorInv m') (hcomp (cellId m') G.unit) _ _)
      (hcomp φ (cellId G.loose)) (slideCompanions F G m n α),
    rightUnitorInv_hcomp_unit_vcomp_whiskerRight G φ,
    globular_vcomp_vcomp φ (vcomp (rightUnitorInv m) (hcomp (cellId m) G.unit) _ _) _,
    globular_vcomp_vcomp φ _ (vcomp (hcomp F.counit (cellId n)) (leftUnitor n) _ _),
    ← slideCompanions_symm_apply F G m n, Equiv.symm_apply_apply]

/-- `slideCompanions` is natural with respect to globular postcomposition on the right. -/
@[simp]
theorem slideCompanions_vcomp_right {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Companion g) (m : Loose a b) {n n' : Loose c d}
    (α : Cell m n f g) (ψ : Globular n n') :
    slideCompanions F G m n' (vcomp α ψ (Category.comp_id f) (Category.comp_id g)) =
      Globular.comp (slideCompanions F G m n α) (hcomp (cellId F.loose) ψ) := by
  refine (slideCompanions_eq_iff F G m n' _ _).mpr ?_
  rw [Globular.comp_def,
    ← vcomp_vcomp_globular (vcomp (rightUnitorInv m) (hcomp (cellId m) G.unit) _ _)
      (slideCompanions F G m n α) (hcomp (cellId F.loose) ψ),
    PseudoDoubleCategory.vcomp_assoc
      (vcomp (vcomp (rightUnitorInv m) (hcomp (cellId m) G.unit) _ _)
        (slideCompanions F G m n α) _ _)
      (hcomp (cellId F.loose) ψ)
      (vcomp (hcomp F.counit (cellId n')) (leftUnitor n') _ _)
      (f₁₂ := 𝟙 a) (g₁₂ := g) (f₂₃ := f) (g₂₃ := 𝟙 d),
    whiskerLeft_vcomp_hcomp_counit_leftUnitor F ψ,
    ← vcomp_vcomp_globular
      (vcomp (vcomp (rightUnitorInv m) (hcomp (cellId m) G.unit) _ _)
        (slideCompanions F G m n α) _ _)
      (vcomp (hcomp F.counit (cellId n)) (leftUnitor n) _ _) ψ,
    ← slideCompanions_symm_apply F G m n, Equiv.symm_apply_apply]

/-- Inverse form of left globular naturality for `slideCompanions`. -/
theorem slideCompanions_symm_comp_left {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Companion g) {m' m : Loose a b} (n : Loose c d)
    (φ : Globular m' m) (β : Globular (m ⊙ G.loose) (F.loose ⊙ n)) :
    (slideCompanions F G m' n).symm (Globular.comp (hcomp φ (cellId G.loose)) β) =
      vcomp φ ((slideCompanions F G m n).symm β) (Category.id_comp f) (Category.id_comp g) := by
  rw [Equiv.symm_apply_eq, slideCompanions_vcomp_left, Equiv.apply_symm_apply]

/-- Inverse form of right globular naturality for `slideCompanions`. -/
theorem slideCompanions_symm_comp_right {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Companion g) (m : Loose a b) {n n' : Loose c d}
    (β : Globular (m ⊙ G.loose) (F.loose ⊙ n)) (ψ : Globular n n') :
    (slideCompanions F G m n').symm (Globular.comp β (hcomp (cellId F.loose) ψ)) =
      vcomp ((slideCompanions F G m n).symm β) ψ (Category.comp_id f) (Category.comp_id g) := by
  rw [Equiv.symm_apply_eq, slideCompanions_vcomp_right, Equiv.apply_symm_apply]

/-- `slideRestrict` is natural with respect to globular precomposition on the left. -/
@[simp]
theorem slideRestrict_vcomp_left {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G' : Conjoint g) {m' m : Loose a b} (n : Loose c d)
    (φ : Globular m' m) (α : Cell m n f g) :
    slideRestrict F G' m' n (vcomp φ α (Category.id_comp f) (Category.id_comp g)) =
      Globular.comp φ (slideRestrict F G' m n α) := by
  refine (slideRestrict_eq_iff F G' m' n _ _).mpr ?_
  rw [Globular.comp_def,
    globular_vcomp_vcomp φ (slideRestrict F G' m n α) _,
    ← slideRestrict_symm_apply F G' m n, Equiv.symm_apply_apply]

/-- `slideRestrict` is natural with respect to globular postcomposition on the right. -/
@[simp]
theorem slideRestrict_vcomp_right {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G' : Conjoint g) (m : Loose a b) {n n' : Loose c d}
    (α : Cell m n f g) (ψ : Globular n n') :
    slideRestrict F G' m n' (vcomp α ψ (Category.comp_id f) (Category.comp_id g)) =
      Globular.comp (slideRestrict F G' m n α)
        (hcomp (hcomp (cellId F.loose) ψ) (cellId G'.loose)) := by
  refine (slideRestrict_eq_iff F G' m n' _ _).mpr ?_
  rw [Globular.comp_def,
    globular_vcomp_vcomp (slideRestrict F G' m n α)
      (hcomp (hcomp (cellId F.loose) ψ) (cellId G'.loose)) _,
    whiskerLeft_whiskerRight_vcomp_restrictCell F G' ψ,
    ← globular_vcomp_vcomp (slideRestrict F G' m n α) _ ψ,
    ← slideRestrict_symm_apply F G' m n, Equiv.symm_apply_apply]

/-- Inverse form of left globular naturality for `slideRestrict`. -/
theorem slideRestrict_symm_comp_left {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G' : Conjoint g) {m' m : Loose a b} (n : Loose c d)
    (φ : Globular m' m) (ψ : Globular m ((F.loose ⊙ n) ⊙ G'.loose)) :
    (slideRestrict F G' m' n).symm (Globular.comp φ ψ) =
      vcomp φ ((slideRestrict F G' m n).symm ψ) (Category.id_comp f) (Category.id_comp g) := by
  rw [Equiv.symm_apply_eq, slideRestrict_vcomp_left, Equiv.apply_symm_apply]

/-- Inverse form of right globular naturality for `slideRestrict`. -/
theorem slideRestrict_symm_comp_right {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G' : Conjoint g) (m : Loose a b) {n n' : Loose c d}
    (φ : Globular m ((F.loose ⊙ n) ⊙ G'.loose)) (ψ : Globular n n') :
    (slideRestrict F G' m n').symm
        (Globular.comp φ (hcomp (hcomp (cellId F.loose) ψ) (cellId G'.loose))) =
      vcomp ((slideRestrict F G' m n).symm φ) ψ (Category.comp_id f) (Category.comp_id g) := by
  rw [Equiv.symm_apply_eq, slideRestrict_vcomp_right, Equiv.apply_symm_apply]

/-- `slideExtend` is natural with respect to globular precomposition on the left. -/
@[simp]
theorem slideExtend_vcomp_left {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F' : Conjoint f) (G : Companion g) {m' m : Loose a b} (n : Loose c d)
    (φ : Globular m' m) (α : Cell m n f g) :
    slideExtend F' G m' n (vcomp φ α (Category.id_comp f) (Category.id_comp g)) =
      Globular.comp (hcomp (hcomp (cellId F'.loose) φ) (cellId G.loose))
        (slideExtend F' G m n α) := by
  refine (slideExtend_eq_iff F' G m' n _ _).mpr ?_
  rw [Globular.comp_def,
    ← vcomp_vcomp_globular _ (hcomp (hcomp (cellId F'.loose) φ) (cellId G.loose))
      (slideExtend F' G m n α),
    extendCell_vcomp_whiskerLeft_whiskerRight F' G φ,
    globular_vcomp_vcomp φ _ (slideExtend F' G m n α),
    ← slideExtend_symm_apply F' G m n, Equiv.symm_apply_apply]

/-- `slideExtend` is natural with respect to globular postcomposition on the right. -/
@[simp]
theorem slideExtend_vcomp_right {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F' : Conjoint f) (G : Companion g) (m : Loose a b) {n n' : Loose c d}
    (α : Cell m n f g) (ψ : Globular n n') :
    slideExtend F' G m n' (vcomp α ψ (Category.comp_id f) (Category.comp_id g)) =
      Globular.comp (slideExtend F' G m n α) ψ := by
  refine (slideExtend_eq_iff F' G m n' _ _).mpr ?_
  rw [Globular.comp_def,
    ← vcomp_globular_vcomp _ (slideExtend F' G m n α) ψ,
    ← slideExtend_symm_apply F' G m n, Equiv.symm_apply_apply]

/-- Inverse form of left globular naturality for `slideExtend`. -/
theorem slideExtend_symm_comp_left {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F' : Conjoint f) (G : Companion g) {m' m : Loose a b} (n : Loose c d)
    (φ : Globular m' m) (ψ : Globular ((F'.loose ⊙ m) ⊙ G.loose) n) :
    (slideExtend F' G m' n).symm
        (Globular.comp (hcomp (hcomp (cellId F'.loose) φ) (cellId G.loose)) ψ) =
      vcomp φ ((slideExtend F' G m n).symm ψ) (Category.id_comp f) (Category.id_comp g) := by
  rw [Equiv.symm_apply_eq, slideExtend_vcomp_left, Equiv.apply_symm_apply]

/-- Inverse form of right globular naturality for `slideExtend`. -/
theorem slideExtend_symm_comp_right {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F' : Conjoint f) (G : Companion g) (m : Loose a b) {n n' : Loose c d}
    (φ : Globular ((F'.loose ⊙ m) ⊙ G.loose) n) (ψ : Globular n n') :
    (slideExtend F' G m n').symm (Globular.comp φ ψ) =
      vcomp ((slideExtend F' G m n).symm φ) ψ (Category.comp_id f) (Category.comp_id g) := by
  rw [Equiv.symm_apply_eq, slideExtend_vcomp_right, Equiv.apply_symm_apply]

/-- `slideConjoints` is natural with respect to globular precomposition on the left. -/
@[simp]
theorem slideConjoints_vcomp_left {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F' : Conjoint f) (G' : Conjoint g) {m' m : Loose a b} (n : Loose c d)
    (φ : Globular m' m) (α : Cell m n f g) :
    slideConjoints F' G' m' n (vcomp φ α (Category.id_comp f) (Category.id_comp g)) =
      Globular.comp (hcomp (cellId F'.loose) φ) (slideConjoints F' G' m n α) := by
  refine (slideConjoints_eq_iff F' G' m' n _ _).mpr ?_
  rw [Globular.comp_def,
    ← vcomp_vcomp_globular (vcomp (leftUnitorInv m') (hcomp F'.unit (cellId m')) _ _)
      (hcomp (cellId F'.loose) φ) (slideConjoints F' G' m n α),
    leftUnitorInv_hcomp_unit_vcomp_whiskerLeft F' φ,
    globular_vcomp_vcomp φ (vcomp (leftUnitorInv m) (hcomp F'.unit (cellId m)) _ _) _,
    globular_vcomp_vcomp φ _ (vcomp (hcomp (cellId n) G'.counit) (rightUnitor n) _ _),
    ← slideConjoints_symm_apply F' G' m n, Equiv.symm_apply_apply]

/-- `slideConjoints` is natural with respect to globular postcomposition on the right. -/
@[simp]
theorem slideConjoints_vcomp_right {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F' : Conjoint f) (G' : Conjoint g) (m : Loose a b) {n n' : Loose c d}
    (α : Cell m n f g) (ψ : Globular n n') :
    slideConjoints F' G' m n' (vcomp α ψ (Category.comp_id f) (Category.comp_id g)) =
      Globular.comp (slideConjoints F' G' m n α) (hcomp ψ (cellId G'.loose)) := by
  refine (slideConjoints_eq_iff F' G' m n' _ _).mpr ?_
  rw [Globular.comp_def,
    ← vcomp_vcomp_globular (vcomp (leftUnitorInv m) (hcomp F'.unit (cellId m)) _ _)
      (slideConjoints F' G' m n α) (hcomp ψ (cellId G'.loose)),
    PseudoDoubleCategory.vcomp_assoc
      (vcomp (vcomp (leftUnitorInv m) (hcomp F'.unit (cellId m)) _ _)
        (slideConjoints F' G' m n α) _ _)
      (hcomp ψ (cellId G'.loose))
      (vcomp (hcomp (cellId n') G'.counit) (rightUnitor n') _ _)
      (f₁₂ := f) (g₁₂ := 𝟙 b) (f₂₃ := 𝟙 c) (g₂₃ := g),
    whiskerRight_vcomp_hcomp_counit_rightUnitor G' ψ,
    ← vcomp_vcomp_globular
      (vcomp (vcomp (leftUnitorInv m) (hcomp F'.unit (cellId m)) _ _)
        (slideConjoints F' G' m n α) _ _)
      (vcomp (hcomp (cellId n) G'.counit) (rightUnitor n) _ _) ψ,
    ← slideConjoints_symm_apply F' G' m n, Equiv.symm_apply_apply]

/-- Inverse form of left globular naturality for `slideConjoints`. -/
theorem slideConjoints_symm_comp_left {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F' : Conjoint f) (G' : Conjoint g) {m' m : Loose a b} (n : Loose c d)
    (φ : Globular m' m) (γ : Globular (F'.loose ⊙ m) (n ⊙ G'.loose)) :
    (slideConjoints F' G' m' n).symm (Globular.comp (hcomp (cellId F'.loose) φ) γ) =
      vcomp φ ((slideConjoints F' G' m n).symm γ) (Category.id_comp f) (Category.id_comp g) := by
  rw [Equiv.symm_apply_eq, slideConjoints_vcomp_left, Equiv.apply_symm_apply]

/-- Inverse form of right globular naturality for `slideConjoints`. -/
theorem slideConjoints_symm_comp_right {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F' : Conjoint f) (G' : Conjoint g) (m : Loose a b) {n n' : Loose c d}
    (γ : Globular (F'.loose ⊙ m) (n ⊙ G'.loose)) (ψ : Globular n n') :
    (slideConjoints F' G' m n').symm (Globular.comp γ (hcomp ψ (cellId G'.loose))) =
      vcomp ((slideConjoints F' G' m n).symm γ) ψ (Category.comp_id f) (Category.comp_id g) := by
  rw [Equiv.symm_apply_eq, slideConjoints_vcomp_right, Equiv.apply_symm_apply]

end Naturality

/-! ### Compatibility with `cast`, `uniqueUpToIso`, identities, and unit cells -/

section Compatibility

/-- Transporting `slideCompanions` along tight equalities acts trivially on the underlying
globular cell. -/
theorem slideCompanions_cast {a b c d : D} {f₁ f₂ : a ⟶ c} {g₁ g₂ : b ⟶ d}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (F : Companion f₁) (G : Companion g₁)
    (m : Loose a b) (n : Loose c d) (α : Cell m n f₁ g₁) :
    slideCompanions (F.cast hf) (G.cast hg) m n (α.cast hf hg) =
      slideCompanions F G m n α := by
  refine (slideCompanions_eq_iff (F.cast hf) (G.cast hg) m n _ _).mpr ?_
  subst hf; subst hg
  simp [← slideCompanions_symm_apply]

/-- Transporting `slideRestrict` along tight equalities acts trivially on the underlying
globular cell. -/
theorem slideRestrict_cast {a b c d : D} {f₁ f₂ : a ⟶ c} {g₁ g₂ : b ⟶ d}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (F : Companion f₁) (G' : Conjoint g₁)
    (m : Loose a b) (n : Loose c d) (α : Cell m n f₁ g₁) :
    slideRestrict (F.cast hf) (G'.cast hg) m n (α.cast hf hg) =
      slideRestrict F G' m n α := by
  refine (slideRestrict_eq_iff (F.cast hf) (G'.cast hg) m n _ _).mpr ?_
  subst hf; subst hg
  simp [← slideRestrict_symm_apply]

/-- Transporting `slideExtend` along tight equalities acts trivially on the underlying
globular cell. -/
theorem slideExtend_cast {a b c d : D} {f₁ f₂ : a ⟶ c} {g₁ g₂ : b ⟶ d}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (F' : Conjoint f₁) (G : Companion g₁)
    (m : Loose a b) (n : Loose c d) (α : Cell m n f₁ g₁) :
    slideExtend (F'.cast hf) (G.cast hg) m n (α.cast hf hg) =
      slideExtend F' G m n α := by
  refine (slideExtend_eq_iff (F'.cast hf) (G.cast hg) m n _ _).mpr ?_
  subst hf; subst hg
  simp [← slideExtend_symm_apply]

/-- Transporting `slideConjoints` along tight equalities acts trivially on the underlying
globular cell. -/
theorem slideConjoints_cast {a b c d : D} {f₁ f₂ : a ⟶ c} {g₁ g₂ : b ⟶ d}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (F' : Conjoint f₁) (G' : Conjoint g₁)
    (m : Loose a b) (n : Loose c d) (α : Cell m n f₁ g₁) :
    slideConjoints (F'.cast hf) (G'.cast hg) m n (α.cast hf hg) =
      slideConjoints F' G' m n α := by
  refine (slideConjoints_eq_iff (F'.cast hf) (G'.cast hg) m n _ _).mpr ?_
  subst hf; subst hg
  simp [← slideConjoints_symm_apply]

/-- Changing companions along `Companion.uniqueUpToIso` conjugates `slideCompanions` by the
corresponding canonical globular isomorphisms. -/
theorem slideCompanions_uniqueUpToIso {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F₁ F₂ : Companion f) (G₁ G₂ : Companion g)
    (m : Loose a b) (n : Loose c d) (α : Cell m n f g) :
    slideCompanions F₂ G₂ m n α =
      Globular.comp (hcomp (cellId m) (G₁.uniqueUpToIso G₂).inv)
        (Globular.comp (slideCompanions F₁ G₁ m n α)
          (hcomp (F₁.uniqueUpToIso F₂).hom (cellId n))) := by
  refine (slideCompanions_eq_iff F₂ G₂ m n _ _).mpr ?_
  have huG :
      vcomp G₂.unit (G₁.uniqueUpToIso G₂).inv (Category.comp_id _) (Category.comp_id _) =
        G₁.unit := by
    rw [Companion.uniqueUpToIso_inv]
    exact G₂.unit_vcomp_uniqueUpToIso_hom G₁
  have hL :
      vcomp (vcomp (rightUnitorInv m) (hcomp (cellId m) G₂.unit)
            (Category.id_comp (𝟙 a)) (Category.id_comp g))
          (hcomp (cellId m) (G₁.uniqueUpToIso G₂).inv)
          (Category.comp_id (𝟙 a)) (Category.comp_id g) =
        vcomp (rightUnitorInv m) (hcomp (cellId m) G₁.unit)
          (Category.id_comp (𝟙 a)) (Category.id_comp g) := by
    rw [PseudoDoubleCategory.vcomp_assoc (rightUnitorInv m) (hcomp (cellId m) G₂.unit) _
        (f₁₂ := 𝟙 a) (g₁₂ := g) (f₂₃ := 𝟙 a) (g₂₃ := g),
      ← PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
        (hh := Category.comp_id _),
      PseudoDoubleCategory.vcomp_id, huG]
  have hR :
      vcomp (hcomp (F₁.uniqueUpToIso F₂).hom (cellId n))
          (vcomp (hcomp F₂.counit (cellId n)) (leftUnitor n)
            (Category.comp_id f) (Category.comp_id (𝟙 d)))
          (Category.id_comp f) (Category.id_comp (𝟙 d)) =
        vcomp (hcomp F₁.counit (cellId n)) (leftUnitor n)
          (Category.comp_id f) (Category.comp_id (𝟙 d)) := by
    rw [← PseudoDoubleCategory.vcomp_assoc (hcomp (F₁.uniqueUpToIso F₂).hom (cellId n))
        (hcomp F₂.counit (cellId n)) (leftUnitor n) (f₁₂ := f) (g₁₂ := 𝟙 d),
      ← PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.comp_id _)
        (hh := Category.id_comp _),
      PseudoDoubleCategory.vcomp_id, F₁.uniqueUpToIso_hom_vcomp_counit F₂]
  rw [Globular.comp_def, Globular.comp_def,
    ← vcomp_vcomp_globular (vcomp (rightUnitorInv m) (hcomp (cellId m) G₂.unit) _ _)
      (hcomp (cellId m) (G₁.uniqueUpToIso G₂).inv) _,
    hL,
    ← vcomp_globular_vcomp (vcomp (rightUnitorInv m) (hcomp (cellId m) G₁.unit) _ _)
      (slideCompanions F₁ G₁ m n α) (hcomp (F₁.uniqueUpToIso F₂).hom (cellId n)),
    vcomp_globular_vcomp
      (vcomp (vcomp (rightUnitorInv m) (hcomp (cellId m) G₁.unit) _ _)
        (slideCompanions F₁ G₁ m n α) _ _)
      (hcomp (F₁.uniqueUpToIso F₂).hom (cellId n))
      (vcomp (hcomp F₂.counit (cellId n)) (leftUnitor n) _ _),
    hR, ← slideCompanions_symm_apply F₁ G₁ m n, Equiv.symm_apply_apply]

/-- Changing the companion and conjoint along `uniqueUpToIso` composes `slideRestrict` with the
corresponding canonical globular isomorphisms. -/
theorem slideRestrict_uniqueUpToIso {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F₁ F₂ : Companion f) (G₁' G₂' : Conjoint g)
    (m : Loose a b) (n : Loose c d) (α : Cell m n f g) :
    slideRestrict F₂ G₂' m n α =
      Globular.comp (slideRestrict F₁ G₁' m n α)
        (hcomp (hcomp (F₁.uniqueUpToIso F₂).hom (cellId n)) (G₁'.uniqueUpToIso G₂').hom) := by
  refine (slideRestrict_eq_iff F₂ G₂' m n _ _).mpr ?_
  have hR :
      vcomp (hcomp (hcomp (F₁.uniqueUpToIso F₂).hom (cellId n)) (G₁'.uniqueUpToIso G₂').hom)
          (hcomp (hcomp F₂.counit (cellId n)) G₂'.counit)
          (Category.id_comp f) (Category.id_comp g) =
        hcomp (hcomp F₁.counit (cellId n)) G₁'.counit := by
    rw [← PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.id_comp _)
        (hh := Category.id_comp g),
      ← PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.id_comp _)
        (hh := Category.id_comp _),
      F₁.uniqueUpToIso_hom_vcomp_counit F₂, G₁'.uniqueUpToIso_hom_vcomp_counit G₂',
      PseudoDoubleCategory.vcomp_id]
  rw [Globular.comp_def,
    globular_vcomp_vcomp (slideRestrict F₁ G₁' m n α) _ _,
    ← globular_vcomp_vcomp _ _ (leftUnitor n),
    ← PseudoDoubleCategory.vcomp_assoc _
      (hcomp (hcomp F₂.counit (cellId n)) G₂'.counit) (rightUnitor (looseId c ⊙ n))
      (f₁₂ := f) (g₁₂ := g) (f₂₃ := f) (g₂₃ := g),
    hR, ← slideRestrict_symm_apply F₁ G₁' m n, Equiv.symm_apply_apply]

/-- Changing the conjoint and companion along `uniqueUpToIso` precomposes `slideExtend` with the
corresponding canonical globular isomorphisms. -/
theorem slideExtend_uniqueUpToIso {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F₁' F₂' : Conjoint f) (G₁ G₂ : Companion g)
    (m : Loose a b) (n : Loose c d) (α : Cell m n f g) :
    slideExtend F₂' G₂ m n α =
      Globular.comp
        (hcomp (hcomp (F₁'.uniqueUpToIso F₂').inv (cellId m)) (G₁.uniqueUpToIso G₂).inv)
        (slideExtend F₁' G₁ m n α) := by
  refine (slideExtend_eq_iff F₂' G₂ m n _ _).mpr ?_
  have huF : vcomp F₂'.unit (F₁'.uniqueUpToIso F₂').inv
      (Category.comp_id _) (Category.comp_id _) = F₁'.unit := by
    rw [Conjoint.uniqueUpToIso_inv]
    exact F₂'.unit_vcomp_uniqueUpToIso_hom F₁'
  have huG : vcomp G₂.unit (G₁.uniqueUpToIso G₂).inv
      (Category.comp_id _) (Category.comp_id _) = G₁.unit := by
    rw [Companion.uniqueUpToIso_inv]
    exact G₂.unit_vcomp_uniqueUpToIso_hom G₁
  have hL :
      vcomp (hcomp (hcomp F₂'.unit (cellId m)) G₂.unit)
          (hcomp (hcomp (F₁'.uniqueUpToIso F₂').inv (cellId m)) (G₁.uniqueUpToIso G₂).inv)
          (Category.comp_id f) (Category.comp_id g) =
        hcomp (hcomp F₁'.unit (cellId m)) G₁.unit := by
    rw [← PseudoDoubleCategory.interchange (hf := Category.comp_id f) (hg := Category.id_comp _)
        (hh := Category.comp_id g),
      ← PseudoDoubleCategory.interchange (hf := Category.comp_id f) (hg := Category.id_comp _)
        (hh := Category.id_comp _),
      huF, huG, PseudoDoubleCategory.vcomp_id]
  rw [Globular.comp_def,
    ← vcomp_vcomp_globular _
      (hcomp (hcomp (F₁'.uniqueUpToIso F₂').inv (cellId m)) (G₁.uniqueUpToIso G₂).inv) _,
    PseudoDoubleCategory.vcomp_assoc
      (vcomp (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m)) _ _)
      (hcomp (hcomp F₂'.unit (cellId m)) G₂.unit) _
      (f₁₂ := f) (g₁₂ := g) (f₂₃ := f) (g₂₃ := g),
    hL, ← slideExtend_symm_apply F₁' G₁ m n, Equiv.symm_apply_apply]

/-- Changing conjoints along `Conjoint.uniqueUpToIso` conjugates `slideConjoints` by the
corresponding canonical globular isomorphisms. -/
theorem slideConjoints_uniqueUpToIso {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F₁' F₂' : Conjoint f) (G₁' G₂' : Conjoint g)
    (m : Loose a b) (n : Loose c d) (α : Cell m n f g) :
    slideConjoints F₂' G₂' m n α =
      Globular.comp (hcomp (F₁'.uniqueUpToIso F₂').inv (cellId m))
        (Globular.comp (slideConjoints F₁' G₁' m n α)
          (hcomp (cellId n) (G₁'.uniqueUpToIso G₂').hom)) := by
  refine (slideConjoints_eq_iff F₂' G₂' m n _ _).mpr ?_
  have huF :
      vcomp F₂'.unit (F₁'.uniqueUpToIso F₂').inv (Category.comp_id _) (Category.comp_id _) =
        F₁'.unit := by
    rw [Conjoint.uniqueUpToIso_inv]
    exact F₂'.unit_vcomp_uniqueUpToIso_hom F₁'
  have hL :
      vcomp (vcomp (leftUnitorInv m) (hcomp F₂'.unit (cellId m))
            (Category.id_comp f) (Category.id_comp (𝟙 b)))
          (hcomp (F₁'.uniqueUpToIso F₂').inv (cellId m))
          (Category.comp_id f) (Category.comp_id (𝟙 b)) =
        vcomp (leftUnitorInv m) (hcomp F₁'.unit (cellId m))
          (Category.id_comp f) (Category.id_comp (𝟙 b)) := by
    rw [PseudoDoubleCategory.vcomp_assoc (leftUnitorInv m) (hcomp F₂'.unit (cellId m)) _
        (f₁₂ := f) (g₁₂ := 𝟙 b) (f₂₃ := f) (g₂₃ := 𝟙 b),
      ← PseudoDoubleCategory.interchange (hf := Category.comp_id f) (hg := Category.id_comp _)
        (hh := Category.id_comp _),
      PseudoDoubleCategory.vcomp_id, huF]
  have hR :
      vcomp (hcomp (cellId n) (G₁'.uniqueUpToIso G₂').hom)
          (vcomp (hcomp (cellId n) G₂'.counit) (rightUnitor n)
            (Category.comp_id (𝟙 c)) (Category.comp_id g))
          (Category.id_comp (𝟙 c)) (Category.id_comp g) =
        vcomp (hcomp (cellId n) G₁'.counit) (rightUnitor n)
          (Category.comp_id (𝟙 c)) (Category.comp_id g) := by
    rw [← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId n) (G₁'.uniqueUpToIso G₂').hom)
        (hcomp (cellId n) G₂'.counit) (rightUnitor n) (f₁₂ := 𝟙 c) (g₁₂ := g),
      ← PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
        (hh := Category.id_comp g),
      PseudoDoubleCategory.vcomp_id, G₁'.uniqueUpToIso_hom_vcomp_counit G₂']
  rw [Globular.comp_def, Globular.comp_def,
    ← vcomp_vcomp_globular (vcomp (leftUnitorInv m) (hcomp F₂'.unit (cellId m)) _ _)
      (hcomp (F₁'.uniqueUpToIso F₂').inv (cellId m)) _,
    hL,
    ← vcomp_globular_vcomp (vcomp (leftUnitorInv m) (hcomp F₁'.unit (cellId m)) _ _)
      (slideConjoints F₁' G₁' m n α) (hcomp (cellId n) (G₁'.uniqueUpToIso G₂').hom),
    vcomp_globular_vcomp
      (vcomp (vcomp (leftUnitorInv m) (hcomp F₁'.unit (cellId m)) _ _)
        (slideConjoints F₁' G₁' m n α) _ _)
      (hcomp (cellId n) (G₁'.uniqueUpToIso G₂').hom)
      (vcomp (hcomp (cellId n) G₂'.counit) (rightUnitor n) _ _),
    hR, ← slideConjoints_symm_apply F₁' G₁' m n, Equiv.symm_apply_apply]

/-- For identity companions, `slideCompanions` on a globular cell acts by unitors. -/
theorem slideCompanions_id {a b : D} (m n : Loose a b) (α : Globular m n) :
    slideCompanions (Companion.id a) (Companion.id b) m n α =
      Globular.comp (rightUnitor m) (Globular.comp α (leftUnitorInv n)) := by
  refine (slideCompanions_eq_iff (Companion.id a) (Companion.id b) m n _ _).mpr ?_
  have hbicat : ∀ {a' b' : LooseBicat D} {m' n' : a' ⟶ b'} (α' : m' ⟶ n'),
      (((ρ_ m').inv ≫ 𝟙 (m' ≫ 𝟙 b')) ≫ ((ρ_ m').hom ≫ α' ≫ (λ_ n').inv)) ≫
          (𝟙 (𝟙 a' ≫ n') ≫ (λ_ n').hom) =
        α' := by
    intro _ _ _ _ _
    bicategory
  have h := hbicat (a' := ⟨a⟩) (b' := ⟨b⟩) (m' := m) (n' := n) α
  simp only [LooseBicat.hom_id_def, LooseBicat.hom_comp_def, LooseBicat.leftUnitor_hom,
    LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_hom, LooseBicat.rightUnitor_inv] at h
  simp only [Companion.id_loose, Companion.id_unit, Companion.id_counit, hcomp_cellId,
    Globular.comp_def]
  exact h

/-- For an identity companion and an identity conjoint, `slideRestrict` on a globular cell acts
by inverse unitors. -/
theorem slideRestrict_id {a b : D} (m n : Loose a b) (α : Globular m n) :
    slideRestrict (Companion.id a) (Conjoint.id b) m n α =
      Globular.comp α (Globular.comp (leftUnitorInv n) (rightUnitorInv (looseId a ⊙ n))) := by
  refine (slideRestrict_eq_iff (Companion.id a) (Conjoint.id b) m n _ _).mpr ?_
  have hbicat : ∀ {a' b' : LooseBicat D} {m' n' : a' ⟶ b'} (α' : m' ⟶ n'),
      (α' ≫ (λ_ n').inv ≫ (ρ_ (𝟙 a' ≫ n')).inv) ≫
          ((𝟙 ((𝟙 a' ≫ n') ≫ 𝟙 b') ≫ (ρ_ (𝟙 a' ≫ n')).hom) ≫ (λ_ n').hom) =
        α' := by
    intro _ _ _ _ _
    bicategory
  have h := hbicat (a' := ⟨a⟩) (b' := ⟨b⟩) (m' := m) (n' := n) α
  simp only [LooseBicat.hom_id_def, LooseBicat.hom_comp_def, LooseBicat.leftUnitor_hom,
    LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_hom, LooseBicat.rightUnitor_inv] at h
  simp only [Companion.id_loose, Conjoint.id_loose, Companion.id_counit, Conjoint.id_counit,
    hcomp_cellId, Globular.comp_def]
  exact h

/-- For an identity conjoint and an identity companion, `slideExtend` on a globular cell acts
by unitors. -/
theorem slideExtend_id {a b : D} (m n : Loose a b) (α : Globular m n) :
    slideExtend (Conjoint.id a) (Companion.id b) m n α =
      Globular.comp (Globular.comp (rightUnitor (looseId a ⊙ m)) (leftUnitor m)) α := by
  refine (slideExtend_eq_iff (Conjoint.id a) (Companion.id b) m n _ _).mpr ?_
  have hbicat : ∀ {a' b' : LooseBicat D} {m' n' : a' ⟶ b'} (α' : m' ⟶ n'),
      (((λ_ m').inv ≫ (ρ_ (𝟙 a' ≫ m')).inv) ≫ 𝟙 ((𝟙 a' ≫ m') ≫ 𝟙 b')) ≫
          ((ρ_ (𝟙 a' ≫ m')).hom ≫ (λ_ m').hom) ≫ α' =
        α' := by
    intro _ _ _ _ _
    bicategory
  have h := hbicat (a' := ⟨a⟩) (b' := ⟨b⟩) (m' := m) (n' := n) α
  simp only [LooseBicat.hom_id_def, LooseBicat.hom_comp_def, LooseBicat.leftUnitor_hom,
    LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_hom, LooseBicat.rightUnitor_inv] at h
  simp only [Conjoint.id_loose, Companion.id_loose, Conjoint.id_unit, Companion.id_unit,
    hcomp_cellId, Globular.comp_def]
  exact h

/-- For identity conjoints, `slideConjoints` on a globular cell acts by unitors. -/
theorem slideConjoints_id {a b : D} (m n : Loose a b) (α : Globular m n) :
    slideConjoints (Conjoint.id a) (Conjoint.id b) m n α =
      Globular.comp (leftUnitor m) (Globular.comp α (rightUnitorInv n)) := by
  refine (slideConjoints_eq_iff (Conjoint.id a) (Conjoint.id b) m n _ _).mpr ?_
  have hbicat : ∀ {a' b' : LooseBicat D} {m' n' : a' ⟶ b'} (α' : m' ⟶ n'),
      (((λ_ m').inv ≫ 𝟙 (𝟙 a' ≫ m')) ≫ ((λ_ m').hom ≫ α' ≫ (ρ_ n').inv)) ≫
          (𝟙 (n' ≫ 𝟙 b') ≫ (ρ_ n').hom) =
        α' := by
    intro _ _ _ _ _
    bicategory
  have h := hbicat (a' := ⟨a⟩) (b' := ⟨b⟩) (m' := m) (n' := n) α
  simp only [LooseBicat.hom_id_def, LooseBicat.hom_comp_def, LooseBicat.leftUnitor_hom,
    LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_hom, LooseBicat.rightUnitor_inv] at h
  simp only [Conjoint.id_loose, Conjoint.id_unit, Conjoint.id_counit, hcomp_cellId,
    Globular.comp_def]
  exact h

/-- Under `slideCompanions`, the unit cell `unitCell f` corresponds to the unitor isomorphism
`looseId a ⊙ F.loose ≅ F.loose ⊙ looseId c`. -/
@[simp]
theorem slideCompanions_unitCell {a c : D} {f : a ⟶ c} (F : Companion f) :
    slideCompanions F F (looseId a) (looseId c) (unitCell f) =
      Globular.comp (leftUnitor F.loose) (rightUnitorInv F.loose) := by
  refine (slideCompanions_eq_iff F F (looseId a) (looseId c) _ _).mpr ?_
  have hL :
      vcomp (vcomp (rightUnitorInv (looseId a)) (hcomp (cellId (looseId a)) F.unit)
            (Category.id_comp (𝟙 a)) (Category.id_comp f))
          (leftUnitor F.loose) (Category.comp_id (𝟙 a)) (Category.comp_id f) =
        F.unit := by
    rw [← leftUnitorInv_looseId_eq_rightUnitorInv_looseId, ← PseudoDoubleCategory.unitCell_id a,
      PseudoDoubleCategory.vcomp_assoc (leftUnitorInv (looseId a))
        (hcomp (unitCell (𝟙 a)) F.unit) (leftUnitor F.loose)
        (f₁₂ := 𝟙 a) (g₁₂ := f) (f₂₃ := 𝟙 a) (g₂₃ := f),
      PseudoDoubleCategory.leftUnitor_naturality F.unit,
      ← globular_vcomp_vcomp (leftUnitorInv (looseId a)) (leftUnitor (looseId a)) F.unit,
      PseudoDoubleCategory.leftUnitorInv_vcomp, PseudoDoubleCategory.id_vcomp]
  rw [Globular.comp_def,
    ← vcomp_vcomp_globular (vcomp (rightUnitorInv (looseId a))
        (hcomp (cellId (looseId a)) F.unit) _ _)
      (leftUnitor F.loose) (rightUnitorInv F.loose),
    hL,
    PseudoDoubleCategory.vcomp_assoc F.unit (rightUnitorInv F.loose) _
      (f₁₂ := 𝟙 a) (g₁₂ := f) (f₂₃ := f) (g₂₃ := 𝟙 c),
    rightUnitorInv_vcomp_hcomp_counit_leftUnitor F,
    F.unit_vcomp_counit]

/-- Under `slideRestrict`, the unit cell `unitCell f` corresponds to the unit of `F.adjunction F'`
composed with `rightUnitorInv F.loose ⊙ cellId F'.loose`. -/
@[simp]
theorem slideRestrict_unitCell {a c : D} {f : a ⟶ c} (F : Companion f) (F' : Conjoint f) :
    slideRestrict F F' (looseId a) (looseId c) (unitCell f) =
      Globular.comp (F.adjunction F').unit (hcomp (rightUnitorInv F.loose) (cellId F'.loose)) := by
  rw [slideRestrict_eq_homEquiv₂_slideCompanions F F F', slideCompanions_unitCell]
  have hhom : ∀ {a' c' : LooseBicat D} {l : a' ⟶ c'} {r : c' ⟶ a'} (adj : l ⊣ r),
      adj.homEquiv₂ ((λ_ l).hom ≫ (ρ_ l).inv) = adj.unit ≫ (ρ_ l).inv ▷ r := by
    intro _ _ _ _ adj
    rw [Bicategory.Adjunction.homEquiv₂_apply]
    bicategory
  have h := hhom (F.adjunction F')
  simp only [LooseBicat.hom_comp_def, LooseBicat.whiskerRight_def, LooseBicat.leftUnitor_hom,
    LooseBicat.rightUnitor_inv, Globular.whiskerRight_def, ← Globular.comp_def] at h
  exact h

/-- Under `slideExtend`, the unit cell `unitCell f` corresponds to the counit of
`F.adjunction F'` precomposed with `rightUnitor F'.loose ⊙ cellId F.loose`. -/
@[simp]
theorem slideExtend_unitCell {a c : D} {f : a ⟶ c} (F : Companion f) (F' : Conjoint f) :
    slideExtend F' F (looseId a) (looseId c) (unitCell f) =
      Globular.comp (hcomp (rightUnitor F'.loose) (cellId F.loose)) (F.adjunction F').counit := by
  rw [slideExtend_eq_associator_comp_homEquiv₁_slideCompanions F F' F, slideCompanions_unitCell]
  have hhom : ∀ {a' c' : LooseBicat D} {l : a' ⟶ c'} {r : c' ⟶ a'} (adj : l ⊣ r),
      (α_ r (𝟙 a') l).hom ≫ adj.homEquiv₁ ((λ_ l).hom ≫ (ρ_ l).inv) =
        (ρ_ r).hom ▷ l ≫ adj.counit := by
    intro _ _ _ _ adj
    rw [Bicategory.Adjunction.homEquiv₁_apply]
    bicategory
  have h := hhom (F.adjunction F')
  simp only [LooseBicat.hom_comp_def, LooseBicat.whiskerRight_def, LooseBicat.associator_hom,
    LooseBicat.leftUnitor_hom, LooseBicat.rightUnitor_hom, LooseBicat.rightUnitor_inv,
    Globular.whiskerRight_def, ← Globular.comp_def] at h
  exact h

/-- Under `slideConjoints`, the unit cell `unitCell f` corresponds to the unitor isomorphism
`F'.loose ⊙ looseId a ≅ looseId c ⊙ F'.loose`. -/
@[simp]
theorem slideConjoints_unitCell {a c : D} {f : a ⟶ c} (F' : Conjoint f) :
    slideConjoints F' F' (looseId a) (looseId c) (unitCell f) =
      Globular.comp (rightUnitor F'.loose) (leftUnitorInv F'.loose) := by
  refine (slideConjoints_eq_iff F' F' (looseId a) (looseId c) _ _).mpr ?_
  have hL :
      vcomp (vcomp (leftUnitorInv (looseId a)) (hcomp F'.unit (cellId (looseId a)))
            (Category.id_comp f) (Category.id_comp (𝟙 a)))
          (rightUnitor F'.loose) (Category.comp_id f) (Category.comp_id (𝟙 a)) =
        F'.unit := by
    rw [leftUnitorInv_looseId_eq_rightUnitorInv_looseId, ← PseudoDoubleCategory.unitCell_id a,
      PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (looseId a))
        (hcomp F'.unit (unitCell (𝟙 a))) (rightUnitor F'.loose)
        (f₁₂ := f) (g₁₂ := 𝟙 a) (f₂₃ := f) (g₂₃ := 𝟙 a),
      PseudoDoubleCategory.rightUnitor_naturality F'.unit,
      ← globular_vcomp_vcomp (rightUnitorInv (looseId a)) (rightUnitor (looseId a)) F'.unit,
      PseudoDoubleCategory.rightUnitorInv_vcomp, PseudoDoubleCategory.id_vcomp]
  have hR :
      vcomp (leftUnitorInv F'.loose)
          (vcomp (hcomp (cellId (looseId c)) F'.counit) (rightUnitor (looseId c))
            (Category.comp_id (𝟙 c)) (Category.comp_id f))
          (Category.id_comp (𝟙 c)) (Category.id_comp f) =
        F'.counit := by
    rw [← leftUnitor_looseId_eq_rightUnitor_looseId, ← PseudoDoubleCategory.unitCell_id c,
      PseudoDoubleCategory.leftUnitor_naturality F'.counit,
      ← globular_vcomp_vcomp (leftUnitorInv F'.loose) (leftUnitor F'.loose) F'.counit,
      PseudoDoubleCategory.leftUnitorInv_vcomp, PseudoDoubleCategory.id_vcomp]
  rw [Globular.comp_def,
    ← vcomp_vcomp_globular (vcomp (leftUnitorInv (looseId a))
        (hcomp F'.unit (cellId (looseId a))) _ _)
      (rightUnitor F'.loose) (leftUnitorInv F'.loose),
    hL,
    PseudoDoubleCategory.vcomp_assoc F'.unit (leftUnitorInv F'.loose) _
      (f₁₂ := f) (g₁₂ := 𝟙 a) (f₂₃ := 𝟙 c) (g₂₃ := f),
    hR, F'.unit_vcomp_counit]

end Compatibility

end

end TauCeti
