/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Conjoint from a companion and a right adjoint

Given a companion `F : Companion f` of a tight arrow `f : a ⟶ b`, any right adjoint `r` to
`F.loose` in `LooseBicat D` carries a canonical `Conjoint f` structure `F.toConjoint adj`.
Together with `Companion.adjunction`, this yields an equivalence
`Companion.conjointEquivRightAdjoint` between `Conjoint f` and right adjoints of `F.loose`
in `LooseBicat D`.

## Main declarations

* `TauCeti.Companion.toConjoint`: constructs a `Conjoint f` from a right adjoint to `F.loose` in
  `LooseBicat D`.
* `TauCeti.Companion.toConjoint_adjunction`, `TauCeti.Companion.adjunction_toConjoint`: the
  round-trip identities showing `toConjoint` and `adjunction` are mutually inverse.
* `TauCeti.Companion.conjointEquivRightAdjoint`: equivalence `Conjoint f ≃ RightAdjoint F.loose`.
* `TauCeti.Companion.nonempty_conjoint_iff_isLeftAdjoint`: `Nonempty (Conjoint f)` holds if and
  only if `F.loose` is a left adjoint in `LooseBicat D`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Proposition 5.3.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct CategoryTheory.Bicategory

section

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

-- Close a globular cell equality from a general bicategorical identity in LooseBicat D.
-- Local to this module because Tau Ceti forbids cross-module tactics and custom simp attributes.
local macro "exact_looseBicat " h:term : tactic =>
  `(tactic| (have hbicat := $h
             simp only [LooseBicat.hom_comp_def, LooseBicat.hom_id_def,
               LooseBicat.leftUnitor_hom, LooseBicat.leftUnitor_inv,
               LooseBicat.rightUnitor_hom, LooseBicat.rightUnitor_inv,
               LooseBicat.associator_hom, LooseBicat.associator_inv,
               LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
               Globular.comp_def, Globular.id_def,
               Globular.whiskerLeft_def, Globular.whiskerRight_def,
               globular_vcomp_vcomp] at hbicat ⊢
             exact hbicat))

namespace Companion

private theorem toConjoint_unit_vcomp_counit_aux {a b : D} {f : a ⟶ b}
    (F : Companion f) (r : Loose b a) :
    vcomp (hcomp F.counit (cellId r))
      (vcomp (rightUnitorInv (looseId b ⊙ r))
        (vcomp (associator (looseId b) r (looseId a))
          (vcomp (leftUnitor (r ⊙ looseId a)) (hcomp (cellId r) F.unit)
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _))
      (Category.comp_id _) (Category.id_comp _) =
      vcomp (rightUnitorInv (F.loose ⊙ r))
        (vcomp (associator F.loose r (looseId a))
          (vcomp (hcomp F.counit (hcomp (cellId r) F.unit))
            (leftUnitor (r ⊙ F.loose))
            (Category.comp_id _) (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  -- Slide `hcomp (cellId r) F.unit` past `leftUnitor`, pull `hcomp F.counit (cellId r)` past
  -- `rightUnitorInv` and `associator`, then merge both cells horizontally via interchange.
  have hl : vcomp (leftUnitor (r ⊙ looseId a)) (hcomp (cellId r) F.unit)
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (hcomp (cellId (looseId b)) (hcomp (cellId r) F.unit)) (leftUnitor (r ⊙ F.loose))
        (Category.id_comp _) (Category.comp_id _) := by
    rw [← PseudoDoubleCategory.unitCell_id b,
      ← PseudoDoubleCategory.leftUnitor_naturality (hcomp (cellId r) F.unit),
      PseudoDoubleCategory.unitCell_id]
  rw [hl, ← vcomp_globular_vcomp, PseudoDoubleCategory.rightUnitorInv_naturality,
    PseudoDoubleCategory.unitCell_id, globular_vcomp_vcomp, ← vcomp_globular_vcomp,
    PseudoDoubleCategory.associator_naturality, globular_vcomp_vcomp, ← vcomp_vcomp_globular,
    PseudoDoubleCategory.hcomp_cellId, ← PseudoDoubleCategory.hcomp_eq_vcomp_cellId_right]

private theorem toConjoint_pull_counit_bot {a b : D} {f : a ⟶ b} (F : Companion f) {r : Loose b a}
    (c : Globular (r ⊙ F.loose) (looseId b)) :
    vcomp (hcomp F.counit (cellId (r ⊙ F.loose)))
        (vcomp (leftUnitor (r ⊙ F.loose)) c (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id _) (Category.id_comp _) =
      vcomp (hcomp (cellId F.loose) c)
        (vcomp (rightUnitor F.loose) F.counit (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  -- Pull `c` past `leftUnitor` to the top, swap `F.counit` and `c` via framed factorization,
  -- then slide `F.counit` past `rightUnitor (looseId b)`.
  rw [← PseudoDoubleCategory.leftUnitor_naturality c, PseudoDoubleCategory.unitCell_id b,
    ← vcomp_vcomp_globular, ← PseudoDoubleCategory.hcomp_eq_vcomp_cellId_right,
    PseudoDoubleCategory.hcomp_eq_vcomp_cellId_left, vcomp_vcomp_globular,
    PseudoDoubleCategory.leftUnitor_looseId_eq_rightUnitor_looseId b,
    ← PseudoDoubleCategory.unitCell_id b, PseudoDoubleCategory.rightUnitor_naturality F.counit]

private theorem toConjoint_pull_counit {a b : D} {f : a ⟶ b} (F : Companion f) {r : Loose b a}
    (c : Globular (r ⊙ F.loose) (looseId b)) :
    vcomp (associator F.loose r (looseId a))
      (vcomp (vcomp (hcomp F.counit (hcomp (cellId r) F.unit))
          (leftUnitor (r ⊙ F.loose)) (Category.comp_id _) (Category.comp_id _))
        c (Category.comp_id _) (Category.comp_id _))
      (Category.id_comp _) (Category.id_comp _) =
      vcomp (hcomp (hcomp (cellId F.loose) (cellId r)) F.unit)
        (vcomp (associator F.loose r F.loose)
          (vcomp (hcomp (cellId F.loose) c)
            (vcomp (rightUnitor F.loose) F.counit (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.comp_id _) := by
  -- Factor `F.unit` out of `hcomp F.counit (hcomp (cellId r) F.unit)`, apply
  -- `toConjoint_pull_counit_bot`, and slide `F.unit` above `associator`.
  rw [PseudoDoubleCategory.hcomp_eq_vcomp_cellId_left F.counit (hcomp (cellId r) F.unit)]
  simp only [vcomp_vcomp_globular]
  rw [toConjoint_pull_counit_bot, ← globular_vcomp_vcomp,
    ← PseudoDoubleCategory.associator_naturality, PseudoDoubleCategory.hcomp_cellId]
  simp only [vcomp_globular_vcomp]

private theorem toConjoint_pull_unit_swap {a b : D} {f : a ⟶ b} (F : Companion f) {r : Loose b a}
    (u : Globular (looseId a) (F.loose ⊙ r)) :
    vcomp (hcomp u (cellId (looseId a)))
        (hcomp (hcomp (cellId F.loose) (cellId r)) F.unit)
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (hcomp (cellId (looseId a)) F.unit) (hcomp u (cellId F.loose))
        (Category.id_comp _) (Category.comp_id _) := by
  rw [PseudoDoubleCategory.hcomp_cellId, ← PseudoDoubleCategory.hcomp_eq_vcomp_cellId_right,
    PseudoDoubleCategory.hcomp_eq_vcomp_cellId_left]

private theorem toConjoint_pull_unit {a b c d : D} {f : a ⟶ b} (F : Companion f) {r : Loose b a}
    {p : Loose c d} {f' : a ⟶ c} {g' : b ⟶ d} {g'' : a ⟶ d}
    (u : Globular (looseId a) (F.loose ⊙ r))
    {γ : Cell ((F.loose ⊙ r) ⊙ F.loose) p f' g'} (hg : f ≫ g' = g'') :
    vcomp (vcomp u (rightUnitorInv (F.loose ⊙ r))
        (Category.id_comp _) (Category.id_comp _))
      (vcomp (hcomp (hcomp (cellId F.loose) (cellId r)) F.unit) γ
        (Category.id_comp _) hg)
      (Category.id_comp _) (Category.id_comp _) =
      vcomp F.unit
        (vcomp (leftUnitorInv F.loose)
          (vcomp (hcomp u (cellId F.loose)) γ (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) hg := by
  -- Slide `u` past `rightUnitorInv`, swap `u` and `F.unit` via `toConjoint_pull_unit_swap`,
  -- then pull `F.unit` above `leftUnitorInv F.loose`.
  have htop : vcomp u (rightUnitorInv (F.loose ⊙ r))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (leftUnitorInv (looseId a)) (hcomp u (cellId (looseId a)))
        (Category.id_comp _) (Category.id_comp _) := by
    rw [PseudoDoubleCategory.rightUnitorInv_naturality u, PseudoDoubleCategory.unitCell_id a,
      PseudoDoubleCategory.leftUnitorInv_looseId_eq_rightUnitorInv_looseId a]
  have hl : vcomp (leftUnitorInv (looseId a)) (hcomp (cellId (looseId a)) F.unit)
        (Category.id_comp _) (Category.id_comp _) =
      vcomp F.unit (leftUnitorInv F.loose) (Category.comp_id _) (Category.comp_id _) := by
    rw [← PseudoDoubleCategory.unitCell_id a,
      ← PseudoDoubleCategory.leftUnitorInv_naturality F.unit]
  rw [htop, globular_vcomp_vcomp, ← globular_vcomp_vcomp (hcomp u (cellId (looseId a))),
    toConjoint_pull_unit_swap, vcomp_globular_vcomp, ← globular_vcomp_vcomp, hl]
  simp only [vcomp_globular_vcomp]

private theorem toConjoint_left_zigzag_vcomp {a b : D} {f : a ⟶ b}
    (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    vcomp (leftUnitorInv F.loose)
      (vcomp (hcomp adj.unit (cellId F.loose))
        (vcomp (associator F.loose r F.loose)
          (vcomp (hcomp (cellId F.loose) adj.counit)
            (vcomp (rightUnitor F.loose) F.counit (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _))
      (Category.id_comp _) (Category.id_comp _) = F.counit := by
  have hz : vcomp (leftUnitorInv F.loose)
      (vcomp (hcomp adj.unit (cellId F.loose))
        (vcomp (associator F.loose r F.loose)
          (vcomp (hcomp (cellId F.loose) adj.counit) (rightUnitor F.loose)
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _))
      (Category.id_comp _) (Category.id_comp _) = cellId F.loose := by
    exact_looseBicat adj.left_triangle_eq_id
  have h := congrArg (fun x ↦ vcomp x F.counit (Category.id_comp _) (Category.id_comp _)) hz
  simpa only [globular_vcomp_vcomp, PseudoDoubleCategory.id_vcomp] using h

private theorem toConjoint_unitor_swap_bicat {B : Type*} [Bicategory B] {a b : B} (r : b ⟶ a) :
    (λ_ r).hom ≫ (ρ_ r).inv =
      ((ρ_ (𝟙 b ≫ r)).inv ≫ (α_ (𝟙 b) r (𝟙 a)).hom) ≫ (λ_ (r ≫ 𝟙 a)).hom := by
  bicategory

private theorem toConjoint_unitor_swap {a b : D} (r : Loose b a) :
    vcomp (leftUnitor r) (rightUnitorInv r) (Category.id_comp _) (Category.id_comp _) =
      vcomp (vcomp (rightUnitorInv (looseId b ⊙ r))
          (associator (looseId b) r (looseId a)) (Category.id_comp _) (Category.id_comp _))
        (leftUnitor (r ⊙ looseId a)) (Category.id_comp _) (Category.id_comp _) := by
  exact_looseBicat toConjoint_unitor_swap_bicat (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) r

private theorem toConjoint_unit_vcomp_counit_reassoc {a b : D} {f : a ⟶ b}
    (F : Companion f) {r : Loose b a} (c : Globular (r ⊙ F.loose) (looseId b)) :
    vcomp (vcomp (hcomp F.counit (cellId r)) (leftUnitor r)
        (Category.comp_id _) (Category.comp_id _))
      (vcomp (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
          (Category.id_comp (𝟙 b)) (Category.id_comp f))
        c (Category.comp_id (𝟙 b)) (Category.comp_id f))
      (Category.comp_id _) (Category.id_comp _) =
      vcomp (rightUnitorInv (F.loose ⊙ r))
        (vcomp (associator F.loose r (looseId a))
          (vcomp (vcomp (hcomp F.counit (hcomp (cellId r) F.unit))
              (leftUnitor (r ⊙ F.loose)) (Category.comp_id _) (Category.comp_id _))
            c (Category.comp_id _) (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  -- Reassociate to expose `leftUnitor r` followed by `rightUnitorInv r`, swap them via
  -- `toConjoint_unitor_swap`, and reduce via `toConjoint_unit_vcomp_counit_aux`.
  have haux := congrArg (fun x ↦ vcomp x c (Category.comp_id _) (Category.comp_id _))
    (toConjoint_unit_vcomp_counit_aux F r)
  simp only [globular_vcomp_vcomp, vcomp_globular_vcomp, vcomp_vcomp_globular] at haux ⊢
  rw [← globular_vcomp_vcomp (leftUnitor r) (rightUnitorInv r), toConjoint_unitor_swap r]
  simpa only [globular_vcomp_vcomp] using haux

private theorem toConjoint_unit_vcomp_counit {a b : D} {f : a ⟶ b}
    (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    vcomp
      (vcomp (vcomp (adj.unit : Globular (looseId a) (F.loose ⊙ r)) (hcomp F.counit (cellId r))
          (Category.id_comp f) (Category.id_comp (𝟙 a)))
        (leftUnitor r) (Category.comp_id f) (Category.comp_id (𝟙 a)))
      (vcomp (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
          (Category.id_comp (𝟙 b)) (Category.id_comp f))
        (adj.counit : Globular (r ⊙ F.loose) (looseId b))
        (Category.comp_id (𝟙 b)) (Category.comp_id f))
      (Category.comp_id _) (Category.id_comp _) = unitCell f := by
  -- Peel `adj.unit` off the top, pull `adj.counit` up and `adj.unit` down around the
  -- `F.unit`/`F.counit` block, collapse `adj`'s left zigzag, and close via `F.unit_vcomp_counit`.
  rw [vcomp_vcomp_globular, globular_vcomp_vcomp,
    toConjoint_unit_vcomp_counit_reassoc, toConjoint_pull_counit,
    ← globular_vcomp_vcomp, toConjoint_pull_unit,
    toConjoint_left_zigzag_vcomp, F.unit_vcomp_counit]

private theorem toConjoint_counit_hcomp_unit_bicat {B : Type*} [Bicategory B] {a' b' : B}
    {f' : a' ⟶ b'} {r' : b' ⟶ a'} (adj : Bicategory.Adjunction f' r') :
    ((ρ_ r').inv ≫ (r' ◁ adj.unit ≫ (ρ_ r').inv ▷ (f' ≫ r')) ≫
      (α_ r' (𝟙 a') (f' ≫ r')).hom ≫
      r' ◁ ((α_ (𝟙 a') f' r').inv ≫ ((λ_ f').hom ≫ (ρ_ f').inv) ▷ r' ≫
        (α_ f' (𝟙 b') r').hom) ≫
      (α_ r' f' (𝟙 b' ≫ r')).inv ≫
      ((r' ≫ f') ◁ (λ_ r').hom ≫ adj.counit ▷ r') ≫
      (λ_ r').hom) = 𝟙 r' := by
  have hmid :
      (ρ_ r').inv ▷ (f' ≫ r') ≫ (α_ r' (𝟙 a') (f' ≫ r')).hom ≫
        r' ◁ (α_ (𝟙 a') f' r').inv ≫ r' ◁ ((λ_ f').hom ▷ r') =
      𝟙 (r' ≫ (f' ≫ r')) := by bicategory
  have hbot :
      r' ◁ ((ρ_ f').inv ▷ r') ≫ r' ◁ (α_ f' (𝟙 b') r').hom ≫
        (α_ r' f' (𝟙 b' ≫ r')).inv ≫ (r' ≫ f') ◁ (λ_ r').hom =
      (α_ r' f' r').inv := by bicategory
  simp only [Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight,
    Category.assoc] at hmid hbot ⊢
  rw [reassoc_of% hmid, reassoc_of% hbot]
  exact adj.right_triangle_eq_id

private theorem toConjoint_counit_hcomp_unit {a b : D} {f : a ⟶ b}
    (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    vcomp (vcomp (rightUnitorInv r)
        (hcomp
          (vcomp (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
              (Category.id_comp (𝟙 b)) (Category.id_comp f))
            (adj.counit : Globular (r ⊙ F.loose) (looseId b))
            (Category.comp_id (𝟙 b)) (Category.comp_id f))
          (vcomp (vcomp (adj.unit : Globular (looseId a) (F.loose ⊙ r))
              (hcomp F.counit (cellId r))
              (Category.id_comp f) (Category.id_comp (𝟙 a)))
            (leftUnitor r) (Category.comp_id f) (Category.comp_id (𝟙 a))))
        (Category.id_comp _) (Category.id_comp _))
      (leftUnitor r) (Category.id_comp _) (Category.id_comp _) = cellId r := by
  -- Use interchange to isolate `hcomp (hcomp (cellId r) F.unit) (hcomp F.counit (cellId r))`,
  -- collapse `F.hcomp_unit_counit`, then close by bicategorical coherence.
  rw [PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := Category.comp_id _)
      (hh := Category.comp_id _),
    PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
      (hh := Category.id_comp _),
    hcomp_hcomp_eq_associator_vcomp (cellId r) F.unit (hcomp F.counit (cellId r)),
    hcomp_hcomp_eq_associatorInv_vcomp F.unit F.counit (cellId r),
    F.hcomp_unit_counit,
    Globular.hcomp_eq_whiskerLeft_comp_whiskerRight
      (α := rightUnitorInv r) (β := (adj.unit : Globular (looseId a) (F.loose ⊙ r))),
    Globular.hcomp_eq_whiskerLeft_comp_whiskerRight
      (α := (adj.counit : Globular (r ⊙ F.loose) (looseId b))) (β := leftUnitor r)]
  exact_looseBicat toConjoint_counit_hcomp_unit_bicat adj

/-- A right adjoint `r` of a companion `F : Companion f` in `LooseBicat D` carries a canonical
conjoint structure for `f`. -/
-- Body exposed so consumers can compute `unit`/`counit` types from `(F.toConjoint adj).loose`.
-- In `LooseBicat D`, `𝟙 ⟨a⟩ ≡ looseId a`, `m ≫ n ≡ m ⊙ n`, and 2-cells `m ⟶ n` are `Globular m n`,
-- so the `Globular` ascriptions guide `vcomp` elaboration without coercion.
-- Proof fields use `by exact` so an `@[expose]` def in a `module` file can cite private helpers.
@[expose] def toConjoint {a b : D} {f : a ⟶ b} (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    Conjoint f where
  loose := r
  counit := vcomp (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
      (Category.id_comp (𝟙 b)) (Category.id_comp f))
    (adj.counit : Globular (r ⊙ F.loose) (looseId b))
    (Category.comp_id (𝟙 b)) (Category.comp_id f)
  unit := vcomp (vcomp (adj.unit : Globular (looseId a) (F.loose ⊙ r)) (hcomp F.counit (cellId r))
      (Category.id_comp f) (Category.id_comp (𝟙 a)))
    (leftUnitor r) (Category.comp_id f) (Category.comp_id (𝟙 a))
  unit_vcomp_counit := by exact toConjoint_unit_vcomp_counit F adj
  rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor := by
    exact toConjoint_counit_hcomp_unit F adj

@[simp]
theorem toConjoint_loose {a b : D} {f : a ⟶ b} (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    (F.toConjoint adj).loose = r := rfl

@[simp]
theorem toConjoint_unit {a b : D} {f : a ⟶ b} (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    (F.toConjoint adj).unit =
      vcomp (vcomp (adj.unit : Globular (looseId a) (F.loose ⊙ r)) (hcomp F.counit (cellId r))
          (Category.id_comp f) (Category.id_comp (𝟙 a)))
        (leftUnitor r) (Category.comp_id f) (Category.comp_id (𝟙 a)) := (rfl)

@[simp]
theorem toConjoint_counit {a b : D} {f : a ⟶ b} (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    (F.toConjoint adj).counit =
      vcomp (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
          (Category.id_comp (𝟙 b)) (Category.id_comp f))
        (adj.counit : Globular (r ⊙ F.loose) (looseId b))
        (Category.comp_id (𝟙 b)) (Category.comp_id f) := (rfl)

/-- Recovering a conjoint from `F.adjunction G` returns `G`. -/
@[simp]
theorem toConjoint_adjunction {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    F.toConjoint (F.adjunction G) = G := by
  have hu : (F.toConjoint (F.adjunction G)).unit = G.unit := by
    simp only [toConjoint_unit, toConjoint_loose, adjunction_unit_def, globular_vcomp_vcomp]
    rw [← vcomp_vcomp_globular (hcomp F.unit G.unit),
      ← PseudoDoubleCategory.interchange (hg := Category.comp_id f),
      F.unit_vcomp_counit, PseudoDoubleCategory.vcomp_id, ← globular_vcomp_vcomp]
    exact leftUnitorInv_vcomp_hcomp_unitCell_vcomp_leftUnitor G.unit
  exact Conjoint.ext_of_unit rfl (heq_of_eq hu)

private theorem adjunction_toConjoint_unit_bicat {B : Type*} [Bicategory B] {a b : B}
    {f' : a ⟶ b} {r' : b ⟶ a} (u : 𝟙 a ⟶ f' ≫ r') :
    (λ_ (𝟙 a)).inv ≫ 𝟙 a ◁ u ≫
      ((α_ (𝟙 a) f' r').inv ≫ ((λ_ f').hom ≫ (ρ_ f').inv) ▷ r' ≫ (α_ f' (𝟙 b) r').hom) ≫
      f' ◁ (λ_ r').hom = u := by
  have h1 : (λ_ (𝟙 a)).inv ≫ 𝟙 a ◁ u = u ≫ (λ_ (f' ≫ r')).inv := by bicategory
  have h2 : (λ_ (f' ≫ r')).inv ≫ (α_ (𝟙 a) f' r').inv ≫ ((λ_ f').hom ≫ (ρ_ f').inv) ▷ r' ≫
      (α_ f' (𝟙 b) r').hom ≫ f' ◁ (λ_ r').hom = 𝟙 (f' ≫ r') := by bicategory
  simp only [Category.assoc] at h2 ⊢
  rw [reassoc_of% h1, h2, Category.comp_id]

private theorem adjunction_toConjoint_unit {a b : D} {f : a ⟶ b} (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    (F.adjunction (F.toConjoint adj)).unit = adj.unit := by
  -- Pull `adj.unit` to the top via interchange, collapse `F.hcomp_unit_counit`,
  -- and close by bicategorical coherence.
  simp only [adjunction_unit_def, toConjoint_loose, toConjoint_unit]
  nth_rw 1 [← PseudoDoubleCategory.vcomp_id F.unit]
  rw [PseudoDoubleCategory.interchange]
  nth_rw 1 [← PseudoDoubleCategory.id_vcomp F.unit]
  rw [PseudoDoubleCategory.interchange, globular_vcomp_vcomp,
    hcomp_hcomp_eq_associatorInv_vcomp F.unit F.counit (cellId r), F.hcomp_unit_counit]
  exact_looseBicat adjunction_toConjoint_unit_bicat adj.unit

private theorem adjunction_toConjoint_counit_bicat {B : Type*} [Bicategory B] {a b : B}
    {f' : a ⟶ b} {r' : b ⟶ a} (c : r' ≫ f' ⟶ 𝟙 b) :
    ((ρ_ r').inv ▷ f' ≫
      ((α_ r' (𝟙 a) f').hom ≫ r' ◁ ((λ_ f').hom ≫ (ρ_ f').inv) ≫ (α_ r' f' (𝟙 b)).inv) ≫
      c ▷ 𝟙 b) ≫ (λ_ (𝟙 b)).hom = c := by
  have h1 : (ρ_ r').inv ▷ f' ≫ (α_ r' (𝟙 a) f').hom ≫
      r' ◁ ((λ_ f').hom ≫ (ρ_ f').inv) ≫ (α_ r' f' (𝟙 b)).inv =
      (ρ_ (r' ≫ f')).inv := by bicategory
  have h2 : (ρ_ (r' ≫ f')).inv ≫ c ▷ 𝟙 b ≫ (λ_ (𝟙 b)).hom = c := by
    have hunit : (λ_ (𝟙 b)).hom = (ρ_ (𝟙 b)).hom := by bicategory
    rw [hunit]
    bicategory
  simp only [Category.assoc] at h1 h2 ⊢
  rw [reassoc_of% h1, h2]

private theorem adjunction_toConjoint_counit {a b : D} {f : a ⟶ b} (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    (F.adjunction (F.toConjoint adj)).counit = adj.counit := by
  -- Pull `adj.counit` to the bottom via interchange, collapse `F.hcomp_unit_counit`,
  -- and close by bicategorical coherence.
  simp only [adjunction_counit_def, toConjoint_loose, toConjoint_counit]
  nth_rw 1 [← PseudoDoubleCategory.vcomp_id F.counit]
  rw [PseudoDoubleCategory.interchange]
  nth_rw 1 [← PseudoDoubleCategory.id_vcomp F.counit]
  rw [PseudoDoubleCategory.interchange,
    hcomp_hcomp_eq_associator_vcomp (cellId r) F.unit F.counit, F.hcomp_unit_counit]
  exact_looseBicat adjunction_toConjoint_counit_bicat adj.counit

/-- Recovering an adjunction from `F.toConjoint adj` returns `adj`. -/
@[simp]
theorem adjunction_toConjoint {a b : D} {f : a ⟶ b} (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    F.adjunction (F.toConjoint adj) = adj := by
  ext
  · exact adjunction_toConjoint_unit F adj
  · exact adjunction_toConjoint_counit F adj

/-- Conjoints of `f` are in bijection with right adjoints of `F.loose` in `LooseBicat D`. -/
def conjointEquivRightAdjoint {a b : D} {f : a ⟶ b} (F : Companion f) :
    Conjoint f ≃ Bicategory.RightAdjoint (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose where
  toFun G := ⟨G.loose, F.adjunction G⟩
  invFun R := F.toConjoint R.adj
  left_inv G := F.toConjoint_adjunction G
  right_inv R := by
    cases R with
    | mk r adj =>
      simp only [toConjoint_loose]
      congr 1
      exact F.adjunction_toConjoint adj

@[simp]
theorem conjointEquivRightAdjoint_apply {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    F.conjointEquivRightAdjoint G = ⟨G.loose, F.adjunction G⟩ := (rfl)

@[simp]
theorem conjointEquivRightAdjoint_symm_apply {a b : D} {f : a ⟶ b} (F : Companion f)
    (R : Bicategory.RightAdjoint (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose) :
    F.conjointEquivRightAdjoint.symm R = F.toConjoint R.adj := (rfl)

/-- Given a companion `F : Companion f`, `f` has a conjoint if and only if `F.loose` is a left
adjoint in `LooseBicat D`. -/
theorem nonempty_conjoint_iff_isLeftAdjoint {a b : D} {f : a ⟶ b} (F : Companion f) :
    Nonempty (Conjoint f) ↔
      Bicategory.IsLeftAdjoint (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose :=
  ⟨fun ⟨G⟩ ↦ F.isLeftAdjoint G, fun ⟨⟨R⟩⟩ ↦ ⟨F.toConjoint R.adj⟩⟩

end Companion

end

end TauCeti
