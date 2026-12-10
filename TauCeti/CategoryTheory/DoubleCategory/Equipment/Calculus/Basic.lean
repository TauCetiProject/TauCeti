/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Functoriality and loose-composition calculus of restriction and extension

In an equipment `D`, restriction and extension act functorially on globular cells and distribute
over loose composition up to canonical natural globular isomorphisms:

* `IsEquipment.restrictMap` and `IsEquipment.extendMap`: functoriality of `restrict` and
  `extend` on globular cells.
* `isCartesianCell_hcomp_of_restriction` and `isOpcartesianCell_hcomp_of_extension`:
  Shulman Corollary 4.13 and its dual for opcartesian cells.
* `IsEquipment.restrictLooseCompIso` and `IsEquipment.extendLooseCompIso`: canonical natural
  globular isomorphisms
  `restrict f (m ⊙ n) g ≅ restrict f m (𝟙 e) ⊙ restrict (𝟙 e) n g` and
  `extend f (m ⊙ n) g ≅ extend f m (𝟙 e) ⊙ extend (𝟙 e) n g`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Corollary 4.13.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory Opposite PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct CategoryTheory.Bicategory

/-! ### Tight duality helpers -/

section TightOpHelpers

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

private theorem tightOp_companion_id (a : D) :
    (Companion.tightOpEquivConjoint (𝟙 a)).symm (Conjoint.id a) = Companion.id (op a) :=
  Companion.ext_of_unit rfl HEq.rfl

private theorem tightOp_conjoint_id (a : D) :
    (Conjoint.tightOpEquivCompanion (𝟙 a)).symm (Companion.id a) = Conjoint.id (op a) :=
  Conjoint.ext_of_unit rfl HEq.rfl

private theorem tightOp_companion_idIso_hom {a : D} (F : Conjoint (𝟙 a)) :
    TightOp.Cell.unop (((Companion.tightOpEquivConjoint (𝟙 a)).symm F).idIso).hom =
      F.idIso.inv := by
  rw [Companion.idIso_hom, Conjoint.idIso_inv, Conjoint.uniqueUpToIso_inv]
  refine Conjoint.eq_uniqueUpToIso_hom_of_counit (Conjoint.id a) F _ ?_
  have hc := Companion.unit_vcomp_uniqueUpToIso_hom
    ((Companion.tightOpEquivConjoint (𝟙 a)).symm F) (Companion.id (op a))
  have hc' := congrArg TightOp.Cell.unop hc
  rw [TightOp.unop_vcomp] at hc'
  exact hc'

private theorem tightOp_conjoint_idIso_hom {a : D} (G : Companion (𝟙 a)) :
    TightOp.Cell.unop (((Conjoint.tightOpEquivCompanion (𝟙 a)).symm G).idIso).hom =
      G.idIso.inv := by
  rw [Conjoint.idIso_hom, Companion.idIso_inv, Companion.uniqueUpToIso_inv]
  refine Companion.eq_uniqueUpToIso_hom_of_counit (Companion.id a) G _ ?_
  have hc := Conjoint.unit_vcomp_uniqueUpToIso_hom
    ((Conjoint.tightOpEquivCompanion (𝟙 a)).symm G) (Conjoint.id (op a))
  have hc' := congrArg TightOp.Cell.unop hc
  rw [TightOp.unop_vcomp] at hc'
  exact hc'

private theorem tightOp_unop_vcomp_inv {a b c d : D} {f : c ⟶ a} {g : d ⟶ b}
    {m' n' : Loose (op a) (op b)} {p' : Loose (op c) (op d)} (e : GlobularIso m' n')
    (α : Cell n' p' f.op g.op) (β : Cell m' p' f.op g.op)
    (h : vcomp e.hom α (Category.id_comp f.op) (Category.id_comp g.op) = β) :
    vcomp (TightOp.Cell.unop β) (TightOp.Cell.unop e.inv)
        (Category.comp_id f) (Category.comp_id g) =
      TightOp.Cell.unop α := by
  have h1 := congrArg TightOp.Cell.unop h
  simp only [TightOp.unop_vcomp] at h1
  have hinvhom : vcomp (TightOp.Cell.unop e.hom) (TightOp.Cell.unop e.inv)
      (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)) = cellId n'.unop := by
    have hi := congrArg TightOp.Cell.unop e.inv_hom_id
    simp only [TightOp.unop_vcomp, TightOp.unop_cellId] at hi
    exact hi
  rw [← h1, PseudoDoubleCategory.vcomp_assoc (TightOp.Cell.unop α) (TightOp.Cell.unop e.hom)
    (TightOp.Cell.unop e.inv) (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b), hinvhom, PseudoDoubleCategory.vcomp_id]

end TightOpHelpers

/-! ### Functoriality on globular cells (choice-free) -/

section FunctorialCells

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- Horizontal whiskering by `F.loose` and `G.loose` commutes with the restriction cell of
`Restriction.ofCompanionConjoint`. -/
theorem Restriction.ofCompanionConjoint_map_vcomp_cell {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Conjoint g) {n n' : Loose c d} (α : Globular n n') :
    vcomp (hcomp (hcomp (cellId F.loose) α) (cellId G.loose))
        (Restriction.ofCompanionConjoint F n' G).cell (Category.id_comp f) (Category.id_comp g) =
      vcomp (Restriction.ofCompanionConjoint F n G).cell α
        (Category.comp_id f) (Category.comp_id g) := by
  rw [Restriction.ofCompanionConjoint_cell_eq, Restriction.ofCompanionConjoint_cell_eq,
    ← PseudoDoubleCategory.vcomp_assoc _ _ (leftUnitor n')
      (f₁₂ := f) (g₁₂ := g) (f₂₃ := f) (g₂₃ := g),
    ← PseudoDoubleCategory.vcomp_assoc _ (hcomp (hcomp F.counit (cellId n')) G.counit)
      (rightUnitor (looseId c ⊙ n')) (f₁₂ := f) (g₁₂ := g),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
      (hh := Category.id_comp _),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
      (hh := Category.id_comp _),
    PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.vcomp_id F.counit, ← PseudoDoubleCategory.vcomp_id G.counit,
    ← PseudoDoubleCategory.id_vcomp α,
    PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := Category.id_comp _)
      (hh := Category.id_comp _),
    PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := Category.id_comp _)
      (hh := Category.comp_id _),
    ← PseudoDoubleCategory.unitCell_id d,
    PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp F.counit (cellId n)) G.counit) _
      (rightUnitor (looseId c ⊙ n')) (f₂₃ := 𝟙 c) (g₂₃ := 𝟙 d),
    PseudoDoubleCategory.rightUnitor_naturality,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp F.counit (cellId n)) G.counit)
      (rightUnitor (looseId c ⊙ n)) _ (f₁₂ := f) (g₁₂ := g),
    ← PseudoDoubleCategory.unitCell_id c,
    PseudoDoubleCategory.vcomp_assoc _ (hcomp (unitCell (𝟙 c)) α) (leftUnitor n')
      (f₂₃ := 𝟙 c) (g₂₃ := 𝟙 d),
    PseudoDoubleCategory.leftUnitor_naturality,
    ← PseudoDoubleCategory.vcomp_assoc _ (leftUnitor n) α (f₁₂ := f) (g₁₂ := g)]
  simp only [PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.vcomp_id,
    PseudoDoubleCategory.id_vcomp]
  rfl

/-- Horizontal whiskering by `F.loose` and `G.loose` commutes with the extension cell of
`Extension.ofConjointCompanion`. -/
theorem Extension.ofConjointCompanion_cell_vcomp_map {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Companion g) {m m' : Loose a b} (α : Globular m m') :
    vcomp (Extension.ofConjointCompanion F m G).cell
        (hcomp (hcomp (cellId F.loose) α) (cellId G.loose))
        (Category.comp_id f) (Category.comp_id g) =
      vcomp α (Extension.ofConjointCompanion F m' G).cell
        (Category.id_comp f) (Category.id_comp g) :=
  congrArg TightOp.Cell.unop
    (Restriction.ofCompanionConjoint_map_vcomp_cell
      ((Companion.tightOpEquivConjoint f).symm F)
      ((Conjoint.tightOpEquivCompanion g).symm G)
      (TightOp.Cell.op α))

end FunctorialCells

/-! ### Loose-composition compatibility (choice-free) -/

section LooseCompHelpers

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

private theorem hcomp_ofCompanionLeft_ofConjointRight_eq {a b c d e : D}
    {f : a ⟶ c} (F : Companion f) (m : Loose c e) (n : Loose e d) {g : b ⟶ d} (G : Conjoint g) :
    vcomp
        (vcomp (hcomp (associatorInv F.loose m n) (cellId G.loose))
          (associator (F.loose ⊙ m) n G.loose) (Category.id_comp _) (Category.id_comp _))
        (hcomp (Restriction.ofCompanionLeft F m).cell (Restriction.ofConjointRight n G).cell)
        (Category.id_comp f) (Category.id_comp g) =
      (Restriction.ofCompanionConjoint F (m ⊙ n) G).cell := by
  rw [Restriction.ofCompanionLeft_cell, Restriction.ofConjointRight_cell,
    Restriction.ofCompanionConjoint_cell_eq,
    PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := Category.comp_id _)
      (hh := Category.comp_id _),
    ← PseudoDoubleCategory.vcomp_assoc _ (hcomp (hcomp F.counit (cellId m))
        (hcomp (cellId n) G.counit))
      (hcomp (leftUnitor m) (rightUnitor n)) (f₁₂ := f) (g₁₂ := g),
    PseudoDoubleCategory.vcomp_assoc (hcomp (associatorInv F.loose m n) (cellId G.loose))
      (associator (F.loose ⊙ m) n G.loose) _ (f₂₃ := f) (g₂₃ := g),
    ← PseudoDoubleCategory.associator_naturality (hcomp F.counit (cellId m)) (cellId n) G.counit,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (associatorInv F.loose m n) (cellId G.loose))
      (hcomp (hcomp (hcomp F.counit (cellId m)) (cellId n)) G.counit)
      (associator (looseId c ⊙ m) n (looseId d)) (f₁₂ := f) (g₁₂ := g),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
      (hh := Category.id_comp _),
    PseudoDoubleCategory.id_vcomp,
    ← PseudoDoubleCategory.associatorInv_naturality F.counit (cellId m) (cellId n),
    ← PseudoDoubleCategory.vcomp_id G.counit,
    PseudoDoubleCategory.interchange (hf := Category.comp_id f) (hg := Category.comp_id (𝟙 d))
      (hh := Category.comp_id g),
    PseudoDoubleCategory.hcomp_cellId,
    PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp F.counit (cellId (m ⊙ n))) G.counit)
      (hcomp (associatorInv (looseId c) m n) (cellId (looseId d)))
      (associator (looseId c ⊙ m) n (looseId d)) (f₂₃ := 𝟙 c) (g₂₃ := 𝟙 d),
    PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp F.counit (cellId (m ⊙ n))) G.counit) _
      (hcomp (leftUnitor m) (rightUnitor n)) (f₂₃ := 𝟙 c) (g₂₃ := 𝟙 d),
    PseudoDoubleCategory.vcomp_id G.counit,
    PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp F.counit (cellId (m ⊙ n))) G.counit)
      (rightUnitor (looseId c ⊙ (m ⊙ n))) (leftUnitor (m ⊙ n)) (f₂₃ := 𝟙 c) (g₂₃ := 𝟙 d)]
  congr 1
  let c' : LooseBicat D := ⟨c⟩; let e' : LooseBicat D := ⟨e⟩; let d' : LooseBicat D := ⟨d⟩
  let m' : c' ⟶ e' := m; let n' : e' ⟶ d' := n
  have hbicat :
      (((α_ (𝟙 c') m' n').inv ▷ (𝟙 d')) ≫ (α_ (𝟙 c' ≫ m') n' (𝟙 d')).hom) ≫
          (((𝟙 c' ≫ m') ◁ (ρ_ n').hom) ≫ ((λ_ m').hom ▷ n')) =
        (ρ_ (𝟙 c' ≫ (m' ≫ n'))).hom ≫ (λ_ (m' ≫ n')).hom := by
    bicategory
  dsimp only [Quiver.Hom, CategoryStruct.comp, CategoryStruct.id, Bicategory.homCategory,
    LooseHom.category, Bicategory.toCategoryStruct, LooseBicat.categoryStruct] at hbicat
  rw [Globular.hcomp_eq_whiskerLeft_comp_whiskerRight (leftUnitor m) (rightUnitor n)]
  simpa only [LooseBicat.hom_comp_def, LooseBicat.associator_hom,
    LooseBicat.associator_inv, LooseBicat.leftUnitor_hom, LooseBicat.rightUnitor_hom,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def, Globular.comp_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def, c', e', d', m', n'] using hbicat

/-- The horizontal composite of cartesian cells `R₁ : Restriction f m (𝟙 e)` and
`R₂ : Restriction (𝟙 e) n g` is cartesian whenever `f` has a companion and `g` has a conjoint
(Shulman, Corollary 4.13). -/
theorem isCartesianCell_hcomp_of_restriction {a b c d e : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose c e} {n : Loose e d} (F : Companion f) (G : Conjoint g)
    (R₁ : Restriction f m (𝟙 e)) (R₂ : Restriction (𝟙 e) n g) :
    IsCartesianCell (hcomp R₁.cell R₂.cell) := by
  let R₁' := Restriction.ofCompanionLeft F m
  let R₂' := Restriction.ofConjointRight n G
  have h1 : R₁.cell = vcomp (R₁.uniqueUpToIso R₁').hom R₁'.cell
      (Category.id_comp f) (Category.id_comp (𝟙 e)) :=
    (R₁.uniqueUpToIso_hom_vcomp_cell R₁').symm
  have h2 : R₂.cell = vcomp (R₂.uniqueUpToIso R₂').hom R₂'.cell
      (Category.id_comp (𝟙 e)) (Category.id_comp g) :=
    (R₂.uniqueUpToIso_hom_vcomp_cell R₂').symm
  rw [h1, h2, PseudoDoubleCategory.interchange (hf := Category.id_comp f)
    (hg := Category.id_comp (𝟙 e)) (hh := Category.id_comp g),
    IsCartesianCell.iso_vcomp_iff (hcomp (R₁.uniqueUpToIso R₁').hom (R₂.uniqueUpToIso R₂').hom)
      (hcomp R₁'.cell R₂'.cell)]
  have heq := hcomp_ofCompanionLeft_ofConjointRight_eq F m n G
  let α := vcomp (hcomp (associatorInv F.loose m n) (cellId G.loose))
    (associator (F.loose ⊙ m) n G.loose) (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b))
  have hiso : IsIsoCell α := isIsoCell_vcomp_of_eq _ _ (Category.id_comp _) (Category.id_comp _)
  have hcart : IsCartesianCell (vcomp α (hcomp R₁'.cell R₂'.cell)
      (Category.id_comp f) (Category.id_comp g)) := by
    rw [heq]
    exact Restriction.isCartesianCell (Restriction.ofCompanionConjoint F (m ⊙ n) G)
  exact (IsCartesianCell.iso_vcomp_iff α (hcomp R₁'.cell R₂'.cell) (hf := Category.id_comp f)
    (hg := Category.id_comp g)).mp hcart

/-- Dual of Shulman Corollary 4.13: the horizontal composite of opcartesian cells
`E₁ : Extension f m (𝟙 e)` and `E₂ : Extension (𝟙 e) n g` is opcartesian whenever `f` has a
conjoint and `g` has a companion. -/
theorem isOpcartesianCell_hcomp_of_extension {a b c d e : D} {f : a ⟶ c} {g : b ⟶ d}
    {m : Loose a e} {n : Loose e b} (F : Conjoint f) (G : Companion g)
    (E₁ : Extension f m (𝟙 e)) (E₂ : Extension (𝟙 e) n g) :
    IsOpcartesianCell (hcomp E₁.cell E₂.cell) := by
  have hcart := isCartesianCell_hcomp_of_restriction
    ((Companion.tightOpEquivConjoint f).symm F)
    ((Conjoint.tightOpEquivCompanion g).symm G)
    ((Restriction.tightOpEquivExtension f m (𝟙 e)).symm E₁)
    ((Restriction.tightOpEquivExtension (𝟙 e) n g).symm E₂)
  exact (isCartesianCell_tightOp_iff (hcomp
    ((Restriction.tightOpEquivExtension f m (𝟙 e)).symm E₁).cell
    ((Restriction.tightOpEquivExtension (𝟙 e) n g).symm E₂).cell)).mp hcart

private def restrictLooseCompIsoOf {a b c d e : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Conjoint g) (I₁ : Conjoint (𝟙 e)) (I₂ : Companion (𝟙 e))
    (m : Loose c e) (n : Loose e d) :
    GlobularIso ((F.loose ⊙ (m ⊙ n)) ⊙ G.loose)
      (((F.loose ⊙ m) ⊙ I₁.loose) ⊙ ((I₂.loose ⊙ n) ⊙ G.loose)) :=
  let F' : (⟨a⟩ : LooseBicat D) ⟶ ⟨c⟩ := F.loose
  let m' : (⟨c⟩ : LooseBicat D) ⟶ ⟨e⟩ := m
  let n' : (⟨e⟩ : LooseBicat D) ⟶ ⟨d⟩ := n
  let G' : (⟨d⟩ : LooseBicat D) ⟶ ⟨b⟩ := G.loose
  let Fm' : (⟨a⟩ : LooseBicat D) ⟶ ⟨e⟩ := F.loose ⊙ m
  let idE : (⟨e⟩ : LooseBicat D) ⟶ ⟨e⟩ := looseId e
  let eN' : (⟨e⟩ : LooseBicat D) ⟶ ⟨d⟩ := looseId e ⊙ n
  let nG' : (⟨e⟩ : LooseBicat D) ⟶ ⟨b⟩ := n ⊙ G.loose
  let i₁ : (idE ≅ I₁.loose) := I₁.idIso.symm
  let i₂ : (idE ≅ I₂.loose) := I₂.idIso.symm
  Iso.toGlobularIso <|
    ((α_ F' m' n').symm ▷ᵢ G') ≪≫
      (α_ Fm' n' G') ≪≫
      ((ρ_ Fm').symm ▷ᵢ nG') ≪≫
      ((Fm' ⊙ idE : (⟨a⟩ : LooseBicat D) ⟶ ⟨e⟩) ◁ᵢ ((λ_ n').symm ▷ᵢ G')) ≪≫
      ((Fm' ◁ᵢ i₁) ▷ᵢ (eN' ⊙ G.loose : (⟨e⟩ : LooseBicat D) ⟶ ⟨b⟩)) ≪≫
      ((Fm' ⊙ I₁.loose : (⟨a⟩ : LooseBicat D) ⟶ ⟨e⟩) ◁ᵢ ((i₂ ▷ᵢ n') ▷ᵢ G'))

private theorem hcomp_ofCompanionConjoint_conjointId_cell {a c e : D} {f : a ⟶ c}
    (F : Companion f) (m : Loose c e) (I₁ : Conjoint (𝟙 e)) :
    vcomp (hcomp (cellId (F.loose ⊙ m)) I₁.idIso.inv)
        (Restriction.ofCompanionConjoint F m I₁).cell
        (Category.id_comp f) (Category.id_comp (𝟙 e)) =
      vcomp (rightUnitor (F.loose ⊙ m)) (Restriction.ofCompanionLeft F m).cell
        (Category.id_comp f) (Category.id_comp (𝟙 e)) := by
  have hc : vcomp I₁.idIso.inv I₁.counit (Category.id_comp (𝟙 e)) (Category.id_comp (𝟙 e)) =
      cellId (looseId e) := by
    rw [Conjoint.idIso_inv, Conjoint.uniqueUpToIso_inv]
    exact Conjoint.uniqueUpToIso_hom_vcomp_counit (Conjoint.id e) I₁
  have hcell : (Restriction.ofCompanionConjoint F m I₁).cell =
      vcomp (vcomp (hcomp (cellId (F.loose ⊙ m)) I₁.counit) (rightUnitor (F.loose ⊙ m))
          (Category.comp_id (𝟙 a)) (Category.comp_id (𝟙 e)))
        (vcomp (hcomp F.counit (cellId m)) (leftUnitor m)
          (Category.comp_id f) (Category.comp_id (𝟙 e)))
        (Category.id_comp f) (Category.comp_id (𝟙 e)) := rfl
  rw [hcell, ← PseudoDoubleCategory.vcomp_assoc _ _
      (vcomp (hcomp F.counit (cellId m)) (leftUnitor m)
        (Category.comp_id f) (Category.comp_id (𝟙 e)))
      (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 e),
    ← PseudoDoubleCategory.vcomp_assoc _ (hcomp (cellId (F.loose ⊙ m)) I₁.counit)
      (rightUnitor (F.loose ⊙ m)) (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 e),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
      (hh := Category.id_comp _),
    PseudoDoubleCategory.id_vcomp, hc, PseudoDoubleCategory.hcomp_cellId,
    PseudoDoubleCategory.id_vcomp]
  rfl

private theorem companionId_inv_vcomp_leftUnitor {e d b : D}
    (I₂ : Companion (𝟙 e)) (n : Loose e d) {g : b ⟶ d} (G : Conjoint g) :
    vcomp
        (vcomp (vcomp (hcomp (cellId (looseId e ⊙ n)) G.counit) (rightUnitor (looseId e ⊙ n))
            (Category.comp_id (𝟙 e)) (Category.comp_id g))
          (hcomp I₂.idIso.inv (cellId n)) (Category.id_comp (𝟙 e)) (Category.comp_id g))
        (vcomp (hcomp I₂.counit (cellId n)) (leftUnitor n)
          (Category.comp_id (𝟙 e)) (Category.comp_id (𝟙 d)))
        (Category.comp_id (𝟙 e)) (Category.comp_id g) =
      vcomp (hcomp (leftUnitor n) (cellId G.loose))
        (vcomp (hcomp (cellId n) G.counit) (rightUnitor n)
          (Category.comp_id (𝟙 e)) (Category.comp_id g))
        (Category.id_comp (𝟙 e)) (Category.id_comp g) := by
  have hc : vcomp I₂.idIso.inv I₂.counit (Category.id_comp (𝟙 e)) (Category.id_comp (𝟙 e)) =
      cellId (looseId e) := by
    rw [Companion.idIso_inv, Companion.uniqueUpToIso_inv]
    exact Companion.uniqueUpToIso_hom_vcomp_counit (Companion.id e) I₂
  rw [PseudoDoubleCategory.vcomp_assoc _ (hcomp I₂.idIso.inv (cellId n))
      (vcomp (hcomp I₂.counit (cellId n)) (leftUnitor n)
        (Category.comp_id (𝟙 e)) (Category.comp_id (𝟙 d)))
      (f₁₂ := 𝟙 e) (g₁₂ := g) (f₂₃ := 𝟙 e) (g₂₃ := 𝟙 d),
    ← PseudoDoubleCategory.vcomp_assoc (hcomp I₂.idIso.inv (cellId n))
      (hcomp I₂.counit (cellId n)) (leftUnitor n) (f₁₂ := 𝟙 e) (g₁₂ := 𝟙 d),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
      (hh := Category.id_comp _),
    hc, PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.hcomp_cellId,
    PseudoDoubleCategory.id_vcomp,
    PseudoDoubleCategory.vcomp_assoc (hcomp (cellId (looseId e ⊙ n)) G.counit)
      (rightUnitor (looseId e ⊙ n)) (leftUnitor n) (f₂₃ := 𝟙 e) (g₂₃ := 𝟙 d),
    ← PseudoDoubleCategory.rightUnitor_naturality (leftUnitor n),
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId (looseId e ⊙ n)) G.counit) _
      (rightUnitor n) (f₁₂ := 𝟙 e) (g₁₂ := g),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
      (hh := Category.comp_id _),
    PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.unitCell_id,
    PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.id_vcomp G.counit, ← PseudoDoubleCategory.vcomp_id (leftUnitor n),
    PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.comp_id _)
      (hh := Category.id_comp _),
    PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp,
    PseudoDoubleCategory.vcomp_assoc _ (hcomp (cellId n) G.counit) (rightUnitor n)
      (f₂₃ := 𝟙 e) (g₂₃ := g)]

private theorem hcomp_ofCompanionConjoint_companionId_cell {e d b : D}
    (I₂ : Companion (𝟙 e)) (n : Loose e d) {g : b ⟶ d} (G : Conjoint g) :
    vcomp (hcomp (hcomp I₂.idIso.inv (cellId n)) (cellId G.loose))
        (Restriction.ofCompanionConjoint I₂ n G).cell
        (Category.id_comp (𝟙 e)) (Category.id_comp g) =
      vcomp (hcomp (leftUnitor n) (cellId G.loose)) (Restriction.ofConjointRight n G).cell
        (Category.id_comp (𝟙 e)) (Category.id_comp g) := by
  have hcell : (Restriction.ofCompanionConjoint I₂ n G).cell =
      vcomp (vcomp (hcomp (cellId (I₂.loose ⊙ n)) G.counit) (rightUnitor (I₂.loose ⊙ n))
          (Category.comp_id (𝟙 e)) (Category.comp_id g))
        (vcomp (hcomp I₂.counit (cellId n)) (leftUnitor n)
          (Category.comp_id (𝟙 e)) (Category.comp_id (𝟙 d)))
        (Category.id_comp (𝟙 e)) (Category.comp_id g) := rfl
  have hinter :
      vcomp (hcomp (hcomp I₂.idIso.inv (cellId n)) (cellId G.loose))
          (hcomp (cellId (I₂.loose ⊙ n)) G.counit)
          (Category.id_comp (𝟙 e)) (Category.id_comp g) =
        vcomp (hcomp (cellId (looseId e ⊙ n)) G.counit)
          (hcomp (hcomp I₂.idIso.inv (cellId n)) (unitCell (𝟙 d)))
          (Category.id_comp (𝟙 e)) (Category.comp_id g) := by
    rw [← PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
        (hh := Category.id_comp _),
      PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id,
      PseudoDoubleCategory.unitCell_id,
      ← PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
        (hh := Category.comp_id _),
      PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id]
  rw [Restriction.ofConjointRight_cell, hcell,
    ← PseudoDoubleCategory.vcomp_assoc _ _
      (vcomp (hcomp I₂.counit (cellId n)) (leftUnitor n)
        (Category.comp_id (𝟙 e)) (Category.comp_id (𝟙 d)))
      (f₁₂ := 𝟙 e) (g₁₂ := g),
    ← PseudoDoubleCategory.vcomp_assoc _ (hcomp (cellId (I₂.loose ⊙ n)) G.counit)
      (rightUnitor (I₂.loose ⊙ n)) (f₁₂ := 𝟙 e) (g₁₂ := g),
    hinter, PseudoDoubleCategory.vcomp_assoc _ _ (rightUnitor (I₂.loose ⊙ n))
      (f₂₃ := 𝟙 e) (g₂₃ := 𝟙 d),
    PseudoDoubleCategory.rightUnitor_naturality (hcomp I₂.idIso.inv (cellId n)),
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId (looseId e ⊙ n)) G.counit) _
      (hcomp I₂.idIso.inv (cellId n)) (f₁₂ := 𝟙 e) (g₁₂ := g)]
  exact companionId_inv_vcomp_leftUnitor I₂ n G

private theorem restrictLooseCompIsoOf_step56 {a b c d e : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Conjoint g) (I₁ : Conjoint (𝟙 e)) (I₂ : Companion (𝟙 e))
    (m : Loose c e) (n : Loose e d) :
    vcomp
        (vcomp (hcomp (hcomp (cellId (F.loose ⊙ m)) I₁.idIso.inv)
            (cellId ((looseId e ⊙ n) ⊙ G.loose)))
          (hcomp (cellId ((F.loose ⊙ m) ⊙ I₁.loose))
            (hcomp (hcomp I₂.idIso.inv (cellId n)) (cellId G.loose)))
          (Category.id_comp _) (Category.id_comp _))
        (hcomp (Restriction.ofCompanionConjoint F m I₁).cell
          (Restriction.ofCompanionConjoint I₂ n G).cell)
        (Category.id_comp f) (Category.id_comp g) =
      vcomp (hcomp (rightUnitor (F.loose ⊙ m)) (hcomp (leftUnitor n) (cellId G.loose)))
        (hcomp (Restriction.ofCompanionLeft F m).cell (Restriction.ofConjointRight n G).cell)
        (Category.id_comp f) (Category.id_comp g) := by
  have hs :
      vcomp (hcomp (hcomp (cellId (F.loose ⊙ m)) I₁.idIso.inv)
          (cellId ((looseId e ⊙ n) ⊙ G.loose)))
        (hcomp (cellId ((F.loose ⊙ m) ⊙ I₁.loose))
          (hcomp (hcomp I₂.idIso.inv (cellId n)) (cellId G.loose)))
        (Category.id_comp _) (Category.id_comp _) =
      hcomp (hcomp (cellId (F.loose ⊙ m)) I₁.idIso.inv)
        (hcomp (hcomp I₂.idIso.inv (cellId n)) (cellId G.loose)) := by
    rw [← PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
        (hh := Category.id_comp _),
      PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp]
  calc
    vcomp
        (vcomp (hcomp (hcomp (cellId (F.loose ⊙ m)) I₁.idIso.inv)
            (cellId ((looseId e ⊙ n) ⊙ G.loose)))
          (hcomp (cellId ((F.loose ⊙ m) ⊙ I₁.loose))
            (hcomp (hcomp I₂.idIso.inv (cellId n)) (cellId G.loose)))
          (Category.id_comp _) (Category.id_comp _))
        (hcomp (Restriction.ofCompanionConjoint F m I₁).cell
          (Restriction.ofCompanionConjoint I₂ n G).cell)
        (Category.id_comp f) (Category.id_comp g)
      = vcomp (hcomp (hcomp (cellId (F.loose ⊙ m)) I₁.idIso.inv)
            (hcomp (hcomp I₂.idIso.inv (cellId n)) (cellId G.loose)))
          (hcomp (Restriction.ofCompanionConjoint F m I₁).cell
            (Restriction.ofCompanionConjoint I₂ n G).cell)
          (Category.id_comp f) (Category.id_comp g) := by rw [hs]
    _ = hcomp
          (vcomp (hcomp (cellId (F.loose ⊙ m)) I₁.idIso.inv)
            (Restriction.ofCompanionConjoint F m I₁).cell
            (Category.id_comp f) (Category.id_comp (𝟙 e)))
          (vcomp (hcomp (hcomp I₂.idIso.inv (cellId n)) (cellId G.loose))
            (Restriction.ofCompanionConjoint I₂ n G).cell
            (Category.id_comp (𝟙 e)) (Category.id_comp g)) :=
        (PseudoDoubleCategory.interchange _ _ _ _ (Category.id_comp f) (Category.id_comp (𝟙 e))
          (Category.id_comp g)).symm
    _ = hcomp
          (vcomp (rightUnitor (F.loose ⊙ m)) (Restriction.ofCompanionLeft F m).cell
            (Category.id_comp f) (Category.id_comp (𝟙 e)))
          (vcomp (hcomp (leftUnitor n) (cellId G.loose)) (Restriction.ofConjointRight n G).cell
            (Category.id_comp (𝟙 e)) (Category.id_comp g)) := by
        rw [hcomp_ofCompanionConjoint_conjointId_cell, hcomp_ofCompanionConjoint_companionId_cell]
    _ = vcomp (hcomp (rightUnitor (F.loose ⊙ m)) (hcomp (leftUnitor n) (cellId G.loose)))
          (hcomp (Restriction.ofCompanionLeft F m).cell (Restriction.ofConjointRight n G).cell)
          (Category.id_comp f) (Category.id_comp g) :=
        PseudoDoubleCategory.interchange _ _ _ _ (Category.id_comp f) (Category.id_comp (𝟙 e))
          (Category.id_comp g)

private theorem restrictLooseCompIsoOf_step34 {a b c d e : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Conjoint g) (m : Loose c e) (n : Loose e d) :
    vcomp
        (vcomp (hcomp (rightUnitorInv (F.loose ⊙ m)) (cellId (n ⊙ G.loose)))
          (hcomp (cellId ((F.loose ⊙ m) ⊙ looseId e))
            (hcomp (leftUnitorInv n) (cellId G.loose)))
          (Category.id_comp _) (Category.id_comp _))
        (hcomp (rightUnitor (F.loose ⊙ m)) (hcomp (leftUnitor n) (cellId G.loose)))
        (Category.id_comp _) (Category.id_comp _) =
      cellId ((F.loose ⊙ m) ⊙ (n ⊙ G.loose)) := by
  have hs :
      vcomp (hcomp (rightUnitorInv (F.loose ⊙ m)) (cellId (n ⊙ G.loose)))
        (hcomp (cellId ((F.loose ⊙ m) ⊙ looseId e))
          (hcomp (leftUnitorInv n) (cellId G.loose)))
        (Category.id_comp _) (Category.id_comp _) =
      hcomp (rightUnitorInv (F.loose ⊙ m)) (hcomp (leftUnitorInv n) (cellId G.loose)) := by
    rw [← PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
        (hh := Category.id_comp _),
      PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp]
  rw [hs, ← PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
      (hh := Category.id_comp _),
    PseudoDoubleCategory.rightUnitorInv_vcomp,
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
      (hh := Category.id_comp _),
    PseudoDoubleCategory.leftUnitorInv_vcomp,
    PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.hcomp_cellId,
    PseudoDoubleCategory.hcomp_cellId]

private theorem restrictLooseCompIsoOf_hom_eq {a b c d e : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Conjoint g) (I₁ : Conjoint (𝟙 e)) (I₂ : Companion (𝟙 e))
    (m : Loose c e) (n : Loose e d) :
    (restrictLooseCompIsoOf F G I₁ I₂ m n).hom =
      vcomp
        (vcomp (hcomp (associatorInv F.loose m n) (cellId G.loose))
          (associator (F.loose ⊙ m) n G.loose) (Category.id_comp _) (Category.id_comp _))
        (vcomp
          (vcomp (hcomp (rightUnitorInv (F.loose ⊙ m)) (cellId (n ⊙ G.loose)))
            (hcomp (cellId ((F.loose ⊙ m) ⊙ looseId e))
              (hcomp (leftUnitorInv n) (cellId G.loose)))
            (Category.id_comp _) (Category.id_comp _))
          (vcomp (hcomp (hcomp (cellId (F.loose ⊙ m)) I₁.idIso.inv)
              (cellId ((looseId e ⊙ n) ⊙ G.loose)))
            (hcomp (cellId ((F.loose ⊙ m) ⊙ I₁.loose))
              (hcomp (hcomp I₂.idIso.inv (cellId n)) (cellId G.loose)))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  simp only [restrictLooseCompIsoOf, Iso.toGlobularIso_hom, Iso.trans_hom,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom, Iso.symm_hom,
    LooseHom.comp_def, LooseBicat.associator_hom, LooseBicat.associator_inv,
    LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_inv,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def]
  rw [← PseudoDoubleCategory.vcomp_assoc (hcomp (associatorInv F.loose m n) (cellId G.loose))
      (associator (F.loose ⊙ m) n G.loose) _ (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b),
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (rightUnitorInv (F.loose ⊙ m)) _)
      (hcomp (cellId ((F.loose ⊙ m) ⊙ looseId e)) _) _ (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b)]

private theorem restrictLooseCompIsoOf_hom_vcomp_hcomp_expand {a b c d e : D} {f : a ⟶ c}
    {g : b ⟶ d} (F : Companion f) (G : Conjoint g) (I₁ : Conjoint (𝟙 e)) (I₂ : Companion (𝟙 e))
    (m : Loose c e) (n : Loose e d) :
    vcomp (restrictLooseCompIsoOf F G I₁ I₂ m n).hom
        (hcomp (Restriction.ofCompanionConjoint F m I₁).cell
          (Restriction.ofCompanionConjoint I₂ n G).cell)
        (Category.id_comp f) (Category.id_comp g) =
      vcomp
        (vcomp (hcomp (associatorInv F.loose m n) (cellId G.loose))
          (associator (F.loose ⊙ m) n G.loose) (Category.id_comp _) (Category.id_comp _))
        (vcomp
          (vcomp (hcomp (rightUnitorInv (F.loose ⊙ m)) (cellId (n ⊙ G.loose)))
            (hcomp (cellId ((F.loose ⊙ m) ⊙ looseId e))
              (hcomp (leftUnitorInv n) (cellId G.loose)))
            (Category.id_comp _) (Category.id_comp _))
          (vcomp
            (vcomp (hcomp (hcomp (cellId (F.loose ⊙ m)) I₁.idIso.inv)
                (cellId ((looseId e ⊙ n) ⊙ G.loose)))
              (hcomp (cellId ((F.loose ⊙ m) ⊙ I₁.loose))
                (hcomp (hcomp I₂.idIso.inv (cellId n)) (cellId G.loose)))
              (Category.id_comp _) (Category.id_comp _))
            (hcomp (Restriction.ofCompanionConjoint F m I₁).cell
              (Restriction.ofCompanionConjoint I₂ n G).cell)
            (Category.id_comp f) (Category.id_comp g))
          (Category.id_comp f) (Category.id_comp g))
        (Category.id_comp f) (Category.id_comp g) := by
  rw [restrictLooseCompIsoOf_hom_eq,
    PseudoDoubleCategory.vcomp_assoc _ _ _ (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b) (f₂₃ := f) (g₂₃ := g)]
  exact congrArg (fun z => vcomp _ z (Category.id_comp f) (Category.id_comp g))
    (PseudoDoubleCategory.vcomp_assoc _ _ _ (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b) (f₂₃ := f) (g₂₃ := g))

private theorem restrictLooseCompIsoOf_hom_vcomp_hcomp {a b c d e : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Conjoint g) (I₁ : Conjoint (𝟙 e)) (I₂ : Companion (𝟙 e))
    (m : Loose c e) (n : Loose e d) :
    vcomp (restrictLooseCompIsoOf F G I₁ I₂ m n).hom
        (hcomp (Restriction.ofCompanionConjoint F m I₁).cell
          (Restriction.ofCompanionConjoint I₂ n G).cell)
        (Category.id_comp f) (Category.id_comp g) =
      (Restriction.ofCompanionConjoint F (m ⊙ n) G).cell := by
  refine (restrictLooseCompIsoOf_hom_vcomp_hcomp_expand F G I₁ I₂ m n).trans ?_
  refine (congrArg (fun z => vcomp _ (vcomp _ z (Category.id_comp f) (Category.id_comp g))
    (Category.id_comp f) (Category.id_comp g)) (restrictLooseCompIsoOf_step56 F G I₁ I₂ m n)).trans
    ?_
  refine (congrArg (fun z => vcomp _ z (Category.id_comp f) (Category.id_comp g))
    (PseudoDoubleCategory.vcomp_assoc _ _ _ (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b) (f₂₃ := f)
      (g₂₃ := g)).symm).trans ?_
  refine (congrArg (fun z => vcomp _ z (Category.id_comp f) (Category.id_comp g))
    (by rw [restrictLooseCompIsoOf_step34, PseudoDoubleCategory.id_vcomp])).trans ?_
  exact hcomp_ofCompanionLeft_ofConjointRight_eq F m n G

private def extendLooseCompIsoOf {a b c d e : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Companion g) (I₁ : Companion (𝟙 e)) (I₂ : Conjoint (𝟙 e))
    (m : Loose a e) (n : Loose e b) :
    GlobularIso ((F.loose ⊙ (m ⊙ n)) ⊙ G.loose)
      (((F.loose ⊙ m) ⊙ I₁.loose) ⊙ ((I₂.loose ⊙ n) ⊙ G.loose)) :=
  let F' : (⟨c⟩ : LooseBicat D) ⟶ ⟨a⟩ := F.loose
  let m' : (⟨a⟩ : LooseBicat D) ⟶ ⟨e⟩ := m
  let n' : (⟨e⟩ : LooseBicat D) ⟶ ⟨b⟩ := n
  let G' : (⟨b⟩ : LooseBicat D) ⟶ ⟨d⟩ := G.loose
  let Fm' : (⟨c⟩ : LooseBicat D) ⟶ ⟨e⟩ := F.loose ⊙ m
  let idE : (⟨e⟩ : LooseBicat D) ⟶ ⟨e⟩ := looseId e
  let eN' : (⟨e⟩ : LooseBicat D) ⟶ ⟨b⟩ := looseId e ⊙ n
  let nG' : (⟨e⟩ : LooseBicat D) ⟶ ⟨d⟩ := n ⊙ G.loose
  let i₁ : (idE ≅ I₁.loose) := I₁.idIso.symm
  let i₂ : (idE ≅ I₂.loose) := I₂.idIso.symm
  Iso.toGlobularIso <|
    ((α_ F' m' n').symm ▷ᵢ G') ≪≫
      (α_ Fm' n' G') ≪≫
      ((ρ_ Fm').symm ▷ᵢ nG') ≪≫
      ((Fm' ⊙ idE : (⟨c⟩ : LooseBicat D) ⟶ ⟨e⟩) ◁ᵢ ((λ_ n').symm ▷ᵢ G')) ≪≫
      ((Fm' ◁ᵢ i₁) ▷ᵢ (eN' ⊙ G.loose : (⟨e⟩ : LooseBicat D) ⟶ ⟨d⟩)) ≪≫
      ((Fm' ⊙ I₁.loose : (⟨c⟩ : LooseBicat D) ⟶ ⟨e⟩) ◁ᵢ ((i₂ ▷ᵢ n') ▷ᵢ G'))

private theorem extendLooseCompIsoOf_hom_unop_eq {a b c d e : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Companion g) (I₁ : Companion (𝟙 e)) (I₂ : Conjoint (𝟙 e))
    (m : Loose a e) (n : Loose e b) :
    TightOp.Cell.unop (restrictLooseCompIsoOf
        ((Companion.tightOpEquivConjoint f).symm F)
        ((Conjoint.tightOpEquivCompanion g).symm G)
        ((Conjoint.tightOpEquivCompanion (𝟙 e)).symm I₁)
        ((Companion.tightOpEquivConjoint (𝟙 e)).symm I₂)
        (TightOp.opLoose m) (TightOp.opLoose n)).inv =
      (extendLooseCompIsoOf F G I₁ I₂ m n).hom := by
  simp only [restrictLooseCompIsoOf, extendLooseCompIsoOf, Iso.toGlobularIso_inv,
    Iso.toGlobularIso_hom, Iso.trans_inv, Iso.trans_hom, Bicategory.whiskerRightIso_inv,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_inv, Bicategory.whiskerLeftIso_hom,
    Iso.symm_inv, Iso.symm_hom, LooseHom.comp_def,
    LooseBicat.associator_hom, LooseBicat.associator_inv,
    LooseBicat.leftUnitor_hom, LooseBicat.leftUnitor_inv,
    LooseBicat.rightUnitor_hom, LooseBicat.rightUnitor_inv,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def,
    TightOp.unop_vcomp, TightOp.unop_hcomp, TightOp.unop_cellId,
    TightOp.unop_associator, TightOp.unop_associatorInv,
    TightOp.unop_leftUnitor, TightOp.unop_rightUnitor,
    tightOp_companion_idIso_hom, tightOp_conjoint_idIso_hom]
  rfl

private theorem extendLooseCompIsoOf_vcomp_hom {a b c d e : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Companion g) (I₁ : Companion (𝟙 e)) (I₂ : Conjoint (𝟙 e))
    (m : Loose a e) (n : Loose e b) :
    vcomp (Extension.ofConjointCompanion F (m ⊙ n) G).cell
        (extendLooseCompIsoOf F G I₁ I₂ m n).hom (Category.comp_id f) (Category.comp_id g) =
      hcomp (Extension.ofConjointCompanion F m I₁).cell
        (Extension.ofConjointCompanion I₂ n G).cell := by
  let eIso := restrictLooseCompIsoOf
    ((Companion.tightOpEquivConjoint f).symm F)
    ((Conjoint.tightOpEquivCompanion g).symm G)
    ((Conjoint.tightOpEquivCompanion (𝟙 e)).symm I₁)
    ((Companion.tightOpEquivConjoint (𝟙 e)).symm I₂)
    (TightOp.opLoose m) (TightOp.opLoose n)
  have h := tightOp_unop_vcomp_inv eIso
    (hcomp (Restriction.ofCompanionConjoint ((Companion.tightOpEquivConjoint f).symm F)
        (TightOp.opLoose m) ((Conjoint.tightOpEquivCompanion (𝟙 e)).symm I₁)).cell
      (Restriction.ofCompanionConjoint ((Companion.tightOpEquivConjoint (𝟙 e)).symm I₂)
        (TightOp.opLoose n) ((Conjoint.tightOpEquivCompanion g).symm G)).cell)
    (Restriction.ofCompanionConjoint ((Companion.tightOpEquivConjoint f).symm F)
      (TightOp.opLoose m ⊙ TightOp.opLoose n)
      ((Conjoint.tightOpEquivCompanion g).symm G)).cell
    (restrictLooseCompIsoOf_hom_vcomp_hcomp _ _ _ _ _ _)
  rw [← extendLooseCompIsoOf_hom_unop_eq]
  exact h

end LooseCompHelpers

/-! ### Equipment calculus API -/

namespace IsEquipment

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D] [IsEquipment D]

/-- Rewriting bridge between `restrictCell` and `Restriction.ofCompanionConjoint`. -/
theorem restrictCell_eq_ofCompanionConjoint {a b c d : D} (f : a ⟶ c) (n : Loose c d)
    (g : b ⟶ d) :
    restrictCell f n g =
      (Restriction.ofCompanionConjoint (Companion.choose f) n (Conjoint.choose g)).cell :=
  (restrictCell_eq f n g).trans
    (Restriction.ofCompanionConjoint_cell_eq (Companion.choose f) n (Conjoint.choose g)).symm

/-- Rewriting bridge between `extendCell` and `Extension.ofConjointCompanion`. -/
theorem extendCell_eq_ofConjointCompanion {a b c d : D} (f : a ⟶ c) (m : Loose a b)
    (g : b ⟶ d) :
    extendCell f m g =
      (Extension.ofConjointCompanion (Conjoint.choose f) m (Companion.choose g)).cell :=
  (extendCell_eq f m g).trans
    (Extension.ofConjointCompanion_cell_eq (Conjoint.choose f) m (Companion.choose g)).symm

section Map

/-- Functorial action of `IsEquipment.restrict` on globular cells. -/
noncomputable def restrictMap {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)
    {n n' : Loose c d} (α : Globular n n') :
    Globular (restrict f n g) (restrict f n' g) :=
  hcomp (hcomp (cellId (Companion.choose f).loose) α) (cellId (Conjoint.choose g).loose)

theorem restrictMap_def {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)
    {n n' : Loose c d} (α : Globular n n') :
    restrictMap f g α =
      hcomp (hcomp (cellId (Companion.choose f).loose) α) (cellId (Conjoint.choose g).loose) :=
  (rfl)

@[simp]
theorem restrictMap_id {a b c d : D} (f : a ⟶ c) (g : b ⟶ d) (n : Loose c d) :
    restrictMap f g (cellId n) = cellId (restrict f n g) := by
  simp [restrictMap, restrict]

@[simp]
theorem restrictMap_comp {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)
    {n₁ n₂ n₃ : Loose c d} (α : Globular n₁ n₂) (β : Globular n₂ n₃) :
    restrictMap f g (Globular.comp α β) =
      Globular.comp (restrictMap f g α) (restrictMap f g β) := by
  symm
  simp only [restrictMap, restrict, Globular.comp_def]
  rw [← PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
      (hh := Category.id_comp _),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
      (hh := Category.id_comp _),
    PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.id_vcomp]

@[simp]
theorem restrictMap_vcomp_restrictCell {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)
    {n n' : Loose c d} (α : Globular n n') :
    vcomp (restrictMap f g α) (restrictCell f n' g) (Category.id_comp f) (Category.id_comp g) =
      vcomp (restrictCell f n g) α (Category.comp_id f) (Category.comp_id g) := by
  rw [restrictCell_eq_ofCompanionConjoint, restrictCell_eq_ofCompanionConjoint]
  exact Restriction.ofCompanionConjoint_map_vcomp_cell (Companion.choose f) (Conjoint.choose g) α

/-- Functorial action of `IsEquipment.extend` on globular cells. -/
noncomputable def extendMap {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)
    {m m' : Loose a b} (α : Globular m m') :
    Globular (extend f m g) (extend f m' g) :=
  hcomp (hcomp (cellId (Conjoint.choose f).loose) α) (cellId (Companion.choose g).loose)

theorem extendMap_def {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)
    {m m' : Loose a b} (α : Globular m m') :
    extendMap f g α =
      hcomp (hcomp (cellId (Conjoint.choose f).loose) α) (cellId (Companion.choose g).loose) :=
  (rfl)

@[simp]
theorem extendMap_id {a b c d : D} (f : a ⟶ c) (g : b ⟶ d) (m : Loose a b) :
    extendMap f g (cellId m) = cellId (extend f m g) := by
  simp [extendMap, extend]

@[simp]
theorem extendMap_comp {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)
    {m₁ m₂ m₃ : Loose a b} (α : Globular m₁ m₂) (β : Globular m₂ m₃) :
    extendMap f g (Globular.comp α β) =
      Globular.comp (extendMap f g α) (extendMap f g β) := by
  symm
  simp only [extendMap, extend, Globular.comp_def]
  rw [← PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
      (hh := Category.id_comp _),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
      (hh := Category.id_comp _),
    PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.id_vcomp]

@[simp]
theorem extendCell_vcomp_extendMap {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)
    {m m' : Loose a b} (α : Globular m m') :
    vcomp (extendCell f m g) (extendMap f g α) (Category.comp_id f) (Category.comp_id g) =
      vcomp α (extendCell f m' g) (Category.id_comp f) (Category.id_comp g) := by
  rw [extendCell_eq_ofConjointCompanion, extendCell_eq_ofConjointCompanion]
  exact Extension.ofConjointCompanion_cell_vcomp_map (Conjoint.choose f) (Companion.choose g) α

end Map

section LooseComp

/-- Canonical globular isomorphism `restrict f (m ⊙ n) g ≅ restrict f m (𝟙 e) ⊙ restrict (𝟙 e) n g`.
-/
noncomputable def restrictLooseCompIso {a b c d e : D} (f : a ⟶ c) (m : Loose c e) (n : Loose e d)
    (g : b ⟶ d) :
    GlobularIso (restrict f (m ⊙ n) g) (restrict f m (𝟙 e) ⊙ restrict (𝟙 e) n g) :=
  restrictLooseCompIsoOf (Companion.choose f) (Conjoint.choose g) (Conjoint.choose (𝟙 e))
    (Companion.choose (𝟙 e)) m n

instance isCartesianCell_hcomp_restrictCell {a b c d e : D} (f : a ⟶ c) (m : Loose c e)
    (n : Loose e d) (g : b ⟶ d) :
    IsCartesianCell (hcomp (restrictCell f m (𝟙 e)) (restrictCell (𝟙 e) n g)) := by
  rw [restrictCell_eq_ofCompanionConjoint, restrictCell_eq_ofCompanionConjoint]
  exact isCartesianCell_hcomp_of_restriction (Companion.choose f) (Conjoint.choose g)
    (Restriction.ofCompanionConjoint (Companion.choose f) m (Conjoint.choose (𝟙 e)))
    (Restriction.ofCompanionConjoint (Companion.choose (𝟙 e)) n (Conjoint.choose g))

@[simp]
theorem restrictLooseCompIso_hom_vcomp_hcomp {a b c d e : D} (f : a ⟶ c) (m : Loose c e)
    (n : Loose e d) (g : b ⟶ d) :
    vcomp (restrictLooseCompIso f m n g).hom
        (hcomp (restrictCell f m (𝟙 e)) (restrictCell (𝟙 e) n g))
        (Category.id_comp f) (Category.id_comp g) =
      restrictCell f (m ⊙ n) g := by
  rw [restrictCell_eq_ofCompanionConjoint, restrictCell_eq_ofCompanionConjoint,
    restrictCell_eq_ofCompanionConjoint]
  exact restrictLooseCompIsoOf_hom_vcomp_hcomp (Companion.choose f) (Conjoint.choose g)
    (Conjoint.choose (𝟙 e)) (Companion.choose (𝟙 e)) m n

@[simp]
theorem restrictLooseCompIso_inv_vcomp_restrictCell {a b c d e : D} (f : a ⟶ c) (m : Loose c e)
    (n : Loose e d) (g : b ⟶ d) :
    vcomp (restrictLooseCompIso f m n g).inv (restrictCell f (m ⊙ n) g)
        (Category.id_comp f) (Category.id_comp g) =
      hcomp (restrictCell f m (𝟙 e)) (restrictCell (𝟙 e) n g) :=
  ((restrictLooseCompIso f m n g).inv_vcomp_eq_iff _ _
    (hf := Category.id_comp f) (hg := Category.id_comp g)
    (hf' := Category.id_comp f) (hg' := Category.id_comp g)).mpr
    (restrictLooseCompIso_hom_vcomp_hcomp f m n g).symm

/-- Naturality of `restrictLooseCompIso` with respect to globular cells. -/
theorem restrictLooseCompIso_naturality {a b c d e : D} (f : a ⟶ c) (g : b ⟶ d)
    {m m' : Loose c e} {n n' : Loose e d} (α : Globular m m') (β : Globular n n') :
    Globular.comp (restrictMap f g (hcomp α β)) (restrictLooseCompIso f m' n' g).hom =
      Globular.comp (restrictLooseCompIso f m n g).hom
        (hcomp (restrictMap f (𝟙 e) α) (restrictMap (𝟙 e) g β)) := by
  refine IsCartesianCell.vcomp_ext (hcomp (restrictCell f m' (𝟙 e)) (restrictCell (𝟙 e) n' g))
    (Category.id_comp f) (Category.id_comp g) ?_
  rw [Globular.comp_def, Globular.comp_def,
    PseudoDoubleCategory.vcomp_assoc (f₂₃ := f) (g₂₃ := g),
    PseudoDoubleCategory.vcomp_assoc (f₂₃ := f) (g₂₃ := g),
    restrictLooseCompIso_hom_vcomp_hcomp, restrictMap_vcomp_restrictCell,
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.id_comp (𝟙 e))
      (hh := Category.id_comp g),
    restrictMap_vcomp_restrictCell, restrictMap_vcomp_restrictCell,
    PseudoDoubleCategory.interchange (hf := Category.comp_id f) (hg := Category.comp_id (𝟙 e))
      (hh := Category.comp_id g),
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := f) (g₁₂ := g),
    restrictLooseCompIso_hom_vcomp_hcomp]

/-- Canonical globular isomorphism `extend f (m ⊙ n) g ≅ extend f m (𝟙 e) ⊙ extend (𝟙 e) n g`. -/
noncomputable def extendLooseCompIso {a b c d e : D} (f : a ⟶ c) (m : Loose a e) (n : Loose e b)
    (g : b ⟶ d) :
    GlobularIso (extend f (m ⊙ n) g) (extend f m (𝟙 e) ⊙ extend (𝟙 e) n g) :=
  extendLooseCompIsoOf (Conjoint.choose f) (Companion.choose g) (Companion.choose (𝟙 e))
    (Conjoint.choose (𝟙 e)) m n

instance isOpcartesianCell_hcomp_extendCell {a b c d e : D} (f : a ⟶ c) (m : Loose a e)
    (n : Loose e b) (g : b ⟶ d) :
    IsOpcartesianCell (hcomp (extendCell f m (𝟙 e)) (extendCell (𝟙 e) n g)) := by
  rw [extendCell_eq_ofConjointCompanion, extendCell_eq_ofConjointCompanion]
  exact isOpcartesianCell_hcomp_of_extension (Conjoint.choose f) (Companion.choose g)
    (Extension.ofConjointCompanion (Conjoint.choose f) m (Companion.choose (𝟙 e)))
    (Extension.ofConjointCompanion (Conjoint.choose (𝟙 e)) n (Companion.choose g))

@[simp]
theorem extendCell_vcomp_extendLooseCompIso_hom {a b c d e : D} (f : a ⟶ c) (m : Loose a e)
    (n : Loose e b) (g : b ⟶ d) :
    vcomp (extendCell f (m ⊙ n) g) (extendLooseCompIso f m n g).hom
        (Category.comp_id f) (Category.comp_id g) =
      hcomp (extendCell f m (𝟙 e)) (extendCell (𝟙 e) n g) := by
  rw [extendCell_eq_ofConjointCompanion, extendCell_eq_ofConjointCompanion,
    extendCell_eq_ofConjointCompanion]
  exact extendLooseCompIsoOf_vcomp_hom (Conjoint.choose f) (Companion.choose g)
    (Companion.choose (𝟙 e)) (Conjoint.choose (𝟙 e)) m n

@[simp]
theorem hcomp_extendCell_vcomp_extendLooseCompIso_inv {a b c d e : D} (f : a ⟶ c) (m : Loose a e)
    (n : Loose e b) (g : b ⟶ d) :
    vcomp (hcomp (extendCell f m (𝟙 e)) (extendCell (𝟙 e) n g))
        (extendLooseCompIso f m n g).inv (Category.comp_id f) (Category.comp_id g) =
      extendCell f (m ⊙ n) g :=
  (((extendLooseCompIso f m n g).eq_vcomp_inv_iff _ _
    (hf := Category.comp_id f) (hg := Category.comp_id g)
    (hf' := Category.comp_id f) (hg' := Category.comp_id g)).mpr
    (extendCell_vcomp_extendLooseCompIso_hom f m n g)).symm

/-- Naturality of `extendLooseCompIso` with respect to globular cells. -/
theorem extendLooseCompIso_naturality {a b c d e : D} (f : a ⟶ c) (g : b ⟶ d)
    {m m' : Loose a e} {n n' : Loose e b} (α : Globular m m') (β : Globular n n') :
    Globular.comp (extendMap f g (hcomp α β)) (extendLooseCompIso f m' n' g).hom =
      Globular.comp (extendLooseCompIso f m n g).hom
        (hcomp (extendMap f (𝟙 e) α) (extendMap (𝟙 e) g β)) := by
  refine IsOpcartesianCell.vcomp_ext (extendCell f (m ⊙ n) g)
    (Category.comp_id f) (Category.comp_id g) ?_
  rw [Globular.comp_def, Globular.comp_def,
    ← PseudoDoubleCategory.vcomp_assoc (extendCell f (m ⊙ n) g) _ _
      (f₁₂ := f) (g₁₂ := g),
    ← PseudoDoubleCategory.vcomp_assoc (extendCell f (m ⊙ n) g) _ _
      (f₁₂ := f) (g₁₂ := g),
    extendCell_vcomp_extendMap, extendCell_vcomp_extendLooseCompIso_hom,
    PseudoDoubleCategory.vcomp_assoc (hcomp α β) (extendCell f (m' ⊙ n') g) _
      (f₂₃ := f) (g₂₃ := g),
    extendCell_vcomp_extendLooseCompIso_hom,
    ← PseudoDoubleCategory.interchange (hf := Category.comp_id f) (hg := Category.comp_id (𝟙 e))
      (hh := Category.comp_id g),
    extendCell_vcomp_extendMap, extendCell_vcomp_extendMap,
    PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.id_comp (𝟙 e))
      (hh := Category.id_comp g)]

end LooseComp

end IsEquipment

end TauCeti
