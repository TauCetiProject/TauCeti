/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EqToHom
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Basic
public import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Invertible cells and unit coherence in pseudo double categories

This module develops invertible cells in a pseudo double category, inverse naturality of the
coherence cells, and coherence properties derived from invertibility:

* `TauCeti.CellIso` and `TauCeti.GlobularIso`: bundled invertible cells over tight isomorphisms
  (and identity frames, respectively), with identity, inverse and composition operations,
  `leftUnitorIso`, `rightUnitorIso`, `associatorIso`, and `gatherSidesIso` (along with its
  naturality and unitor coherence laws).
* `TauCeti.IsIsoCell` and `TauCeti.invCell`: unbundled invertibility predicate for cells over
  tight `IsIso` frames, uniqueness of inverses (`TauCeti.eq_of_vcomp_eq_id`), and cancellation
  laws for tight composition.
* Inverse naturality of `leftUnitorInv`, `rightUnitorInv`, and `associatorInv`, and the
  identification of `hcomp (unitCell f) (unitCell f)` with `unitCell f` under the unitors.
* `TauCeti.LooseHom` and `TauCeti.LooseBicat`: the globular hom-categories and loose bicategory,
  giving access to Mathlib's bicategorical coherence API. In particular,
  `leftUnitor (looseId a) = rightUnitor (looseId a)` follows from that API.

The globular algebra follows the names and conventions of `CategoryTheory.Bicategory` in
`Mathlib.CategoryTheory.Bicategory.Basic`. Unit coherence uses its `unitors_equal` and
`unitors_inv_equal` directly. The inverse pentagon and triangle identities are also supplied
as cell-level lemmas; further identities such as `whiskerLeft_rightUnitor` and
`leftUnitor_whiskerRight` are available through `LooseBicat D`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §2.
* G. M. Kelly, *On MacLane's conditions for coherence of natural associativities,
  commutativities, etc.*, Journal of Algebra **1** (1964), 397–402.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

/-! ### Invertible cells -/

section Struct

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategoryStruct.{u, v, w, x} D]

/-- A bundled invertible cell over tight isomorphisms `e₁ : a ≅ c` and `e₂ : b ≅ d`. -/
@[ext]
structure CellIso {a b c d : D} (m : Loose a b) (n : Loose c d) (e₁ : a ≅ c) (e₂ : b ≅ d) where
  /-- The forward cell. -/
  hom : Cell m n e₁.hom e₂.hom
  /-- The inverse cell. -/
  inv : Cell n m e₁.inv e₂.inv
  /-- Tight composition of `hom` and `inv` is the identity cell on `m`. -/
  hom_inv_id : vcomp hom inv e₁.hom_inv_id e₂.hom_inv_id = cellId m
  /-- Tight composition of `inv` and `hom` is the identity cell on `n`. -/
  inv_hom_id : vcomp inv hom e₁.inv_hom_id e₂.inv_hom_id = cellId n

attribute [simp] CellIso.hom_inv_id CellIso.inv_hom_id

/-- A globular isomorphism between loose arrows with the same endpoints. -/
abbrev GlobularIso {a b : D} (m n : Loose a b) : Type x :=
  CellIso m n (Iso.refl a) (Iso.refl b)

namespace CellIso

/-- The inverse of an invertible cell. -/
def symm {a b c d : D} {m : Loose a b} {n : Loose c d} {e₁ : a ≅ c} {e₂ : b ≅ d}
    (α : CellIso m n e₁ e₂) : CellIso n m e₁.symm e₂.symm where
  hom := α.inv
  inv := α.hom
  hom_inv_id := α.inv_hom_id
  inv_hom_id := α.hom_inv_id

@[simp]
theorem symm_hom {a b c d : D} {m : Loose a b} {n : Loose c d} {e₁ : a ≅ c} {e₂ : b ≅ d}
    (α : CellIso m n e₁ e₂) : α.symm.hom = α.inv := (rfl)

@[simp]
theorem symm_inv {a b c d : D} {m : Loose a b} {n : Loose c d} {e₁ : a ≅ c} {e₂ : b ≅ d}
    (α : CellIso m n e₁ e₂) : α.symm.inv = α.hom := (rfl)

@[simp]
theorem symm_symm {a b c d : D} {m : Loose a b} {n : Loose c d} {e₁ : a ≅ c} {e₂ : b ≅ d}
    (α : CellIso m n e₁ e₂) : α.symm.symm = α := (rfl)

end CellIso

/-- Predicate asserting that a cell `α : Cell m n f g` with invertible frames `f` and `g` admits
a two-sided inverse for tight composition. -/
class IsIsoCell {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    [IsIso f] [IsIso g] (α : Cell m n f g) : Prop where
  /-- Existence of a two-sided inverse cell. -/
  out : ∃ β : Cell n m (inv f) (inv g),
    vcomp α β (IsIso.hom_inv_id f) (IsIso.hom_inv_id g) = cellId m ∧
      vcomp β α (IsIso.inv_hom_id f) (IsIso.inv_hom_id g) = cellId n

/-- The inverse of a cell satisfying `IsIsoCell`. -/
noncomputable def invCell {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    [IsIso f] [IsIso g] (α : Cell m n f g) [IsIsoCell α] : Cell n m (inv f) (inv g) :=
  Classical.choose (IsIsoCell.out (α := α))

@[simp]
theorem vcomp_invCell {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    [IsIso f] [IsIso g] (α : Cell m n f g) [IsIsoCell α]
    (hf : f ≫ inv f = 𝟙 a := by cat_disch) (hg : g ≫ inv g = 𝟙 b := by cat_disch) :
    vcomp α (invCell α) hf hg = cellId m := by
  exact (Classical.choose_spec (IsIsoCell.out (α := α))).1

@[simp]
theorem invCell_vcomp {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    [IsIso f] [IsIso g] (α : Cell m n f g) [IsIsoCell α]
    (hf : inv f ≫ f = 𝟙 c := by cat_disch) (hg : inv g ≫ g = 𝟙 d := by cat_disch) :
    vcomp (invCell α) α hf hg = cellId n := by
  exact (Classical.choose_spec (IsIsoCell.out (α := α))).2

instance CellIso.isIsoCell {a b c d : D} {m : Loose a b} {n : Loose c d}
    {e₁ : a ≅ c} {e₂ : b ≅ d} (α : CellIso m n e₁ e₂) : IsIsoCell α.hom :=
  ⟨⟨α.inv.cast (IsIso.inv_eq_of_hom_inv_id e₁.hom_inv_id).symm
      (IsIso.inv_eq_of_hom_inv_id e₂.hom_inv_id).symm,
    by simp, by simp⟩⟩

/-- Bundle a cell satisfying `IsIsoCell` into a `CellIso`. -/
noncomputable def IsIsoCell.toCellIso {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} [IsIso f] [IsIso g] (α : Cell m n f g) [IsIsoCell α] :
    CellIso m n (asIso f) (asIso g) where
  hom := α
  inv := invCell α
  hom_inv_id := vcomp_invCell α
  inv_hom_id := invCell_vcomp α

@[simp]
theorem IsIsoCell.toCellIso_hom {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} [IsIso f] [IsIso g] (α : Cell m n f g) [IsIsoCell α] :
    (IsIsoCell.toCellIso α).hom = α := (rfl)

@[simp]
theorem IsIsoCell.toCellIso_inv {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} [IsIso f] [IsIso g] (α : Cell m n f g) [IsIsoCell α] :
    (IsIsoCell.toCellIso α).inv = invCell α := (rfl)

/-- Bundle a globular cell satisfying `IsIsoCell` into a `GlobularIso`. -/
noncomputable def IsIsoCell.toGlobularIso {a b : D} {m n : Loose a b} (α : Globular m n)
    [IsIsoCell α] : GlobularIso m n where
  hom := α
  inv := (invCell α).cast IsIso.inv_id IsIso.inv_id
  hom_inv_id := by simp
  inv_hom_id := by simp

@[simp]
theorem IsIsoCell.toGlobularIso_hom {a b : D} {m n : Loose a b} (α : Globular m n)
    [IsIsoCell α] : (IsIsoCell.toGlobularIso α).hom = α := (rfl)

@[simp]
theorem IsIsoCell.toGlobularIso_inv {a b : D} {m n : Loose a b} (α : Globular m n)
    [IsIsoCell α] :
    (IsIsoCell.toGlobularIso α).inv = (invCell α).cast IsIso.inv_id IsIso.inv_id := (rfl)

theorem isIsoCell_cast {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f f' : a ⟶ c} {g g' : b ⟶ d} (α : Cell m n f g)
    (hf : f = f') (hg : g = g') [IsIso f] [IsIso g] [IsIso f'] [IsIso g']
    [IsIsoCell α] : IsIsoCell (α.cast hf hg) := by
  subst hf hg
  simpa using (inferInstance : IsIsoCell α)

theorem isIsoCell_cast_iff {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f f' : a ⟶ c} {g g' : b ⟶ d} (α : Cell m n f g)
    (hf : f = f') (hg : g = g') [IsIso f] [IsIso g] [IsIso f'] [IsIso g'] :
    IsIsoCell (α.cast hf hg) ↔ IsIsoCell α := by
  subst hf hg
  simp

end Struct

section Lawful

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- A left inverse and a right inverse of a cell for tight composition must agree. -/
theorem eq_of_vcomp_eq_id {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ a} {g' : d ⟶ b}
    (hf₁ : f ≫ f' = 𝟙 a) (hg₁ : g ≫ g' = 𝟙 b) (hf₂ : f' ≫ f = 𝟙 c) (hg₂ : g' ≫ g = 𝟙 d)
    (α : Cell m n f g) (β₁ β₂ : Cell n m f' g')
    (h₁ : vcomp β₁ α hf₂ hg₂ = cellId n) (h₂ : vcomp α β₂ hf₁ hg₁ = cellId m) :
    β₁ = β₂ := by
  calc
    β₁ = vcomp β₁ (cellId m) (Category.comp_id f') (Category.comp_id g') :=
      (PseudoDoubleCategory.vcomp_id β₁).symm
    _ = vcomp β₁ (vcomp α β₂ hf₁ hg₁) (Category.comp_id f') (Category.comp_id g') := by
      rw [h₂]
    _ = vcomp (vcomp β₁ α hf₂ hg₂) β₂ (Category.id_comp f') (Category.id_comp g') :=
      (PseudoDoubleCategory.vcomp_assoc β₁ α β₂ hf₂ hg₂ hf₁ hg₁
        (Category.id_comp f') (Category.id_comp g')
        (Category.comp_id f') (Category.comp_id g')).symm
    _ = vcomp (cellId n) β₂ (Category.id_comp f') (Category.id_comp g') := by rw [h₁]
    _ = β₂ := PseudoDoubleCategory.id_vcomp β₂

/-- Uniqueness of the right inverse of a cell satisfying `IsIsoCell`. -/
theorem invCell_eq_of_vcomp_eq_id {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} [IsIso f] [IsIso g] (α : Cell m n f g) [IsIsoCell α]
    (β : Cell n m (inv f) (inv g))
    (h : vcomp α β (IsIso.hom_inv_id f) (IsIso.hom_inv_id g) = cellId m) :
    invCell α = β :=
  eq_of_vcomp_eq_id (IsIso.hom_inv_id f) (IsIso.hom_inv_id g)
    (IsIso.inv_hom_id f) (IsIso.inv_hom_id g) α (invCell α) β (invCell_vcomp α) h

/-- Uniqueness of the left inverse of a cell satisfying `IsIsoCell`. -/
theorem invCell_eq_of_vcomp_eq_id_left {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} [IsIso f] [IsIso g] (α : Cell m n f g) [IsIsoCell α]
    (β : Cell n m (inv f) (inv g))
    (h : vcomp β α (IsIso.inv_hom_id f) (IsIso.inv_hom_id g) = cellId n) :
    invCell α = β :=
  (eq_of_vcomp_eq_id (IsIso.hom_inv_id f) (IsIso.hom_inv_id g)
    (IsIso.inv_hom_id f) (IsIso.inv_hom_id g) α β (invCell α) h (vcomp_invCell α)).symm

namespace CellIso

/-- Two `CellIso`s with the same forward cell are equal. -/
theorem ext_hom {a b c d : D} {m : Loose a b} {n : Loose c d} {e₁ : a ≅ c} {e₂ : b ≅ d}
    {α β : CellIso m n e₁ e₂} (h : α.hom = β.hom) : α = β := by
  ext
  · exact h
  · exact eq_of_vcomp_eq_id e₁.hom_inv_id e₂.hom_inv_id e₁.inv_hom_id e₂.inv_hom_id
      α.hom α.inv β.inv α.inv_hom_id (h ▸ β.hom_inv_id)

/-- Two `CellIso`s with the same inverse cell are equal. -/
theorem ext_inv {a b c d : D} {m : Loose a b} {n : Loose c d} {e₁ : a ≅ c} {e₂ : b ≅ d}
    {α β : CellIso m n e₁ e₂} (h : α.inv = β.inv) : α = β := by
  have hs : α.symm = β.symm := ext_hom h
  simpa using congrArg CellIso.symm hs

/-- The inverse is the unique right inverse for tight composition. -/
theorem inv_eq_of_vcomp_eq_id {a b c d : D} {m : Loose a b} {n : Loose c d}
    {e₁ : a ≅ c} {e₂ : b ≅ d} (α : CellIso m n e₁ e₂) (β : Cell n m e₁.inv e₂.inv)
    (h : vcomp α.hom β e₁.hom_inv_id e₂.hom_inv_id = cellId m) :
    α.inv = β :=
  eq_of_vcomp_eq_id e₁.hom_inv_id e₂.hom_inv_id e₁.inv_hom_id e₂.inv_hom_id
    α.hom α.inv β α.inv_hom_id h

/-- The inverse is the unique left inverse for tight composition. -/
theorem inv_eq_of_vcomp_eq_id_left {a b c d : D} {m : Loose a b} {n : Loose c d}
    {e₁ : a ≅ c} {e₂ : b ≅ d} (α : CellIso m n e₁ e₂) (β : Cell n m e₁.inv e₂.inv)
    (h : vcomp β α.hom e₁.inv_hom_id e₂.inv_hom_id = cellId n) :
    α.inv = β :=
  (eq_of_vcomp_eq_id e₁.hom_inv_id e₂.hom_inv_id e₁.inv_hom_id e₂.inv_hom_id
    α.hom β α.inv h α.hom_inv_id).symm

/-- Cancel an invertible cell on the left of tight composition. -/
theorem vcomp_cancel_left {a b c d e e' : D} {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {e₁ : a ≅ c} {e₂ : b ≅ d} {f' : c ⟶ e} {g' : d ⟶ e'} {f'' : a ⟶ e} {g'' : b ⟶ e'}
    (α : CellIso m n e₁ e₂) {β γ : Cell n p f' g'}
    (hf : e₁.hom ≫ f' = f'' := by cat_disch) (hg : e₂.hom ≫ g' = g'' := by cat_disch)
    (h : vcomp α.hom β hf hg = vcomp α.hom γ hf hg) : β = γ := by
  have h1 := congrArg (vcomp α.inv · (by rw [← hf, Iso.inv_hom_id_assoc])
    (by rw [← hg, Iso.inv_hom_id_assoc])) h
  simpa [← PseudoDoubleCategory.vcomp_assoc] using h1

/-- Cancel an invertible cell on the right of tight composition. -/
theorem vcomp_cancel_right {a b c d e e' : D} {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {e₁ : c ≅ e} {e₂ : d ≅ e'} {f'' : a ⟶ e} {g'' : b ⟶ e'}
    {α β : Cell m n f g} (γ : CellIso n p e₁ e₂)
    (hf : f ≫ e₁.hom = f'' := by cat_disch) (hg : g ≫ e₂.hom = g'' := by cat_disch)
    (h : vcomp α γ.hom hf hg = vcomp β γ.hom hf hg) : α = β := by
  have h1 := congrArg (vcomp · γ.inv (by rw [← hf, Category.assoc, e₁.hom_inv_id, Category.comp_id])
    (by rw [← hg, Category.assoc, e₂.hom_inv_id, Category.comp_id])) h
  simpa [PseudoDoubleCategory.vcomp_assoc] using h1

/-- Move an invertible cell on the right across an equality. -/
theorem eq_vcomp_inv_iff {a b c d e e' : D} {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {f : a ⟶ e} {g : b ⟶ e'} {f' : a ⟶ c} {g' : b ⟶ d} {e₁ : c ≅ e} {e₂ : d ≅ e'}
    (α : Cell m p f g) (β : Cell m n f' g') (γ : CellIso n p e₁ e₂)
    (hf : f' ≫ e₁.hom = f := by cat_disch) (hg : g' ≫ e₂.hom = g := by cat_disch)
    (hf' : f ≫ e₁.inv = f' := by cat_disch) (hg' : g ≫ e₂.inv = g' := by cat_disch) :
    β = vcomp α γ.inv hf' hg' ↔ vcomp β γ.hom hf hg = α := by
  constructor
  · intro h
    subst h
    rw [PseudoDoubleCategory.vcomp_assoc α γ.inv γ.hom hf' hg' e₁.inv_hom_id e₂.inv_hom_id
      hf hg (Category.comp_id f) (Category.comp_id g)]
    simp
  · intro h
    subst h
    rw [PseudoDoubleCategory.vcomp_assoc β γ.hom γ.inv hf hg e₁.hom_inv_id e₂.hom_inv_id
      hf' hg' (Category.comp_id f') (Category.comp_id g')]
    simp

/-- Move an invertible cell on the left across an equality. -/
theorem inv_vcomp_eq_iff {a b c d e e' : D} {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {e₁ : a ≅ c} {e₂ : b ≅ d} {f : c ⟶ e} {g : d ⟶ e'} {f' : a ⟶ e} {g' : b ⟶ e'}
    (α : CellIso m n e₁ e₂) (β : Cell n p f g) (γ : Cell m p f' g')
    (hf : e₁.hom ≫ f = f' := by cat_disch) (hg : e₂.hom ≫ g = g' := by cat_disch)
    (hf' : e₁.inv ≫ f' = f := by cat_disch) (hg' : e₂.inv ≫ g' = g := by cat_disch) :
    vcomp α.inv γ hf' hg' = β ↔ γ = vcomp α.hom β hf hg := by
  constructor
  · intro h
    subst h
    rw [← PseudoDoubleCategory.vcomp_assoc α.hom α.inv γ e₁.hom_inv_id e₂.hom_inv_id
      hf' hg' (Category.id_comp f') (Category.id_comp g') hf hg]
    simp
  · intro h
    subst h
    rw [← PseudoDoubleCategory.vcomp_assoc α.inv α.hom β e₁.inv_hom_id e₂.inv_hom_id
      hf hg (Category.id_comp f) (Category.id_comp g) hf' hg']
    simp

/-- Naturality of inverses follows from naturality of the forward invertible cells, with
explicitly supplied composite boundary equalities. -/
theorem inv_naturality {a b c d a' b' c' d' : D}
    {m : Loose a b} {n : Loose c d} {m' : Loose a' b'} {n' : Loose c' d'}
    {e₁ : a ≅ a'} {e₂ : b ≅ b'} {e₃ : c ≅ c'} {e₄ : d ≅ d'}
    (φ : CellIso m m' e₁ e₂) (ψ : CellIso n n' e₃ e₄)
    {u : a ⟶ c} {v : b ⟶ d} {u' : a' ⟶ c'} {v' : b' ⟶ d'}
    {fu : a ⟶ c'} {gv : b ⟶ d'} {fu' : a' ⟶ c} {gv' : b' ⟶ d}
    (X : Cell m n u v) (Y : Cell m' n' u' v')
    {hf₁ : u ≫ e₃.hom = fu} {hg₁ : v ≫ e₄.hom = gv}
    {hf₂ : e₁.hom ≫ u' = fu} {hg₂ : e₂.hom ≫ v' = gv}
    (h : vcomp X ψ.hom hf₁ hg₁ = vcomp φ.hom Y hf₂ hg₂)
    (hf₁' : u' ≫ e₃.inv = fu') (hg₁' : v' ≫ e₄.inv = gv')
    (hf₂' : e₁.inv ≫ u = fu') (hg₂' : e₂.inv ≫ v = gv') :
    vcomp Y ψ.inv hf₁' hg₁' = vcomp φ.inv X hf₂' hg₂' := by
  have hL : e₁.hom ≫ fu' = u := by rw [← hf₂', Iso.hom_inv_id_assoc]
  have hR : e₂.hom ≫ gv' = v := by rw [← hg₂', Iso.hom_inv_id_assoc]
  have hfu : fu ≫ e₃.inv = u := by rw [← hf₁, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hgv : gv ≫ e₄.inv = v := by rw [← hg₁, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [eq_comm, φ.inv_vcomp_eq_iff (hf := hL) (hg := hR) (hf' := hf₂') (hg' := hg₂'),
    ← PseudoDoubleCategory.vcomp_assoc φ.hom Y ψ.inv hf₂ hg₂ hf₁' hg₁' hfu hgv hL hR,
    ψ.eq_vcomp_inv_iff (hf := hf₁) (hg := hg₁) (hf' := hfu) (hg' := hgv)]
  exact h

/-- The identity globular isomorphism on a loose arrow. -/
def refl {a b : D} (m : Loose a b) : GlobularIso m m where
  hom := cellId m
  inv := cellId m
  hom_inv_id := by simp
  inv_hom_id := by simp

@[simp]
theorem refl_hom {a b : D} (m : Loose a b) : (refl m).hom = cellId m := (rfl)

@[simp]
theorem refl_inv {a b : D} (m : Loose a b) : (refl m).inv = cellId m := (rfl)

/-- Tight composition of invertible cells. -/
def trans {a b c d e e' : D} {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {e₁ : a ≅ c} {e₂ : b ≅ d} {e₁' : c ≅ e} {e₂' : d ≅ e'}
    {e₁'' : a ≅ e} {e₂'' : b ≅ e'}
    (α : CellIso m n e₁ e₂) (β : CellIso n p e₁' e₂')
    (hf : e₁ ≪≫ e₁' = e₁'' := by cat_disch)
    (hg : e₂ ≪≫ e₂' = e₂'' := by cat_disch) : CellIso m p e₁'' e₂'' := by
  subst hf hg
  exact {
    hom := vcomp α.hom β.hom rfl rfl
    inv := vcomp β.inv α.inv rfl rfl
    hom_inv_id := by
      rw [PseudoDoubleCategory.vcomp_assoc α.hom β.hom (vcomp β.inv α.inv rfl rfl)
        (f₂₃ := e₁.inv) (g₂₃ := e₂.inv)]
      rw [← PseudoDoubleCategory.vcomp_assoc β.hom β.inv α.inv (f₁₂ := 𝟙 c) (g₁₂ := 𝟙 d)]
      simp
    inv_hom_id := by
      rw [PseudoDoubleCategory.vcomp_assoc β.inv α.inv (vcomp α.hom β.hom rfl rfl)
        (f₂₃ := e₁'.hom) (g₂₃ := e₂'.hom)]
      rw [← PseudoDoubleCategory.vcomp_assoc α.inv α.hom β.hom (f₁₂ := 𝟙 c) (g₁₂ := 𝟙 d)]
      simp }

@[simp]
theorem trans_hom {a b c d e e' : D} {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {e₁ : a ≅ c} {e₂ : b ≅ d} {e₁' : c ≅ e} {e₂' : d ≅ e'}
    {e₁'' : a ≅ e} {e₂'' : b ≅ e'}
    (α : CellIso m n e₁ e₂) (β : CellIso n p e₁' e₂')
    (hf : e₁ ≪≫ e₁' = e₁'') (hg : e₂ ≪≫ e₂' = e₂'') :
    (α.trans β hf hg).hom = vcomp α.hom β.hom
      (congrArg Iso.hom hf) (congrArg Iso.hom hg) := by
  subst hf hg
  rfl

@[simp]
theorem trans_inv {a b c d e e' : D} {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {e₁ : a ≅ c} {e₂ : b ≅ d} {e₁' : c ≅ e} {e₂' : d ≅ e'}
    {e₁'' : a ≅ e} {e₂'' : b ≅ e'}
    (α : CellIso m n e₁ e₂) (β : CellIso n p e₁' e₂')
    (hf : e₁ ≪≫ e₁' = e₁'') (hg : e₂ ≪≫ e₂' = e₂'') :
    (α.trans β hf hg).inv = vcomp β.inv α.inv
      (congrArg Iso.inv hf) (congrArg Iso.inv hg) := by
  subst hf hg
  rfl

/-- Loose composition of invertible cells. -/
def hcomp {a b c a' b' c' : D} {m : Loose a b} {m' : Loose b c}
    {n : Loose a' b'} {n' : Loose b' c'} {e₁ : a ≅ a'} {e₂ : b ≅ b'} {e₃ : c ≅ c'}
    (α : CellIso m n e₁ e₂) (β : CellIso m' n' e₂ e₃) : CellIso (m ⊙ m') (n ⊙ n') e₁ e₃ where
  hom := PseudoDoubleCategoryStruct.hcomp α.hom β.hom
  inv := PseudoDoubleCategoryStruct.hcomp α.inv β.inv
  hom_inv_id := by
    rw [← PseudoDoubleCategory.interchange _ _ _ _ e₁.hom_inv_id e₂.hom_inv_id e₃.hom_inv_id]
    simp
  inv_hom_id := by
    rw [← PseudoDoubleCategory.interchange _ _ _ _ e₁.inv_hom_id e₂.inv_hom_id e₃.inv_hom_id]
    simp

@[simp]
theorem hcomp_hom {a b c a' b' c' : D} {m : Loose a b} {m' : Loose b c}
    {n : Loose a' b'} {n' : Loose b' c'} {e₁ : a ≅ a'} {e₂ : b ≅ b'} {e₃ : c ≅ c'}
    (α : CellIso m n e₁ e₂) (β : CellIso m' n' e₂ e₃) :
    (α.hcomp β).hom = PseudoDoubleCategoryStruct.hcomp α.hom β.hom := (rfl)

@[simp]
theorem hcomp_inv {a b c a' b' c' : D} {m : Loose a b} {m' : Loose b c}
    {n : Loose a' b'} {n' : Loose b' c'} {e₁ : a ≅ a'} {e₂ : b ≅ b'} {e₃ : c ≅ c'}
    (α : CellIso m n e₁ e₂) (β : CellIso m' n' e₂ e₃) :
    (α.hcomp β).inv = PseudoDoubleCategoryStruct.hcomp α.inv β.inv := (rfl)

/-- The unit cell of an isomorphism is an invertible cell. -/
def unitCell {a c : D} (e : a ≅ c) : CellIso (looseId a) (looseId c) e e where
  hom := PseudoDoubleCategoryStruct.unitCell e.hom
  inv := PseudoDoubleCategoryStruct.unitCell e.inv
  hom_inv_id := by simp
  inv_hom_id := by simp

@[simp]
theorem unitCell_hom {a c : D} (e : a ≅ c) :
    (CellIso.unitCell e).hom = PseudoDoubleCategoryStruct.unitCell e.hom := (rfl)

@[simp]
theorem unitCell_inv {a c : D} (e : a ≅ c) :
    (CellIso.unitCell e).inv = PseudoDoubleCategoryStruct.unitCell e.inv := (rfl)

end CellIso

/-- Naturality of inverses follows from naturality of the forward globular isomorphisms,
including when the intervening cells have nonidentity tight frames. -/
theorem GlobularIso.inv_naturality {a b c d : D} {m m' : Loose a b} {n n' : Loose c d}
    (φ : GlobularIso m m') (ψ : GlobularIso n n') {f : a ⟶ c} {g : b ⟶ d}
    (X : Cell m n f g) (Y : Cell m' n' f g)
    (h : vcomp X ψ.hom (Category.comp_id f) (Category.comp_id g) =
      vcomp φ.hom Y (Category.id_comp f) (Category.id_comp g)) :
    vcomp Y ψ.inv (Category.comp_id f) (Category.comp_id g) =
      vcomp φ.inv X (Category.id_comp f) (Category.id_comp g) :=
  CellIso.inv_naturality φ ψ X Y h
    (Category.comp_id f) (Category.comp_id g) (Category.id_comp f) (Category.id_comp g)

namespace PseudoDoubleCategory

/-- The left unitor as a globular isomorphism. -/
def leftUnitorIso {a b : D} (m : Loose a b) : GlobularIso (looseId a ⊙ m) m where
  hom := leftUnitor m
  inv := leftUnitorInv m
  hom_inv_id := by simp
  inv_hom_id := by simp

@[simp]
theorem leftUnitorIso_hom {a b : D} (m : Loose a b) : (leftUnitorIso m).hom = leftUnitor m := (rfl)

@[simp]
theorem leftUnitorIso_inv {a b : D} (m : Loose a b) :
    (leftUnitorIso m).inv = leftUnitorInv m := (rfl)

/-- The right unitor as a globular isomorphism. -/
def rightUnitorIso {a b : D} (m : Loose a b) : GlobularIso (m ⊙ looseId b) m where
  hom := rightUnitor m
  inv := rightUnitorInv m
  hom_inv_id := by simp
  inv_hom_id := by simp

@[simp]
theorem rightUnitorIso_hom {a b : D} (m : Loose a b) :
    (rightUnitorIso m).hom = rightUnitor m := (rfl)

@[simp]
theorem rightUnitorIso_inv {a b : D} (m : Loose a b) :
    (rightUnitorIso m).inv = rightUnitorInv m := (rfl)

/-- The associator as a globular isomorphism. -/
def associatorIso {a b c d : D} (m : Loose a b) (n : Loose b c) (p : Loose c d) :
    GlobularIso ((m ⊙ n) ⊙ p) (m ⊙ (n ⊙ p)) where
  hom := associator m n p
  inv := associatorInv m n p
  hom_inv_id := by simp
  inv_hom_id := by simp

@[simp]
theorem associatorIso_hom {a b c d : D} (m : Loose a b) (n : Loose b c) (p : Loose c d) :
    (associatorIso m n p).hom = associator m n p := (rfl)

@[simp]
theorem associatorIso_inv {a b c d : D} (m : Loose a b) (n : Loose b c) (p : Loose c d) :
    (associatorIso m n p).inv = associatorInv m n p := (rfl)

/-- Canonical globular isomorphism gathering the outer factors of a five-fold loose composite
`(a ⊙ ((b ⊙ m) ⊙ c)) ⊙ d ≅ ((a ⊙ b) ⊙ m) ⊙ (c ⊙ d)`. -/
def gatherSidesIso {v₀ v₁ v₂ v₃ v₄ v₅ : D}
    (a : Loose v₀ v₁) (b : Loose v₁ v₂) (m : Loose v₂ v₃)
    (c : Loose v₃ v₄) (d : Loose v₄ v₅) :
    GlobularIso ((a ⊙ ((b ⊙ m) ⊙ c)) ⊙ d) (((a ⊙ b) ⊙ m) ⊙ (c ⊙ d)) :=
  ((associatorIso a (b ⊙ m) c).symm.hcomp (CellIso.refl d)).trans
    (((((associatorIso a b m).symm.hcomp (CellIso.refl c)).hcomp (CellIso.refl d)).trans
      (associatorIso ((a ⊙ b) ⊙ m) c d) :
        GlobularIso (((a ⊙ (b ⊙ m)) ⊙ c) ⊙ d) (((a ⊙ b) ⊙ m) ⊙ (c ⊙ d))))

@[simp]
theorem gatherSidesIso_hom {v₀ v₁ v₂ v₃ v₄ v₅ : D}
    (a : Loose v₀ v₁) (b : Loose v₁ v₂) (m : Loose v₂ v₃)
    (c : Loose v₃ v₄) (d : Loose v₄ v₅) :
    (gatherSidesIso a b m c d).hom =
      vcomp (hcomp (associatorInv a (b ⊙ m) c) (cellId d))
        (vcomp (hcomp (hcomp (associatorInv a b m) (cellId c)) (cellId d))
          (associator ((a ⊙ b) ⊙ m) c d) (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  simp only [gatherSidesIso, CellIso.trans_hom, CellIso.hcomp_hom, CellIso.symm_hom,
    CellIso.refl_hom, associatorIso_hom, associatorIso_inv]

@[simp]
theorem gatherSidesIso_inv {v₀ v₁ v₂ v₃ v₄ v₅ : D}
    (a : Loose v₀ v₁) (b : Loose v₁ v₂) (m : Loose v₂ v₃)
    (c : Loose v₃ v₄) (d : Loose v₄ v₅) :
    (gatherSidesIso a b m c d).inv =
      vcomp (associatorInv ((a ⊙ b) ⊙ m) c d)
        (vcomp (hcomp (hcomp (associator a b m) (cellId c)) (cellId d))
          (hcomp (associator a (b ⊙ m) c) (cellId d))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  simp only [gatherSidesIso, CellIso.trans_inv, CellIso.hcomp_inv, CellIso.symm_inv,
    CellIso.refl_inv, associatorIso_hom, associatorIso_inv]
  exact PseudoDoubleCategory.vcomp_assoc _ _ _ (f₁₂ := 𝟙 v₀) (g₁₂ := 𝟙 v₅)
    (f₂₃ := 𝟙 v₀) (g₂₃ := 𝟙 v₅)

end PseudoDoubleCategory

open PseudoDoubleCategory

theorem IsIsoCell.vcomp_cancel_left {a b c d e e' : D} {m : Loose a b} {n : Loose c d}
    {p : Loose e e'} {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'}
    {f'' : a ⟶ e} {g'' : b ⟶ e'} [IsIso f] [IsIso g] (α : Cell m n f g) [IsIsoCell α]
    {β γ : Cell n p f' g'} (hf : f ≫ f' = f'' := by cat_disch)
    (hg : g ≫ g' = g'' := by cat_disch) (h : vcomp α β hf hg = vcomp α γ hf hg) :
    β = γ :=
  (IsIsoCell.toCellIso α).vcomp_cancel_left hf hg h

theorem IsIsoCell.vcomp_cancel_right {a b c d e e' : D} {m : Loose a b} {n : Loose c d}
    {p : Loose e e'} {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'}
    {f'' : a ⟶ e} {g'' : b ⟶ e'} {α β : Cell m n f g} [IsIso f'] [IsIso g']
    (γ : Cell n p f' g') [IsIsoCell γ] (hf : f ≫ f' = f'' := by cat_disch)
    (hg : g ≫ g' = g'' := by cat_disch) (h : vcomp α γ hf hg = vcomp β γ hf hg) :
    α = β :=
  (IsIsoCell.toCellIso γ).vcomp_cancel_right hf hg h

instance isIsoCell_cellId {a b : D} (m : Loose a b) : IsIsoCell (cellId m) :=
  (CellIso.refl m).isIsoCell

instance isIsoCell_leftUnitor {a b : D} (m : Loose a b) : IsIsoCell (leftUnitor m) :=
  (leftUnitorIso m).isIsoCell

instance isIsoCell_leftUnitorInv {a b : D} (m : Loose a b) : IsIsoCell (leftUnitorInv m) :=
  (leftUnitorIso m).symm.isIsoCell

instance isIsoCell_rightUnitor {a b : D} (m : Loose a b) : IsIsoCell (rightUnitor m) :=
  (rightUnitorIso m).isIsoCell

instance isIsoCell_rightUnitorInv {a b : D} (m : Loose a b) : IsIsoCell (rightUnitorInv m) :=
  (rightUnitorIso m).symm.isIsoCell

instance isIsoCell_associator {a b c d : D} (m : Loose a b) (n : Loose b c) (p : Loose c d) :
    IsIsoCell (associator m n p) :=
  (associatorIso m n p).isIsoCell

instance isIsoCell_associatorInv {a b c d : D} (m : Loose a b) (n : Loose b c) (p : Loose c d) :
    IsIsoCell (associatorInv m n p) :=
  (associatorIso m n p).symm.isIsoCell

instance isIsoCell_unitCell {a c : D} (f : a ⟶ c) [IsIso f] : IsIsoCell (unitCell f) :=
  (CellIso.unitCell (asIso f)).isIsoCell

instance isIsoCell_invCell {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} [IsIso f] [IsIso g] (α : Cell m n f g) [IsIsoCell α] :
    IsIsoCell (invCell α) :=
  (IsIsoCell.toCellIso α).symm.isIsoCell

instance isIsoCell_vcomp {a b c d e e' : D} {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'}
    [IsIso f] [IsIso g] [IsIso f'] [IsIso g']
    (α : Cell m n f g) (β : Cell n p f' g') [IsIsoCell α] [IsIsoCell β] :
    IsIsoCell (vcomp α β rfl rfl) :=
  ((IsIsoCell.toCellIso α).trans (IsIsoCell.toCellIso β) rfl rfl).isIsoCell

theorem isIsoCell_vcomp_of_eq {a b c d e e' : D} {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'} {f'' : a ⟶ e} {g'' : b ⟶ e'}
    [IsIso f] [IsIso g] [IsIso f'] [IsIso g'] [IsIso f''] [IsIso g'']
    (α : Cell m n f g) (β : Cell n p f' g') [IsIsoCell α] [IsIsoCell β]
    (hf : f ≫ f' = f'') (hg : g ≫ g' = g'') : IsIsoCell (vcomp α β hf hg) := by
  subst hf hg
  infer_instance

instance isIsoCell_hcomp {a b c a' b' c' : D} {m : Loose a b} {m' : Loose b c}
    {n : Loose a' b'} {n' : Loose b' c'} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    [IsIso f] [IsIso g] [IsIso h] (α : Cell m n f g) (β : Cell m' n' g h)
    [IsIsoCell α] [IsIsoCell β] : IsIsoCell (hcomp α β) :=
  ((IsIsoCell.toCellIso α).hcomp (IsIsoCell.toCellIso β)).isIsoCell

instance Globular.isIsoCell_comp {a b : D} {m n p : Loose a b}
    (α : Globular m n) (β : Globular n p) [IsIsoCell α] [IsIsoCell β] :
    IsIsoCell (Globular.comp α β) := by
  rw [Globular.comp_def]
  exact isIsoCell_vcomp_of_eq α β _ _

instance Globular.isIsoCell_whiskerLeft {a b c : D} (m : Loose a b) {n n' : Loose b c}
    (α : Globular n n') [IsIsoCell α] : IsIsoCell (Globular.whiskerLeft m α) := by
  rw [Globular.whiskerLeft_def]
  infer_instance

instance Globular.isIsoCell_whiskerRight {a b c : D} {m m' : Loose a b}
    (α : Globular m m') [IsIsoCell α] (n : Loose b c) :
    IsIsoCell (Globular.whiskerRight α n) := by
  rw [Globular.whiskerRight_def]
  infer_instance

/-- Taking the inverse twice returns the original cell, transported along inverse frame laws. -/
@[simp]
theorem invCell_invCell {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} [IsIso f] [IsIso g] (α : Cell m n f g) [IsIsoCell α] :
    invCell (invCell α) = α.cast IsIso.inv_inv.symm IsIso.inv_inv.symm := by
  refine invCell_eq_of_vcomp_eq_id (invCell α) _ ?_
  simp

/-- The inverse of a unit cell on an isomorphism is the unit cell of the inverse isomorphism. -/
@[simp]
theorem invCell_unitCell {a c : D} (f : a ⟶ c) [IsIso f] :
    invCell (unitCell f) = unitCell (inv f) := by
  have h : IsIsoCell.toCellIso (unitCell f) = CellIso.unitCell (asIso f) :=
    CellIso.ext_hom rfl
  simpa only [IsIsoCell.toCellIso_inv, CellIso.unitCell_inv, asIso_inv] using
    congrArg CellIso.inv h

/-- The inverse of a horizontal composite of invertible cells is the horizontal composite of
their inverses. -/
@[simp]
theorem invCell_hcomp {a b c a' b' c' : D} {m : Loose a b} {m' : Loose b c}
    {n : Loose a' b'} {n' : Loose b' c'} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    [IsIso f] [IsIso g] [IsIso h] (α : Cell m n f g) (β : Cell m' n' g h)
    [IsIsoCell α] [IsIsoCell β] :
    invCell (hcomp α β) = hcomp (invCell α) (invCell β) := by
  have h : IsIsoCell.toCellIso (hcomp α β) =
      (IsIsoCell.toCellIso α).hcomp (IsIsoCell.toCellIso β) :=
    CellIso.ext_hom rfl
  simpa only [IsIsoCell.toCellIso_inv, CellIso.hcomp_inv] using congrArg CellIso.inv h

/-- Inverting the invertible vertical sides of a commuting square of cells yields the inverse
commuting square. -/
theorem invCell_naturality {a b c d a' b' c' d' : D}
    {m : Loose a b} {n : Loose c d} {m' : Loose a' b'} {n' : Loose c' d'}
    {f₁ : a ⟶ a'} {g₁ : b ⟶ b'} {f₂ : c ⟶ c'} {g₂ : d ⟶ d'}
    [IsIso f₁] [IsIso g₁] [IsIso f₂] [IsIso g₂]
    (φ : Cell m m' f₁ g₁) (ψ : Cell n n' f₂ g₂) [IsIsoCell φ] [IsIsoCell ψ]
    {u : a ⟶ c} {v : b ⟶ d} {u' : a' ⟶ c'} {v' : b' ⟶ d'}
    {fu : a ⟶ c'} {gv : b ⟶ d'} {fu' : a' ⟶ c} {gv' : b' ⟶ d}
    (X : Cell m n u v) (Y : Cell m' n' u' v')
    {hf₁ : u ≫ f₂ = fu} {hg₁ : v ≫ g₂ = gv}
    {hf₂ : f₁ ≫ u' = fu} {hg₂ : g₁ ≫ v' = gv}
    (h : vcomp X ψ hf₁ hg₁ = vcomp φ Y hf₂ hg₂)
    (hf₁' : u' ≫ inv f₂ = fu') (hg₁' : v' ≫ inv g₂ = gv')
    (hf₂' : inv f₁ ≫ u = fu') (hg₂' : inv g₁ ≫ v = gv') :
    vcomp Y (invCell ψ) hf₁' hg₁' = vcomp (invCell φ) X hf₂' hg₂' :=
  CellIso.inv_naturality (IsIsoCell.toCellIso φ) (IsIsoCell.toCellIso ψ) X Y h
    hf₁' hg₁' hf₂' hg₂'

/-! ### Inverse naturality and unit-cell identities -/

namespace PseudoDoubleCategory

/-- Naturality of `leftUnitorInv` against an arbitrary cell. -/
theorem leftUnitorInv_naturality {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) :
    vcomp α (leftUnitorInv n) (Category.comp_id f) (Category.comp_id g) =
      vcomp (leftUnitorInv m) (hcomp (unitCell f) α) (Category.id_comp f) (Category.id_comp g) :=
  GlobularIso.inv_naturality (leftUnitorIso m) (leftUnitorIso n) _ _
    (PseudoDoubleCategory.leftUnitor_naturality α)

/-- Naturality of `rightUnitorInv` against an arbitrary cell. -/
theorem rightUnitorInv_naturality {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) :
    vcomp α (rightUnitorInv n) (Category.comp_id f) (Category.comp_id g) =
      vcomp (rightUnitorInv m) (hcomp α (unitCell g))
        (Category.id_comp f) (Category.id_comp g) :=
  GlobularIso.inv_naturality (rightUnitorIso m) (rightUnitorIso n) _ _
    (PseudoDoubleCategory.rightUnitor_naturality α)

/-- Naturality of `associatorInv` against arbitrary cells. -/
@[simp]
theorem associatorInv_naturality {a b c d a' b' c' d' : D}
    {m : Loose a b} {m' : Loose b c} {m'' : Loose c d}
    {n : Loose a' b'} {n' : Loose b' c'} {n'' : Loose c' d'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'} {k : d ⟶ d'}
    (α : Cell m n f g) (β : Cell m' n' g h) (γ : Cell m'' n'' h k) :
    vcomp (hcomp α (hcomp β γ)) (associatorInv n n' n'')
        (Category.comp_id f) (Category.comp_id k) =
      vcomp (associatorInv m m' m'') (hcomp (hcomp α β) γ)
        (Category.id_comp f) (Category.id_comp k) :=
  GlobularIso.inv_naturality (associatorIso m m' m'') (associatorIso n n' n'') _ _
    (PseudoDoubleCategory.associator_naturality α β γ)

/-- Reassociate tight composition when the third cell is globular. -/
theorem vcomp_vcomp_globular {a₀ b₀ a₁ b₁ a₂ b₂ : D}
    {m₀ : Loose a₀ b₀} {m₁ : Loose a₁ b₁} {m₂ : Loose a₂ b₂} {m₃ : Loose a₂ b₂}
    {f₁ : a₀ ⟶ a₁} {g₁ : b₀ ⟶ b₁} {f₂ : a₁ ⟶ a₂} {g₂ : b₁ ⟶ b₂}
    {f₁₂ : a₀ ⟶ a₂} {g₁₂ : b₀ ⟶ b₂}
    (α : Cell m₀ m₁ f₁ g₁) (β : Cell m₁ m₂ f₂ g₂) (γ : Globular m₂ m₃)
    (hf₁₂ : f₁ ≫ f₂ = f₁₂ := by cat_disch) (hg₁₂ : g₁ ≫ g₂ = g₁₂ := by cat_disch)
    (hf : f₁₂ ≫ 𝟙 a₂ = f₁₂ := Category.comp_id _)
    (hg : g₁₂ ≫ 𝟙 b₂ = g₁₂ := Category.comp_id _) :
    vcomp (vcomp α β hf₁₂ hg₁₂) γ hf hg =
      vcomp α (vcomp β γ (Category.comp_id _) (Category.comp_id _)) hf₁₂ hg₁₂ :=
  PseudoDoubleCategory.vcomp_assoc α β γ hf₁₂ hg₁₂ (Category.comp_id _) (Category.comp_id _)
    hf hg hf₁₂ hg₁₂

/-- Reassociate tight composition when the middle cell is globular. -/
theorem vcomp_globular_vcomp {a₀ b₀ a₁ b₁ a₂ b₂ : D}
    {m₀ : Loose a₀ b₀} {m₁ : Loose a₁ b₁} {m₂ : Loose a₁ b₁} {m₃ : Loose a₂ b₂}
    {f₁ : a₀ ⟶ a₁} {g₁ : b₀ ⟶ b₁} {f₃ : a₁ ⟶ a₂} {g₃ : b₁ ⟶ b₂}
    {f₁₃ : a₀ ⟶ a₂} {g₁₃ : b₀ ⟶ b₂}
    (α : Cell m₀ m₁ f₁ g₁) (β : Globular m₁ m₂) (γ : Cell m₂ m₃ f₃ g₃)
    (hf : f₁ ≫ f₃ = f₁₃ := by cat_disch) (hg : g₁ ≫ g₃ = g₁₃ := by cat_disch) :
    vcomp (vcomp α β (Category.comp_id _) (Category.comp_id _)) γ hf hg =
      vcomp α (vcomp β γ (Category.id_comp _) (Category.id_comp _)) hf hg :=
  PseudoDoubleCategory.vcomp_assoc α β γ (Category.comp_id _) (Category.comp_id _)
    (Category.id_comp _) (Category.id_comp _) hf hg hf hg

/-- Reassociate tight composition when the first cell is globular. -/
theorem globular_vcomp_vcomp {a₀ b₀ a₁ b₁ a₂ b₂ : D}
    {m₀ : Loose a₀ b₀} {m₁ : Loose a₀ b₀} {m₂ : Loose a₁ b₁} {m₃ : Loose a₂ b₂}
    {f₂ : a₀ ⟶ a₁} {g₂ : b₀ ⟶ b₁} {f₃ : a₁ ⟶ a₂} {g₃ : b₁ ⟶ b₂}
    {f₂₃ : a₀ ⟶ a₂} {g₂₃ : b₀ ⟶ b₂}
    (α : Globular m₀ m₁) (β : Cell m₁ m₂ f₂ g₂) (γ : Cell m₂ m₃ f₃ g₃)
    (hf : f₂ ≫ f₃ = f₂₃ := by cat_disch) (hg : g₂ ≫ g₃ = g₂₃ := by cat_disch) :
    vcomp (vcomp α β (Category.id_comp _) (Category.id_comp _)) γ hf hg =
      vcomp α (vcomp β γ hf hg) (Category.id_comp _) (Category.id_comp _) :=
  PseudoDoubleCategory.vcomp_assoc α β γ (Category.id_comp _) (Category.id_comp _)
    hf hg hf hg (Category.id_comp _) (Category.id_comp _)

/-- Reassociate a right-nested horizontal pasting by conjugating with associators. -/
theorem hcomp_hcomp_eq_associatorInv_vcomp {a b c d a' b' c' d' : D}
    {m : Loose a b} {m' : Loose b c} {m'' : Loose c d}
    {n : Loose a' b'} {n' : Loose b' c'} {n'' : Loose c' d'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'} {k : d ⟶ d'}
    (α : Cell m n f g) (β : Cell m' n' g h) (γ : Cell m'' n'' h k) :
    hcomp α (hcomp β γ) =
      vcomp (vcomp (associatorInv m m' m'') (hcomp (hcomp α β) γ)
          (Category.id_comp _) (Category.id_comp _))
        (associator n n' n'') (Category.comp_id _) (Category.comp_id _) := by
  rw [← PseudoDoubleCategory.vcomp_id (hcomp α (hcomp β γ)),
    ← PseudoDoubleCategory.associatorInv_vcomp n n' n'',
    ← vcomp_vcomp_globular,
    PseudoDoubleCategory.associatorInv_naturality]

/-- Reassociate a left-nested horizontal pasting by conjugating with associators. -/
theorem hcomp_hcomp_eq_associator_vcomp {a b c d a' b' c' d' : D}
    {m : Loose a b} {m' : Loose b c} {m'' : Loose c d}
    {n : Loose a' b'} {n' : Loose b' c'} {n'' : Loose c' d'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'} {k : d ⟶ d'}
    (α : Cell m n f g) (β : Cell m' n' g h) (γ : Cell m'' n'' h k) :
    hcomp (hcomp α β) γ =
      vcomp (vcomp (associator m m' m'') (hcomp α (hcomp β γ))
          (Category.id_comp _) (Category.id_comp _))
        (associatorInv n n' n'') (Category.comp_id _) (Category.comp_id _) := by
  rw [← PseudoDoubleCategory.vcomp_id (hcomp (hcomp α β) γ),
    ← PseudoDoubleCategory.associator_vcomp_inv n n' n'',
    ← vcomp_vcomp_globular,
    PseudoDoubleCategory.associator_naturality]

@[simp]
theorem leftUnitorInv_vcomp_hcomp_unitCell_vcomp_leftUnitor {a b c d : D}
    {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) :
    vcomp (vcomp (leftUnitorInv m) (hcomp (unitCell f) α) (Category.id_comp f) (Category.id_comp g))
        (leftUnitor n) (Category.comp_id f) (Category.comp_id g) = α := by
  rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := f) (g₂₃ := g),
    PseudoDoubleCategory.leftUnitor_naturality,
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b)]
  simp

@[simp]
theorem rightUnitorInv_vcomp_hcomp_unitCell_vcomp_rightUnitor {a b c d : D}
    {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) :
    vcomp (vcomp (rightUnitorInv m) (hcomp α (unitCell g))
          (Category.id_comp f) (Category.id_comp g))
        (rightUnitor n) (Category.comp_id f) (Category.comp_id g) = α := by
  rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := f) (g₂₃ := g),
    PseudoDoubleCategory.rightUnitor_naturality,
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b)]
  simp

/-- Loose self-composition of `unitCell f` corresponds to `unitCell f` under the left unitor of
`looseId`. -/
theorem hcomp_unitCell_self {a c : D} (f : a ⟶ c) :
    hcomp (unitCell f) (unitCell f) =
      vcomp (vcomp (leftUnitor (looseId a)) (unitCell f) (Category.id_comp f) (Category.id_comp f))
        (leftUnitorInv (looseId c)) (Category.comp_id f) (Category.comp_id f) := by
  rw [← leftUnitorIso_inv (looseId c),
    (leftUnitorIso (looseId c)).eq_vcomp_inv_iff
      (hf := Category.comp_id f) (hg := Category.comp_id f)
      (hf' := Category.comp_id f) (hg' := Category.comp_id f),
    leftUnitorIso_hom]
  exact PseudoDoubleCategory.leftUnitor_naturality (unitCell f)

end PseudoDoubleCategory

/-! ### Hom-categories and bicategorical coherence -/

/-- The hom of a composite globular isomorphism is globular composition of its homs. -/
theorem GlobularIso.trans_hom {a b : D} {m n p : Loose a b}
    (α : GlobularIso m n) (β : GlobularIso n p) :
    (α.trans β : GlobularIso m p).hom = Globular.comp α.hom β.hom := by
  rw [CellIso.trans_hom, Globular.comp_def]

/-- The inverse of a composite globular isomorphism is globular composition of its inverses in
reverse order. -/
theorem GlobularIso.trans_inv {a b : D} {m n p : Loose a b}
    (α : GlobularIso m n) (β : GlobularIso n p) :
    (α.trans β : GlobularIso m p).inv = Globular.comp β.inv α.inv := by
  rw [CellIso.trans_inv, Globular.comp_def]

/-- A globular isomorphism, regarded as an isomorphism in the globular hom-category. -/
def GlobularIso.toIso {a b : D} {m n : Loose a b} (α : GlobularIso m n) :
    Iso (C := LooseHom a b) m n where
  hom := α.hom
  inv := α.inv
  hom_inv_id := (Globular.comp_def _ _).trans (α.hom_inv_id.trans (Globular.id_def m).symm)
  inv_hom_id := (Globular.comp_def _ _).trans (α.inv_hom_id.trans (Globular.id_def n).symm)

@[simp]
theorem GlobularIso.toIso_hom {a b : D} {m n : Loose a b} (α : GlobularIso m n) :
    α.toIso.hom = α.hom := (rfl)

@[simp]
theorem GlobularIso.toIso_inv {a b : D} {m n : Loose a b} (α : GlobularIso m n) :
    α.toIso.inv = α.inv := (rfl)

/-- Tight composition of globular isomorphisms agrees with composition in the hom-category. -/
@[simp]
theorem GlobularIso.trans_toIso {a b : D} {m n p : Loose a b}
    (α : GlobularIso m n) (β : GlobularIso n p) :
    GlobularIso.toIso (α.trans β (Iso.refl_trans _) (Iso.refl_trans _)) = α.toIso ≪≫ β.toIso := by
  ext
  simp [LooseHom.comp_def]

/-- A globular isomorphism induced by an equality of loose arrows. -/
def GlobularIso.eqToIso {a b : D} {m n : Loose a b} (h : m = n) : GlobularIso m n := by
  subst h
  exact CellIso.refl m

@[simp]
theorem GlobularIso.eqToIso_rfl {a b : D} (m : Loose a b) :
    GlobularIso.eqToIso (rfl : m = m) = CellIso.refl m := (rfl)

@[simp]
theorem GlobularIso.eqToIso_hom {a b : D} {m n : LooseHom a b} (h : m = n) :
    (GlobularIso.eqToIso h).hom = CategoryTheory.eqToHom h := by
  subst h
  simp [GlobularIso.eqToIso, LooseHom.id_def]

@[simp]
theorem GlobularIso.eqToIso_inv {a b : D} {m n : LooseHom a b} (h : m = n) :
    (GlobularIso.eqToIso h).inv = CategoryTheory.eqToHom h.symm := by
  subst h
  simp [GlobularIso.eqToIso, LooseHom.id_def]

@[simp]
theorem GlobularIso.eqToIso_symm {a b : D} {m n : Loose a b} (h : m = n) :
    (GlobularIso.eqToIso h).symm = GlobularIso.eqToIso h.symm := by
  subst h
  rfl

@[simp]
theorem GlobularIso.eqToIso_trans {a b : D} {m n p : Loose a b} (h₁ : m = n) (h₂ : n = p) :
    (GlobularIso.eqToIso h₁).trans (GlobularIso.eqToIso h₂)
        (Iso.refl_trans _) (Iso.refl_trans _) =
      GlobularIso.eqToIso (h₁.trans h₂) := by
  subst h₁ h₂
  exact CellIso.ext_hom (by simp)

/-- An isomorphism in a globular hom-category, regarded as an invertible globular cell. -/
def _root_.CategoryTheory.Iso.toGlobularIso {a b : D} {m n : LooseHom a b}
    (α : m ≅ n) : GlobularIso m n where
  hom := α.hom
  inv := α.inv
  hom_inv_id := by
    simpa only [LooseHom.comp_def, Globular.comp_def, LooseHom.id_def, Globular.id_def]
      using α.hom_inv_id
  inv_hom_id := by
    simpa only [LooseHom.comp_def, Globular.comp_def, LooseHom.id_def, Globular.id_def]
      using α.inv_hom_id

@[simp]
theorem _root_.CategoryTheory.Iso.toGlobularIso_hom {a b : D} {m n : LooseHom a b}
    (α : m ≅ n) : α.toGlobularIso.hom = α.hom := (rfl)

@[simp]
theorem _root_.CategoryTheory.Iso.toGlobularIso_inv {a b : D} {m n : LooseHom a b}
    (α : m ≅ n) : α.toGlobularIso.inv = α.inv := (rfl)

@[simp]
theorem GlobularIso.toIso_toGlobularIso {a b : D} {m n : Loose a b}
    (α : GlobularIso m n) : α.toIso.toGlobularIso = α :=
  CellIso.ext_hom (GlobularIso.toIso_hom α)

@[simp]
theorem _root_.CategoryTheory.Iso.toGlobularIso_toIso {a b : D} {m n : LooseHom a b}
    (α : m ≅ n) : α.toGlobularIso.toIso = α :=
  Iso.ext (Iso.toGlobularIso_hom α)

/-- Globular isomorphisms are exactly the isomorphisms in a globular hom-category. -/
def GlobularIso.equivIso {a b : D} {m n : Loose a b} :
    GlobularIso m n ≃ Iso (C := LooseHom a b) m n where
  toFun := GlobularIso.toIso
  invFun := Iso.toGlobularIso
  left_inv := GlobularIso.toIso_toGlobularIso
  right_inv := Iso.toGlobularIso_toIso

@[simp]
theorem GlobularIso.equivIso_apply {a b : D} {m n : Loose a b} (α : GlobularIso m n) :
    GlobularIso.equivIso α = α.toIso := (rfl)

@[simp]
theorem GlobularIso.equivIso_symm_apply {a b : D} {m n : LooseHom a b} (α : m ≅ n) :
    GlobularIso.equivIso.symm α = α.toGlobularIso := (rfl)

instance Globular.isIso {a b : D} {m n : LooseHom a b} (α : m ⟶ n) [IsIsoCell α] :
    IsIso α :=
  (IsIsoCell.toGlobularIso α).toIso.isIso_hom

/-- An invertible morphism of a globular hom-category is an invertible cell.
This is explicit to avoid a typeclass cycle with `Globular.isIso`. -/
theorem Globular.isIsoCell_of_isIso {a b : D} {m n : LooseHom a b} (α : m ⟶ n) [IsIso α] :
    IsIsoCell α :=
  (asIso α).toGlobularIso.isIsoCell

/-- The categorical and cellwise notions of invertibility agree on globular cells. -/
@[simp]
theorem Globular.isIsoCell_iff_isIso {a b : D} {m n : LooseHom a b} (α : m ⟶ n) :
    IsIsoCell α ↔ IsIso α :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ Globular.isIsoCell_of_isIso α⟩

/-- The objects of a pseudo double category, with loose arrows as 1-morphisms and globular
cells as 2-morphisms. The wrapper keeps the tight category structure on `D` separate. -/
structure LooseBicat (D : Type u) where
  /-- The underlying object of the double category. -/
  obj : D

namespace LooseBicat

instance categoryStruct : CategoryStruct.{w} (LooseBicat D) where
  Hom a b := LooseHom a.obj b.obj
  id a := looseId a.obj
  comp m n := m ⊙ n

instance (a b : LooseBicat D) : Category.{x} (a ⟶ b) :=
  LooseHom.category (a := a.obj) (b := b.obj)

private theorem id_whiskerLeft_aux {a b : LooseBicat D} {m n : a ⟶ b} (α : m ⟶ n) :
    Globular.whiskerLeft (looseId a.obj) α =
      (leftUnitorIso m).toIso.hom ≫ α ≫ (leftUnitorIso n).toIso.inv := by
  rw [← Category.assoc, (leftUnitorIso n).toIso.eq_comp_inv]
  simpa only [GlobularIso.toIso_hom, leftUnitorIso_hom, LooseHom.comp_def,
    Globular.comp_def] using Globular.leftUnitor_naturality α

private theorem comp_whiskerLeft_aux {a b c d : LooseBicat D} (m : a ⟶ b) (n : b ⟶ c)
    {p p' : c ⟶ d} (α : p ⟶ p') :
    Globular.whiskerLeft (m ⊙ n) α =
      (associatorIso m n p).toIso.hom ≫
        Globular.whiskerLeft m (Globular.whiskerLeft n α) ≫ (associatorIso m n p').toIso.inv := by
  rw [← Category.assoc, (associatorIso m n p').toIso.eq_comp_inv]
  simpa only [GlobularIso.toIso_hom, associatorIso_hom, LooseHom.comp_def, Globular.comp_def] using
    Globular.associator_naturality_right m n α

private theorem whiskerRight_id_aux {a b : LooseBicat D} {m n : a ⟶ b} (α : m ⟶ n) :
    Globular.whiskerRight α (looseId b.obj) =
      (rightUnitorIso m).toIso.hom ≫ α ≫ (rightUnitorIso n).toIso.inv := by
  rw [← Category.assoc, (rightUnitorIso n).toIso.eq_comp_inv]
  simpa only [GlobularIso.toIso_hom, rightUnitorIso_hom, LooseHom.comp_def,
    Globular.comp_def] using Globular.rightUnitor_naturality α

private theorem whiskerRight_comp_aux {a b c d : LooseBicat D} {m m' : a ⟶ b}
    (α : m ⟶ m') (n : b ⟶ c) (p : c ⟶ d) :
    Globular.whiskerRight α (n ⊙ p) =
      (associatorIso m n p).toIso.inv ≫
        Globular.whiskerRight (Globular.whiskerRight α n) p ≫ (associatorIso m' n p).toIso.hom := by
  rw [(associatorIso m n p).toIso.eq_inv_comp]
  simpa only [GlobularIso.toIso_hom, associatorIso_hom, LooseHom.comp_def, Globular.comp_def] using
    (Globular.associator_naturality_left α n p).symm

private theorem whisker_assoc_aux {a b c d : LooseBicat D} (m : a ⟶ b)
    {n n' : b ⟶ c} (α : n ⟶ n') (p : c ⟶ d) :
    Globular.whiskerRight (Globular.whiskerLeft m α) p =
      (associatorIso m n p).toIso.hom ≫
        Globular.whiskerLeft m (Globular.whiskerRight α p) ≫ (associatorIso m n' p).toIso.inv := by
  rw [← Category.assoc, (associatorIso m n' p).toIso.eq_comp_inv]
  simpa only [GlobularIso.toIso_hom, associatorIso_hom, LooseHom.comp_def, Globular.comp_def] using
    Globular.associator_naturality_middle m α p

private theorem pentagon_aux {a b c d e : LooseBicat D}
    (m : a ⟶ b) (n : b ⟶ c) (p : c ⟶ d) (q : d ⟶ e) :
    Globular.whiskerRight (associatorIso m n p).toIso.hom q ≫
        (associatorIso m (n ⊙ p) q).toIso.hom ≫
        Globular.whiskerLeft m (associatorIso n p q).toIso.hom =
      (associatorIso (m ⊙ n) p q).toIso.hom ≫ (associatorIso m n (p ⊙ q)).toIso.hom := by
  have h := Globular.pentagon m n p q
  rw [Globular.comp_assoc] at h
  simpa only [GlobularIso.toIso_hom, associatorIso_hom,
    LooseHom.comp_def, Globular.comp_def] using h

private theorem triangle_aux {a b c : LooseBicat D} (m : a ⟶ b) (n : b ⟶ c) :
    (associatorIso m (looseId b.obj) n).toIso.hom ≫
        Globular.whiskerLeft m (leftUnitorIso n).toIso.hom =
      Globular.whiskerRight (rightUnitorIso m).toIso.hom n := by
  simpa only [GlobularIso.toIso_hom, associatorIso_hom, leftUnitorIso_hom,
    rightUnitorIso_hom, LooseHom.comp_def, Globular.comp_def] using Globular.triangle m n

/-- Globular hom-categories and the specified loose coherence cells form a bicategory. -/
instance : Bicategory.{x, w} (LooseBicat D) where
  toCategoryStruct := categoryStruct
  homCategory a b := LooseHom.category (a := a.obj) (b := b.obj)
  whiskerLeft {a b c} m {n n'} α :=
    @Globular.whiskerLeft D _ _ a.obj b.obj c.obj m n n' α
  whiskerRight {a b c} {m m'} α n :=
    @Globular.whiskerRight D _ _ a.obj b.obj c.obj m m' α n
  associator m n p := (associatorIso m n p).toIso
  leftUnitor m := (leftUnitorIso m).toIso
  rightUnitor m := (rightUnitorIso m).toIso
  whiskerLeft_id := Globular.whiskerLeft_id
  whiskerLeft_comp := Globular.whiskerLeft_comp
  id_whiskerLeft := by exact id_whiskerLeft_aux
  comp_whiskerLeft := by exact comp_whiskerLeft_aux
  id_whiskerRight := Globular.id_whiskerRight
  comp_whiskerRight := Globular.comp_whiskerRight
  whiskerRight_id := by exact whiskerRight_id_aux
  whiskerRight_comp := by exact whiskerRight_comp_aux
  whisker_assoc := by exact whisker_assoc_aux
  whisker_exchange := Globular.whisker_exchange
  pentagon := by exact pentagon_aux
  triangle := by exact triangle_aux

@[simp]
theorem id_def (a : LooseBicat D) : (𝟙 a : a ⟶ a) = looseId a.obj := (rfl)

@[simp]
theorem comp_def {a b c : LooseBicat D} (m : a ⟶ b) (n : b ⟶ c) :
    m ≫ n = m ⊙ n := (rfl)

/-- Identity 2-morphism in `LooseBicat D` is the identity cell.
Unlike `LooseHom.id_def`, this matches the bicategory hom-category instance without unfolding it. -/
@[simp]
theorem hom_id_def {a b : LooseBicat D} (m : a ⟶ b) :
    𝟙 m = cellId m :=
  Globular.id_def m

/-- Vertical composition of 2-morphisms in `LooseBicat D` is tight composition of cells.
`LooseHom.comp_def` does not match this instance in `simp`; this bridge avoids unfolding the
bicategory hom-category instance or the unexposed `Globular.comp`. -/
@[simp]
theorem hom_comp_def {a b : LooseBicat D} {m n p : a ⟶ b} (α : m ⟶ n) (β : n ⟶ p) :
    α ≫ β = vcomp α β (Category.id_comp _) (Category.id_comp _) :=
  Globular.comp_def α β

/-- Identity 2-morphism in `LooseBicat D` as `Globular.id`; not `@[simp]`, since
`hom_id_def` rewrites the same term to `cellId`. -/
theorem id₂_def {a b : LooseBicat D} (m : a ⟶ b) : (𝟙 m : m ⟶ m) = Globular.id m := (rfl)

/-- Vertical composition of 2-morphisms in `LooseBicat D` as `Globular.comp`; not `@[simp]`,
since `hom_comp_def` rewrites the same term to `vcomp`. -/
theorem comp₂_def {a b : LooseBicat D} {m n p : a ⟶ b} (α : m ⟶ n) (β : n ⟶ p) :
    α ≫ β = Globular.comp α β := (rfl)

@[simp]
theorem leftUnitor_hom {a b : LooseBicat D} (m : a ⟶ b) :
    (Bicategory.leftUnitor m).hom = leftUnitor m := (rfl)

@[simp]
theorem leftUnitor_inv {a b : LooseBicat D} (m : a ⟶ b) :
    (Bicategory.leftUnitor m).inv = leftUnitorInv m := (rfl)

@[simp]
theorem rightUnitor_hom {a b : LooseBicat D} (m : a ⟶ b) :
    (Bicategory.rightUnitor m).hom = rightUnitor m := (rfl)

@[simp]
theorem rightUnitor_inv {a b : LooseBicat D} (m : a ⟶ b) :
    (Bicategory.rightUnitor m).inv = rightUnitorInv m := (rfl)

@[simp]
theorem associator_hom {a b c d : LooseBicat D} (m : a ⟶ b) (n : b ⟶ c) (p : c ⟶ d) :
    (Bicategory.associator m n p).hom = associator m n p := (rfl)

@[simp]
theorem associator_inv {a b c d : LooseBicat D} (m : a ⟶ b) (n : b ⟶ c) (p : c ⟶ d) :
    (Bicategory.associator m n p).inv = associatorInv m n p := (rfl)

@[simp]
theorem whiskerLeft_def {a b c : LooseBicat D} (m : a ⟶ b) {n n' : b ⟶ c} (α : n ⟶ n') :
    Bicategory.whiskerLeft m α = Globular.whiskerLeft m α := (rfl)

@[simp]
theorem whiskerRight_def {a b c : LooseBicat D} {m m' : a ⟶ b} (α : m ⟶ m') (n : b ⟶ c) :
    Bicategory.whiskerRight α n = Globular.whiskerRight α n := (rfl)

end LooseBicat

@[simp]
theorem GlobularIso.eqToIso_toIso {D : Type u₁} [Category.{v₁} D]
    [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D] {a b : LooseBicat D} {m n : a ⟶ b} (h : m = n) :
    GlobularIso.toIso (GlobularIso.eqToIso h) = CategoryTheory.eqToIso h := by
  subst h
  ext
  simp

namespace PseudoDoubleCategory

open scoped CategoryTheory.Bicategory

/-- The inverse right unitor on a composite, followed by the associator,
is the left whiskering of the inverse right unitor. -/
theorem rightUnitorInv_vcomp_associator {a b c : D} (m : Loose a b) (n : Loose b c) :
    vcomp (rightUnitorInv (m ⊙ n)) (associator m n (looseId c))
        (Category.id_comp _) (Category.id_comp _) =
      hcomp (cellId m) (rightUnitorInv n) := by
  have hb := (Bicategory.whiskerLeft_rightUnitor_inv
    (a := (⟨a⟩ : LooseBicat D)) (b := ⟨b⟩) (c := ⟨c⟩) m n).symm
  simp only [LooseBicat.hom_comp_def, LooseBicat.rightUnitor_inv, LooseBicat.associator_hom,
    LooseBicat.whiskerLeft_def, Globular.whiskerLeft_def] at hb
  exact hb

/-- Whiskering an inverse right unitor, then applying the inverse associator and right
unitor, gives the identity cell. -/
theorem whiskerLeft_rightUnitorInv_vcomp_associatorInv_rightUnitor {a b d : D}
    (m : Loose a b) (g : Loose b d) :
    vcomp (hcomp (cellId m) (rightUnitorInv g))
        (vcomp (associatorInv m g (looseId d)) (rightUnitor (m ⊙ g))
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)))
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)) =
      cellId (m ⊙ g) := by
  rw [← PseudoDoubleCategory.rightUnitorInv_vcomp_associator,
    PseudoDoubleCategory.vcomp_assoc _ _ _ (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 d),
    ← PseudoDoubleCategory.vcomp_assoc (associator m g (looseId d))
      (associatorInv m g (looseId d)) (rightUnitor (m ⊙ g))
      (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 d),
    PseudoDoubleCategory.associator_vcomp_inv, PseudoDoubleCategory.id_vcomp,
    PseudoDoubleCategory.rightUnitorInv_vcomp]

/-- The inverse left unitor on a composite, followed by the inverse associator,
is the right whiskering of the inverse left unitor. -/
theorem leftUnitorInv_vcomp_associatorInv {a b c : D} (m : Loose a b) (n : Loose b c) :
    vcomp (leftUnitorInv (m ⊙ n)) (associatorInv (looseId a) m n)
        (Category.id_comp _) (Category.id_comp _) =
      hcomp (leftUnitorInv m) (cellId n) := by
  have hb := (Bicategory.leftUnitor_inv_whiskerRight
    (a := (⟨a⟩ : LooseBicat D)) (b := ⟨b⟩) (c := ⟨c⟩) m n).symm
  simp only [LooseBicat.hom_comp_def, LooseBicat.leftUnitor_inv, LooseBicat.associator_inv,
    LooseBicat.whiskerRight_def, Globular.whiskerRight_def] at hb
  exact hb

/-- The inverse left unitor and inverse associator cancel the right whiskering of the
left unitor. -/
theorem leftUnitorInv_associatorInv_vcomp_whiskerRight_leftUnitor {a c d : D}
    (f : Loose a c) (p : Loose c d) :
    vcomp
        (vcomp (leftUnitorInv (f ⊙ p)) (associatorInv (looseId a) f p)
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)))
        (hcomp (leftUnitor f) (cellId p))
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)) =
      cellId (f ⊙ p) := by
  rw [PseudoDoubleCategory.leftUnitorInv_vcomp_associatorInv,
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp (𝟙 a))
      (hg := Category.id_comp (𝟙 c)) (hh := Category.id_comp (𝟙 d)),
    PseudoDoubleCategory.leftUnitorInv_vcomp, PseudoDoubleCategory.id_vcomp,
    PseudoDoubleCategory.hcomp_cellId]

/-- The associator on a left-identity composite, followed by the left unitor,
is the right whiskering of the left unitor. -/
theorem associator_vcomp_leftUnitor {a b c : D} (m : Loose a b) (n : Loose b c) :
    vcomp (associator (looseId a) m n) (leftUnitor (m ⊙ n))
        (Category.id_comp _) (Category.id_comp _) =
      hcomp (leftUnitor m) (cellId n) := by
  have hb := (Bicategory.leftUnitor_whiskerRight
    (a := (⟨a⟩ : LooseBicat D)) (b := ⟨b⟩) (c := ⟨c⟩) m n).symm
  simp only [LooseBicat.hom_comp_def, LooseBicat.leftUnitor_hom, LooseBicat.associator_hom,
    LooseBicat.whiskerRight_def, Globular.whiskerRight_def] at hb
  exact hb

/-- The left and right unitors on the loose identity arrow `looseId a` are equal. -/
@[simp]
theorem leftUnitor_looseId_eq_rightUnitor_looseId (a : D) :
    leftUnitor (looseId a) = rightUnitor (looseId a) := by
  simpa only [LooseBicat.leftUnitor_hom, LooseBicat.rightUnitor_hom, CategoryStruct.id] using
    Bicategory.unitors_equal (a := (⟨a⟩ : LooseBicat D))

/-- The inverse left and right unitors on the loose identity arrow `looseId a` are equal. -/
@[simp]
theorem leftUnitorInv_looseId_eq_rightUnitorInv_looseId (a : D) :
    leftUnitorInv (looseId a) = rightUnitorInv (looseId a) := by
  simpa only [LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_inv, CategoryStruct.id] using
    Bicategory.unitors_inv_equal (a := (⟨a⟩ : LooseBicat D))

/-- The pentagon identity for inverse associator cells. -/
theorem pentagon_inv {a b c d e : D}
    (m : Loose a b) (n : Loose b c) (p : Loose c d) (q : Loose d e) :
    vcomp (hcomp (cellId m) (associatorInv n p q))
        (vcomp (associatorInv m (n ⊙ p) q) (hcomp (associatorInv m n p) (cellId q))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (associatorInv m n (p ⊙ q)) (associatorInv (m ⊙ n) p q)
        (Category.id_comp _) (Category.id_comp _) := by
  have h := @Bicategory.pentagon_inv (LooseBicat D) _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ ⟨e⟩ m n p q
  -- Normalize the bicategory's induced hom-category before applying its public cell lemmas.
  -- Its category projections do not match LooseHom.comp_def under simp's transparency.
  dsimp only [Quiver.Hom, CategoryStruct.comp, Bicategory.homCategory, LooseHom.category,
    Bicategory.toCategoryStruct, LooseBicat.categoryStruct] at h
  simpa only [LooseBicat.associator_inv, LooseBicat.whiskerLeft_def,
    LooseBicat.whiskerRight_def, Globular.comp_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def] using h

/-- The triangle identity with inverse associator and inverse unitors. -/
theorem triangle_assoc_comp_left_inv {a b c : D} (m : Loose a b) (n : Loose b c) :
    vcomp (hcomp (cellId m) (leftUnitorInv n)) (associatorInv m (looseId b) n)
        (Category.id_comp _) (Category.id_comp _) =
      hcomp (rightUnitorInv m) (cellId n) := by
  have h := @Bicategory.triangle_assoc_comp_left_inv (LooseBicat D) _ ⟨a⟩ ⟨b⟩ ⟨c⟩ m n
  -- Normalize the induced hom-category and 1-cell identity to their loose-cell operations.
  dsimp only [Quiver.Hom, CategoryStruct.comp, CategoryStruct.id, Bicategory.homCategory,
    LooseHom.category, Bicategory.toCategoryStruct, LooseBicat.categoryStruct] at h
  simpa only [LooseBicat.associator_inv, LooseBicat.leftUnitor_inv,
    LooseBicat.rightUnitor_inv, LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.comp_def, Globular.whiskerLeft_def,
    Globular.whiskerRight_def] using h

/-- The triangle identity with the inverse associator composed with the right unitor. -/
theorem triangle_assoc_comp_right {a b c : D} (m : Loose a b) (n : Loose b c) :
    vcomp (associatorInv m (looseId b) n) (hcomp (rightUnitor m) (cellId n))
        (Category.id_comp _) (Category.id_comp _) =
      hcomp (cellId m) (leftUnitor n) := by
  have h := @Bicategory.triangle_assoc_comp_right (LooseBicat D) _ ⟨a⟩ ⟨b⟩ ⟨c⟩ m n
  -- Normalize the induced hom-category and 1-cell identity to their loose-cell operations.
  dsimp only [Quiver.Hom, CategoryStruct.comp, CategoryStruct.id, Bicategory.homCategory,
    LooseHom.category, Bicategory.toCategoryStruct, LooseBicat.categoryStruct] at h
  simpa only [LooseBicat.associator_inv, LooseBicat.leftUnitor_hom,
    LooseBicat.rightUnitor_hom, LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.comp_def, Globular.whiskerLeft_def,
    Globular.whiskerRight_def] using h

/-- Tight composition with the inverse left unitor is injective. -/
theorem leftUnitorInv_vcomp_inj {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α β : Cell (looseId a ⊙ m) n f g) :
    vcomp (leftUnitorInv m) α (Category.id_comp f) (Category.id_comp g) =
        vcomp (leftUnitorInv m) β (Category.id_comp f) (Category.id_comp g) ↔
      α = β := by
  exact ⟨IsIsoCell.vcomp_cancel_left (leftUnitorInv m) _ _,
    congrArg (vcomp (leftUnitorInv m) · (Category.id_comp f) (Category.id_comp g))⟩

/-- Coherence for two inverse left unitors and the inverse associator. -/
theorem leftUnitorInv_vcomp_whiskerLeft_leftUnitorInv_vcomp_associatorInv
    {a b : D} (m : Loose a b) :
    vcomp
        (vcomp (leftUnitorInv m) (hcomp (cellId (looseId a)) (leftUnitorInv m))
          (Category.id_comp _) (Category.id_comp _))
        (associatorInv (looseId a) (looseId a) m)
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (leftUnitorInv m) (hcomp (leftUnitorInv (looseId a)) (cellId m))
        (Category.id_comp _) (Category.id_comp _) := by
  rw [← unitCell_id a, ← leftUnitorInv_naturality, globular_vcomp_vcomp,
    leftUnitorInv_vcomp_associatorInv]

/-- Coherence for the associator and two left unitors. -/
theorem associator_vcomp_whiskerLeft_leftUnitor_vcomp_leftUnitor
    {a b : D} (m : Loose a b) :
    vcomp (associator (looseId a) (looseId a) m)
        (vcomp (hcomp (cellId (looseId a)) (leftUnitor m)) (leftUnitor m)
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (hcomp (leftUnitor (looseId a)) (cellId m)) (leftUnitor m)
        (Category.id_comp _) (Category.id_comp _) := by
  rw [← unitCell_id a, leftUnitor_naturality, ← globular_vcomp_vcomp,
    associator_vcomp_leftUnitor]

/-- Whiskering the inverse left unitor cancels the associator and left unitor. -/
theorem leftUnitorInv_whiskerRight_vcomp_associator_vcomp_whiskerLeft_leftUnitor
    {b c : D} (m : Loose b c) :
    vcomp
        (vcomp (hcomp (leftUnitorInv (looseId b)) (cellId m))
          (associator (looseId b) (looseId b) m) (Category.id_comp _) (Category.id_comp _))
        (hcomp (cellId (looseId b)) (leftUnitor m)) (Category.id_comp _) (Category.id_comp _) =
      cellId (looseId b ⊙ m) := by
  rw [leftUnitorInv_looseId_eq_rightUnitorInv_looseId, globular_vcomp_vcomp, triangle,
    ← hcomp_vcomp_cellId, rightUnitorInv_vcomp, hcomp_cellId]

/-- The associator followed by a left-whiskered right unitor is the right unitor. -/
theorem associator_vcomp_whiskerLeft_rightUnitor {a b c : D}
    (m : Loose a b) (n : Loose b c) :
    vcomp (associator m n (looseId c)) (hcomp (cellId m) (rightUnitor n))
        (Category.id_comp _) (Category.id_comp _) =
      rightUnitor (m ⊙ n) := by
  apply IsIsoCell.vcomp_cancel_left (rightUnitorInv (m ⊙ n))
    (Category.id_comp _) (Category.id_comp _)
  rw [← globular_vcomp_vcomp, rightUnitorInv_vcomp_associator,
    ← interchange (hf := Category.id_comp (𝟙 a)) (hg := Category.id_comp (𝟙 b))
      (hh := Category.id_comp (𝟙 c)), id_vcomp, rightUnitorInv_vcomp,
    hcomp_cellId, rightUnitorInv_vcomp]

/-- If two tight composites on the left of a horizontal composition agree, then horizontally
composing them with a cell `δ` on the right and `cellId` preserves equality. -/
theorem vcomp_hcomp_cellId_eq_of_vcomp_eq {v₀ v₀' v₄ v₄' v₅ v₅' : D}
    {f : v₀ ⟶ v₀'} {k : v₄ ⟶ v₄'} {g : v₅ ⟶ v₅'}
    {u₁ u₂ : Loose v₀ v₄} {u₁' : Loose v₀' v₄'} {u₃ : Loose v₀' v₄'}
    {X : Cell u₁ u₁' f k} {Y : Globular u₁' u₃}
    {X' : Globular u₁ u₂} {Y' : Cell u₂ u₃ f k}
    {d : Loose v₄ v₅} {d' : Loose v₄' v₅'} (δ : Cell d d' k g)
    (h : vcomp X Y (Category.comp_id f) (Category.comp_id k) =
      vcomp X' Y' (Category.id_comp f) (Category.id_comp k)) :
    vcomp (hcomp X δ) (hcomp Y (cellId d')) (Category.comp_id f) (Category.comp_id g) =
      vcomp (hcomp X' (cellId d)) (hcomp Y' δ) (Category.id_comp f) (Category.id_comp g) := by
  rw [← PseudoDoubleCategory.interchange X Y δ (cellId d') (Category.comp_id f)
      (Category.comp_id k) (Category.comp_id g),
    ← PseudoDoubleCategory.interchange X' Y' (cellId d) δ (Category.id_comp f)
      (Category.id_comp k) (Category.id_comp g),
    PseudoDoubleCategory.vcomp_id δ, PseudoDoubleCategory.id_vcomp δ, h]

/-- Naturality of `(gatherSidesIso a b m c d).hom` with respect to outer cells `α` and `δ`. -/
theorem hcomp_vcomp_gatherSidesIso_hom {v₀ v₀' v₁ v₂ v₃ v₄ v₅ v₅' : D}
    {f : v₀ ⟶ v₀'} {g : v₅ ⟶ v₅'}
    {a : Loose v₀ v₁} {a' : Loose v₀' v₁} (α : Cell a a' f (𝟙 v₁))
    (b : Loose v₁ v₂) (m : Loose v₂ v₃) (c : Loose v₃ v₄)
    {d : Loose v₄ v₅} {d' : Loose v₄ v₅'} (δ : Cell d d' (𝟙 v₄) g) :
    vcomp (hcomp (hcomp α (cellId ((b ⊙ m) ⊙ c))) δ)
        (gatherSidesIso a' b m c d').hom (Category.comp_id f) (Category.comp_id g) =
      vcomp (gatherSidesIso a b m c d).hom
        (hcomp (hcomp (hcomp α (cellId b)) (cellId m)) (hcomp (cellId c) δ))
        (Category.id_comp f) (Category.id_comp g) := by
  -- Slide `α` and `δ` past the three associators of `gatherSidesIso.hom`:
  -- first `associatorInv a' (b ⊙ m) c`, then `associatorInv a' b m`, then `associator _ c d'`.
  have h₁ :
      vcomp (hcomp (hcomp α (cellId ((b ⊙ m) ⊙ c))) δ)
          (hcomp (associatorInv a' (b ⊙ m) c) (cellId d'))
          (Category.comp_id f) (Category.comp_id g) =
        vcomp (hcomp (associatorInv a (b ⊙ m) c) (cellId d))
          (hcomp (hcomp (hcomp α (cellId (b ⊙ m))) (cellId c)) δ)
          (Category.id_comp f) (Category.id_comp g) :=
    vcomp_hcomp_cellId_eq_of_vcomp_eq δ (by
      rw [← PseudoDoubleCategory.hcomp_cellId (b ⊙ m) c]
      exact PseudoDoubleCategory.associatorInv_naturality α (cellId (b ⊙ m)) (cellId c))
  have h₂ :
      vcomp (hcomp (hcomp (hcomp α (cellId (b ⊙ m))) (cellId c)) δ)
          (hcomp (hcomp (associatorInv a' b m) (cellId c)) (cellId d'))
          (Category.comp_id f) (Category.comp_id g) =
        vcomp (hcomp (hcomp (associatorInv a b m) (cellId c)) (cellId d))
          (hcomp (hcomp (hcomp (hcomp α (cellId b)) (cellId m)) (cellId c)) δ)
          (Category.id_comp f) (Category.id_comp g) :=
    vcomp_hcomp_cellId_eq_of_vcomp_eq δ (vcomp_hcomp_cellId_eq_of_vcomp_eq (cellId c) (by
      rw [← PseudoDoubleCategory.hcomp_cellId b m]
      exact PseudoDoubleCategory.associatorInv_naturality α (cellId b) (cellId m)))
  rw [gatherSidesIso_hom, gatherSidesIso_hom,
    ← PseudoDoubleCategory.vcomp_vcomp_globular (hcomp (hcomp α (cellId ((b ⊙ m) ⊙ c))) δ), h₁,
    PseudoDoubleCategory.globular_vcomp_vcomp (hcomp (associatorInv a (b ⊙ m) c) (cellId d)),
    ← PseudoDoubleCategory.vcomp_vcomp_globular
      (hcomp (hcomp (hcomp α (cellId (b ⊙ m))) (cellId c)) δ), h₂,
    PseudoDoubleCategory.globular_vcomp_vcomp
      (hcomp (hcomp (associatorInv a b m) (cellId c)) (cellId d)),
    PseudoDoubleCategory.associator_naturality (hcomp (hcomp α (cellId b)) (cellId m)) (cellId c) δ,
    ← PseudoDoubleCategory.globular_vcomp_vcomp
      (hcomp (hcomp (associatorInv a b m) (cellId c)) (cellId d)),
    ← PseudoDoubleCategory.globular_vcomp_vcomp (hcomp (associatorInv a (b ⊙ m) c) (cellId d))]

/-- Naturality of `(gatherSidesIso a b m c d).inv` with respect to outer cells `α` and `δ`. -/
theorem gatherSidesIso_inv_vcomp_hcomp {v₀ v₀' v₁ v₂ v₃ v₄ v₅ v₅' : D}
    {f : v₀ ⟶ v₀'} {g : v₅ ⟶ v₅'}
    {a : Loose v₀ v₁} {a' : Loose v₀' v₁} (α : Cell a a' f (𝟙 v₁))
    (b : Loose v₁ v₂) (m : Loose v₂ v₃) (c : Loose v₃ v₄)
    {d : Loose v₄ v₅} {d' : Loose v₄ v₅'} (δ : Cell d d' (𝟙 v₄) g) :
    vcomp (gatherSidesIso a b m c d).inv
        (hcomp (hcomp α (cellId ((b ⊙ m) ⊙ c))) δ)
        (Category.id_comp f) (Category.id_comp g) =
      vcomp (hcomp (hcomp (hcomp α (cellId b)) (cellId m)) (hcomp (cellId c) δ))
        (gatherSidesIso a' b m c d').inv
        (Category.comp_id f) (Category.comp_id g) :=
  (GlobularIso.inv_naturality (gatherSidesIso a b m c d) (gatherSidesIso a' b m c d')
    _ _ (hcomp_vcomp_gatherSidesIso_hom α b m c δ)).symm

/-- When the outer factors of `gatherSidesIso` are loose identities, composing its inverse with
the outer unitors reduces to the inner left and right unitors on `b` and `c`. -/
theorem gatherSidesIso_symm_trans_unitor {v₁ v₂ v₃ v₄ : D}
    (b : Loose v₁ v₂) (m : Loose v₂ v₃) (c : Loose v₃ v₄) :
    ((gatherSidesIso (looseId v₁) b m c (looseId v₄)).symm.trans
        ((rightUnitorIso (looseId v₁ ⊙ ((b ⊙ m) ⊙ c))).trans (leftUnitorIso ((b ⊙ m) ⊙ c)) :
          GlobularIso _ _) : GlobularIso _ _) =
      (((leftUnitorIso b).hcomp (CellIso.refl m) : GlobularIso _ _).hcomp (rightUnitorIso c) :
        GlobularIso _ _) := by
  apply CellIso.ext_hom
  let v₁' : LooseBicat D := ⟨v₁⟩; let v₂' : LooseBicat D := ⟨v₂⟩
  let v₃' : LooseBicat D := ⟨v₃⟩; let v₄' : LooseBicat D := ⟨v₄⟩
  let b' : v₁' ⟶ v₂' := b; let m' : v₂' ⟶ v₃' := m; let c' : v₃' ⟶ v₄' := c
  have hbicat :
      ((α_ ((𝟙 v₁' ≫ b') ≫ m') c' (𝟙 v₄')).inv ≫
          ((((α_ (𝟙 v₁') b' m').hom ▷ c') ▷ (𝟙 v₄')) ≫
            ((α_ (𝟙 v₁') (b' ≫ m') c').hom ▷ (𝟙 v₄')))) ≫
        ((ρ_ (𝟙 v₁' ≫ ((b' ≫ m') ≫ c'))).hom ≫ (λ_ ((b' ≫ m') ≫ c')).hom) =
      ((((𝟙 v₁' ≫ b') ≫ m') ◁ (ρ_ c').hom) ≫
        ((((𝟙 v₁' ≫ b') ◁ 𝟙 m') ≫ ((λ_ b').hom ▷ m')) ▷ c')) := by
    bicategory
  simp only [CellIso.trans_hom, CellIso.symm_hom, CellIso.hcomp_hom, CellIso.refl_hom,
    leftUnitorIso_hom, rightUnitorIso_hom, gatherSidesIso_inv]
  rw [Globular.hcomp_eq_whiskerLeft_comp_whiskerRight (hcomp (leftUnitor b) (cellId m))
      (rightUnitor c),
    Globular.hcomp_eq_whiskerLeft_comp_whiskerRight (leftUnitor b) (cellId m)]
  simp only [LooseBicat.hom_comp_def, LooseBicat.associator_hom, LooseBicat.associator_inv,
    LooseBicat.leftUnitor_hom, LooseBicat.rightUnitor_hom, LooseBicat.whiskerLeft_def,
    LooseBicat.whiskerRight_def, LooseBicat.hom_id_def, Globular.comp_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def, v₁', v₂', v₃', v₄', b', m', c']
    at hbicat ⊢
  exact hbicat

/-- Composing the outer inverse unitors with `(gatherSidesIso (looseId v₁) b m c (looseId v₄)).hom`
yields the horizontal composite of `leftUnitorInv b`, `cellId m`, and `rightUnitorInv c`. -/
theorem unitorInv_vcomp_gatherSidesIso_hom {v₁ v₂ v₃ v₄ : D}
    (b : Loose v₁ v₂) (m : Loose v₂ v₃) (c : Loose v₃ v₄) :
    vcomp
        (vcomp (leftUnitorInv ((b ⊙ m) ⊙ c)) (rightUnitorInv (looseId v₁ ⊙ ((b ⊙ m) ⊙ c)))
          (Category.id_comp _) (Category.id_comp _))
        (gatherSidesIso (looseId v₁) b m c (looseId v₄)).hom
        (Category.id_comp _) (Category.id_comp _) =
      hcomp (hcomp (leftUnitorInv b) (cellId m)) (rightUnitorInv c) := by
  simpa only [CellIso.trans_inv, CellIso.symm_inv, CellIso.hcomp_inv, CellIso.refl_inv,
    leftUnitorIso_inv, rightUnitorIso_inv] using
    congrArg CellIso.inv (gatherSidesIso_symm_trans_unitor b m c)

/-- Composing `(gatherSidesIso (looseId v₁) b m c (looseId v₄)).inv` with the outer unitors
yields the horizontal composite of `leftUnitor b`, `cellId m`, and `rightUnitor c`. -/
theorem gatherSidesIso_inv_vcomp_unitor {v₁ v₂ v₃ v₄ : D}
    (b : Loose v₁ v₂) (m : Loose v₂ v₃) (c : Loose v₃ v₄) :
    vcomp (gatherSidesIso (looseId v₁) b m c (looseId v₄)).inv
        (vcomp (rightUnitor (looseId v₁ ⊙ ((b ⊙ m) ⊙ c))) (leftUnitor ((b ⊙ m) ⊙ c))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) =
      hcomp (hcomp (leftUnitor b) (cellId m)) (rightUnitor c) := by
  simpa only [CellIso.trans_hom, CellIso.symm_hom, CellIso.hcomp_hom, CellIso.refl_hom,
    leftUnitorIso_hom, rightUnitorIso_hom] using
    congrArg CellIso.hom (gatherSidesIso_symm_trans_unitor b m c)

end PseudoDoubleCategory

end Lawful

end TauCeti
