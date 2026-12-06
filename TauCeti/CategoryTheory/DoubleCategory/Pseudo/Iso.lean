/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Basic

/-!
# Invertible cells and unit coherence in pseudo double categories

This module develops invertible cells in a pseudo double category, inverse naturality of the
coherence cells, and coherence properties derived from invertibility:

* `TauCeti.CellIso` and `TauCeti.GlobularIso`: bundled invertible cells over tight isomorphisms
  (and identity frames, respectively), with `refl`, `symm`, `trans`, `hcomp`, `unitCell`,
  `leftUnitorIso`, `rightUnitorIso`, and `associatorIso`.
* `TauCeti.IsIsoCell` and `TauCeti.invCell`: unbundled invertibility predicate for cells over
  tight `IsIso` frames, uniqueness of inverses (`TauCeti.eq_of_vcomp_eq_id`), and cancellation
  laws for tight composition.
* Inverse naturality of `leftUnitorInv`, `rightUnitorInv`, and `associatorInv`, and the
  identification of `hcomp (unitCell f) (unitCell f)` with `unitCell f` under the unitors.
* Invertible globular coherence (`TauCeti.Globular.pentagon_inv`, `TauCeti.Globular.triangle_inv`,
  `TauCeti.Globular.whiskerLeft_rightUnitor`, `TauCeti.Globular.leftUnitor_whiskerRight`) and the
  equality `leftUnitor (looseId a) = rightUnitor (looseId a)`.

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
  ⟨⟨α.inv.congr (IsIso.inv_eq_of_hom_inv_id e₁.hom_inv_id).symm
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
  inv := (invCell α).congr IsIso.inv_id IsIso.inv_id
  hom_inv_id := by simp
  inv_hom_id := by simp

@[simp]
theorem IsIsoCell.toGlobularIso_hom {a b : D} {m n : Loose a b} (α : Globular m n)
    [IsIsoCell α] : (IsIsoCell.toGlobularIso α).hom = α := (rfl)

@[simp]
theorem IsIsoCell.toGlobularIso_inv {a b : D} {m n : Loose a b} (α : Globular m n)
    [IsIsoCell α] :
    (IsIsoCell.toGlobularIso α).inv = (invCell α).congr IsIso.inv_id IsIso.inv_id := (rfl)

theorem isIsoCell_congr {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f f' : a ⟶ c} {g g' : b ⟶ d} (α : Cell m n f g)
    (hf : f = f') (hg : g = g') [IsIso f] [IsIso g] [IsIso f'] [IsIso g']
    [IsIsoCell α] : IsIsoCell (α.congr hf hg) := by
  subst hf hg
  simpa using (inferInstance : IsIsoCell α)

theorem isIsoCell_congr_iff {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f f' : a ⟶ c} {g g' : b ⟶ d} (α : Cell m n f g)
    (hf : f = f') (hg : g = g') [IsIso f] [IsIso g] [IsIso f'] [IsIso g'] :
    IsIsoCell (α.congr hf hg) ↔ IsIsoCell α := by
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

theorem inv_eq_of_vcomp_eq_id {a b c d : D} {m : Loose a b} {n : Loose c d}
    {e₁ : a ≅ c} {e₂ : b ≅ d} (α : CellIso m n e₁ e₂) (β : Cell n m e₁.inv e₂.inv)
    (h : vcomp α.hom β e₁.hom_inv_id e₂.hom_inv_id = cellId m) :
    α.inv = β :=
  eq_of_vcomp_eq_id e₁.hom_inv_id e₂.hom_inv_id e₁.inv_hom_id e₂.inv_hom_id
    α.hom α.inv β α.inv_hom_id h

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
    (α : CellIso m n e₁ e₂) (β : CellIso n p e₁' e₂') : CellIso m p (e₁ ≪≫ e₁') (e₂ ≪≫ e₂') where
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
    simp

@[simp]
theorem trans_hom {a b c d e e' : D} {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {e₁ : a ≅ c} {e₂ : b ≅ d} {e₁' : c ≅ e} {e₂' : d ≅ e'}
    (α : CellIso m n e₁ e₂) (β : CellIso n p e₁' e₂') :
    (α.trans β).hom = vcomp α.hom β.hom rfl rfl := (rfl)

@[simp]
theorem trans_inv {a b c d e e' : D} {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {e₁ : a ≅ c} {e₂ : b ≅ d} {e₁' : c ≅ e} {e₂' : d ≅ e'}
    (α : CellIso m n e₁ e₂) (β : CellIso n p e₁' e₂') :
    (α.trans β).inv = vcomp β.inv α.inv rfl rfl := (rfl)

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

/-- Composition of globular isomorphisms as a `GlobularIso`. -/
def GlobularIso.trans {a b : D} {m n p : Loose a b}
    (α : GlobularIso m n) (β : GlobularIso n p) : GlobularIso m p where
  hom := vcomp α.hom β.hom (Category.id_comp _) (Category.id_comp _)
  inv := vcomp β.inv α.inv (Category.id_comp _) (Category.id_comp _)
  hom_inv_id := by
    rw [PseudoDoubleCategory.vcomp_assoc α.hom β.hom
      (vcomp β.inv α.inv (Category.id_comp _) (Category.id_comp _)) (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b)]
    rw [← PseudoDoubleCategory.vcomp_assoc β.hom β.inv α.inv (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b)]
    simp
  inv_hom_id := by
    rw [PseudoDoubleCategory.vcomp_assoc β.inv α.inv
      (vcomp α.hom β.hom (Category.id_comp _) (Category.id_comp _)) (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b)]
    rw [← PseudoDoubleCategory.vcomp_assoc α.inv α.hom β.hom (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b)]
    simp

@[simp]
theorem GlobularIso.trans_hom {a b : D} {m n p : Loose a b}
    (α : GlobularIso m n) (β : GlobularIso n p) :
    (GlobularIso.trans α β).hom =
      vcomp α.hom β.hom (Category.id_comp _) (Category.id_comp _) := (rfl)

@[simp]
theorem GlobularIso.trans_inv {a b : D} {m n p : Loose a b}
    (α : GlobularIso m n) (β : GlobularIso n p) :
    (GlobularIso.trans α β).inv =
      vcomp β.inv α.inv (Category.id_comp _) (Category.id_comp _) := (rfl)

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
  ((IsIsoCell.toCellIso α).trans (IsIsoCell.toCellIso β)).isIsoCell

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

@[simp]
theorem invCell_invCell {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} [IsIso f] [IsIso g] (α : Cell m n f g) [IsIsoCell α] :
    invCell (invCell α) = α.congr IsIso.inv_inv.symm IsIso.inv_inv.symm := by
  refine invCell_eq_of_vcomp_eq_id (invCell α) _ ?_
  simp

/-! ### Inverse naturality and unit-cell identities -/

namespace PseudoDoubleCategory

/-- Naturality of `leftUnitorInv` against an arbitrary cell. -/
theorem leftUnitorInv_naturality {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) :
    vcomp α (leftUnitorInv n) (Category.comp_id f) (Category.comp_id g) =
      vcomp (leftUnitorInv m) (hcomp (unitCell f) α) (Category.id_comp f) (Category.id_comp g) := by
  rw [eq_comm, ← leftUnitorIso_inv m,
    (leftUnitorIso m).inv_vcomp_eq_iff (hf := Category.id_comp f) (hg := Category.id_comp g)
      (hf' := Category.id_comp f) (hg' := Category.id_comp g),
    leftUnitorIso_hom, ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := f) (g₁₂ := g),
    ← leftUnitorIso_inv n,
    (leftUnitorIso n).eq_vcomp_inv_iff (hf := Category.comp_id f) (hg := Category.comp_id g)
      (hf' := Category.comp_id f) (hg' := Category.comp_id g)]
  simp [leftUnitorIso_hom]

/-- Naturality of `rightUnitorInv` against an arbitrary cell. -/
theorem rightUnitorInv_naturality {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) :
    vcomp α (rightUnitorInv n) (Category.comp_id f) (Category.comp_id g) =
      vcomp (rightUnitorInv m) (hcomp α (unitCell g))
        (Category.id_comp f) (Category.id_comp g) := by
  rw [eq_comm, ← rightUnitorIso_inv m,
    (rightUnitorIso m).inv_vcomp_eq_iff (hf := Category.id_comp f) (hg := Category.id_comp g)
      (hf' := Category.id_comp f) (hg' := Category.id_comp g),
    rightUnitorIso_hom, ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := f) (g₁₂ := g),
    ← rightUnitorIso_inv n,
    (rightUnitorIso n).eq_vcomp_inv_iff (hf := Category.comp_id f) (hg := Category.comp_id g)
      (hf' := Category.comp_id f) (hg' := Category.comp_id g)]
  simp [rightUnitorIso_hom]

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
        (Category.id_comp f) (Category.id_comp k) := by
  rw [eq_comm, ← associatorIso_inv m m' m'',
    (associatorIso m m' m'').inv_vcomp_eq_iff
      (hf := Category.id_comp f) (hg := Category.id_comp k)
      (hf' := Category.id_comp f) (hg' := Category.id_comp k),
    associatorIso_hom, ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := f) (g₁₂ := k),
    ← associatorIso_inv n n' n'',
    (associatorIso n n' n'').eq_vcomp_inv_iff
      (hf := Category.comp_id f) (hg := Category.comp_id k)
      (hf' := Category.comp_id f) (hg' := Category.comp_id k)]
  simp [associatorIso_hom]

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

/-! ### Globular cancellation and coherence -/

namespace Globular

theorem comp_cancel_left {a b : D} {m n p : Loose a b}
    (α : GlobularIso m n) {β γ : Globular n p}
    (h : Globular.comp α.hom β = Globular.comp α.hom γ) : β = γ := by
  simp only [Globular.comp_def] at h
  exact α.vcomp_cancel_left (Category.id_comp _) (Category.id_comp _) h

theorem comp_cancel_right {a b : D} {m n p : Loose a b}
    {α β : Globular m n} (γ : GlobularIso n p)
    (h : Globular.comp α γ.hom = Globular.comp β γ.hom) : α = β := by
  simp only [Globular.comp_def] at h
  exact γ.vcomp_cancel_right (Category.id_comp _) (Category.id_comp _) h

theorem comp_cancel_left_of_isIso {a b : D} {m n p : Loose a b}
    (α : Globular m n) [IsIsoCell α] {β γ : Globular n p}
    (h : Globular.comp α β = Globular.comp α γ) : β = γ := by
  simp only [Globular.comp_def] at h
  exact IsIsoCell.vcomp_cancel_left α (Category.id_comp _) (Category.id_comp _) h

theorem comp_cancel_right_of_isIso {a b : D} {m n p : Loose a b}
    {α β : Globular m n} (γ : Globular n p) [IsIsoCell γ]
    (h : Globular.comp α γ = Globular.comp β γ) : α = β := by
  simp only [Globular.comp_def] at h
  exact IsIsoCell.vcomp_cancel_right γ (Category.id_comp _) (Category.id_comp _) h

theorem leftUnitorInv_naturality {a b : D} {m n : Loose a b} (α : Globular m n) :
    Globular.comp α (leftUnitorInv n) =
      Globular.comp (leftUnitorInv m) (Globular.whiskerLeft (looseId a) α) := by
  simpa [comp_def, whiskerLeft_def] using
    PseudoDoubleCategory.leftUnitorInv_naturality α

theorem rightUnitorInv_naturality {a b : D} {m n : Loose a b} (α : Globular m n) :
    Globular.comp α (rightUnitorInv n) =
      Globular.comp (rightUnitorInv m) (Globular.whiskerRight α (looseId b)) := by
  simpa [comp_def, whiskerRight_def] using
    PseudoDoubleCategory.rightUnitorInv_naturality α

theorem associatorInv_naturality_left {a b c d : D} {m m' : Loose a b}
    (α : Globular m m') (n : Loose b c) (p : Loose c d) :
    Globular.comp (Globular.whiskerRight α (n ⊙ p)) (associatorInv m' n p) =
      Globular.comp (associatorInv m n p)
        (Globular.whiskerRight (Globular.whiskerRight α n) p) := by
  rw [comp_def, whiskerRight_def, whiskerRight_def, whiskerRight_def,
    ← PseudoDoubleCategory.hcomp_cellId, PseudoDoubleCategory.associatorInv_naturality]
  simp [comp_def]

theorem associatorInv_naturality_middle {a b c d : D} (m : Loose a b) {n n' : Loose b c}
    (β : Globular n n') (p : Loose c d) :
    Globular.comp (Globular.whiskerLeft m (Globular.whiskerRight β p)) (associatorInv m n' p) =
      Globular.comp (associatorInv m n p) (Globular.whiskerRight (Globular.whiskerLeft m β) p) := by
  simp [comp_def, whiskerLeft_def, whiskerRight_def]

theorem associatorInv_naturality_right {a b c d : D} (m : Loose a b) (n : Loose b c)
    {p p' : Loose c d} (γ : Globular p p') :
    Globular.comp (Globular.whiskerLeft m (Globular.whiskerLeft n γ)) (associatorInv m n p') =
      Globular.comp (associatorInv m n p) (Globular.whiskerLeft (m ⊙ n) γ) := by
  simp [comp_def, whiskerLeft_def]

theorem whiskerLeft_looseId_inj {a b : D} {m n : Loose a b} {α β : Globular m n}
    (h : Globular.whiskerLeft (looseId a) α = Globular.whiskerLeft (looseId a) β) :
    α = β := by
  have h' : Globular.comp (leftUnitor m) α = Globular.comp (leftUnitor m) β := by
    rw [← leftUnitor_naturality α, ← leftUnitor_naturality β, h]
  exact comp_cancel_left (leftUnitorIso m) h'

theorem whiskerRight_looseId_inj {a b : D} {m n : Loose a b} {α β : Globular m n}
    (h : Globular.whiskerRight α (looseId b) = Globular.whiskerRight β (looseId b)) :
    α = β := by
  have h' : Globular.comp (rightUnitor m) α = Globular.comp (rightUnitor m) β := by
    rw [← rightUnitor_naturality α, ← rightUnitor_naturality β, h]
  exact comp_cancel_left (rightUnitorIso m) h'

theorem pentagon_inv {a b c d e : D}
    (m : Loose a b) (n : Loose b c) (p : Loose c d) (q : Loose d e) :
    Globular.comp (Globular.whiskerLeft m (associatorInv n p q))
        (Globular.comp (associatorInv m (n ⊙ p) q)
          (Globular.whiskerRight (associatorInv m n p) q)) =
      Globular.comp (associatorInv m n (p ⊙ q)) (associatorInv (m ⊙ n) p q) := by
  apply comp_cancel_left (associatorIso m n (p ⊙ q))
  apply comp_cancel_left (associatorIso (m ⊙ n) p q)
  have hp := congrArg (Globular.comp ·
    (Globular.comp (Globular.whiskerLeft m (associatorInv n p q))
      (Globular.comp (associatorInv m (n ⊙ p) q)
        (Globular.whiskerRight (associatorInv m n p) q)))) (pentagon m n p q)
  simp only [comp_assoc, associatorIso_hom] at hp ⊢
  rw [← comp_assoc (Globular.whiskerLeft m (associator n p q)), ← whiskerLeft_comp] at hp
  have h1 : Globular.comp (associator n p q) (associatorInv n p q) = Globular.id ((n ⊙ p) ⊙ q) := by
    simp [comp_def, id_def]
  have h2 : Globular.comp (associator m (n ⊙ p) q) (associatorInv m (n ⊙ p) q) =
      Globular.id ((m ⊙ (n ⊙ p)) ⊙ q) := by
    simp [comp_def, id_def]
  have h3 : Globular.comp (associator m n p) (associatorInv m n p) = Globular.id ((m ⊙ n) ⊙ p) := by
    simp [comp_def, id_def]
  have h4 : Globular.comp (associator (m ⊙ n) p q) (associatorInv (m ⊙ n) p q) =
      Globular.id (((m ⊙ n) ⊙ p) ⊙ q) := by
    simp [comp_def, id_def]
  have h5 : Globular.comp (associator m n (p ⊙ q)) (associatorInv m n (p ⊙ q)) =
      Globular.id ((m ⊙ n) ⊙ (p ⊙ q)) := by
    simp [comp_def, id_def]
  rw [h1, whiskerLeft_id, id_comp, ← comp_assoc (associator m (n ⊙ p) q), h2, id_comp,
    ← comp_whiskerRight, h3, id_whiskerRight] at hp
  rw [← hp, ← comp_assoc (associator m n (p ⊙ q)), h5, id_comp, h4]

theorem triangle_assoc_comp_right {a b c : D} (m : Loose a b) (n : Loose b c) :
    Globular.comp (associatorInv m (looseId b) n) (Globular.whiskerRight (rightUnitor m) n) =
      Globular.whiskerLeft m (leftUnitor n) := by
  rw [← triangle, ← comp_assoc]
  simp [comp_def]

theorem triangle_inv {a b c : D} (m : Loose a b) (n : Loose b c) :
    Globular.comp (Globular.whiskerLeft m (leftUnitorInv n)) (associatorInv m (looseId b) n) =
      Globular.whiskerRight (rightUnitorInv m) n := by
  apply comp_cancel_right (associatorIso m (looseId b) n)
  have : IsIsoCell (Globular.whiskerLeft m (leftUnitor n)) := by
    rw [whiskerLeft_def]
    infer_instance
  apply comp_cancel_right_of_isIso (Globular.whiskerLeft m (leftUnitor n))
  simp only [associatorIso_hom]
  rw [comp_assoc (Globular.whiskerLeft m (leftUnitorInv n))]
  have ha : Globular.comp (associatorInv m (looseId b) n) (associator m (looseId b) n) =
      Globular.id (m ⊙ (looseId b ⊙ n)) := by
    simp [comp_def, id_def]
  rw [ha, comp_id, ← whiskerLeft_comp]
  have hl : Globular.comp (leftUnitorInv n) (leftUnitor n) = Globular.id n := by
    simp [comp_def, id_def]
  rw [hl, whiskerLeft_id, comp_assoc, triangle, ← comp_whiskerRight]
  have hr : Globular.comp (rightUnitorInv m) (rightUnitor m) = Globular.id m := by
    simp [comp_def, id_def]
  rw [hr, id_whiskerRight]

/-- Left whiskering of the right unitor in terms of the associator and right unitor. -/
theorem whiskerLeft_rightUnitor {a b c : D} (m : Loose a b) (n : Loose b c) :
    Globular.whiskerLeft m (rightUnitor n) =
      Globular.comp (associatorInv m n (looseId c)) (rightUnitor (m ⊙ n)) := by
  refine whiskerRight_looseId_inj ?_
  refine comp_cancel_left (associatorIso m (n ⊙ looseId c) (looseId c)).symm ?_
  have : IsIsoCell (Globular.whiskerLeft m (associatorInv n (looseId c) (looseId c))) := by
    rw [whiskerLeft_def]
    infer_instance
  refine comp_cancel_left_of_isIso
    (Globular.whiskerLeft m (associatorInv n (looseId c) (looseId c))) ?_
  simp only [CellIso.symm_hom, associatorIso_inv]
  have lhs_eq :
      Globular.comp (Globular.whiskerLeft m (associatorInv n (looseId c) (looseId c)))
        (Globular.comp (associatorInv m (n ⊙ looseId c) (looseId c))
          (Globular.whiskerRight (Globular.whiskerLeft m (rightUnitor n)) (looseId c))) =
      Globular.comp (associatorInv m n (looseId c ⊙ looseId c))
        (Globular.comp (associatorInv (m ⊙ n) (looseId c) (looseId c))
          (Globular.whiskerRight (rightUnitor (m ⊙ n)) (looseId c))) := by
    rw [← associatorInv_naturality_middle, ← comp_assoc, ← whiskerLeft_comp,
      triangle_assoc_comp_right, associatorInv_naturality_right, triangle_assoc_comp_right]
  have rhs_eq :
      Globular.comp (Globular.whiskerLeft m (associatorInv n (looseId c) (looseId c)))
        (Globular.comp (associatorInv m (n ⊙ looseId c) (looseId c))
          (Globular.whiskerRight
            (Globular.comp (associatorInv m n (looseId c)) (rightUnitor (m ⊙ n)))
            (looseId c))) =
      Globular.comp (associatorInv m n (looseId c ⊙ looseId c))
        (Globular.comp (associatorInv (m ⊙ n) (looseId c) (looseId c))
          (Globular.whiskerRight (rightUnitor (m ⊙ n)) (looseId c))) := by
    rw [comp_whiskerRight, ← comp_assoc (associatorInv m (n ⊙ looseId c) (looseId c)),
      ← comp_assoc (Globular.whiskerLeft m _), pentagon_inv, comp_assoc]
  exact lhs_eq.trans rhs_eq.symm

/-- Right whiskering of the left unitor in terms of the associator and left unitor. -/
theorem leftUnitor_whiskerRight {a b c : D} (m : Loose a b) (n : Loose b c) :
    Globular.whiskerRight (leftUnitor m) n =
      Globular.comp (associator (looseId a) m n) (leftUnitor (m ⊙ n)) := by
  refine whiskerLeft_looseId_inj ?_
  refine comp_cancel_left (associatorIso (looseId a) (looseId a ⊙ m) n) ?_
  have : IsIsoCell (Globular.whiskerRight (associator (looseId a) (looseId a) m) n) := by
    rw [whiskerRight_def]
    infer_instance
  refine comp_cancel_left_of_isIso
    (Globular.whiskerRight (associator (looseId a) (looseId a) m) n) ?_
  simp only [associatorIso_hom]
  have lhs_eq :
      Globular.comp (Globular.whiskerRight (associator (looseId a) (looseId a) m) n)
        (Globular.comp (associator (looseId a) (looseId a ⊙ m) n)
          (Globular.whiskerLeft (looseId a) (Globular.whiskerRight (leftUnitor m) n))) =
      Globular.comp (associator (looseId a ⊙ looseId a) m n)
        (Globular.comp (associator (looseId a) (looseId a) (m ⊙ n))
          (Globular.whiskerLeft (looseId a) (leftUnitor (m ⊙ n)))) := by
    rw [← associator_naturality_middle, ← comp_assoc, ← comp_whiskerRight,
      triangle, associator_naturality_left, triangle]
  have rhs_eq :
      Globular.comp (Globular.whiskerRight (associator (looseId a) (looseId a) m) n)
        (Globular.comp (associator (looseId a) (looseId a ⊙ m) n)
          (Globular.whiskerLeft (looseId a)
            (Globular.comp (associator (looseId a) m n) (leftUnitor (m ⊙ n))))) =
      Globular.comp (associator (looseId a ⊙ looseId a) m n)
        (Globular.comp (associator (looseId a) (looseId a) (m ⊙ n))
          (Globular.whiskerLeft (looseId a) (leftUnitor (m ⊙ n)))) := by
    rw [whiskerLeft_comp, ← comp_assoc (associator (looseId a) (looseId a ⊙ m) n),
      ← comp_assoc (Globular.whiskerRight _ n), ← comp_assoc (Globular.whiskerRight _ n),
      pentagon, comp_assoc]
  exact lhs_eq.trans rhs_eq.symm

end Globular

namespace PseudoDoubleCategory

/-- The left and right unitors on a loose identity cell are equal. -/
theorem leftUnitor_looseId_eq_rightUnitor_looseId (a : D) :
    leftUnitor (looseId a) = rightUnitor (looseId a) := by
  refine Globular.whiskerLeft_looseId_inj ?_
  refine Globular.comp_cancel_left (associatorIso (looseId a) (looseId a) (looseId a)) ?_
  refine Globular.comp_cancel_right (rightUnitorIso (looseId a)) ?_
  simp only [associatorIso_hom, rightUnitorIso_hom]
  have h1 : Globular.comp (Globular.comp (associator (looseId a) (looseId a) (looseId a))
      (Globular.whiskerLeft (looseId a) (leftUnitor (looseId a)))) (rightUnitor (looseId a)) =
      Globular.comp (rightUnitor (looseId a ⊙ looseId a)) (rightUnitor (looseId a)) := by
    rw [Globular.triangle, Globular.rightUnitor_naturality]
  have h2 : Globular.comp (Globular.comp (associator (looseId a) (looseId a) (looseId a))
      (Globular.whiskerLeft (looseId a) (rightUnitor (looseId a)))) (rightUnitor (looseId a)) =
      Globular.comp (rightUnitor (looseId a ⊙ looseId a)) (rightUnitor (looseId a)) := by
    rw [Globular.whiskerLeft_rightUnitor, ← Globular.comp_assoc]
    simp [Globular.comp_def]
  exact h1.trans h2.symm

/-- The inverse left and right unitors on a loose identity cell are equal. -/
theorem leftUnitorInv_looseId_eq_rightUnitorInv_looseId (a : D) :
    leftUnitorInv (looseId a) = rightUnitorInv (looseId a) := by
  have h : leftUnitorIso (looseId a) = rightUnitorIso (looseId a) :=
    CellIso.ext_hom (leftUnitor_looseId_eq_rightUnitor_looseId a)
  exact congrArg CellIso.inv h

end PseudoDoubleCategory

end Lawful

end TauCeti
