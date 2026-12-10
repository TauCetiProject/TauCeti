/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Restriction.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Opposite.Basic

/-!
# Restrictions, extensions, and cartesian cells under tight and loose opposites

In a pseudo double category `D`, passing to the tight opposite `Dᵒᵖ` or to the loose opposite
`LooseOp D` (`Dˡᵒᵖ`) transforms cartesian and opcartesian cells, restrictions and extensions,
and the fibration property of `PseudoDoubleCategory.srcTgt`:

* Under `Dᵒᵖ`, cartesian and opcartesian cells interchange (`isCartesianCell_tightOp_iff`,
  `isOpcartesianCell_tightOp_iff`), so restrictions in `Dᵒᵖ` are extensions in `D` and vice versa
  (`Restriction.tightOpEquivExtension`, `Extension.tightOpEquivRestriction`), and
  `srcTgt Dᵒᵖ` is a fibration iff `(srcTgt D).op` is a fibration
  (`isFibered_srcTgt_tightOp_iff_isFibered_srcTgt_op`).
* Under `LooseOp D`, cartesian and opcartesian cells are preserved (`isCartesianCell_looseOp_iff`,
  `isOpcartesianCell_looseOp_iff`), restrictions and extensions correspond across swapped frames
  (`Restriction.looseOpEquiv`, `Extension.looseOpEquiv`), and `srcTgt (LooseOp D)` is a fibration
  iff `srcTgt D` is a fibration (`isFibered_srcTgt_looseOp_iff`).

## Main declarations

* `TauCeti.isCartesianCell_tightOp_iff`, `TauCeti.isOpcartesianCell_tightOp_iff`,
  `TauCeti.isCartesianCell_looseOp_iff`, and `TauCeti.isOpcartesianCell_looseOp_iff`.
* `TauCeti.Restriction.tightOpEquivExtension`, `TauCeti.Extension.tightOpEquivRestriction`,
  `TauCeti.Restriction.looseOpEquiv`, and `TauCeti.Extension.looseOpEquiv`.
* `TauCeti.isFibered_srcTgt_tightOp_iff_isFibered_srcTgt_op` and
  `TauCeti.isFibered_srcTgt_looseOp_iff`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §4.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory Opposite PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

/-! ### Cartesian and opcartesian cells under opposites -/

section Opposites

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategoryStruct.{u, v, w, x} D]

@[simp]
theorem isCartesianCell_tightOp_iff {a b c d : Dᵒᵖ} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) :
    IsCartesianCell α ↔ IsOpcartesianCell α.unop := by
  constructor
  · intro h
    refine IsOpcartesianCell.mk' α.unop fun {c' d' p h' k'} θ => ?_
    obtain ⟨φ, hφ, huniq⟩ := IsCartesianCell.universal_property (α := α) (TightOp.Cell.op θ)
      (f' := (h'.op ≫ f : op c' ⟶ c)) (g' := (k'.op ≫ g : op d' ⟶ d))
      (h := h'.op) (k := k'.op) (p := TightOp.opLoose p) rfl rfl
    refine ⟨φ.unop, congrArg TightOp.Cell.unop hφ, fun ψ hψ => ?_⟩
    exact congrArg TightOp.Cell.unop (huniq (TightOp.Cell.op ψ) (TightOp.cell_ext hψ))
  · intro h
    refine IsCartesianCell.mk' α fun {a' b' p h' k'} θ => ?_
    obtain ⟨φ, hφ, huniq⟩ := IsOpcartesianCell.universal_property (α := α.unop) θ.unop
      (f' := (h' ≫ f).unop) (g' := (k' ≫ g).unop) (h := h'.unop) (k := k'.unop) (p := p.unop)
      rfl rfl
    refine ⟨TightOp.Cell.op φ, TightOp.cell_ext hφ, fun ψ hψ => ?_⟩
    exact TightOp.cell_ext (huniq ψ.unop (congrArg TightOp.Cell.unop hψ))

@[simp]
theorem isOpcartesianCell_tightOp_iff {a b c d : Dᵒᵖ} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) :
    IsOpcartesianCell α ↔ IsCartesianCell α.unop := by
  constructor
  · intro h
    refine IsCartesianCell.mk' α.unop fun {a' b' p h' k'} θ => ?_
    obtain ⟨φ, hφ, huniq⟩ := IsOpcartesianCell.universal_property (α := α) (TightOp.Cell.op θ)
      (f' := (f ≫ h'.op : a ⟶ op a')) (g' := (g ≫ k'.op : b ⟶ op b'))
      (h := h'.op) (k := k'.op) (p := TightOp.opLoose p) rfl rfl
    refine ⟨φ.unop, congrArg TightOp.Cell.unop hφ, fun ψ hψ => ?_⟩
    exact congrArg TightOp.Cell.unop (huniq (TightOp.Cell.op ψ) (TightOp.cell_ext hψ))
  · intro h
    refine IsOpcartesianCell.mk' α fun {c' d' p h' k'} θ => ?_
    obtain ⟨φ, hφ, huniq⟩ := IsCartesianCell.universal_property (α := α.unop) θ.unop
      (f' := (f ≫ h').unop) (g' := (g ≫ k').unop) (h := h'.unop) (k := k'.unop) (p := p.unop)
      rfl rfl
    refine ⟨TightOp.Cell.op φ, TightOp.cell_ext hφ, fun ψ hψ => ?_⟩
    exact TightOp.cell_ext (huniq ψ.unop (congrArg TightOp.Cell.unop hψ))

/-- A restriction in `Dᵒᵖ` along `(f.op, g.op)` is equivalently an extension in `D` along
`(f, g)`. Exposed so consumers can compute `loose`, `cell`, and factorizations. -/
@[expose]
def Restriction.tightOpEquivExtension {a b c d : D} (f : a ⟶ c) (m : Loose a b) (g : b ⟶ d) :
    Restriction f.op (TightOp.opLoose m) g.op ≃ Extension f m g where
  toFun R :=
    { loose := R.loose.unop
      cell := R.cell.unop
      desc θ hf hg := (R.lift (TightOp.Cell.op θ) (congrArg Quiver.Hom.op hf)
        (congrArg Quiver.Hom.op hg)).unop
      vcomp_desc θ hf hg := congrArg TightOp.Cell.unop
        (R.lift_vcomp (TightOp.Cell.op θ) (congrArg Quiver.Hom.op hf) (congrArg Quiver.Hom.op hg))
      desc_unique θ hf hg φ hφ := congrArg TightOp.Cell.unop
        (R.lift_unique (TightOp.Cell.op θ) (congrArg Quiver.Hom.op hf)
          (congrArg Quiver.Hom.op hg) (TightOp.Cell.op φ) (TightOp.cell_ext hφ)) }
  invFun E :=
    { loose := TightOp.opLoose E.loose
      cell := TightOp.Cell.op E.cell
      lift θ hf hg := TightOp.Cell.op (E.desc θ.unop (congrArg Quiver.Hom.unop hf)
        (congrArg Quiver.Hom.unop hg))
      lift_vcomp θ hf hg := TightOp.cell_ext
        (E.vcomp_desc θ.unop (congrArg Quiver.Hom.unop hf) (congrArg Quiver.Hom.unop hg))
      lift_unique θ hf hg φ hφ := TightOp.cell_ext
        (E.desc_unique θ.unop (congrArg Quiver.Hom.unop hf) (congrArg Quiver.Hom.unop hg)
          φ.unop (congrArg TightOp.Cell.unop hφ)) }
  left_inv _ := Restriction.ext rfl HEq.rfl
  right_inv _ := Extension.ext rfl HEq.rfl

@[simp]
theorem Restriction.tightOpEquivExtension_loose {a b c d : D} {f : a ⟶ c} {m : Loose a b}
    {g : b ⟶ d} (R : Restriction f.op (TightOp.opLoose m) g.op) :
    (Restriction.tightOpEquivExtension f m g R).loose = R.loose.unop := (rfl)

@[simp]
theorem Restriction.tightOpEquivExtension_cell {a b c d : D} {f : a ⟶ c} {m : Loose a b}
    {g : b ⟶ d} (R : Restriction f.op (TightOp.opLoose m) g.op) :
    (Restriction.tightOpEquivExtension f m g R).cell = R.cell.unop := (rfl)

@[simp]
theorem Restriction.tightOpEquivExtension_desc {a b c d c' d' : D} {f : a ⟶ c} {m : Loose a b}
    {g : b ⟶ d} (R : Restriction f.op (TightOp.opLoose m) g.op)
    {p : Loose c' d'} {h : c ⟶ c'} {k : d ⟶ d'} {f' : a ⟶ c'} {g' : b ⟶ d'}
    (θ : Cell m p f' g') (hf : f ≫ h = f') (hg : g ≫ k = g') :
    (Restriction.tightOpEquivExtension f m g R).desc θ hf hg =
      (R.lift (TightOp.Cell.op θ) (congrArg Quiver.Hom.op hf)
        (congrArg Quiver.Hom.op hg)).unop := (rfl)

@[simp]
theorem Restriction.tightOpEquivExtension_symm_loose {a b c d : D} {f : a ⟶ c} {m : Loose a b}
    {g : b ⟶ d} (E : Extension f m g) :
    ((Restriction.tightOpEquivExtension f m g).symm E).loose = TightOp.opLoose E.loose := (rfl)

@[simp]
theorem Restriction.tightOpEquivExtension_symm_cell {a b c d : D} {f : a ⟶ c} {m : Loose a b}
    {g : b ⟶ d} (E : Extension f m g) :
    ((Restriction.tightOpEquivExtension f m g).symm E).cell = TightOp.Cell.op E.cell := (rfl)

@[simp]
theorem Restriction.tightOpEquivExtension_symm_lift {a b c d : D} {a' b' : Dᵒᵖ}
    {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d} (E : Extension f m g)
    {p : Loose a' b'} {h : a' ⟶ op c} {k : b' ⟶ op d} {f' : a' ⟶ op a} {g' : b' ⟶ op b}
    (θ : Cell p (TightOp.opLoose m) f' g') (hf : h ≫ f.op = f') (hg : k ≫ g.op = g') :
    ((Restriction.tightOpEquivExtension f m g).symm E).lift θ hf hg =
      TightOp.Cell.op (E.desc θ.unop (congrArg Quiver.Hom.unop hf)
        (congrArg Quiver.Hom.unop hg)) := (rfl)

/-- An extension in `Dᵒᵖ` along `(f.op, g.op)` is equivalently a restriction in `D` along
`(f, g)`. Exposed so consumers can compute `loose`, `cell`, and factorizations. -/
@[expose]
def Extension.tightOpEquivRestriction {a b c d : D} (f : a ⟶ c) (n : Loose c d) (g : b ⟶ d) :
    Extension f.op (TightOp.opLoose n) g.op ≃ Restriction f n g where
  toFun E :=
    { loose := E.loose.unop
      cell := E.cell.unop
      lift θ hf hg := (E.desc (TightOp.Cell.op θ) (congrArg Quiver.Hom.op hf)
        (congrArg Quiver.Hom.op hg)).unop
      lift_vcomp θ hf hg := congrArg TightOp.Cell.unop
        (E.vcomp_desc (TightOp.Cell.op θ) (congrArg Quiver.Hom.op hf) (congrArg Quiver.Hom.op hg))
      lift_unique θ hf hg φ hφ := congrArg TightOp.Cell.unop
        (E.desc_unique (TightOp.Cell.op θ) (congrArg Quiver.Hom.op hf)
          (congrArg Quiver.Hom.op hg) (TightOp.Cell.op φ) (TightOp.cell_ext hφ)) }
  invFun R :=
    { loose := TightOp.opLoose R.loose
      cell := TightOp.Cell.op R.cell
      desc θ hf hg := TightOp.Cell.op (R.lift θ.unop (congrArg Quiver.Hom.unop hf)
        (congrArg Quiver.Hom.unop hg))
      vcomp_desc θ hf hg := TightOp.cell_ext
        (R.lift_vcomp θ.unop (congrArg Quiver.Hom.unop hf) (congrArg Quiver.Hom.unop hg))
      desc_unique θ hf hg φ hφ := TightOp.cell_ext
        (R.lift_unique θ.unop (congrArg Quiver.Hom.unop hf) (congrArg Quiver.Hom.unop hg)
          φ.unop (congrArg TightOp.Cell.unop hφ)) }
  left_inv _ := Extension.ext rfl HEq.rfl
  right_inv _ := Restriction.ext rfl HEq.rfl

@[simp]
theorem Extension.tightOpEquivRestriction_loose {a b c d : D} {f : a ⟶ c} {n : Loose c d}
    {g : b ⟶ d} (E : Extension f.op (TightOp.opLoose n) g.op) :
    (Extension.tightOpEquivRestriction f n g E).loose = E.loose.unop := (rfl)

@[simp]
theorem Extension.tightOpEquivRestriction_cell {a b c d : D} {f : a ⟶ c} {n : Loose c d}
    {g : b ⟶ d} (E : Extension f.op (TightOp.opLoose n) g.op) :
    (Extension.tightOpEquivRestriction f n g E).cell = E.cell.unop := (rfl)

@[simp]
theorem Extension.tightOpEquivRestriction_lift {a b c d a' b' : D} {f : a ⟶ c} {n : Loose c d}
    {g : b ⟶ d} (E : Extension f.op (TightOp.opLoose n) g.op)
    {p : Loose a' b'} {h : a' ⟶ a} {k : b' ⟶ b} {f' : a' ⟶ c} {g' : b' ⟶ d}
    (θ : Cell p n f' g') (hf : h ≫ f = f') (hg : k ≫ g = g') :
    (Extension.tightOpEquivRestriction f n g E).lift θ hf hg =
      (E.desc (TightOp.Cell.op θ) (congrArg Quiver.Hom.op hf)
        (congrArg Quiver.Hom.op hg)).unop := (rfl)

@[simp]
theorem Extension.tightOpEquivRestriction_symm_loose {a b c d : D} {f : a ⟶ c} {n : Loose c d}
    {g : b ⟶ d} (R : Restriction f n g) :
    ((Extension.tightOpEquivRestriction f n g).symm R).loose = TightOp.opLoose R.loose := (rfl)

@[simp]
theorem Extension.tightOpEquivRestriction_symm_cell {a b c d : D} {f : a ⟶ c} {n : Loose c d}
    {g : b ⟶ d} (R : Restriction f n g) :
    ((Extension.tightOpEquivRestriction f n g).symm R).cell = TightOp.Cell.op R.cell := (rfl)

@[simp]
theorem Extension.tightOpEquivRestriction_symm_desc {a b c d : D} {c' d' : Dᵒᵖ}
    {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d} (R : Restriction f n g)
    {p : Loose c' d'} {h : op a ⟶ c'} {k : op b ⟶ d'} {f' : op c ⟶ c'} {g' : op d ⟶ d'}
    (θ : Cell (TightOp.opLoose n) p f' g') (hf : f.op ≫ h = f') (hg : g.op ≫ k = g') :
    ((Extension.tightOpEquivRestriction f n g).symm R).desc θ hf hg =
      TightOp.Cell.op (R.lift θ.unop (congrArg Quiver.Hom.unop hf)
        (congrArg Quiver.Hom.unop hg)) := (rfl)

@[simp]
theorem isCartesianCell_looseOp_iff {a b c d : LooseOp D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) :
    IsCartesianCell α ↔ IsCartesianCell α.unlop := by
  constructor
  · intro h
    refine IsCartesianCell.mk' α.unlop fun {a' b' p h' k'} θ => ?_
    obtain ⟨φ, hφ, huniq⟩ := IsCartesianCell.universal_property (α := α) (LooseOp.Cell.lop θ)
      (f' := (LooseOp.lopHom k' ≫ f : LooseOp.lop b' ⟶ c))
      (g' := (LooseOp.lopHom h' ≫ g : LooseOp.lop a' ⟶ d))
      (h := LooseOp.lopHom k') (k := LooseOp.lopHom h') (p := LooseOp.lopLoose p) rfl rfl
    refine ⟨φ.unlop, congrArg LooseOp.Cell.unlop hφ, fun ψ hψ => ?_⟩
    exact congrArg LooseOp.Cell.unlop (huniq (LooseOp.Cell.lop ψ) (LooseOp.cell_ext hψ))
  · intro h
    refine IsCartesianCell.mk' α fun {a' b' p h' k'} θ => ?_
    obtain ⟨φ, hφ, huniq⟩ := IsCartesianCell.universal_property (α := α.unlop) θ.unlop
      (f' := (k' ≫ g).hom) (g' := (h' ≫ f).hom) (h := k'.hom) (k := h'.hom) (p := p.unlop)
      rfl rfl
    refine ⟨LooseOp.Cell.lop φ, LooseOp.cell_ext hφ, fun ψ hψ => ?_⟩
    exact LooseOp.cell_ext (huniq ψ.unlop (congrArg LooseOp.Cell.unlop hψ))

@[simp]
theorem isOpcartesianCell_looseOp_iff {a b c d : LooseOp D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) :
    IsOpcartesianCell α ↔ IsOpcartesianCell α.unlop := by
  constructor
  · intro h
    refine IsOpcartesianCell.mk' α.unlop fun {c' d' p h' k'} θ => ?_
    obtain ⟨φ, hφ, huniq⟩ := IsOpcartesianCell.universal_property (α := α) (LooseOp.Cell.lop θ)
      (f' := (f ≫ LooseOp.lopHom k' : a ⟶ LooseOp.lop d'))
      (g' := (g ≫ LooseOp.lopHom h' : b ⟶ LooseOp.lop c'))
      (h := LooseOp.lopHom k') (k := LooseOp.lopHom h') (p := LooseOp.lopLoose p) rfl rfl
    refine ⟨φ.unlop, congrArg LooseOp.Cell.unlop hφ, fun ψ hψ => ?_⟩
    exact congrArg LooseOp.Cell.unlop (huniq (LooseOp.Cell.lop ψ) (LooseOp.cell_ext hψ))
  · intro h
    refine IsOpcartesianCell.mk' α fun {c' d' p h' k'} θ => ?_
    obtain ⟨φ, hφ, huniq⟩ := IsOpcartesianCell.universal_property (α := α.unlop) θ.unlop
      (f' := (g ≫ k').hom) (g' := (f ≫ h').hom) (h := k'.hom) (k := h'.hom) (p := p.unlop)
      rfl rfl
    refine ⟨LooseOp.Cell.lop φ, LooseOp.cell_ext hφ, fun ψ hψ => ?_⟩
    exact LooseOp.cell_ext (huniq ψ.unlop (congrArg LooseOp.Cell.unlop hψ))

/-- A restriction in `LooseOp D` along `(lopHom g, lopHom f)` is equivalently a restriction in
`D` along `(f, g)`. Exposed so consumers can compute `loose`, `cell`, and factorizations. -/
@[expose]
def Restriction.looseOpEquiv {a b c d : D} (f : a ⟶ c) (n : Loose c d) (g : b ⟶ d) :
    Restriction (LooseOp.lopHom g) (LooseOp.lopLoose n) (LooseOp.lopHom f) ≃
      Restriction f n g where
  toFun R :=
    { loose := R.loose.unlop
      cell := R.cell.unlop
      lift θ hf hg := (R.lift (LooseOp.Cell.lop θ) (congrArg LooseOp.lopHom hg)
        (congrArg LooseOp.lopHom hf)).unlop
      lift_vcomp θ hf hg := congrArg LooseOp.Cell.unlop
        (R.lift_vcomp (LooseOp.Cell.lop θ) (congrArg LooseOp.lopHom hg)
          (congrArg LooseOp.lopHom hf))
      lift_unique θ hf hg φ hφ := congrArg LooseOp.Cell.unlop
        (R.lift_unique (LooseOp.Cell.lop θ) (congrArg LooseOp.lopHom hg)
          (congrArg LooseOp.lopHom hf) (LooseOp.Cell.lop φ) (LooseOp.cell_ext hφ)) }
  invFun R :=
    { loose := LooseOp.lopLoose R.loose
      cell := LooseOp.Cell.lop R.cell
      lift θ hf hg := LooseOp.Cell.lop (R.lift θ.unlop (congrArg InducedCategory.Hom.hom hg)
        (congrArg InducedCategory.Hom.hom hf))
      lift_vcomp θ hf hg := LooseOp.cell_ext
        (R.lift_vcomp θ.unlop (congrArg InducedCategory.Hom.hom hg)
          (congrArg InducedCategory.Hom.hom hf))
      lift_unique θ hf hg φ hφ := LooseOp.cell_ext
        (R.lift_unique θ.unlop (congrArg InducedCategory.Hom.hom hg)
          (congrArg InducedCategory.Hom.hom hf) φ.unlop (congrArg LooseOp.Cell.unlop hφ)) }
  left_inv _ := Restriction.ext rfl HEq.rfl
  right_inv _ := Restriction.ext rfl HEq.rfl

@[simp]
theorem Restriction.looseOpEquiv_loose {a b c d : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d}
    (R : Restriction (LooseOp.lopHom g) (LooseOp.lopLoose n) (LooseOp.lopHom f)) :
    (Restriction.looseOpEquiv f n g R).loose = R.loose.unlop := (rfl)

@[simp]
theorem Restriction.looseOpEquiv_cell {a b c d : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d}
    (R : Restriction (LooseOp.lopHom g) (LooseOp.lopLoose n) (LooseOp.lopHom f)) :
    (Restriction.looseOpEquiv f n g R).cell = R.cell.unlop := (rfl)

@[simp]
theorem Restriction.looseOpEquiv_lift {a b c d a' b' : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d}
    (R : Restriction (LooseOp.lopHom g) (LooseOp.lopLoose n) (LooseOp.lopHom f))
    {p : Loose a' b'} {h : a' ⟶ a} {k : b' ⟶ b} {f' : a' ⟶ c} {g' : b' ⟶ d}
    (θ : Cell p n f' g') (hf : h ≫ f = f') (hg : k ≫ g = g') :
    (Restriction.looseOpEquiv f n g R).lift θ hf hg =
      (R.lift (LooseOp.Cell.lop θ) (congrArg LooseOp.lopHom hg)
        (congrArg LooseOp.lopHom hf)).unlop := (rfl)

@[simp]
theorem Restriction.looseOpEquiv_symm_loose {a b c d : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d}
    (R : Restriction f n g) :
    ((Restriction.looseOpEquiv f n g).symm R).loose = LooseOp.lopLoose R.loose := (rfl)

@[simp]
theorem Restriction.looseOpEquiv_symm_cell {a b c d : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d}
    (R : Restriction f n g) :
    ((Restriction.looseOpEquiv f n g).symm R).cell = LooseOp.Cell.lop R.cell := (rfl)

@[simp]
theorem Restriction.looseOpEquiv_symm_lift {a b c d : D} {a' b' : LooseOp D}
    {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d} (R : Restriction f n g)
    {p : Loose a' b'} {h : a' ⟶ LooseOp.lop b} {k : b' ⟶ LooseOp.lop a}
    {f' : a' ⟶ LooseOp.lop d} {g' : b' ⟶ LooseOp.lop c}
    (θ : Cell p (LooseOp.lopLoose n) f' g')
    (hf : h ≫ LooseOp.lopHom g = f') (hg : k ≫ LooseOp.lopHom f = g') :
    ((Restriction.looseOpEquiv f n g).symm R).lift θ hf hg =
      LooseOp.Cell.lop (R.lift θ.unlop (congrArg InducedCategory.Hom.hom hg)
        (congrArg InducedCategory.Hom.hom hf)) := (rfl)

/-- An extension in `LooseOp D` along `(lopHom g, lopHom f)` is equivalently an extension in `D`
along `(f, g)`. Exposed so consumers can compute `loose`, `cell`, and factorizations. -/
@[expose]
def Extension.looseOpEquiv {a b c d : D} (f : a ⟶ c) (m : Loose a b) (g : b ⟶ d) :
    Extension (LooseOp.lopHom g) (LooseOp.lopLoose m) (LooseOp.lopHom f) ≃
      Extension f m g where
  toFun E :=
    { loose := E.loose.unlop
      cell := E.cell.unlop
      desc θ hf hg := (E.desc (LooseOp.Cell.lop θ) (congrArg LooseOp.lopHom hg)
        (congrArg LooseOp.lopHom hf)).unlop
      vcomp_desc θ hf hg := congrArg LooseOp.Cell.unlop
        (E.vcomp_desc (LooseOp.Cell.lop θ) (congrArg LooseOp.lopHom hg)
          (congrArg LooseOp.lopHom hf))
      desc_unique θ hf hg φ hφ := congrArg LooseOp.Cell.unlop
        (E.desc_unique (LooseOp.Cell.lop θ) (congrArg LooseOp.lopHom hg)
          (congrArg LooseOp.lopHom hf) (LooseOp.Cell.lop φ) (LooseOp.cell_ext hφ)) }
  invFun E :=
    { loose := LooseOp.lopLoose E.loose
      cell := LooseOp.Cell.lop E.cell
      desc θ hf hg := LooseOp.Cell.lop (E.desc θ.unlop (congrArg InducedCategory.Hom.hom hg)
        (congrArg InducedCategory.Hom.hom hf))
      vcomp_desc θ hf hg := LooseOp.cell_ext
        (E.vcomp_desc θ.unlop (congrArg InducedCategory.Hom.hom hg)
          (congrArg InducedCategory.Hom.hom hf))
      desc_unique θ hf hg φ hφ := LooseOp.cell_ext
        (E.desc_unique θ.unlop (congrArg InducedCategory.Hom.hom hg)
          (congrArg InducedCategory.Hom.hom hf) φ.unlop (congrArg LooseOp.Cell.unlop hφ)) }
  left_inv _ := Extension.ext rfl HEq.rfl
  right_inv _ := Extension.ext rfl HEq.rfl

@[simp]
theorem Extension.looseOpEquiv_loose {a b c d : D} {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d}
    (E : Extension (LooseOp.lopHom g) (LooseOp.lopLoose m) (LooseOp.lopHom f)) :
    (Extension.looseOpEquiv f m g E).loose = E.loose.unlop := (rfl)

@[simp]
theorem Extension.looseOpEquiv_cell {a b c d : D} {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d}
    (E : Extension (LooseOp.lopHom g) (LooseOp.lopLoose m) (LooseOp.lopHom f)) :
    (Extension.looseOpEquiv f m g E).cell = E.cell.unlop := (rfl)

@[simp]
theorem Extension.looseOpEquiv_desc {a b c d c' d' : D} {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d}
    (E : Extension (LooseOp.lopHom g) (LooseOp.lopLoose m) (LooseOp.lopHom f))
    {p : Loose c' d'} {h : c ⟶ c'} {k : d ⟶ d'} {f' : a ⟶ c'} {g' : b ⟶ d'}
    (θ : Cell m p f' g') (hf : f ≫ h = f') (hg : g ≫ k = g') :
    (Extension.looseOpEquiv f m g E).desc θ hf hg =
      (E.desc (LooseOp.Cell.lop θ) (congrArg LooseOp.lopHom hg)
        (congrArg LooseOp.lopHom hf)).unlop := (rfl)

@[simp]
theorem Extension.looseOpEquiv_symm_loose {a b c d : D} {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d}
    (E : Extension f m g) :
    ((Extension.looseOpEquiv f m g).symm E).loose = LooseOp.lopLoose E.loose := (rfl)

@[simp]
theorem Extension.looseOpEquiv_symm_cell {a b c d : D} {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d}
    (E : Extension f m g) :
    ((Extension.looseOpEquiv f m g).symm E).cell = LooseOp.Cell.lop E.cell := (rfl)

@[simp]
theorem Extension.looseOpEquiv_symm_desc {a b c d : D} {c' d' : LooseOp D}
    {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d} (E : Extension f m g)
    {p : Loose c' d'} {h : LooseOp.lop d ⟶ c'} {k : LooseOp.lop c ⟶ d'}
    {f' : LooseOp.lop b ⟶ c'} {g' : LooseOp.lop a ⟶ d'}
    (θ : Cell (LooseOp.lopLoose m) p f' g')
    (hf : LooseOp.lopHom g ≫ h = f') (hg : LooseOp.lopHom f ≫ k = g') :
    ((Extension.looseOpEquiv f m g).symm E).desc θ hf hg =
      LooseOp.Cell.lop (E.desc θ.unlop (congrArg InducedCategory.Hom.hom hg)
        (congrArg InducedCategory.Hom.hom hf)) := (rfl)

end Opposites

section OppositesLawful

variable (D : Type u) [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- `srcTgt Dᵒᵖ` is a fibration iff `(srcTgt D).op` is a fibration. -/
theorem isFibered_srcTgt_tightOp_iff_isFibered_srcTgt_op :
    (PseudoDoubleCategory.srcTgt.{u, v, w, x} Dᵒᵖ).IsFibered ↔
      (PseudoDoubleCategory.srcTgt.{u, v, w, x} D).op.IsFibered := by
  rw [isFibered_srcTgt_iff_nonempty_restriction, isFibered_srcTgt_op_iff_nonempty_extension]
  constructor
  · intro h a b c d f m g
    exact ⟨Restriction.tightOpEquivExtension f m g (h f.op (TightOp.opLoose m) g.op).some⟩
  · intro h a b c d f n g
    exact ⟨(Restriction.tightOpEquivExtension f.unop n.unop g.unop).symm
      (h f.unop n.unop g.unop).some⟩

/-- `srcTgt (LooseOp D)` is a fibration iff `srcTgt D` is a fibration. -/
theorem isFibered_srcTgt_looseOp_iff :
    (PseudoDoubleCategory.srcTgt.{u, v, w, x} (LooseOp D)).IsFibered ↔
      (PseudoDoubleCategory.srcTgt.{u, v, w, x} D).IsFibered := by
  rw [isFibered_srcTgt_iff_nonempty_restriction, isFibered_srcTgt_iff_nonempty_restriction]
  constructor
  · intro h a b c d f n g
    exact ⟨Restriction.looseOpEquiv f n g
      (h (LooseOp.lopHom g) (LooseOp.lopLoose n) (LooseOp.lopHom f)).some⟩
  · intro h a b c d f n g
    exact ⟨((Restriction.looseOpEquiv g.hom n.unlop f.hom).symm
      (h g.hom n.unlop f.hom).some).cast (LooseOp.lopHom_hom f) (LooseOp.lopHom_hom g)⟩

end OppositesLawful

end TauCeti
