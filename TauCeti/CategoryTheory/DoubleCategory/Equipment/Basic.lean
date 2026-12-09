/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Opposite
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Restriction
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Equipments and their fibration characterizations

A pseudo double category `D` is an *equipment* (`TauCeti.IsEquipment D`) when every tight arrow
admits a companion and a conjoint. By Shulman's characterization theorem, the following three
conditions are equivalent:

1. `PseudoDoubleCategory.srcTgt D : LooseArrow D ⥤ D × D` is a fibration (`Functor.IsFibered`);
2. `PseudoDoubleCategory.srcTgt D` is an opfibration (`(srcTgt D).op.IsFibered`);
3. every tight arrow in `D` has both a companion and a conjoint (`IsEquipment D`).

In an equipment, a companion `f_!` of `f : a ⟶ c` and a conjoint `g^*` of `g : b ⟶ d` yield a
cartesian restriction `(f_! ⊙ n) ⊙ g^*` of `n : Loose c d`, and a conjoint `f^*` and companion
`g_!` yield an opcartesian extension `(f^* ⊙ m) ⊙ g_!` of `m : Loose a b`. Conversely,
restrictions and extensions of loose identities along `(f, 𝟙)` and `(𝟙, f)` recover companions
and conjoints, and passing to the tight opposite `Dᵒᵖ` dualizes condition (1) to condition (2).

## Main declarations

* `TauCeti.Restriction.tightOpEquivExtension`, `TauCeti.Extension.tightOpEquivRestriction`,
  `TauCeti.Restriction.looseOpEquiv`, and `TauCeti.Extension.looseOpEquiv`: duality equivalences
  for restrictions and extensions under tight and loose opposites.
* `TauCeti.Restriction.ofCompanionConjoint` and `TauCeti.Extension.ofConjointCompanion`: explicit
  restriction and extension formulas `(f_! ⊙ n) ⊙ g^*` and `(f^* ⊙ m) ⊙ g_!`, packaged in
  `TauCeti.exists_restriction_of_companion_of_conjoint` and
  `TauCeti.exists_extension_of_conjoint_of_companion`.
* `TauCeti.Companion.ofRestriction`, `TauCeti.Conjoint.ofRestriction`,
  `TauCeti.Companion.ofExtension`, and `TauCeti.Conjoint.ofExtension`: extraction of companions
  and conjoints from restrictions and extensions of loose identities.
* `TauCeti.IsEquipment`: the equipment typeclass (`HasCompanions D` and `HasConjoints D`).
* `TauCeti.isEquipment_iff_isFibered_srcTgt`, `TauCeti.isEquipment_iff_isFibered_srcTgt_op`, and
  `TauCeti.isFibered_srcTgt_iff_isFibered_srcTgt_op`: Shulman's characterization of equipments.
* `TauCeti.IsEquipment.restrict`, `TauCeti.IsEquipment.extend`, and the canonical globular
  isomorphisms comparing chosen companions and conjoints with restrictions and extensions of loose
  identities.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Theorem 4.1, Definition 4.8, and equations (4.9)–(4.12) (Definition 4.2 and equations
  (10)–(13) in the published version).
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory Opposite PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct CategoryTheory.Bicategory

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
theorem Restriction.tightOpEquivExtension_symm_loose {a b c d : D} {f : a ⟶ c} {m : Loose a b}
    {g : b ⟶ d} (E : Extension f m g) :
    ((Restriction.tightOpEquivExtension f m g).symm E).loose = TightOp.opLoose E.loose := (rfl)

@[simp]
theorem Restriction.tightOpEquivExtension_symm_cell {a b c d : D} {f : a ⟶ c} {m : Loose a b}
    {g : b ⟶ d} (E : Extension f m g) :
    ((Restriction.tightOpEquivExtension f m g).symm E).cell = TightOp.Cell.op E.cell := (rfl)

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
theorem Extension.tightOpEquivRestriction_symm_loose {a b c d : D} {f : a ⟶ c} {n : Loose c d}
    {g : b ⟶ d} (R : Restriction f n g) :
    ((Extension.tightOpEquivRestriction f n g).symm R).loose = TightOp.opLoose R.loose := (rfl)

@[simp]
theorem Extension.tightOpEquivRestriction_symm_cell {a b c d : D} {f : a ⟶ c} {n : Loose c d}
    {g : b ⟶ d} (R : Restriction f n g) :
    ((Extension.tightOpEquivRestriction f n g).symm R).cell = TightOp.Cell.op R.cell := (rfl)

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
theorem Restriction.looseOpEquiv_symm_loose {a b c d : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d}
    (R : Restriction f n g) :
    ((Restriction.looseOpEquiv f n g).symm R).loose = LooseOp.lopLoose R.loose := (rfl)

@[simp]
theorem Restriction.looseOpEquiv_symm_cell {a b c d : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d}
    (R : Restriction f n g) :
    ((Restriction.looseOpEquiv f n g).symm R).cell = LooseOp.Cell.lop R.cell := (rfl)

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
theorem Extension.looseOpEquiv_symm_loose {a b c d : D} {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d}
    (E : Extension f m g) :
    ((Extension.looseOpEquiv f m g).symm E).loose = LooseOp.lopLoose E.loose := (rfl)

@[simp]
theorem Extension.looseOpEquiv_symm_cell {a b c d : D} {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d}
    (E : Extension f m g) :
    ((Extension.looseOpEquiv f m g).symm E).cell = LooseOp.Cell.lop E.cell := (rfl)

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

/-! ### Restrictions and extensions from companions and conjoints -/

section CompanionConjointFormulas

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

private theorem Restriction.ofCompanionLeft_globular_aux {a c d : D} {f : a ⟶ c}
    (F : Companion f) (n : Loose c d) :
    vcomp (leftUnitorInv (F.loose ⊙ n))
        (hcomp F.unit (vcomp (hcomp F.counit (cellId n)) (leftUnitor n)
          (Category.comp_id f) (Category.comp_id (𝟙 d))))
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)) =
      cellId (F.loose ⊙ n) := by
  nth_rw 1 [← PseudoDoubleCategory.vcomp_id F.unit]
  rw [PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.comp_id _)
      (hh := Category.id_comp _),
    ← PseudoDoubleCategory.vcomp_assoc (leftUnitorInv (F.loose ⊙ n))
      (hcomp F.unit (hcomp F.counit (cellId n))) (hcomp (cellId F.loose) (leftUnitor n))
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)]
  have h : hcomp F.unit (hcomp F.counit (cellId n)) =
      vcomp (vcomp (associatorInv (looseId a) F.loose n)
          (hcomp (hcomp F.unit F.counit) (cellId n))
          (Category.id_comp _) (Category.id_comp _))
        (associator F.loose (looseId c) n) (Category.id_comp _) (Category.id_comp _) :=
    hcomp_hcomp_eq_associatorInv_vcomp _ _ _
  rw [h, F.hcomp_unit_counit]
  let a' : LooseBicat D := ⟨a⟩; let c' : LooseBicat D := ⟨c⟩; let d' : LooseBicat D := ⟨d⟩
  let f' : a' ⟶ c' := F.loose; let n' : c' ⟶ d' := n
  have hbicat : ((λ_ (f' ≫ n')).inv ≫
      (((α_ (𝟙 a') f' n').inv ≫ ((λ_ f').hom ≫ (ρ_ f').inv) ▷ n') ≫
        (α_ f' (𝟙 c') n').hom)) ≫ f' ◁ (λ_ n').hom = 𝟙 (f' ≫ n') := by bicategory
  simp only [LooseBicat.hom_comp_def, LooseBicat.hom_id_def,
    LooseBicat.leftUnitor_hom, LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_inv,
    LooseBicat.associator_hom, LooseBicat.associator_inv, LooseBicat.whiskerLeft_def,
    LooseBicat.whiskerRight_def, Globular.whiskerLeft_def, Globular.whiskerRight_def,
    a', c', d', f', n'] at hbicat
  exact hbicat

/-- A companion `F` of `f : a ⟶ c` gives a restriction of `n : Loose c d` along `(f, 𝟙 d)` with
underlying loose arrow `F.loose ⊙ n`. Exposed so `loose` and `cell` types reduce definitionally. -/
@[expose]
def Restriction.ofCompanionLeft {a c d : D} {f : a ⟶ c} (F : Companion f) (n : Loose c d) :
    Restriction f n (𝟙 d) where
  loose := F.loose ⊙ n
  cell := vcomp (hcomp F.counit (cellId n)) (leftUnitor n)
    (Category.comp_id f) (Category.comp_id (𝟙 d))
  lift {a' b' p h k f' g'} θ hf hg :=
    vcomp (leftUnitorInv p)
      (hcomp (vcomp (unitCell h) F.unit (Category.comp_id h) hf) θ)
      (Category.id_comp h) (by rw [Category.id_comp, ← hg, Category.comp_id])
  lift_vcomp {a' b' p h k f' g'} θ hf hg := by
    rw [← PseudoDoubleCategory.vcomp_assoc _ (hcomp F.counit (cellId n)) (leftUnitor n)
        (f₁₂ := f') (g₁₂ := g'),
      PseudoDoubleCategory.vcomp_assoc (leftUnitorInv p) _ (hcomp F.counit (cellId n))
        (f₂₃ := f') (g₂₃ := g'),
      ← PseudoDoubleCategory.interchange (hf := hf) (hg := Category.comp_id f')
        (hh := Category.comp_id g'),
      PseudoDoubleCategory.vcomp_assoc (unitCell h) F.unit F.counit (f₂₃ := f) (g₂₃ := f),
      F.unit_vcomp_counit, PseudoDoubleCategory.unitCell_comp h f hf, PseudoDoubleCategory.vcomp_id,
      PseudoDoubleCategory.leftUnitorInv_vcomp_hcomp_unitCell_vcomp_leftUnitor]
  lift_unique {a' b' p h k f' g'} θ hf hg φ hφ := by
    subst hφ
    rw [PseudoDoubleCategory.interchange (hf := Category.comp_id h) (hg := hf) (hh := hg),
      ← PseudoDoubleCategory.vcomp_assoc (leftUnitorInv p) (hcomp (unitCell h) φ) _
        (f₁₂ := h) (g₁₂ := k),
      ← PseudoDoubleCategory.leftUnitorInv_naturality φ,
      PseudoDoubleCategory.vcomp_assoc φ (leftUnitorInv (F.loose ⊙ n)) _
        (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 d),
      Restriction.ofCompanionLeft_globular_aux F n, PseudoDoubleCategory.vcomp_id]

@[simp]
theorem Restriction.ofCompanionLeft_loose {a c d : D} {f : a ⟶ c} (F : Companion f)
    (n : Loose c d) : (Restriction.ofCompanionLeft F n).loose = F.loose ⊙ n := (rfl)

@[simp]
theorem Restriction.ofCompanionLeft_cell {a c d : D} {f : a ⟶ c} (F : Companion f)
    (n : Loose c d) :
    (Restriction.ofCompanionLeft F n).cell =
      vcomp (hcomp F.counit (cellId n)) (leftUnitor n)
        (Category.comp_id f) (Category.comp_id (𝟙 d)) := (rfl)

/-- A conjoint `G` of `g : b ⟶ d` gives a restriction of `m : Loose a d` along `(𝟙 a, g)` with
underlying loose arrow `m ⊙ G.loose`. Exposed so `loose` and `cell` types reduce definitionally. -/
@[expose]
def Restriction.ofConjointRight {a b d : D} {g : b ⟶ d} (m : Loose a d) (G : Conjoint g) :
    Restriction (𝟙 a) m g :=
  Restriction.looseOpEquiv (𝟙 a) m g
    (Restriction.ofCompanionLeft ((Companion.looseOpEquivConjoint g).symm G) (LooseOp.lopLoose m))

@[simp]
theorem Restriction.ofConjointRight_loose {a b d : D} {g : b ⟶ d} (m : Loose a d) (G : Conjoint g) :
    (Restriction.ofConjointRight m G).loose = m ⊙ G.loose := (rfl)

@[simp]
theorem Restriction.ofConjointRight_cell {a b d : D} {g : b ⟶ d} (m : Loose a d) (G : Conjoint g) :
    (Restriction.ofConjointRight m G).cell =
      vcomp (hcomp (cellId m) G.counit) (rightUnitor m)
        (Category.comp_id (𝟙 a)) (Category.comp_id g) := (rfl)

/-- A companion `F` of `f : a ⟶ c` and a conjoint `G` of `g : b ⟶ d` give a restriction of
`n : Loose c d` along `(f, g)` with loose arrow `(F.loose ⊙ n) ⊙ G.loose`. Exposed so `loose`
and `cell` types reduce definitionally. -/
@[expose]
def Restriction.ofCompanionConjoint {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (n : Loose c d) (G : Conjoint g) : Restriction f n g :=
  (Restriction.ofCompanionLeft F n).comp
    (Restriction.ofConjointRight (F.loose ⊙ n) G)
    (Category.id_comp f) (Category.comp_id g)

@[simp]
theorem Restriction.ofCompanionConjoint_loose {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (n : Loose c d) (G : Conjoint g) :
    (Restriction.ofCompanionConjoint F n G).loose = (F.loose ⊙ n) ⊙ G.loose := (rfl)

/-- The cartesian cell of `Restriction.ofCompanionConjoint` expressed as the horizontal composite of
the two binding counits and `cellId n` followed by the two unitors. -/
theorem Restriction.ofCompanionConjoint_cell_eq {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (n : Loose c d) (G : Conjoint g) :
    (Restriction.ofCompanionConjoint F n G).cell =
      vcomp
        (vcomp (hcomp (hcomp F.counit (cellId n)) G.counit) (rightUnitor (looseId c ⊙ n))
          (Category.comp_id f) (Category.comp_id g))
        (leftUnitor n) (Category.comp_id f) (Category.comp_id g) := by
  have h :
      vcomp
          (vcomp (hcomp (cellId (F.loose ⊙ n)) G.counit) (rightUnitor (F.loose ⊙ n))
            (Category.comp_id (𝟙 a)) (Category.comp_id g))
          (vcomp (hcomp F.counit (cellId n)) (leftUnitor n)
            (Category.comp_id f) (Category.comp_id (𝟙 d)))
          (Category.id_comp f) (Category.comp_id g) =
        vcomp
          (vcomp (hcomp (hcomp F.counit (cellId n)) G.counit) (rightUnitor (looseId c ⊙ n))
            (Category.comp_id f) (Category.comp_id g))
          (leftUnitor n) (Category.comp_id f) (Category.comp_id g) := by
    rw [← PseudoDoubleCategory.vcomp_assoc _ (hcomp F.counit (cellId n)) (leftUnitor n)
        (f₁₂ := f) (g₁₂ := g),
      PseudoDoubleCategory.vcomp_assoc _ (rightUnitor (F.loose ⊙ n))
        (hcomp F.counit (cellId n)) (f₂₃ := f) (g₂₃ := 𝟙 d),
      ← PseudoDoubleCategory.rightUnitor_naturality (hcomp F.counit (cellId n)),
      ← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId (F.loose ⊙ n)) G.counit) _
        (rightUnitor (looseId c ⊙ n)) (f₁₂ := f) (g₁₂ := g),
      ← PseudoDoubleCategory.interchange (hf := Category.id_comp f)
        (hg := Category.id_comp (𝟙 d)) (hh := Category.comp_id g),
      PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.unitCell_id,
      PseudoDoubleCategory.vcomp_id]
  exact h

/-- A conjoint `F` of `f : a ⟶ c` and a companion `G` of `g : b ⟶ d` give an extension of
`m : Loose a b` along `(f, g)` with loose arrow `(F.loose ⊙ m) ⊙ G.loose`. Exposed so `loose`
and `cell` types reduce definitionally. -/
@[expose]
def Extension.ofConjointCompanion {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (m : Loose a b) (G : Companion g) : Extension f m g :=
  Restriction.tightOpEquivExtension f m g
    (Restriction.ofCompanionConjoint ((Companion.tightOpEquivConjoint f).symm F)
      (TightOp.opLoose m) ((Conjoint.tightOpEquivCompanion g).symm G))

@[simp]
theorem Extension.ofConjointCompanion_loose {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (m : Loose a b) (G : Companion g) :
    (Extension.ofConjointCompanion F m G).loose = (F.loose ⊙ m) ⊙ G.loose := (rfl)

/-- The opcartesian cell of `Extension.ofConjointCompanion` expressed as the two inverse unitors
followed by the horizontal composite of `F.unit`, `cellId m`, and `G.unit`. -/
theorem Extension.ofConjointCompanion_cell_eq {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (m : Loose a b) (G : Companion g) :
    (Extension.ofConjointCompanion F m G).cell =
      vcomp
        (vcomp (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m))
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
        (hcomp (hcomp F.unit (cellId m)) G.unit) (Category.id_comp f) (Category.id_comp g) := by
  have h := congrArg TightOp.Cell.unop
    (Restriction.ofCompanionConjoint_cell_eq ((Companion.tightOpEquivConjoint f).symm F)
      (TightOp.opLoose m) ((Conjoint.tightOpEquivCompanion g).symm G))
  simp only [TightOp.unop_vcomp, TightOp.unop_leftUnitor, TightOp.unop_rightUnitor,
    TightOp.unop_hcomp, TightOp.unop_cellId, unop_id, unop_op] at h
  rw [← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b)] at h
  exact h

/-- A companion of `f` and a conjoint of `g` give a restriction of `n` along `(f, g)` whose
loose arrow is `(F.loose ⊙ n) ⊙ G.loose`. -/
theorem exists_restriction_of_companion_of_conjoint {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Conjoint g) (n : Loose c d) :
    ∃ R : Restriction f n g, R.loose = (F.loose ⊙ n) ⊙ G.loose :=
  ⟨Restriction.ofCompanionConjoint F n G, rfl⟩

/-- A conjoint of `f` and a companion of `g` give an extension of `m` along `(f, g)` whose
loose arrow is `(F.loose ⊙ m) ⊙ G.loose`. -/
theorem exists_extension_of_conjoint_of_companion {a b c d : D} {f : a ⟶ c} {g : b ⟶ d}
    (F : Conjoint f) (G : Companion g) (m : Loose a b) :
    ∃ E : Extension f m g, E.loose = (F.loose ⊙ m) ⊙ G.loose :=
  ⟨Extension.ofConjointCompanion F m G, rfl⟩

/-- The counit cell of a companion is cartesian. -/
instance isCartesianCell_companion_counit {a b : D} {f : a ⟶ b} (F : Companion f) :
    IsCartesianCell F.counit := by
  have hcell : (Restriction.ofCompanionLeft F (looseId b)).cell =
      vcomp (rightUnitor F.loose) F.counit (Category.id_comp f) (Category.id_comp (𝟙 b)) := by
    rw [Restriction.ofCompanionLeft_cell, ← PseudoDoubleCategory.unitCell_id b,
      PseudoDoubleCategory.leftUnitor_looseId_eq_rightUnitor_looseId,
      PseudoDoubleCategory.rightUnitor_naturality F.counit]
  have hc : IsCartesianCell (Restriction.ofCompanionLeft F (looseId b)).cell := inferInstance
  dsimp only [Restriction.ofCompanionLeft] at hcell hc
  rw [hcell, IsCartesianCell.iso_vcomp_iff (rightUnitor F.loose) F.counit] at hc
  exact hc

/-- The counit cell of a conjoint is cartesian. -/
instance isCartesianCell_conjoint_counit {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    IsCartesianCell G.counit :=
  (isCartesianCell_looseOp_iff ((Companion.looseOpEquivConjoint f).symm G).counit).mp inferInstance

/-- The unit cell of a companion is opcartesian. -/
instance isOpcartesianCell_companion_unit {a b : D} {f : a ⟶ b} (F : Companion f) :
    IsOpcartesianCell F.unit :=
  (isCartesianCell_tightOp_iff ((Conjoint.tightOpEquivCompanion f).symm F).counit).mp inferInstance

/-- The unit cell of a conjoint is opcartesian. -/
instance isOpcartesianCell_conjoint_unit {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    IsOpcartesianCell G.unit :=
  (isCartesianCell_tightOp_iff ((Companion.tightOpEquivConjoint f).symm G).counit).mp inferInstance

/-- Package a companion `F` of `f : a ⟶ b` as a restriction of `looseId b` along `(f, 𝟙 b)`.
Exposed so `loose` and `cell` types reduce definitionally. -/
@[expose]
noncomputable def Restriction.ofCompanion {a b : D} {f : a ⟶ b} (F : Companion f) :
    Restriction f (looseId b) (𝟙 b) :=
  Restriction.ofIsCartesianCell F.counit

@[simp]
theorem Restriction.ofCompanion_loose {a b : D} {f : a ⟶ b} (F : Companion f) :
    (Restriction.ofCompanion F).loose = F.loose := (rfl)

@[simp]
theorem Restriction.ofCompanion_cell {a b : D} {f : a ⟶ b} (F : Companion f) :
    (Restriction.ofCompanion F).cell = F.counit := (rfl)

/-- Package a conjoint `G` of `f : a ⟶ b` as a restriction of `looseId b` along `(𝟙 b, f)`.
Exposed so `loose` and `cell` types reduce definitionally. -/
@[expose]
noncomputable def Restriction.ofConjoint {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    Restriction (𝟙 b) (looseId b) f :=
  Restriction.ofIsCartesianCell G.counit

@[simp]
theorem Restriction.ofConjoint_loose {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (Restriction.ofConjoint G).loose = G.loose := (rfl)

@[simp]
theorem Restriction.ofConjoint_cell {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (Restriction.ofConjoint G).cell = G.counit := (rfl)

/-- Package a companion `F` of `f : a ⟶ b` as an extension of `looseId a` along `(𝟙 a, f)`.
Exposed so `loose` and `cell` types reduce definitionally. -/
@[expose]
noncomputable def Extension.ofCompanion {a b : D} {f : a ⟶ b} (F : Companion f) :
    Extension (𝟙 a) (looseId a) f :=
  Extension.ofIsOpcartesianCell F.unit

@[simp]
theorem Extension.ofCompanion_loose {a b : D} {f : a ⟶ b} (F : Companion f) :
    (Extension.ofCompanion F).loose = F.loose := (rfl)

@[simp]
theorem Extension.ofCompanion_cell {a b : D} {f : a ⟶ b} (F : Companion f) :
    (Extension.ofCompanion F).cell = F.unit := (rfl)

/-- Package a conjoint `G` of `f : a ⟶ b` as an extension of `looseId a` along `(f, 𝟙 a)`.
Exposed so `loose` and `cell` types reduce definitionally. -/
@[expose]
noncomputable def Extension.ofConjoint {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    Extension f (looseId a) (𝟙 a) :=
  Extension.ofIsOpcartesianCell G.unit

@[simp]
theorem Extension.ofConjoint_loose {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (Extension.ofConjoint G).loose = G.loose := (rfl)

@[simp]
theorem Extension.ofConjoint_cell {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    (Extension.ofConjoint G).cell = G.unit := (rfl)

end CompanionConjointFormulas

/-! ### Companions and conjoints from restrictions and extensions -/

section OfRestrictionExtension

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

private theorem Companion.ofRestriction_horizontal_zigzag {a b : D} {f : a ⟶ b}
    (R : Restriction f (looseId b) (𝟙 b)) :
    vcomp (vcomp (leftUnitorInv R.loose)
        (hcomp (R.lift (unitCell f) (Category.id_comp f) (Category.comp_id f)) R.cell)
        (Category.id_comp _) (Category.id_comp _))
      (rightUnitor R.loose) (Category.id_comp _) (Category.id_comp _) = cellId R.loose := by
  refine IsCartesianCell.vcomp_ext R.cell (Category.id_comp f) (Category.id_comp (𝟙 b)) ?_
  rw [PseudoDoubleCategory.id_vcomp,
    PseudoDoubleCategory.vcomp_assoc _ (rightUnitor R.loose) R.cell
      (f₂₃ := f) (g₂₃ := 𝟙 b),
    ← PseudoDoubleCategory.rightUnitor_naturality R.cell,
    ← PseudoDoubleCategory.vcomp_assoc _ (hcomp R.cell (unitCell (𝟙 b))) (rightUnitor (looseId b))
      (f₁₂ := f) (g₁₂ := 𝟙 b),
    PseudoDoubleCategory.vcomp_assoc (leftUnitorInv R.loose) _ (hcomp R.cell (unitCell (𝟙 b)))
      (f₂₃ := f) (g₂₃ := 𝟙 b),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.comp_id f)
      (hh := Category.comp_id (𝟙 b)),
    R.lift_vcomp, PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.leftUnitor_looseId_eq_rightUnitor_looseId,
    PseudoDoubleCategory.leftUnitorInv_vcomp_hcomp_unitCell_vcomp_leftUnitor]

/-- A restriction of `looseId b` along `(f, 𝟙 b)` exhibits a companion of `f : a ⟶ b`. Exposed
so consumers can compute `loose`, `unit`, and `counit`. -/
@[expose]
def Companion.ofRestriction {a b : D} {f : a ⟶ b} (R : Restriction f (looseId b) (𝟙 b)) :
    Companion f where
  loose := R.loose
  counit := R.cell
  unit := R.lift (unitCell f) (Category.id_comp f) (Category.comp_id f)
  unit_vcomp_counit := R.lift_vcomp (unitCell f) (Category.id_comp f) (Category.comp_id f)
  leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor := by
    exact Companion.ofRestriction_horizontal_zigzag R

@[simp]
theorem Companion.ofRestriction_loose {a b : D} {f : a ⟶ b}
    (R : Restriction f (looseId b) (𝟙 b)) : (Companion.ofRestriction R).loose = R.loose := (rfl)

@[simp]
theorem Companion.ofRestriction_counit {a b : D} {f : a ⟶ b}
    (R : Restriction f (looseId b) (𝟙 b)) : (Companion.ofRestriction R).counit = R.cell := (rfl)

@[simp]
theorem Companion.ofRestriction_unit {a b : D} {f : a ⟶ b}
    (R : Restriction f (looseId b) (𝟙 b)) :
    (Companion.ofRestriction R).unit =
      R.lift (unitCell f) (Category.id_comp f) (Category.comp_id f) := (rfl)

/-- A restriction of `looseId b` along `(𝟙 b, f)` exhibits a conjoint of `f : a ⟶ b`. Exposed so
consumers can compute `loose`, `unit`, and `counit`. -/
@[expose]
def Conjoint.ofRestriction {a b : D} {f : a ⟶ b} (R : Restriction (𝟙 b) (looseId b) f) :
    Conjoint f :=
  Companion.looseOpEquivConjoint f
    (Companion.ofRestriction ((Restriction.looseOpEquiv (𝟙 b) (looseId b) f).symm R))

@[simp]
theorem Conjoint.ofRestriction_loose {a b : D} {f : a ⟶ b}
    (R : Restriction (𝟙 b) (looseId b) f) : (Conjoint.ofRestriction R).loose = R.loose := (rfl)

@[simp]
theorem Conjoint.ofRestriction_counit {a b : D} {f : a ⟶ b}
    (R : Restriction (𝟙 b) (looseId b) f) : (Conjoint.ofRestriction R).counit = R.cell := (rfl)

@[simp]
theorem Conjoint.ofRestriction_unit {a b : D} {f : a ⟶ b}
    (R : Restriction (𝟙 b) (looseId b) f) :
    (Conjoint.ofRestriction R).unit =
      R.lift (unitCell f) (Category.comp_id f) (Category.id_comp f) := (rfl)

/-- An extension of `looseId a` along `(𝟙 a, f)` exhibits a companion of `f : a ⟶ b`. Exposed so
consumers can compute `loose`, `unit`, and `counit`. -/
@[expose]
def Companion.ofExtension {a b : D} {f : a ⟶ b} (E : Extension (𝟙 a) (looseId a) f) :
    Companion f :=
  Conjoint.tightOpEquivCompanion f
    (Conjoint.ofRestriction ((Restriction.tightOpEquivExtension (𝟙 a) (looseId a) f).symm E))

@[simp]
theorem Companion.ofExtension_loose {a b : D} {f : a ⟶ b}
    (E : Extension (𝟙 a) (looseId a) f) : (Companion.ofExtension E).loose = E.loose := (rfl)

@[simp]
theorem Companion.ofExtension_counit {a b : D} {f : a ⟶ b}
    (E : Extension (𝟙 a) (looseId a) f) :
    (Companion.ofExtension E).counit =
      E.desc (unitCell f) (Category.id_comp f) (Category.comp_id f) := (rfl)

@[simp]
theorem Companion.ofExtension_unit {a b : D} {f : a ⟶ b}
    (E : Extension (𝟙 a) (looseId a) f) : (Companion.ofExtension E).unit = E.cell := (rfl)

/-- An extension of `looseId a` along `(f, 𝟙 a)` exhibits a conjoint of `f : a ⟶ b`. Exposed so
consumers can compute `loose`, `unit`, and `counit`. -/
@[expose]
def Conjoint.ofExtension {a b : D} {f : a ⟶ b} (E : Extension f (looseId a) (𝟙 a)) :
    Conjoint f :=
  Companion.tightOpEquivConjoint f
    (Companion.ofRestriction ((Restriction.tightOpEquivExtension f (looseId a) (𝟙 a)).symm E))

@[simp]
theorem Conjoint.ofExtension_loose {a b : D} {f : a ⟶ b}
    (E : Extension f (looseId a) (𝟙 a)) : (Conjoint.ofExtension E).loose = E.loose := (rfl)

@[simp]
theorem Conjoint.ofExtension_counit {a b : D} {f : a ⟶ b}
    (E : Extension f (looseId a) (𝟙 a)) :
    (Conjoint.ofExtension E).counit =
      E.desc (unitCell f) (Category.comp_id f) (Category.id_comp f) := (rfl)

@[simp]
theorem Conjoint.ofExtension_unit {a b : D} {f : a ⟶ b}
    (E : Extension f (looseId a) (𝟙 a)) : (Conjoint.ofExtension E).unit = E.cell := (rfl)

end OfRestrictionExtension

/-! ### Equipments and Shulman's characterization theorem -/

section EquipmentStruct

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategoryStruct.{u, v, w, x} D]

/-- A pseudo double category is an *equipment* (framed bicategory / fibrant double category)
when every tight arrow has a companion and a conjoint. -/
class IsEquipment (D : Type u) [Category.{v} D]
    [PseudoDoubleCategoryStruct.{u, v, w, x} D] : Prop
    extends HasCompanions.{u, v, w, x} D, HasConjoints.{u, v, w, x} D

theorem isEquipment_iff :
    IsEquipment.{u, v, w, x} D ↔ HasCompanions.{u, v, w, x} D ∧ HasConjoints.{u, v, w, x} D :=
  ⟨fun _ => ⟨inferInstance, inferInstance⟩, fun ⟨_, _⟩ => ⟨⟩⟩

/-- Construct `IsEquipment D` from `HasCompanions D` and `HasConjoints D`. -/
theorem IsEquipment.of_hasCompanions_hasConjoints [HasCompanions D] [HasConjoints D] :
    IsEquipment D :=
  ⟨⟩

@[simp]
theorem isEquipment_looseOp_iff : IsEquipment (LooseOp D) ↔ IsEquipment D := by
  simp [isEquipment_iff, and_comm]

instance LooseOp.isEquipment [IsEquipment D] : IsEquipment (LooseOp D) :=
  (isEquipment_looseOp_iff (D := D)).mpr inferInstance

end EquipmentStruct

section EquipmentCharacterization

variable (D : Type u) [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

@[simp]
theorem isEquipment_tightOp_iff : IsEquipment Dᵒᵖ ↔ IsEquipment D := by
  simp [isEquipment_iff, and_comm]

instance TightOp.isEquipment [IsEquipment D] : IsEquipment Dᵒᵖ :=
  (isEquipment_tightOp_iff (D := D)).mpr inferInstance

/-- Shulman's characterization of equipments (conditions 1 and 3): a pseudo double category is
an equipment iff `srcTgt D : LooseArrow D ⥤ D × D` is a fibration. -/
theorem isEquipment_iff_isFibered_srcTgt :
    IsEquipment.{u, v, w, x} D ↔ (PseudoDoubleCategory.srcTgt.{u, v, w, x} D).IsFibered := by
  rw [isEquipment_iff, isFibered_srcTgt_iff_nonempty_restriction]
  constructor
  · rintro ⟨_, _⟩ _ _ _ _ f n g
    exact ⟨Restriction.ofCompanionConjoint (Companion.choose f) n (Conjoint.choose g)⟩
  · intro h
    refine ⟨⟨fun {a b} f => ⟨Companion.ofRestriction (h f (looseId b) (𝟙 b)).some⟩⟩,
      ⟨fun {a b} f => ⟨Conjoint.ofRestriction (h (𝟙 b) (looseId b) f).some⟩⟩⟩

/-- Shulman's characterization of equipments (conditions 2 and 3): a pseudo double category is
an equipment iff `srcTgt D` is an opfibration, stated as `(srcTgt D).op.IsFibered`. -/
theorem isEquipment_iff_isFibered_srcTgt_op :
    IsEquipment.{u, v, w, x} D ↔ (PseudoDoubleCategory.srcTgt.{u, v, w, x} D).op.IsFibered := by
  rw [← isEquipment_tightOp_iff, isEquipment_iff_isFibered_srcTgt,
    isFibered_srcTgt_tightOp_iff_isFibered_srcTgt_op]

/-- `srcTgt D` is a fibration iff `(srcTgt D).op` is a fibration. -/
theorem isFibered_srcTgt_iff_isFibered_srcTgt_op :
    (PseudoDoubleCategory.srcTgt.{u, v, w, x} D).IsFibered ↔
      (PseudoDoubleCategory.srcTgt.{u, v, w, x} D).op.IsFibered :=
  (isEquipment_iff_isFibered_srcTgt D).symm.trans (isEquipment_iff_isFibered_srcTgt_op D)

variable {D}

instance IsEquipment.isFibered_srcTgt [h : IsEquipment D] :
    (PseudoDoubleCategory.srcTgt D).IsFibered :=
  (isEquipment_iff_isFibered_srcTgt D).mp h

instance IsEquipment.isFibered_srcTgt_op [h : IsEquipment D] :
    (PseudoDoubleCategory.srcTgt D).op.IsFibered :=
  (isEquipment_iff_isFibered_srcTgt_op D).mp h

/-- Any pseudo double category whose tight category is subsingleton and thin is an equipment,
since every tight arrow is equal to an identity arrow. -/
theorem IsEquipment.of_subsingleton_isThin [Subsingleton D] [Quiver.IsThin D] :
    IsEquipment D where
  nonempty_companion {a b} f := by
    have hab : a = b := Subsingleton.elim a b
    subst hab
    exact ⟨(Companion.id a).cast (Subsingleton.elim _ f)⟩
  nonempty_conjoint {a b} f := by
    have hab : a = b := Subsingleton.elim a b
    subst hab
    exact ⟨(Conjoint.id a).cast (Subsingleton.elim _ f)⟩

end EquipmentCharacterization

/-! ### Chosen restrictions, extensions, and companion/conjoint comparisons -/

namespace IsEquipment

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D] [IsEquipment D]

/-- The chosen restriction `(f_! ⊙ n) ⊙ g^*` of `n : Loose c d` along `f : a ⟶ c` and
`g : b ⟶ d` in an equipment. Exposed so cells into and out of `restrict` have their concrete
composite endpoints. -/
@[expose]
noncomputable def restrict {a b c d : D} (f : a ⟶ c) (n : Loose c d) (g : b ⟶ d) : Loose a b :=
  ((Companion.choose f).loose ⊙ n) ⊙ (Conjoint.choose g).loose

/-- The cartesian cell witnessing `IsEquipment.restrict f n g` as a restriction of `n` along
`(f, g)`. -/
noncomputable def restrictCell {a b c d : D} (f : a ⟶ c) (n : Loose c d) (g : b ⟶ d) :
    Cell (restrict f n g) n f g :=
  (Restriction.ofCompanionConjoint (Companion.choose f) n (Conjoint.choose g)).cell

/-- Explicit pasting formula for `IsEquipment.restrictCell`. -/
theorem restrictCell_eq {a b c d : D} (f : a ⟶ c) (n : Loose c d) (g : b ⟶ d) :
    restrictCell f n g =
      vcomp
        (vcomp (hcomp (hcomp (Companion.choose f).counit (cellId n)) (Conjoint.choose g).counit)
          (rightUnitor (looseId c ⊙ n)) (Category.comp_id f) (Category.comp_id g))
        (leftUnitor n) (Category.comp_id f) (Category.comp_id g) :=
  Restriction.ofCompanionConjoint_cell_eq (Companion.choose f) n (Conjoint.choose g)

instance isCartesianCell_restrictCell {a b c d : D} (f : a ⟶ c) (n : Loose c d) (g : b ⟶ d) :
    IsCartesianCell (restrictCell f n g) :=
  (Restriction.ofCompanionConjoint (Companion.choose f) n (Conjoint.choose g)).isCartesianCell

/-- The chosen extension `(f^* ⊙ m) ⊙ g_!` of `m : Loose a b` along `f : a ⟶ c` and
`g : b ⟶ d` in an equipment. Exposed so cells into and out of `extend` have their concrete
composite endpoints. -/
@[expose]
noncomputable def extend {a b c d : D} (f : a ⟶ c) (m : Loose a b) (g : b ⟶ d) : Loose c d :=
  ((Conjoint.choose f).loose ⊙ m) ⊙ (Companion.choose g).loose

/-- The opcartesian cell witnessing `IsEquipment.extend f m g` as an extension of `m` along
`(f, g)`. -/
noncomputable def extendCell {a b c d : D} (f : a ⟶ c) (m : Loose a b) (g : b ⟶ d) :
    Cell m (extend f m g) f g :=
  (Extension.ofConjointCompanion (Conjoint.choose f) m (Companion.choose g)).cell

/-- Explicit pasting formula for `IsEquipment.extendCell`. -/
theorem extendCell_eq {a b c d : D} (f : a ⟶ c) (m : Loose a b) (g : b ⟶ d) :
    extendCell f m g =
      vcomp
        (vcomp (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m))
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
        (hcomp (hcomp (Conjoint.choose f).unit (cellId m)) (Companion.choose g).unit)
        (Category.id_comp f) (Category.id_comp g) :=
  Extension.ofConjointCompanion_cell_eq (Conjoint.choose f) m (Companion.choose g)

instance isOpcartesianCell_extendCell {a b c d : D} (f : a ⟶ c) (m : Loose a b) (g : b ⟶ d) :
    IsOpcartesianCell (extendCell f m g) :=
  (Extension.ofConjointCompanion (Conjoint.choose f) m (Companion.choose g)).isOpcartesianCell

/-- Canonical globular isomorphism `f_! ≅ restrict f (looseId c) (𝟙 c)`. -/
noncomputable def companionIsoRestrict {a c : D} (f : a ⟶ c) :
    GlobularIso (Companion.choose f).loose (restrict f (looseId c) (𝟙 c)) :=
  (Restriction.ofCompanion (Companion.choose f)).uniqueUpToIso
    (Restriction.ofCompanionConjoint (Companion.choose f) (looseId c) (Conjoint.choose (𝟙 c)))

@[simp]
theorem companionIsoRestrict_hom_vcomp_restrictCell {a c : D} (f : a ⟶ c) :
    vcomp (companionIsoRestrict f).hom (restrictCell f (looseId c) (𝟙 c))
        (Category.id_comp f) (Category.id_comp (𝟙 c)) =
      (Companion.choose f).counit :=
  Restriction.uniqueUpToIso_hom_vcomp_cell _ _

@[simp]
theorem companionIsoRestrict_inv_vcomp_counit {a c : D} (f : a ⟶ c) :
    vcomp (companionIsoRestrict f).inv (Companion.choose f).counit
        (Category.id_comp f) (Category.id_comp (𝟙 c)) =
      restrictCell f (looseId c) (𝟙 c) :=
  Restriction.uniqueUpToIso_inv_vcomp_cell _ _

/-- Canonical globular isomorphism `f_! ≅ extend (𝟙 a) (looseId a) f`. -/
noncomputable def companionIsoExtend {a c : D} (f : a ⟶ c) :
    GlobularIso (Companion.choose f).loose (extend (𝟙 a) (looseId a) f) :=
  (Extension.ofCompanion (Companion.choose f)).uniqueUpToIso
    (Extension.ofConjointCompanion (Conjoint.choose (𝟙 a)) (looseId a) (Companion.choose f))

@[simp]
theorem unit_vcomp_companionIsoExtend_hom {a c : D} (f : a ⟶ c) :
    vcomp (Companion.choose f).unit (companionIsoExtend f).hom
        (Category.comp_id (𝟙 a)) (Category.comp_id f) =
      extendCell (𝟙 a) (looseId a) f :=
  Extension.cell_vcomp_uniqueUpToIso_hom (Extension.ofCompanion (Companion.choose f))
    (Extension.ofConjointCompanion (Conjoint.choose (𝟙 a)) (looseId a) (Companion.choose f))

@[simp]
theorem extendCell_vcomp_companionIsoExtend_inv {a c : D} (f : a ⟶ c) :
    vcomp (extendCell (𝟙 a) (looseId a) f) (companionIsoExtend f).inv
        (Category.comp_id (𝟙 a)) (Category.comp_id f) =
      (Companion.choose f).unit :=
  Extension.cell_vcomp_uniqueUpToIso_inv _ _

/-- Canonical globular isomorphism `restrict f (looseId c) (𝟙 c) ≅ extend (𝟙 a) (looseId a) f`. -/
noncomputable def restrictIsoExtendCompanion {a c : D} (f : a ⟶ c) :
    GlobularIso (restrict f (looseId c) (𝟙 c)) (extend (𝟙 a) (looseId a) f) :=
  (companionIsoRestrict f).symm.trans (companionIsoExtend f) (Iso.refl_trans _) (Iso.refl_trans _)

@[simp]
theorem restrictIsoExtendCompanion_hom {a c : D} (f : a ⟶ c) :
    (restrictIsoExtendCompanion f).hom =
      Globular.comp (companionIsoRestrict f).inv (companionIsoExtend f).hom := by
  unfold restrictIsoExtendCompanion
  rw [GlobularIso.trans_hom (companionIsoRestrict f).symm (companionIsoExtend f), CellIso.symm_hom]

@[simp]
theorem restrictIsoExtendCompanion_inv {a c : D} (f : a ⟶ c) :
    (restrictIsoExtendCompanion f).inv =
      Globular.comp (companionIsoExtend f).inv (companionIsoRestrict f).hom := by
  unfold restrictIsoExtendCompanion
  rw [CellIso.trans_inv (companionIsoRestrict f).symm (companionIsoExtend f)
      (Iso.refl_trans _) (Iso.refl_trans _),
    CellIso.symm_inv (companionIsoRestrict f)]
  exact (Globular.comp_def _ _).symm

/-- Canonical globular isomorphism `f^* ≅ restrict (𝟙 c) (looseId c) f`. -/
noncomputable def conjointIsoRestrict {a c : D} (f : a ⟶ c) :
    GlobularIso (Conjoint.choose f).loose (restrict (𝟙 c) (looseId c) f) :=
  (Restriction.ofConjoint (Conjoint.choose f)).uniqueUpToIso
    (Restriction.ofCompanionConjoint (Companion.choose (𝟙 c)) (looseId c) (Conjoint.choose f))

@[simp]
theorem conjointIsoRestrict_hom_vcomp_restrictCell {a c : D} (f : a ⟶ c) :
    vcomp (conjointIsoRestrict f).hom (restrictCell (𝟙 c) (looseId c) f)
        (Category.id_comp (𝟙 c)) (Category.id_comp f) =
      (Conjoint.choose f).counit :=
  Restriction.uniqueUpToIso_hom_vcomp_cell _ _

@[simp]
theorem conjointIsoRestrict_inv_vcomp_counit {a c : D} (f : a ⟶ c) :
    vcomp (conjointIsoRestrict f).inv (Conjoint.choose f).counit
        (Category.id_comp (𝟙 c)) (Category.id_comp f) =
      restrictCell (𝟙 c) (looseId c) f :=
  Restriction.uniqueUpToIso_inv_vcomp_cell _ _

/-- Canonical globular isomorphism `f^* ≅ extend f (looseId a) (𝟙 a)`. -/
noncomputable def conjointIsoExtend {a c : D} (f : a ⟶ c) :
    GlobularIso (Conjoint.choose f).loose (extend f (looseId a) (𝟙 a)) :=
  (Extension.ofConjoint (Conjoint.choose f)).uniqueUpToIso
    (Extension.ofConjointCompanion (Conjoint.choose f) (looseId a) (Companion.choose (𝟙 a)))

@[simp]
theorem unit_vcomp_conjointIsoExtend_hom {a c : D} (f : a ⟶ c) :
    vcomp (Conjoint.choose f).unit (conjointIsoExtend f).hom
        (Category.comp_id f) (Category.comp_id (𝟙 a)) =
      extendCell f (looseId a) (𝟙 a) :=
  Extension.cell_vcomp_uniqueUpToIso_hom (Extension.ofConjoint (Conjoint.choose f))
    (Extension.ofConjointCompanion (Conjoint.choose f) (looseId a) (Companion.choose (𝟙 a)))

@[simp]
theorem extendCell_vcomp_conjointIsoExtend_inv {a c : D} (f : a ⟶ c) :
    vcomp (extendCell f (looseId a) (𝟙 a)) (conjointIsoExtend f).inv
        (Category.comp_id f) (Category.comp_id (𝟙 a)) =
      (Conjoint.choose f).unit :=
  Extension.cell_vcomp_uniqueUpToIso_inv _ _

/-- Canonical globular isomorphism `restrict (𝟙 c) (looseId c) f ≅ extend f (looseId a) (𝟙 a)`. -/
noncomputable def restrictIsoExtendConjoint {a c : D} (f : a ⟶ c) :
    GlobularIso (restrict (𝟙 c) (looseId c) f) (extend f (looseId a) (𝟙 a)) :=
  (conjointIsoRestrict f).symm.trans (conjointIsoExtend f) (Iso.refl_trans _) (Iso.refl_trans _)

@[simp]
theorem restrictIsoExtendConjoint_hom {a c : D} (f : a ⟶ c) :
    (restrictIsoExtendConjoint f).hom =
      Globular.comp (conjointIsoRestrict f).inv (conjointIsoExtend f).hom := by
  unfold restrictIsoExtendConjoint
  rw [GlobularIso.trans_hom (conjointIsoRestrict f).symm (conjointIsoExtend f), CellIso.symm_hom]

@[simp]
theorem restrictIsoExtendConjoint_inv {a c : D} (f : a ⟶ c) :
    (restrictIsoExtendConjoint f).inv =
      Globular.comp (conjointIsoExtend f).inv (conjointIsoRestrict f).hom := by
  unfold restrictIsoExtendConjoint
  rw [CellIso.trans_inv (conjointIsoRestrict f).symm (conjointIsoExtend f)
      (Iso.refl_trans _) (Iso.refl_trans _),
    CellIso.symm_inv (conjointIsoRestrict f)]
  exact (Globular.comp_def _ _).symm

end IsEquipment

end TauCeti
