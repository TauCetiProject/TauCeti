/-
Copyright (c) 2026 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti Contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Adjunction.Basic
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Postcomp.FullyFaithful
import TauCeti.CategoryTheory.DoubleCategory.Equipment.Restriction.Opposite
import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Opposite
import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Basic

/-!
# Kernels, cokernels, inclusions, and covers in an equipment

In a pseudo double category equipped with companions and conjoints, a tight arrow `f : a ⟶ b`
has:
* a **kernel** `f_! ⊙ f^*` witnessing the restriction of `U_b` along `(f, f)`, and
* a **cokernel** `f^* ⊙ f_!` witnessing the extension of `U_a` along `(f, f)`.

A tight arrow `f : a ⟶ b` is an **inclusion** (`IsInclusion f`) when its unit cell `U_f` is
cartesian, and a **cover** (`IsCover f`) when `U_f` is opcartesian. When `f` admits a companion
and a conjoint, `IsInclusion f` is equivalent both to invertibility of the companion–conjoint
adjunction unit `U_a ⇒ f_! ⊙ f^*` and to full faithfulness of postcomposition by `f_!` in
`LooseBicat D`; dually, `IsCover f` is equivalent to invertibility of the adjunction counit
`f^* ⊙ f_! ⇒ U_b`.

## Main definitions and results

* `TauCeti.IsInclusion`, `TauCeti.IsCover`: cartesian and opcartesian unit-cell predicates,
  isomorphisms and identities as inclusions and covers, closure under composition, left/right
  cancellation, and tight/loose opposite dualities.
* `TauCeti.Restriction.kernelCell`, `TauCeti.Restriction.kernel`: choice-free kernel `f_! ⊙ f^*`
  of a companion–conjoint pair for `f`.
* `TauCeti.Restriction.cospanCell`, `TauCeti.Restriction.cospan`: choice-free restriction
  `f_! ⊙ g^*` of `U_c` along a cospan `(f, g)`, generalizing the kernel.
* `TauCeti.Extension.cokernelCell`, `TauCeti.Extension.cokernel`: choice-free cokernel
  `f^* ⊙ f_!` of a companion–conjoint pair for `f`.
* `TauCeti.isInclusion_iff_isIso_adjunction_unit`,
  `TauCeti.isInclusion_iff_fullyFaithful_postcomp`,
  `TauCeti.isCover_iff_isIso_adjunction_counit`.
* `TauCeti.IsEquipment.kernel`, `TauCeti.IsEquipment.cokernel` and their comparisons with
  `restrict` / `extend`.

## References

* K. Hoshino and H. Nasu, *Double categories of relations relative to factorisation systems*,
  Applied Categorical Structures **33** (2025), no. 2
  ([arXiv:2310.19428v3](https://arxiv.org/abs/2310.19428v3)), Definition 3.1.3 (arXiv numbering).
* M. Lambert, *Double categories of relations*, Theory and Applications of Categories **38** (2022),
  no. 33, 1249–1283 ([arXiv:2107.07621v2](https://arxiv.org/abs/2107.07621v2)), Definition 2.4.
* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286v2](https://arxiv.org/abs/0706.1286v2)),
  §4 (arXiv numbering).
-/

public section

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct

universe u v w x

section InclusionsAndCovers

variable {D : Type u} [Category.{v} D]

section Struct

variable [PseudoDoubleCategoryStruct.{u, v, w, x} D]

/-- A tight arrow `f` is an **inclusion** if its unit cell `U_f` is cartesian (Hoshino–Nasu,
Definition 3.1.3; Lambert, Definition 2.4). -/
class IsInclusion {a b : D} (f : a ⟶ b) : Prop where
  /-- The unit cell of an inclusion is cartesian. -/
  isCartesianCell_unitCell : IsCartesianCell (unitCell f)

/-- A tight arrow `f` is a **cover** if its unit cell `U_f` is opcartesian (Hoshino–Nasu,
Definition 3.1.3; Lambert, Definition 2.4). -/
class IsCover {a b : D} (f : a ⟶ b) : Prop where
  /-- The unit cell of a cover is opcartesian. -/
  isOpcartesianCell_unitCell : IsOpcartesianCell (unitCell f)

attribute [instance] IsInclusion.isCartesianCell_unitCell IsCover.isOpcartesianCell_unitCell

theorem isInclusion_iff_isCartesianCell_unitCell {a b : D} (f : a ⟶ b) :
    IsInclusion f ↔ IsCartesianCell (unitCell f) :=
  ⟨fun ⟨h⟩ => h, fun h => ⟨h⟩⟩

theorem isCover_iff_isOpcartesianCell_unitCell {a b : D} (f : a ⟶ b) :
    IsCover f ↔ IsOpcartesianCell (unitCell f) :=
  ⟨fun ⟨h⟩ => h, fun h => ⟨h⟩⟩

section Opposites

open Opposite

@[simp]
theorem isInclusion_tightOp_iff {a b : D} (f : a ⟶ b) :
    IsInclusion f.op ↔ IsCover f := by
  rw [isInclusion_iff_isCartesianCell_unitCell, isCover_iff_isOpcartesianCell_unitCell,
    isCartesianCell_tightOp_iff, TightOp.unop_unitCell]
  -- `f.op.unop = f` and `(looseId (op _)).unop = looseId _` hold definitionally.
  exact Iff.rfl

@[simp]
theorem isCover_tightOp_iff {a b : D} (f : a ⟶ b) :
    IsCover f.op ↔ IsInclusion f := by
  rw [isCover_iff_isOpcartesianCell_unitCell, isInclusion_iff_isCartesianCell_unitCell,
    isOpcartesianCell_tightOp_iff, TightOp.unop_unitCell]
  -- `f.op.unop = f` and `(looseId (op _)).unop = looseId _` hold definitionally.
  exact Iff.rfl

@[simp]
theorem isInclusion_looseOp_iff {a b : D} (f : a ⟶ b) :
    IsInclusion (LooseOp.lopHom f) ↔ IsInclusion f := by
  rw [isInclusion_iff_isCartesianCell_unitCell, isInclusion_iff_isCartesianCell_unitCell,
    isCartesianCell_looseOp_iff, LooseOp.unlop_unitCell, LooseOp.hom_lopHom]

@[simp]
theorem isCover_looseOp_iff {a b : D} (f : a ⟶ b) :
    IsCover (LooseOp.lopHom f) ↔ IsCover f := by
  rw [isCover_iff_isOpcartesianCell_unitCell, isCover_iff_isOpcartesianCell_unitCell,
    isOpcartesianCell_looseOp_iff, LooseOp.unlop_unitCell, LooseOp.hom_lopHom]

end Opposites

end Struct

section Lawful

variable [PseudoDoubleCategory.{u, v, w, x} D]

instance isInclusion_of_isIso {a b : D} (f : a ⟶ b) [IsIso f] : IsInclusion f where
  isCartesianCell_unitCell := inferInstance

instance isCover_of_isIso {a b : D} (f : a ⟶ b) [IsIso f] : IsCover f where
  isOpcartesianCell_unitCell := inferInstance

instance isInclusion_id (a : D) : IsInclusion (𝟙 a) := inferInstance

instance isCover_id (a : D) : IsCover (𝟙 a) := inferInstance

instance isInclusion_comp {a b c : D} (f : a ⟶ b) (g : b ⟶ c)
    [IsInclusion f] [IsInclusion g] : IsInclusion (f ≫ g) where
  isCartesianCell_unitCell := by
    rw [← PseudoDoubleCategory.unitCell_comp f g rfl]
    exact inferInstance

instance isCover_comp {a b c : D} (f : a ⟶ b) (g : b ⟶ c)
    [IsCover f] [IsCover g] : IsCover (f ≫ g) where
  isOpcartesianCell_unitCell := by
    rw [← PseudoDoubleCategory.unitCell_comp f g rfl]
    exact inferInstance

/-- Left factor cancellation for inclusions: if `f ≫ g` and `g` are inclusions, so is `f`. -/
theorem IsInclusion.of_isInclusion_comp_right {a b c : D} (f : a ⟶ b) (g : b ⟶ c)
    [IsInclusion (f ≫ g)] [IsInclusion g] : IsInclusion f where
  isCartesianCell_unitCell := by
    have : IsCartesianCell (vcomp (unitCell f) (unitCell g) rfl rfl) := by
      rw [PseudoDoubleCategory.unitCell_comp f g rfl]
      exact inferInstance
    exact IsCartesianCell.of_vcomp (unitCell f) (unitCell g) rfl rfl

/-- Right factor cancellation for covers: if `f ≫ g` and `f` are covers, so is `g`. -/
theorem IsCover.of_isCover_comp_left {a b c : D} (f : a ⟶ b) (g : b ⟶ c)
    [IsCover (f ≫ g)] [IsCover f] : IsCover g where
  isOpcartesianCell_unitCell := by
    have : IsOpcartesianCell (vcomp (unitCell f) (unitCell g) rfl rfl) := by
      rw [PseudoDoubleCategory.unitCell_comp f g rfl]
      exact inferInstance
    exact IsOpcartesianCell.of_vcomp (unitCell f) (unitCell g) rfl rfl

end Lawful

end InclusionsAndCovers

section KernelsAndCokernels

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- The kernel cell `f_! ⊙ f^* ⇒ U_b` over `(f, f)` built from a companion and conjoint of `f`. -/
def Restriction.kernelCell {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    Cell (F.loose ⊙ G.loose) (looseId b) f f :=
  vcomp (hcomp F.counit G.counit) (rightUnitor (looseId b)) (Category.comp_id f)
    (Category.comp_id f)

/-- Defining formula for `Restriction.kernelCell`. -/
theorem Restriction.kernelCell_def {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    Restriction.kernelCell F G =
      vcomp (hcomp F.counit G.counit) (rightUnitor (looseId b)) (Category.comp_id f)
        (Category.comp_id f) := (rfl)

private theorem hcomp_rightUnitor_vcomp_kernelCell {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) :
    vcomp (hcomp (rightUnitor F.loose) (cellId G.loose)) (Restriction.kernelCell F G)
        (Category.id_comp f) (Category.id_comp f) =
      (Restriction.ofCompanionConjoint F (looseId b) G).cell := by
  -- Unit naturality identifies the two possible unitors after the counit prefix.
  have hunit :
      vcomp (hcomp (rightUnitor (looseId b)) (cellId (looseId b))) (rightUnitor (looseId b))
          (Category.id_comp (𝟙 b)) (Category.id_comp (𝟙 b)) =
        vcomp (rightUnitor (looseId b ⊙ looseId b)) (leftUnitor (looseId b))
          (Category.id_comp (𝟙 b)) (Category.id_comp (𝟙 b)) := by
    rw [← PseudoDoubleCategory.unitCell_id b, PseudoDoubleCategory.rightUnitor_naturality,
      PseudoDoubleCategory.leftUnitor_looseId_eq_rightUnitor_looseId]
  rw [Restriction.ofCompanionConjoint_cell_eq F (looseId b) G, Restriction.kernelCell_def,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (rightUnitor F.loose) (cellId G.loose))
      (hcomp F.counit G.counit) (rightUnitor (looseId b)) (f₁₂ := f) (g₁₂ := f),
    -- Move the right unitor past the left counit, keeping the right counit fixed.
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.id_comp (𝟙 b))
      (hh := Category.id_comp f),
    PseudoDoubleCategory.id_vcomp, ← PseudoDoubleCategory.unitCell_id b,
    ← PseudoDoubleCategory.rightUnitor_naturality,
    PseudoDoubleCategory.unitCell_id, ← PseudoDoubleCategory.vcomp_id G.counit,
    -- Recombine the counits; the remaining globular suffix is the unit identity above.
    PseudoDoubleCategory.interchange (hf := Category.comp_id f) (hg := Category.id_comp (𝟙 b))
      (hh := Category.comp_id f),
    PseudoDoubleCategory.vcomp_id,
    PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp F.counit (cellId (looseId b))) G.counit)
      (hcomp (rightUnitor (looseId b)) (cellId (looseId b))) (rightUnitor (looseId b))
      (f₂₃ := 𝟙 b) (g₂₃ := 𝟙 b),
    hunit,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp F.counit (cellId (looseId b))) G.counit)
      (rightUnitor (looseId b ⊙ looseId b)) (leftUnitor (looseId b))
      (f₁₂ := f) (g₁₂ := f)]

instance Restriction.isCartesianCell_kernelCell {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) : IsCartesianCell (Restriction.kernelCell F G) := by
  refine (IsCartesianCell.iso_vcomp_iff (hcomp (rightUnitor F.loose) (cellId G.loose))
    (Restriction.kernelCell F G) (Category.id_comp f) (Category.id_comp f)).mp ?_
  rw [hcomp_rightUnitor_vcomp_kernelCell]
  exact (Restriction.ofCompanionConjoint F (looseId b) G).isCartesianCell

/-- Choice-free restriction packaging `f_! ⊙ f^*` as the kernel of `f` via `F` and `G`
(Hoshino–Nasu, Definition 3.1.3; Lambert, Definition 2.4). Exposed so `loose` and `cell` types
reduce definitionally. -/
@[expose]
noncomputable def Restriction.kernel {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    Restriction f (looseId b) f :=
  Restriction.ofIsCartesianCell (Restriction.kernelCell F G)

@[simp]
theorem Restriction.kernel_loose {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    (Restriction.kernel F G).loose = F.loose ⊙ G.loose := (rfl)

@[simp]
theorem Restriction.kernel_cell {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    (Restriction.kernel F G).cell = Restriction.kernelCell F G := (rfl)

/-- The cell `f_! ⊙ g^* ⇒ U_c` over `(f, g)` built from a companion `F` of `f : a ⟶ c` and a
conjoint `G` of `g : b ⟶ c`: the loose composite of the counits followed by the unitor of `U_c`.
For `f = g` it is `Restriction.kernelCell F G`. -/
def Restriction.cospanCell {a b c : D} {f : a ⟶ c} {g : b ⟶ c} (F : Companion f)
    (G : Conjoint g) : Cell (F.loose ⊙ G.loose) (looseId c) f g :=
  vcomp (hcomp F.counit G.counit) (rightUnitor (looseId c)) (Category.comp_id f)
    (Category.comp_id g)

/-- Defining formula for `Restriction.cospanCell`. -/
theorem Restriction.cospanCell_def {a b c : D} {f : a ⟶ c} {g : b ⟶ c} (F : Companion f)
    (G : Conjoint g) :
    Restriction.cospanCell F G =
      vcomp (hcomp F.counit G.counit) (rightUnitor (looseId c)) (Category.comp_id f)
        (Category.comp_id g) := (rfl)

instance Restriction.isCartesianCell_cospanCell {a b c : D} {f : a ⟶ c} {g : b ⟶ c}
    (F : Companion f) (G : Conjoint g) : IsCartesianCell (Restriction.cospanCell F G) :=
  have : IsCartesianCell (hcomp F.counit G.counit) :=
    isCartesianCell_hcomp_of_restriction F G (Restriction.ofCompanion F) (Restriction.ofConjoint G)
  isCartesianCell_vcomp_of_eq _ _ _ _

/-- Choice-free restriction packaging `f_! ⊙ g^*` as the restriction of `U_c` along `(f, g)` via a
companion `F` of `f` and a conjoint `G` of `g`; for `f = g` it is the kernel
(`Restriction.kernel_eq_cospan`). Exposed so `loose` and `cell` types reduce definitionally. -/
@[expose]
noncomputable def Restriction.cospan {a b c : D} {f : a ⟶ c} {g : b ⟶ c} (F : Companion f)
    (G : Conjoint g) : Restriction f (looseId c) g :=
  Restriction.ofIsCartesianCell (Restriction.cospanCell F G)

@[simp]
theorem Restriction.cospan_loose {a b c : D} {f : a ⟶ c} {g : b ⟶ c} (F : Companion f)
    (G : Conjoint g) : (Restriction.cospan F G).loose = F.loose ⊙ G.loose := (rfl)

@[simp]
theorem Restriction.cospan_cell {a b c : D} {f : a ⟶ c} {g : b ⟶ c} (F : Companion f)
    (G : Conjoint g) : (Restriction.cospan F G).cell = Restriction.cospanCell F G := (rfl)

/-- The kernel `f_! ⊙ f^*` of a tight arrow `f` is the restriction of `U_b` along the cospan
`(f, f)`. -/
theorem Restriction.kernel_eq_cospan {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    Restriction.kernel F G = Restriction.cospan F G := (rfl)

/-- Vertically composing the companion–conjoint adjunction unit with `Restriction.kernelCell`
recovers the unit cell `U_f`. -/
theorem Companion.adjunction_unit_vcomp_kernelCell {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) :
    vcomp (F.adjunction G).unit (Restriction.kernelCell F G)
        (Category.id_comp f) (Category.id_comp f) =
      unitCell f := by
  rw [Companion.adjunction_unit, Restriction.kernelCell_def,
    PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (looseId a)) (hcomp F.unit G.unit) _
      (f₂₃ := f) (g₂₃ := f),
    ← PseudoDoubleCategory.vcomp_assoc (hcomp F.unit G.unit) (hcomp F.counit G.counit)
      (rightUnitor (looseId b)) (f₁₂ := f) (g₁₂ := f),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.comp_id f)
      (hh := Category.id_comp f),
    F.unit_vcomp_counit, G.unit_vcomp_counit,
    ← PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (looseId a))
      (hcomp (unitCell f) (unitCell f)) (rightUnitor (looseId b)) (f₁₂ := f) (g₁₂ := f)]
  exact PseudoDoubleCategory.rightUnitorInv_vcomp_hcomp_unitCell_vcomp_rightUnitor (unitCell f)

/-- A tight arrow `f` with a companion and conjoint is an inclusion iff the adjunction unit
`U_a ⇒ f_! ⊙ f^*` is invertible (Hoshino–Nasu, Definition 3.1.3; Lambert, Definition 2.4). -/
theorem isInclusion_iff_isIso_adjunction_unit {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) :
    IsInclusion f ↔ IsIso (F.adjunction G).unit := by
  rw [isInclusion_iff_isCartesianCell_unitCell,
    ← Companion.adjunction_unit_vcomp_kernelCell F G]
  constructor
  · intro h
    have hcell : IsCartesianCell (F.adjunction G).unit :=
      IsCartesianCell.of_vcomp (F.adjunction G).unit (Restriction.kernelCell F G)
        (Category.id_comp f) (Category.id_comp f)
    have hiso : IsIsoCell (F.adjunction G).unit :=
      (isIsoCell_iff_isCartesianCell (F.adjunction G).unit).mpr hcell
    exact (Globular.isIsoCell_iff_isIso (F.adjunction G).unit).mp hiso
  · intro _
    have : IsIsoCell (F.adjunction G).unit :=
      (Globular.isIsoCell_iff_isIso (F.adjunction G).unit).mpr inferInstance
    exact isCartesianCell_vcomp_of_eq (F.adjunction G).unit (Restriction.kernelCell F G)
      (Category.id_comp f) (Category.id_comp f)

/-- A tight arrow `f` with a companion and conjoint is an inclusion iff postcomposition with `f_!`
is fully faithful on every hom-category of `LooseBicat D`. -/
theorem isInclusion_iff_fullyFaithful_postcomp {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) :
    IsInclusion f ↔
      ∀ c : LooseBicat D, Nonempty (Bicategory.postcomp c
        (F.loose : (⟨a⟩ : LooseBicat D) ⟶ ⟨b⟩)).FullyFaithful :=
  (isInclusion_iff_isIso_adjunction_unit F G).trans
    (F.adjunction G).isIso_unit_iff_fullyFaithful_postcomp

/-- The cokernel cell `U_a ⇒ f^* ⊙ f_!` over `(f, f)` built from a companion and conjoint of `f`. -/
def Extension.cokernelCell {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    Cell (looseId a) (G.loose ⊙ F.loose) f f :=
  vcomp (rightUnitorInv (looseId a)) (hcomp G.unit F.unit) (Category.id_comp f)
    (Category.id_comp f)

/-- Defining formula for `Extension.cokernelCell`. -/
theorem Extension.cokernelCell_def {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    Extension.cokernelCell F G =
      vcomp (rightUnitorInv (looseId a)) (hcomp G.unit F.unit) (Category.id_comp f)
        (Category.id_comp f) := (rfl)

private theorem tightOp_kernelCell_unop {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) :
    TightOp.Cell.unop
        (Restriction.kernelCell ((Companion.tightOpEquivConjoint f).symm G)
          ((Conjoint.tightOpEquivCompanion f).symm F)) =
      Extension.cokernelCell F G := by
  rw [Restriction.kernelCell_def, Extension.cokernelCell_def]
  simp only [TightOp.unop_vcomp, TightOp.unop_hcomp, TightOp.unop_rightUnitor,
    Companion.tightOpEquivConjoint_symm_counit, Conjoint.tightOpEquivCompanion_symm_counit]
  -- `(looseId (op a)).unop = looseId a` and `(op _).unop = _` hold definitionally.
  rfl

instance Extension.isOpcartesianCell_cokernelCell {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) : IsOpcartesianCell (Extension.cokernelCell F G) := by
  rw [← tightOp_kernelCell_unop F G]
  exact (isCartesianCell_tightOp_iff _).mp (Restriction.isCartesianCell_kernelCell _ _)

/-- Choice-free extension packaging `f^* ⊙ f_!` as the cokernel of `f` via `F` and `G`
(Hoshino–Nasu, Definition 3.1.3; Lambert, Definition 2.4). Exposed so `loose` and `cell` types
reduce definitionally. -/
@[expose]
noncomputable def Extension.cokernel {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    Extension f (looseId a) f :=
  Extension.ofIsOpcartesianCell (Extension.cokernelCell F G)

@[simp]
theorem Extension.cokernel_loose {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    (Extension.cokernel F G).loose = G.loose ⊙ F.loose := (rfl)

@[simp]
theorem Extension.cokernel_cell {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    (Extension.cokernel F G).cell = Extension.cokernelCell F G := (rfl)

/-- Vertically composing `Extension.cokernelCell` with the companion–conjoint adjunction counit
recovers the unit cell `U_f`. -/
theorem Companion.cokernelCell_vcomp_adjunction_counit {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) :
    vcomp (Extension.cokernelCell F G) (F.adjunction G).counit
        (Category.comp_id f) (Category.comp_id f) =
      unitCell f := by
  have hop := congrArg TightOp.Cell.unop
    (Companion.adjunction_unit_vcomp_kernelCell
      ((Companion.tightOpEquivConjoint f).symm G)
      ((Conjoint.tightOpEquivCompanion f).symm F))
  rw [TightOp.unop_vcomp, TightOp.unop_unitCell, tightOp_kernelCell_unop,
    Companion.adjunction_tightOp, TightOp.mapAdjunction_co_unit] at hop
  exact hop

/-- A tight arrow `f` with a companion and conjoint is a cover iff the adjunction counit
`f^* ⊙ f_! ⇒ U_b` is invertible (Hoshino–Nasu, Definition 3.1.3; Lambert, Definition 2.4). -/
theorem isCover_iff_isIso_adjunction_counit {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) :
    IsCover f ↔ IsIso (F.adjunction G).counit := by
  rw [isCover_iff_isOpcartesianCell_unitCell,
    ← Companion.cokernelCell_vcomp_adjunction_counit F G]
  constructor
  · intro h
    have hcell : IsOpcartesianCell (F.adjunction G).counit :=
      IsOpcartesianCell.of_vcomp (Extension.cokernelCell F G) (F.adjunction G).counit
        (Category.comp_id f) (Category.comp_id f)
    have hiso : IsIsoCell (F.adjunction G).counit :=
      (isIsoCell_iff_isOpcartesianCell (F.adjunction G).counit).mpr hcell
    exact (Globular.isIsoCell_iff_isIso (F.adjunction G).counit).mp hiso
  · intro _
    have : IsIsoCell (F.adjunction G).counit :=
      (Globular.isIsoCell_iff_isIso (F.adjunction G).counit).mpr inferInstance
    exact isOpcartesianCell_vcomp_of_eq (Extension.cokernelCell F G) (F.adjunction G).counit
      (Category.comp_id f) (Category.comp_id f)

end KernelsAndCokernels

namespace IsEquipment

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D] [IsEquipment D]

/-- The chosen kernel `f_! ⊙ f^*` of `f : a ⟶ b` in an equipment. Exposed so cells into and out
of `kernel` have their concrete composite endpoints. -/
@[expose]
noncomputable def kernel {a b : D} (f : a ⟶ b) : Loose a a :=
  (Companion.choose f).loose ⊙ (Conjoint.choose f).loose

/-- Defining formula for `IsEquipment.kernel`. -/
theorem kernel_def {a b : D} (f : a ⟶ b) :
    kernel f = (Companion.choose f).loose ⊙ (Conjoint.choose f).loose := (rfl)

/-- The cartesian cell witnessing `IsEquipment.kernel f` as a restriction of `U_b` along
`(f, f)`. -/
noncomputable def kernelCell {a b : D} (f : a ⟶ b) : Cell (kernel f) (looseId b) f f :=
  Restriction.kernelCell (Companion.choose f) (Conjoint.choose f)

/-- Defining formula for `IsEquipment.kernelCell`. -/
theorem kernelCell_def {a b : D} (f : a ⟶ b) :
    kernelCell f = Restriction.kernelCell (Companion.choose f) (Conjoint.choose f) := (rfl)

instance isCartesianCell_kernelCell {a b : D} (f : a ⟶ b) :
    IsCartesianCell (kernelCell f) :=
  Restriction.isCartesianCell_kernelCell (Companion.choose f) (Conjoint.choose f)

/-- Canonical globular isomorphism `kernel f ≅ restrict f (looseId b) f`. -/
noncomputable def kernelIsoRestrict {a b : D} (f : a ⟶ b) :
    GlobularIso (kernel f) (restrict f (looseId b) f) :=
  (Restriction.kernel (Companion.choose f) (Conjoint.choose f)).uniqueUpToIso
    (Restriction.ofCompanionConjoint (Companion.choose f) (looseId b) (Conjoint.choose f))

@[simp]
theorem kernelIsoRestrict_hom_vcomp_restrictCell {a b : D} (f : a ⟶ b) :
    vcomp (kernelIsoRestrict f).hom (restrictCell f (looseId b) f)
        (Category.id_comp f) (Category.id_comp f) =
      kernelCell f := by
  rw [restrictCell_eq_ofCompanionConjoint]
  exact Restriction.uniqueUpToIso_hom_vcomp_cell
    (Restriction.kernel (Companion.choose f) (Conjoint.choose f))
    (Restriction.ofCompanionConjoint (Companion.choose f) (looseId b) (Conjoint.choose f))

@[simp]
theorem kernelIsoRestrict_inv_vcomp_kernelCell {a b : D} (f : a ⟶ b) :
    vcomp (kernelIsoRestrict f).inv (kernelCell f)
        (Category.id_comp f) (Category.id_comp f) =
      restrictCell f (looseId b) f := by
  rw [restrictCell_eq_ofCompanionConjoint]
  exact Restriction.uniqueUpToIso_inv_vcomp_cell
    (Restriction.kernel (Companion.choose f) (Conjoint.choose f))
    (Restriction.ofCompanionConjoint (Companion.choose f) (looseId b) (Conjoint.choose f))

/-- The chosen cokernel `f^* ⊙ f_!` of `f : a ⟶ b` in an equipment. Exposed so cells into and out
of `cokernel` have their concrete composite endpoints. -/
@[expose]
noncomputable def cokernel {a b : D} (f : a ⟶ b) : Loose b b :=
  (Conjoint.choose f).loose ⊙ (Companion.choose f).loose

/-- Defining formula for `IsEquipment.cokernel`. -/
theorem cokernel_def {a b : D} (f : a ⟶ b) :
    cokernel f = (Conjoint.choose f).loose ⊙ (Companion.choose f).loose := (rfl)

/-- The opcartesian cell witnessing `IsEquipment.cokernel f` as an extension of `U_a` along
`(f, f)`. -/
noncomputable def cokernelCell {a b : D} (f : a ⟶ b) : Cell (looseId a) (cokernel f) f f :=
  Extension.cokernelCell (Companion.choose f) (Conjoint.choose f)

/-- Defining formula for `IsEquipment.cokernelCell`. -/
theorem cokernelCell_def {a b : D} (f : a ⟶ b) :
    cokernelCell f = Extension.cokernelCell (Companion.choose f) (Conjoint.choose f) := (rfl)

instance isOpcartesianCell_cokernelCell {a b : D} (f : a ⟶ b) :
    IsOpcartesianCell (cokernelCell f) :=
  Extension.isOpcartesianCell_cokernelCell (Companion.choose f) (Conjoint.choose f)

/-- Canonical globular isomorphism `cokernel f ≅ extend f (looseId a) f`. -/
noncomputable def cokernelIsoExtend {a b : D} (f : a ⟶ b) :
    GlobularIso (cokernel f) (extend f (looseId a) f) :=
  (Extension.cokernel (Companion.choose f) (Conjoint.choose f)).uniqueUpToIso
    (Extension.ofConjointCompanion (Conjoint.choose f) (looseId a) (Companion.choose f))

@[simp]
theorem cokernelCell_vcomp_cokernelIsoExtend_hom {a b : D} (f : a ⟶ b) :
    vcomp (cokernelCell f) (cokernelIsoExtend f).hom
        (Category.comp_id f) (Category.comp_id f) =
      extendCell f (looseId a) f := by
  rw [extendCell_eq_ofConjointCompanion]
  exact Extension.cell_vcomp_uniqueUpToIso_hom
    (Extension.cokernel (Companion.choose f) (Conjoint.choose f))
    (Extension.ofConjointCompanion (Conjoint.choose f) (looseId a) (Companion.choose f))

@[simp]
theorem extendCell_vcomp_cokernelIsoExtend_inv {a b : D} (f : a ⟶ b) :
    vcomp (extendCell f (looseId a) f) (cokernelIsoExtend f).inv
        (Category.comp_id f) (Category.comp_id f) =
      cokernelCell f := by
  rw [extendCell_eq_ofConjointCompanion]
  exact Extension.cell_vcomp_uniqueUpToIso_inv
    (Extension.cokernel (Companion.choose f) (Conjoint.choose f))
    (Extension.ofConjointCompanion (Conjoint.choose f) (looseId a) (Companion.choose f))

/-- In an equipment, `f` is an inclusion iff the chosen companion–conjoint adjunction unit is
invertible. -/
theorem isInclusion_iff_isIso_adjunction_unit {a b : D} (f : a ⟶ b) :
    IsInclusion f ↔ IsIso ((Companion.choose f).adjunction (Conjoint.choose f)).unit :=
  TauCeti.isInclusion_iff_isIso_adjunction_unit (Companion.choose f) (Conjoint.choose f)

/-- In an equipment, `f` is a cover iff the chosen companion–conjoint adjunction counit is
invertible. -/
theorem isCover_iff_isIso_adjunction_counit {a b : D} (f : a ⟶ b) :
    IsCover f ↔ IsIso ((Companion.choose f).adjunction (Conjoint.choose f)).counit :=
  TauCeti.isCover_iff_isIso_adjunction_counit (Companion.choose f) (Conjoint.choose f)

/-- In an equipment, `f` is an inclusion iff postcomposition with its chosen companion is fully
faithful on every hom-category of `LooseBicat D`. -/
theorem isInclusion_iff_fullyFaithful_postcomp {a b : D} (f : a ⟶ b) :
    IsInclusion f ↔
      ∀ c : LooseBicat D, Nonempty (Bicategory.postcomp c
        ((Companion.choose f).loose : (⟨a⟩ : LooseBicat D) ⟶ ⟨b⟩)).FullyFaithful :=
  TauCeti.isInclusion_iff_fullyFaithful_postcomp (Companion.choose f) (Conjoint.choose f)

end IsEquipment

end TauCeti
