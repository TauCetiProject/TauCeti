/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Internal.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Basic

/-!
# Pseudo double categories from internal data

Given an internal pseudo double category `I : InternalPseudoDoubleCategory D₀ D₁` (Shulman,
Definition 2.1), `TauCeti.PseudoDoubleCategory.ofInternal I` constructs a `PseudoDoubleCategory D₀`
whose loose arrows from `a` to `b` are objects of `D₁` over `(a, b)` and whose cells over `(f, g)`
are morphisms of `D₁` projecting to `(f, g)` up to the endpoint identifications.

## Main declarations

* `TauCeti.PseudoDoubleCategoryStruct.ofInternal`: the pseudo double category structure on `D₀`
  determined by `I : InternalPseudoDoubleCategory D₀ D₁`.
* `TauCeti.PseudoDoubleCategory.ofInternal`: the full `PseudoDoubleCategory D₀` instance
  determined by `I`.
* `TauCeti.InternalPseudoDoubleCategory.looseVal` and
  `TauCeti.InternalPseudoDoubleCategory.cellVal`: accessor projections recovering the underlying
  objects and morphisms of `D₁`.
* `TauCeti.InternalPseudoDoubleCategory.looseMk` and
  `TauCeti.InternalPseudoDoubleCategory.cellMk`: constructors with endpoint and frame equations.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Definition 2.1.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

/-! ### Constructing a `PseudoDoubleCategory` from internal data -/

section OfInternalStruct

variable {D₀ : Type u} [Category.{v} D₀] {D₁ : Type w} [Category.{x} D₁]

/-- Identification of `(I.leftUnitorPair ⋙ I.comp).obj m` with `I.comp.obj (unit a, m)` along
`ha : I.src.obj m = a`. -/
theorem ofInternal_leftUnitor_obj_eq
    (I : InternalPseudoDoubleCategory.{u, v, w, x} D₀ D₁) {a : D₀}
    (m : D₁) (ha : I.src.obj m = a) :
    (I.leftUnitorPair ⋙ I.comp).obj m =
      I.comp.obj ⟨I.unit.obj a, m, (I.tgt_unit_obj a).trans ha.symm⟩ :=
  congrArg I.comp.obj (StrictCategoricalPullback.ext (congrArg I.unit.obj ha) rfl)

/-- Identification of `(I.rightUnitorPair ⋙ I.comp).obj m` with `I.comp.obj (m, unit b)` along
`hb : I.tgt.obj m = b`. -/
theorem ofInternal_rightUnitor_obj_eq
    (I : InternalPseudoDoubleCategory.{u, v, w, x} D₀ D₁) {b : D₀}
    (m : D₁) (hb : I.tgt.obj m = b) :
    (I.rightUnitorPair ⋙ I.comp).obj m =
      I.comp.obj ⟨m, I.unit.obj b, hb.trans (I.src_unit_obj b).symm⟩ :=
  congrArg I.comp.obj (StrictCategoricalPullback.ext rfl (congrArg I.unit.obj hb))

/-- Construct `PseudoDoubleCategoryStruct D₀` from an internal pseudo double category
`I : InternalPseudoDoubleCategory D₀ D₁`. -/
@[expose, reducible]
def _root_.TauCeti.PseudoDoubleCategoryStruct.ofInternal
    (I : InternalPseudoDoubleCategory.{u, v, w, x} D₀ D₁) :
    PseudoDoubleCategoryStruct.{u, v, w, x} D₀ where
  Loose a b := { m : D₁ // I.src.obj m = a ∧ I.tgt.obj m = b }
  Cell m n f g := { α : m.val ⟶ n.val //
    I.src.map α = eqToHom m.property.1 ≫ f ≫ eqToHom n.property.1.symm ∧
    I.tgt.map α = eqToHom m.property.2 ≫ g ≫ eqToHom n.property.2.symm }
  looseId a := ⟨I.unit.obj a, I.src_unit_obj a, I.tgt_unit_obj a⟩
  looseComp m n := ⟨I.comp.obj ⟨m.val, n.val, m.property.2.trans n.property.1.symm⟩,
    (I.src_comp_obj _).trans m.property.1, (I.tgt_comp_obj _).trans n.property.2⟩
  cellId m := ⟨𝟙 m.val, by simp, by simp⟩
  vcomp α β hf hg := ⟨α.val ≫ β.val,
    by rw [Functor.map_comp, α.property.1, β.property.1]; simp [← hf],
    by rw [Functor.map_comp, α.property.2, β.property.2]; simp [← hg]⟩
  unitCell f := ⟨I.unit.map f, I.src_unit_map f, I.tgt_unit_map f⟩
  hcomp α β := ⟨I.comp.map ⟨α.val, β.val, by rw [α.property.2, β.property.1]; simp⟩,
    by rw [I.src_comp_map, α.property.1]; simp,
    by rw [I.tgt_comp_map, β.property.2]; simp⟩
  leftUnitor m :=
    ⟨eqToHom (ofInternal_leftUnitor_obj_eq I m.val m.property.1).symm ≫
      I.leftUnitor.hom.app m.val,
    by rw [Functor.map_comp, eqToHom_map, I.src_map_leftUnitor]; simp,
    by rw [Functor.map_comp, eqToHom_map, I.tgt_map_leftUnitor]; simp⟩
  leftUnitorInv m :=
    ⟨I.leftUnitor.inv.app m.val ≫ eqToHom (ofInternal_leftUnitor_obj_eq I m.val m.property.1),
    by rw [Functor.map_comp, eqToHom_map, I.src_map_leftUnitor_inv]; simp,
    by rw [Functor.map_comp, eqToHom_map, I.tgt_map_leftUnitor_inv]; simp⟩
  rightUnitor m :=
    ⟨eqToHom (ofInternal_rightUnitor_obj_eq I m.val m.property.2).symm ≫
      I.rightUnitor.hom.app m.val,
    by rw [Functor.map_comp, eqToHom_map, I.src_map_rightUnitor]; simp,
    by rw [Functor.map_comp, eqToHom_map, I.tgt_map_rightUnitor]; simp⟩
  rightUnitorInv m :=
    ⟨I.rightUnitor.inv.app m.val ≫ eqToHom (ofInternal_rightUnitor_obj_eq I m.val m.property.2),
    by rw [Functor.map_comp, eqToHom_map, I.src_map_rightUnitor_inv]; simp,
    by rw [Functor.map_comp, eqToHom_map, I.tgt_map_rightUnitor_inv]; simp⟩
  associator m n p :=
    ⟨I.associator.hom.app ⟨m.val, n.val, p.val,
      m.property.2.trans n.property.1.symm, n.property.2.trans p.property.1.symm⟩,
    by rw [I.src_map_associator]; simp, by rw [I.tgt_map_associator]; simp⟩
  associatorInv m n p :=
    ⟨I.associator.inv.app ⟨m.val, n.val, p.val,
      m.property.2.trans n.property.1.symm, n.property.2.trans p.property.1.symm⟩,
    by rw [I.src_map_associator_inv]; simp, by rw [I.tgt_map_associator_inv]; simp⟩

end OfInternalStruct

namespace InternalPseudoDoubleCategory

section OfInternalAccessors

variable {D₀ : Type u} [Category.{v} D₀] {D₁ : Type w} [Category.{x} D₁]
variable (I : _root_.TauCeti.InternalPseudoDoubleCategory.{u, v, w, x} D₀ D₁)

/-- Underlying object in `D₁` of a loose arrow in `PseudoDoubleCategoryStruct.ofInternal I`. -/
@[expose, reducible]
def looseVal {a b : D₀} (m : (PseudoDoubleCategoryStruct.ofInternal I).Loose a b) : D₁ :=
  m.val

/-- Endpoint projections for `looseVal I m`. -/
theorem looseVal_prop {a b : D₀}
    (m : (PseudoDoubleCategoryStruct.ofInternal I).Loose a b) :
    I.src.obj (I.looseVal m) = a ∧ I.tgt.obj (I.looseVal m) = b :=
  m.property

/-- Construct a loose arrow from an internal object with specified endpoints.
Its underlying object computes definitionally so it can be used in the type of `cellMk`. -/
@[expose, reducible]
def looseMk {a b : D₀} (m : D₁) (ha : I.src.obj m = a) (hb : I.tgt.obj m = b) :
    (PseudoDoubleCategoryStruct.ofInternal I).Loose a b :=
  ⟨m, ha, hb⟩

@[simp]
theorem looseVal_looseMk {a b : D₀} (m : D₁)
    (ha : I.src.obj m = a) (hb : I.tgt.obj m = b) :
    I.looseVal (I.looseMk m ha hb) = m := (rfl)

/-- Loose arrows are determined by their underlying internal objects. -/
theorem loose_ext {a b : D₀} {m n : (PseudoDoubleCategoryStruct.ofInternal I).Loose a b}
    (h : I.looseVal m = I.looseVal n) : m = n :=
  Subtype.ext h

theorem looseMk_looseVal {a b : D₀} (m : (PseudoDoubleCategoryStruct.ofInternal I).Loose a b) :
    I.looseMk (I.looseVal m) (I.looseVal_prop m).1 (I.looseVal_prop m).2 = m :=
  I.loose_ext rfl

/-- Underlying morphism in `D₁` of a cell in `PseudoDoubleCategoryStruct.ofInternal I`. -/
@[expose, reducible]
def cellVal {a b c d : D₀}
    {m : (PseudoDoubleCategoryStruct.ofInternal I).Loose a b}
    {n : (PseudoDoubleCategoryStruct.ofInternal I).Loose c d}
    {f : a ⟶ c} {g : b ⟶ d}
    (α : (PseudoDoubleCategoryStruct.ofInternal I).Cell m n f g) :
    I.looseVal m ⟶ I.looseVal n :=
  α.val

/-- Frame projections for `cellVal I α`. -/
theorem cellVal_prop {a b c d : D₀}
    {m : (PseudoDoubleCategoryStruct.ofInternal I).Loose a b}
    {n : (PseudoDoubleCategoryStruct.ofInternal I).Loose c d}
    {f : a ⟶ c} {g : b ⟶ d}
    (α : (PseudoDoubleCategoryStruct.ofInternal I).Cell m n f g) :
    I.src.map (I.cellVal α) =
        eqToHom (I.looseVal_prop m).1 ≫ f ≫ eqToHom (I.looseVal_prop n).1.symm ∧
      I.tgt.map (I.cellVal α) =
        eqToHom (I.looseVal_prop m).2 ≫ g ≫ eqToHom (I.looseVal_prop n).2.symm :=
  α.property

/-- Two cells of `PseudoDoubleCategoryStruct.ofInternal I` are equal when their underlying
morphisms in `D₁` agree. -/
theorem cell_ext {a b c d : D₀}
    {m : (PseudoDoubleCategoryStruct.ofInternal I).Loose a b}
    {n : (PseudoDoubleCategoryStruct.ofInternal I).Loose c d}
    {f : a ⟶ c} {g : b ⟶ d}
    {α β : (PseudoDoubleCategoryStruct.ofInternal I).Cell m n f g}
    (h : I.cellVal α = I.cellVal β) : α = β :=
  Subtype.ext h

/-- Two cells in `PseudoDoubleCategoryStruct.ofInternal I` are heterogeneously equal when their
frames are equal and their underlying morphisms in `D₁` agree. -/
theorem cell_heq_of_val_eq {a b c d : D₀}
    {m : (PseudoDoubleCategoryStruct.ofInternal I).Loose a b}
    {n : (PseudoDoubleCategoryStruct.ofInternal I).Loose c d}
    {f f' : a ⟶ c} {g g' : b ⟶ d}
    {α : (PseudoDoubleCategoryStruct.ofInternal I).Cell m n f g}
    {β : (PseudoDoubleCategoryStruct.ofInternal I).Cell m n f' g'}
    (hf : f = f') (hg : g = g') (h : I.cellVal α = I.cellVal β) : α ≍ β := by
  subst hf hg
  exact heq_of_eq (I.cell_ext h)

/-- Construct a cell from an internal morphism satisfying the two frame equations. -/
def cellMk {a b c d : D₀}
    {m : (PseudoDoubleCategoryStruct.ofInternal I).Loose a b}
    {n : (PseudoDoubleCategoryStruct.ofInternal I).Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : I.looseVal m ⟶ I.looseVal n)
    (hf : I.src.map α =
      eqToHom (I.looseVal_prop m).1 ≫ f ≫ eqToHom (I.looseVal_prop n).1.symm)
    (hg : I.tgt.map α =
      eqToHom (I.looseVal_prop m).2 ≫ g ≫ eqToHom (I.looseVal_prop n).2.symm) :
    (PseudoDoubleCategoryStruct.ofInternal I).Cell m n f g :=
  ⟨α, hf, hg⟩

@[simp]
theorem cellVal_cellMk {a b c d : D₀}
    {m : (PseudoDoubleCategoryStruct.ofInternal I).Loose a b}
    {n : (PseudoDoubleCategoryStruct.ofInternal I).Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : I.looseVal m ⟶ I.looseVal n)
    (hf : I.src.map α =
      eqToHom (I.looseVal_prop m).1 ≫ f ≫ eqToHom (I.looseVal_prop n).1.symm)
    (hg : I.tgt.map α =
      eqToHom (I.looseVal_prop m).2 ≫ g ≫ eqToHom (I.looseVal_prop n).2.symm) :
    I.cellVal (I.cellMk α hf hg) = α := (rfl)

@[simp]
theorem cellMk_cellVal {a b c d : D₀}
    {m : (PseudoDoubleCategoryStruct.ofInternal I).Loose a b}
    {n : (PseudoDoubleCategoryStruct.ofInternal I).Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : (PseudoDoubleCategoryStruct.ofInternal I).Cell m n f g) :
    I.cellMk (I.cellVal α) (I.cellVal_prop α).1 (I.cellVal_prop α).2 = α :=
  I.cell_ext rfl

@[simp]
theorem ofInternal_looseId_val (a : D₀) :
    I.looseVal ((PseudoDoubleCategoryStruct.ofInternal I).looseId a) = I.unit.obj a := (rfl)

@[simp]
theorem ofInternal_looseComp_val {a b c : D₀}
    (m : (PseudoDoubleCategoryStruct.ofInternal I).Loose a b)
    (n : (PseudoDoubleCategoryStruct.ofInternal I).Loose b c) :
    I.looseVal ((PseudoDoubleCategoryStruct.ofInternal I).looseComp m n) =
      I.comp.obj ⟨I.looseVal m, I.looseVal n,
        (I.looseVal_prop m).2.trans (I.looseVal_prop n).1.symm⟩ := (rfl)

@[simp]
theorem ofInternal_cellId_val {a b : D₀}
    (m : (PseudoDoubleCategoryStruct.ofInternal I).Loose a b) :
    I.cellVal ((PseudoDoubleCategoryStruct.ofInternal I).cellId m) = 𝟙 (I.looseVal m) := (rfl)

@[simp]
theorem ofInternal_vcomp_val {a b c d e e' : D₀}
    {m : (PseudoDoubleCategoryStruct.ofInternal I).Loose a b}
    {n : (PseudoDoubleCategoryStruct.ofInternal I).Loose c d}
    {p : (PseudoDoubleCategoryStruct.ofInternal I).Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'} {f'' : a ⟶ e} {g'' : b ⟶ e'}
    (α : (PseudoDoubleCategoryStruct.ofInternal I).Cell m n f g)
    (β : (PseudoDoubleCategoryStruct.ofInternal I).Cell n p f' g')
    (hf : f ≫ f' = f'') (hg : g ≫ g' = g'') :
    I.cellVal ((PseudoDoubleCategoryStruct.ofInternal I).vcomp α β hf hg) =
      I.cellVal α ≫ I.cellVal β := (rfl)

@[simp]
theorem ofInternal_unitCell_val {a c : D₀} (f : a ⟶ c) :
    I.cellVal ((PseudoDoubleCategoryStruct.ofInternal I).unitCell f) = I.unit.map f := (rfl)

@[simp]
theorem ofInternal_hcomp_val {a b c a' b' c' : D₀}
    {m : (PseudoDoubleCategoryStruct.ofInternal I).Loose a b}
    {m' : (PseudoDoubleCategoryStruct.ofInternal I).Loose b c}
    {n : (PseudoDoubleCategoryStruct.ofInternal I).Loose a' b'}
    {n' : (PseudoDoubleCategoryStruct.ofInternal I).Loose b' c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (α : (PseudoDoubleCategoryStruct.ofInternal I).Cell m n f g)
    (β : (PseudoDoubleCategoryStruct.ofInternal I).Cell m' n' g h) :
    I.cellVal ((PseudoDoubleCategoryStruct.ofInternal I).hcomp α β) =
      I.comp.map ⟨I.cellVal α, I.cellVal β,
        by rw [(I.cellVal_prop α).2, (I.cellVal_prop β).1]; simp⟩ := (rfl)

@[simp]
theorem ofInternal_leftUnitor_val {a b : D₀}
    (m : (PseudoDoubleCategoryStruct.ofInternal I).Loose a b) :
    I.cellVal ((PseudoDoubleCategoryStruct.ofInternal I).leftUnitor m) =
      eqToHom (ofInternal_leftUnitor_obj_eq I (I.looseVal m) (I.looseVal_prop m).1).symm ≫
        I.leftUnitor.hom.app (I.looseVal m) := (rfl)

@[simp]
theorem ofInternal_leftUnitorInv_val {a b : D₀}
    (m : (PseudoDoubleCategoryStruct.ofInternal I).Loose a b) :
    I.cellVal ((PseudoDoubleCategoryStruct.ofInternal I).leftUnitorInv m) =
      I.leftUnitor.inv.app (I.looseVal m) ≫
        eqToHom (ofInternal_leftUnitor_obj_eq I (I.looseVal m) (I.looseVal_prop m).1) := (rfl)

@[simp]
theorem ofInternal_rightUnitor_val {a b : D₀}
    (m : (PseudoDoubleCategoryStruct.ofInternal I).Loose a b) :
    I.cellVal ((PseudoDoubleCategoryStruct.ofInternal I).rightUnitor m) =
      eqToHom (ofInternal_rightUnitor_obj_eq I (I.looseVal m) (I.looseVal_prop m).2).symm ≫
        I.rightUnitor.hom.app (I.looseVal m) := (rfl)

@[simp]
theorem ofInternal_rightUnitorInv_val {a b : D₀}
    (m : (PseudoDoubleCategoryStruct.ofInternal I).Loose a b) :
    I.cellVal ((PseudoDoubleCategoryStruct.ofInternal I).rightUnitorInv m) =
      I.rightUnitor.inv.app (I.looseVal m) ≫
        eqToHom (ofInternal_rightUnitor_obj_eq I (I.looseVal m) (I.looseVal_prop m).2) := (rfl)

@[simp]
theorem ofInternal_associator_val {a b c d : D₀}
    (m : (PseudoDoubleCategoryStruct.ofInternal I).Loose a b)
    (n : (PseudoDoubleCategoryStruct.ofInternal I).Loose b c)
    (p : (PseudoDoubleCategoryStruct.ofInternal I).Loose c d) :
    I.cellVal ((PseudoDoubleCategoryStruct.ofInternal I).associator m n p) =
      I.associator.hom.app ⟨I.looseVal m, I.looseVal n, I.looseVal p,
        (I.looseVal_prop m).2.trans (I.looseVal_prop n).1.symm,
        (I.looseVal_prop n).2.trans (I.looseVal_prop p).1.symm⟩ := (rfl)

@[simp]
theorem ofInternal_associatorInv_val {a b c d : D₀}
    (m : (PseudoDoubleCategoryStruct.ofInternal I).Loose a b)
    (n : (PseudoDoubleCategoryStruct.ofInternal I).Loose b c)
    (p : (PseudoDoubleCategoryStruct.ofInternal I).Loose c d) :
    I.cellVal ((PseudoDoubleCategoryStruct.ofInternal I).associatorInv m n p) =
      I.associator.inv.app ⟨I.looseVal m, I.looseVal n, I.looseVal p,
        (I.looseVal_prop m).2.trans (I.looseVal_prop n).1.symm,
        (I.looseVal_prop n).2.trans (I.looseVal_prop p).1.symm⟩ := (rfl)

end OfInternalAccessors

section OfInternalLaws

variable {D₀ : Type u} [Category.{v} D₀] {D₁ : Type w} [Category.{x} D₁]
variable (I : _root_.TauCeti.InternalPseudoDoubleCategory.{u, v, w, x} D₀ D₁)

/-- Naturality of `leftUnitor` in `PseudoDoubleCategoryStruct.ofInternal I`. -/
theorem ofInternal_leftUnitor_naturality {a b c d : D₀}
    {m : (PseudoDoubleCategoryStruct.ofInternal I).Loose a b}
    {n : (PseudoDoubleCategoryStruct.ofInternal I).Loose c d}
    {f : a ⟶ c} {g : b ⟶ d}
    (α : (PseudoDoubleCategoryStruct.ofInternal I).Cell m n f g) :
    (PseudoDoubleCategoryStruct.ofInternal I).vcomp
      ((PseudoDoubleCategoryStruct.ofInternal I).hcomp
        ((PseudoDoubleCategoryStruct.ofInternal I).unitCell f) α)
      ((PseudoDoubleCategoryStruct.ofInternal I).leftUnitor n)
      (Category.comp_id f) (Category.comp_id g) =
    (PseudoDoubleCategoryStruct.ofInternal I).vcomp
      ((PseudoDoubleCategoryStruct.ofInternal I).leftUnitor m) α
      (Category.id_comp f) (Category.id_comp g) := by
  rcases m with ⟨m, rfl, rfl⟩
  rcases n with ⟨n, rfl, rfl⟩
  rcases α with ⟨α, hf, hg⟩
  have hf' : I.src.map α = f := by simpa using hf
  subst hf'
  apply I.cell_ext
  simp only [ofInternal_vcomp_val, ofInternal_hcomp_val, ofInternal_unitCell_val,
    ofInternal_leftUnitor_val]
  simp only [eqToHom_refl, Category.id_comp]
  exact I.leftUnitor.hom.naturality α

/-- Naturality of `rightUnitor` in `PseudoDoubleCategoryStruct.ofInternal I`. -/
theorem ofInternal_rightUnitor_naturality {a b c d : D₀}
    {m : (PseudoDoubleCategoryStruct.ofInternal I).Loose a b}
    {n : (PseudoDoubleCategoryStruct.ofInternal I).Loose c d}
    {f : a ⟶ c} {g : b ⟶ d}
    (α : (PseudoDoubleCategoryStruct.ofInternal I).Cell m n f g) :
    (PseudoDoubleCategoryStruct.ofInternal I).vcomp
      ((PseudoDoubleCategoryStruct.ofInternal I).hcomp
        α ((PseudoDoubleCategoryStruct.ofInternal I).unitCell g))
      ((PseudoDoubleCategoryStruct.ofInternal I).rightUnitor n)
      (Category.comp_id f) (Category.comp_id g) =
    (PseudoDoubleCategoryStruct.ofInternal I).vcomp
      ((PseudoDoubleCategoryStruct.ofInternal I).rightUnitor m) α
      (Category.id_comp f) (Category.id_comp g) := by
  rcases m with ⟨m, rfl, rfl⟩
  rcases n with ⟨n, rfl, rfl⟩
  rcases α with ⟨α, hf, hg⟩
  have hg' : I.tgt.map α = g := by simpa using hg
  subst hg'
  apply I.cell_ext
  simp only [ofInternal_vcomp_val, ofInternal_hcomp_val, ofInternal_unitCell_val,
    ofInternal_rightUnitor_val]
  simp only [eqToHom_refl, Category.id_comp]
  exact I.rightUnitor.hom.naturality α

/-- The triangle identity for `PseudoDoubleCategoryStruct.ofInternal I`. -/
theorem ofInternal_triangle {a b c : D₀}
    (m : (PseudoDoubleCategoryStruct.ofInternal I).Loose a b)
    (n : (PseudoDoubleCategoryStruct.ofInternal I).Loose b c) :
    (PseudoDoubleCategoryStruct.ofInternal I).vcomp
      ((PseudoDoubleCategoryStruct.ofInternal I).associator m
        ((PseudoDoubleCategoryStruct.ofInternal I).looseId b) n)
      ((PseudoDoubleCategoryStruct.ofInternal I).hcomp
        ((PseudoDoubleCategoryStruct.ofInternal I).cellId m)
        ((PseudoDoubleCategoryStruct.ofInternal I).leftUnitor n))
      (Category.id_comp _) (Category.id_comp _) =
    (PseudoDoubleCategoryStruct.ofInternal I).hcomp
      ((PseudoDoubleCategoryStruct.ofInternal I).rightUnitor m)
      ((PseudoDoubleCategoryStruct.ofInternal I).cellId n) := by
  rcases m with ⟨m, rfl, rfl⟩
  rcases n with ⟨n, hn, rfl⟩
  apply I.cell_ext
  simp only [ofInternal_vcomp_val, ofInternal_associator_val, ofInternal_hcomp_val,
    ofInternal_cellId_val, ofInternal_leftUnitor_val, ofInternal_rightUnitor_val,
    eqToHom_refl, Category.id_comp]
  dsimp only [looseVal]
  let X : StrictCategoricalPullback I.tgt I.src := ⟨m, n, hn.symm⟩
  let φR : StrictCategoricalPullback.Hom (I.pairRight.obj (I.rightUnitTriple X)) X :=
    ⟨𝟙 m, I.leftUnitor.hom.app n, by dsimp [X]; simp [I.src_map_leftUnitor]⟩
  have hL : I.comp.map (⟨𝟙 m,
      eqToHom (ofInternal_leftUnitor_obj_eq I n hn).symm ≫ I.leftUnitor.hom.app n,
      by dsimp [X]; simp [I.src_map_leftUnitor, eqToHom_map]⟩ :
      StrictCategoricalPullback.Hom (I.pairRight.obj (I.leftUnitTriple X)) X) =
      eqToHom (congrArg (I.pairRight ⋙ I.comp).obj
        (I.leftUnitTriple_eq_rightUnitTriple X)) ≫ I.comp.map φR := by
    have hpair : (⟨𝟙 m,
        eqToHom (ofInternal_leftUnitor_obj_eq I n hn).symm ≫ I.leftUnitor.hom.app n,
        by dsimp [X]; simp [I.src_map_leftUnitor, eqToHom_map]⟩ :
        StrictCategoricalPullback.Hom (I.pairRight.obj (I.leftUnitTriple X)) X) =
        eqToHom (congrArg I.pairRight.obj (I.leftUnitTriple_eq_rightUnitTriple X)) ≫ φR :=
      StrictCategoricalPullback.hom_ext (by simp [φR]) (by simp [φR])
    rw [hpair, I.comp.map_comp, eqToHom_map]
  rw [hL]
  exact I.triangle X

/-- The interchange law for `PseudoDoubleCategoryStruct.ofInternal I`. -/
theorem ofInternal_interchange {a b c a' b' c' a'' b'' c'' : D₀}
    {m : (PseudoDoubleCategoryStruct.ofInternal I).Loose a b}
    {m' : (PseudoDoubleCategoryStruct.ofInternal I).Loose b c}
    {n : (PseudoDoubleCategoryStruct.ofInternal I).Loose a' b'}
    {n' : (PseudoDoubleCategoryStruct.ofInternal I).Loose b' c'}
    {p : (PseudoDoubleCategoryStruct.ofInternal I).Loose a'' b''}
    {p' : (PseudoDoubleCategoryStruct.ofInternal I).Loose b'' c''}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    {f' : a' ⟶ a''} {g' : b' ⟶ b''} {h' : c' ⟶ c''} {f'' : a ⟶ a''} {g'' : b ⟶ b''} {h'' : c ⟶ c''}
    (α : (PseudoDoubleCategoryStruct.ofInternal I).Cell m n f g)
    (α' : (PseudoDoubleCategoryStruct.ofInternal I).Cell n p f' g')
    (β : (PseudoDoubleCategoryStruct.ofInternal I).Cell m' n' g h)
    (β' : (PseudoDoubleCategoryStruct.ofInternal I).Cell n' p' g' h')
    (hf : f ≫ f' = f'') (hg : g ≫ g' = g'') (hh : h ≫ h' = h'') :
    (PseudoDoubleCategoryStruct.ofInternal I).hcomp
      ((PseudoDoubleCategoryStruct.ofInternal I).vcomp α α' hf hg)
      ((PseudoDoubleCategoryStruct.ofInternal I).vcomp β β' hg hh) =
    (PseudoDoubleCategoryStruct.ofInternal I).vcomp
      ((PseudoDoubleCategoryStruct.ofInternal I).hcomp α β)
      ((PseudoDoubleCategoryStruct.ofInternal I).hcomp α' β') hf hh := by
  apply I.cell_ext
  let P : StrictCategoricalPullback I.tgt I.src :=
    ⟨m.val, m'.val, m.property.2.trans m'.property.1.symm⟩
  let Q : StrictCategoricalPullback I.tgt I.src :=
    ⟨n.val, n'.val, n.property.2.trans n'.property.1.symm⟩
  let R : StrictCategoricalPullback I.tgt I.src :=
    ⟨p.val, p'.val, p.property.2.trans p'.property.1.symm⟩
  exact I.comp.map_comp
    (⟨α.val, β.val, by rw [α.property.2, β.property.1]; simp⟩ : StrictCategoricalPullback.Hom P Q)
    (⟨α'.val, β'.val, by rw [α'.property.2, β'.property.1]; simp⟩ :
      StrictCategoricalPullback.Hom Q R)

/-- Naturality of `associator` in `PseudoDoubleCategoryStruct.ofInternal I`. -/
theorem ofInternal_associator_naturality {a b c d a' b' c' d' : D₀}
    {m : (PseudoDoubleCategoryStruct.ofInternal I).Loose a b}
    {m' : (PseudoDoubleCategoryStruct.ofInternal I).Loose b c}
    {m'' : (PseudoDoubleCategoryStruct.ofInternal I).Loose c d}
    {n : (PseudoDoubleCategoryStruct.ofInternal I).Loose a' b'}
    {n' : (PseudoDoubleCategoryStruct.ofInternal I).Loose b' c'}
    {n'' : (PseudoDoubleCategoryStruct.ofInternal I).Loose c' d'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'} {k : d ⟶ d'}
    (α : (PseudoDoubleCategoryStruct.ofInternal I).Cell m n f g)
    (β : (PseudoDoubleCategoryStruct.ofInternal I).Cell m' n' g h)
    (γ : (PseudoDoubleCategoryStruct.ofInternal I).Cell m'' n'' h k) :
    (PseudoDoubleCategoryStruct.ofInternal I).vcomp
      ((PseudoDoubleCategoryStruct.ofInternal I).hcomp
        ((PseudoDoubleCategoryStruct.ofInternal I).hcomp α β) γ)
      ((PseudoDoubleCategoryStruct.ofInternal I).associator n n' n'')
      (Category.comp_id f) (Category.comp_id k) =
    (PseudoDoubleCategoryStruct.ofInternal I).vcomp
      ((PseudoDoubleCategoryStruct.ofInternal I).associator m m' m'')
      ((PseudoDoubleCategoryStruct.ofInternal I).hcomp α
        ((PseudoDoubleCategoryStruct.ofInternal I).hcomp β γ))
      (Category.id_comp f) (Category.id_comp k) := by
  apply I.cell_ext
  let X : ComposableTriple I.src I.tgt :=
    ⟨m.val, m'.val, m''.val, m.property.2.trans m'.property.1.symm,
      m'.property.2.trans m''.property.1.symm⟩
  let Y : ComposableTriple I.src I.tgt :=
    ⟨n.val, n'.val, n''.val, n.property.2.trans n'.property.1.symm,
      n'.property.2.trans n''.property.1.symm⟩
  exact I.associator.hom.naturality
    (⟨α.val, β.val, γ.val, by rw [α.property.2, β.property.1]; simp,
      by rw [β.property.2, γ.property.1]; simp⟩ : ComposableTriple.Hom X Y)

/-- The pentagon identity for `PseudoDoubleCategoryStruct.ofInternal I`. -/
theorem ofInternal_pentagon {a b c d e : D₀}
    (m : (PseudoDoubleCategoryStruct.ofInternal I).Loose a b)
    (n : (PseudoDoubleCategoryStruct.ofInternal I).Loose b c)
    (p : (PseudoDoubleCategoryStruct.ofInternal I).Loose c d)
    (q : (PseudoDoubleCategoryStruct.ofInternal I).Loose d e) :
    let _inst := PseudoDoubleCategoryStruct.ofInternal I
    vcomp
        (vcomp (hcomp (PseudoDoubleCategoryStruct.associator m n p) (cellId q))
          (PseudoDoubleCategoryStruct.associator m (looseComp n p) q)
          (Category.id_comp _) (Category.id_comp _))
        (hcomp (cellId m) (PseudoDoubleCategoryStruct.associator n p q))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (PseudoDoubleCategoryStruct.associator (looseComp m n) p q)
        (PseudoDoubleCategoryStruct.associator m n (looseComp p q))
        (Category.id_comp _) (Category.id_comp _) := by
  let _inst := PseudoDoubleCategoryStruct.ofInternal I
  apply I.cell_ext
  simp only [ofInternal_vcomp_val, ofInternal_hcomp_val, ofInternal_associator_val,
    ofInternal_cellId_val]
  rw [Category.assoc]
  exact I.pentagon
    ((I.looseVal_prop m).2.trans (I.looseVal_prop n).1.symm)
    ((I.looseVal_prop n).2.trans (I.looseVal_prop p).1.symm)
    ((I.looseVal_prop p).2.trans (I.looseVal_prop q).1.symm)

end OfInternalLaws

end InternalPseudoDoubleCategory

/-- Construct a `PseudoDoubleCategory D₀` from an internal pseudo double category
`I : InternalPseudoDoubleCategory D₀ D₁` (Shulman, Definition 2.1). -/
@[expose, reducible]
def PseudoDoubleCategory.ofInternal {D₀ : Type u} [Category.{v} D₀]
    {D₁ : Type w} [Category.{x} D₁]
    (I : InternalPseudoDoubleCategory.{u, v, w, x} D₀ D₁) :
    PseudoDoubleCategory.{u, v, w, x} D₀ where
  toPseudoDoubleCategoryStruct := PseudoDoubleCategoryStruct.ofInternal I
  id_vcomp α := I.cell_ext (Category.id_comp (I.cellVal α))
  vcomp_id α := I.cell_ext (Category.comp_id (I.cellVal α))
  vcomp_assoc α β γ _ _ _ _ _ _ _ _ :=
    I.cell_ext (Category.assoc (I.cellVal α) (I.cellVal β) (I.cellVal γ))
  unitCell_id a := I.cell_ext (I.unit.map_id a)
  unitCell_comp f g h := I.cell_ext (by subst h; exact (I.unit.map_comp f g).symm)
  hcomp_cellId m m' := I.cell_ext (I.comp.map_id _)
  interchange := InternalPseudoDoubleCategory.ofInternal_interchange I
  leftUnitor_vcomp_inv m := I.cell_ext (by simp)
  leftUnitorInv_vcomp m := I.cell_ext (by simp)
  rightUnitor_vcomp_inv m := I.cell_ext (by simp)
  rightUnitorInv_vcomp m := I.cell_ext (by simp)
  associator_vcomp_inv m n p := I.cell_ext (I.associator.hom_inv_id_app _)
  associatorInv_vcomp m n p := I.cell_ext (I.associator.inv_hom_id_app _)
  leftUnitor_naturality := InternalPseudoDoubleCategory.ofInternal_leftUnitor_naturality I
  rightUnitor_naturality := InternalPseudoDoubleCategory.ofInternal_rightUnitor_naturality I
  associator_naturality := InternalPseudoDoubleCategory.ofInternal_associator_naturality I
  pentagon := InternalPseudoDoubleCategory.ofInternal_pentagon I
  triangle := InternalPseudoDoubleCategory.ofInternal_triangle I

section OfInternalSimp

open InternalPseudoDoubleCategory

variable {D₀ : Type u} [Category.{v} D₀] {D₁ : Type w} [Category.{x} D₁]
variable (I : InternalPseudoDoubleCategory.{u, v, w, x} D₀ D₁)

@[simp]
theorem PseudoDoubleCategory.ofInternal_loose_cast_val {a a' b b' : D₀}
    (m : (PseudoDoubleCategory.ofInternal I).Loose a b) (ha : a = a') (hb : b = b') :
    I.looseVal (@Loose.cast D₀ _ (PseudoDoubleCategory.ofInternal I).toPseudoDoubleCategoryStruct
      _ _ _ _ m ha hb) = I.looseVal m := by
  subst ha hb; rfl

@[simp]
theorem PseudoDoubleCategory.ofInternal_cell_cast_val {a b c d : D₀}
    {m : (PseudoDoubleCategory.ofInternal I).Loose a b}
    {n : (PseudoDoubleCategory.ofInternal I).Loose c d}
    {f f' : a ⟶ c} {g g' : b ⟶ d}
    (α : (PseudoDoubleCategory.ofInternal I).Cell m n f g) (hf : f = f') (hg : g = g') :
    I.cellVal (@Cell.cast D₀ _ (PseudoDoubleCategory.ofInternal I).toPseudoDoubleCategoryStruct
      _ _ _ _ _ _ _ _ _ _ α hf hg) = I.cellVal α := by
  subst hf hg; simp

end OfInternalSimp

end TauCeti
