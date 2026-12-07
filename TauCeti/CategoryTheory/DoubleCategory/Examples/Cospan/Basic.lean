/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Iso
public import Mathlib.CategoryTheory.Bicategory.Span.Basic
public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.CategoryTheory.IsoCat
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# The pseudo double category of cospans

Given a category `C` with pushouts, `TauCeti.CospanDbl C` is the pseudo double category whose
tight category is `C` (wrapped as a one-field structure so the loose bicategory remains separate),
whose loose arrows from `a` to `b` are cospans `a ⟶ s ⟵ b` (`TauCeti.CospanDbl.Cospan`), and whose
cells with frames `(f, g)` are morphisms between apexes commuting with the two legs
(`TauCeti.CospanDbl.Cell`). Loose composition is given by pushout of the middle legs.

## Main declarations

* `TauCeti.CospanDbl`: the tight object wrapper around `C`, with its category instance and
  strict equivalence `TauCeti.CospanDbl.categoryEquivalence : CospanDbl C ≌ C`.
* `TauCeti.CospanDbl.Cospan`: a cospan `a ⟶ apex ⟵ b` in `C`, with identity `Cospan.id` and
  pushout composition `Cospan.comp`.
* `TauCeti.CospanDbl.Cell`: framed morphisms of cospans over tight arrows `(f, g)`.
* `TauCeti.CospanDbl.instPseudoDoubleCategory`: the `PseudoDoubleCategory` instance on
  `CospanDbl C` when `[HasPushouts C]`.
* `TauCeti.CospanDbl.isIsoCell_iff`: a cell over invertible tight frames is invertible iff its
  underlying apex morphism is an isomorphism.
* `TauCeti.CospanDbl.looseHomEquivSpanOp`: equivalence between each globular hom-category
  `LooseHom a b` and `(Span ⊤ ⊤ (Opposite.op a.obj) (Opposite.op b.obj))ᵒᵖ`.

## References

* S. Niefield, *Span, cospan, and other double categories*, Theory and Applications of
  Categories **26** (2012), no. 26, 729–742 ([arXiv:1201.3789](https://arxiv.org/abs/1201.3789)),
  Example 2.7 and §3.
* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  §§2, 4.
-/

public section

universe u v

namespace TauCeti

open CategoryTheory Limits PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

/-- Object wrapper for the pseudo double category of cospans in `C`, keeping the tight category
structure separate from `LooseBicat (CospanDbl C)`. -/
@[ext]
structure CospanDbl (C : Type u) : Type u where
  /-- Constructor from an object of `C`. -/
  mk ::
  /-- The underlying object of `C`. -/
  obj : C

namespace CospanDbl

section Category

variable {C : Type u} [Category.{v} C]

/-- The tight category of `CospanDbl C`, induced from `C` by `CospanDbl.obj`. -/
instance instCategory : Category.{v} (CospanDbl C) :=
  inferInstanceAs (Category (InducedCategory C CospanDbl.obj))

/-- Tight morphisms in `CospanDbl C` are determined by their underlying morphisms in `C`. -/
@[ext]
theorem hom_ext {a b : CospanDbl C} {f g : a ⟶ b} (h : f.hom = g.hom) : f = g :=
  InducedCategory.hom_ext h

/-- View a morphism `f : a ⟶ b` in `C` as a tight morphism `mk a ⟶ mk b` in `CospanDbl C`.
The body is exposed so `mkHom` computes in cell frame signatures. -/
@[expose]
def mkHom {a b : C} (f : a ⟶ b) : mk a ⟶ mk b :=
  InducedCategory.homMk f

@[simp]
theorem hom_id (a : CospanDbl C) : (𝟙 a : a ⟶ a).hom = 𝟙 a.obj := (rfl)

@[simp]
theorem hom_comp {a b c : CospanDbl C} (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g).hom = f.hom ≫ g.hom := (rfl)

@[simp]
theorem hom_mkHom {a b : C} (f : a ⟶ b) : (mkHom f).hom = f := (rfl)

@[simp]
theorem mkHom_hom {a b : CospanDbl C} (f : a ⟶ b) : mkHom f.hom = f := (rfl)

@[simp]
theorem mkHom_inj {a b : C} {f g : a ⟶ b} : mkHom f = mkHom g ↔ f = g :=
  ⟨congrArg InducedCategory.Hom.hom, fun h => congrArg mkHom h⟩

@[simp]
theorem mkHom_id (a : C) : mkHom (𝟙 a) = 𝟙 (mk a) := (rfl)

@[simp]
theorem mkHom_comp {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    mkHom (f ≫ g) = mkHom f ≫ mkHom g := (rfl)

/-- The forgetful functor `CospanDbl C ⥤ C` on tight categories. The body is exposed so its
object and morphism maps compute in isomorphism and frame types. -/
@[expose]
def forgetFunctor : CospanDbl C ⥤ C :=
  inducedFunctor CospanDbl.obj

/-- The inclusion functor `C ⥤ CospanDbl C` on tight categories. The body is exposed so its
object map determines the types in `ofObjFunctor_map`. -/
@[expose]
def ofObjFunctor : C ⥤ CospanDbl C where
  obj a := mk a
  map f := mkHom f

@[simp]
theorem forgetFunctor_obj (a : CospanDbl C) : (forgetFunctor (C := C)).obj a = a.obj := (rfl)

@[simp]
theorem forgetFunctor_map {a b : CospanDbl C} (f : a ⟶ b) :
    (forgetFunctor (C := C)).map f = f.hom := (rfl)

@[simp]
theorem ofObjFunctor_obj (a : C) : (ofObjFunctor (C := C)).obj a = mk a := (rfl)

@[simp]
theorem ofObjFunctor_map {a b : C} (f : a ⟶ b) :
    (ofObjFunctor (C := C)).map f = mkHom f := (rfl)

/-- The tight category of `CospanDbl C` is equivalent (and strictly isomorphic) to `C`. -/
def categoryEquivalence : CospanDbl C ≌ C :=
  IsoCat.toEquivalence
    { functor := forgetFunctor
      inverse := ofObjFunctor
      unit_eq := Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)
      counit_eq := Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl) }

@[simp]
theorem categoryEquivalence_functor :
    (categoryEquivalence (C := C)).functor = forgetFunctor := (rfl)

@[simp]
theorem categoryEquivalence_inverse :
    (categoryEquivalence (C := C)).inverse = ofObjFunctor := (rfl)

instance isIso_hom {a b : CospanDbl C} (f : a ⟶ b) [IsIso f] : IsIso f.hom :=
  forgetFunctor.map_isIso f

instance isIso_mkHom {a b : C} (f : a ⟶ b) [IsIso f] : IsIso (mkHom f) :=
  ofObjFunctor.map_isIso f

theorem isIso_of_isIso_hom {a b : CospanDbl C} (f : a ⟶ b) [IsIso f.hom] : IsIso f := by
  have : IsIso ((inducedFunctor CospanDbl.obj).map f) := ‹IsIso f.hom›
  exact (fullyFaithfulInducedFunctor CospanDbl.obj).isIso_of_isIso_map f

@[simp]
theorem isIso_iff {a b : CospanDbl C} (f : a ⟶ b) : IsIso f ↔ IsIso f.hom :=
  ⟨fun _ => inferInstance, fun _ => isIso_of_isIso_hom f⟩

@[simp]
theorem hom_inv {a b : CospanDbl C} (f : a ⟶ b) [IsIso f] : (inv f).hom = inv f.hom :=
  forgetFunctor.map_inv f

@[simp]
theorem mkHom_inv {a b : C} (f : a ⟶ b) [IsIso f] : mkHom (inv f) = inv (mkHom f) :=
  ofObjFunctor.map_inv f

end Category

/-! ### Cospans and framed cospan cells -/

section Cospan

variable {C : Type u} [Category.{v} C]

/-- A cospan `a ⟶ apex ⟵ b` in `C`, forming a loose arrow from `a` to `b`. -/
structure Cospan (a b : C) : Type (max u v) where
  /-- The apex of the cospan. -/
  apex : C
  /-- The left leg of the cospan. -/
  left : a ⟶ apex
  /-- The right leg of the cospan. -/
  right : b ⟶ apex

namespace Cospan

/-- The identity cospan on an object `a`. Exposed and `implicit_reducible` so its apex and legs
compute in cell boundary types at implicit transparency. -/
@[expose, implicit_reducible]
def id (a : C) : Cospan a a where
  apex := a
  left := 𝟙 a
  right := 𝟙 a

@[simp]
theorem id_apex (a : C) : (Cospan.id a).apex = a := (rfl)

@[simp]
theorem id_left (a : C) : (Cospan.id a).left = 𝟙 a := (rfl)

@[simp]
theorem id_right (a : C) : (Cospan.id a).right = 𝟙 a := (rfl)

/-- Loose composition of cospans via pushout of the inner legs. Exposed and `implicit_reducible`
so its apex and legs compute in cell boundary types at implicit transparency. -/
@[expose, implicit_reducible]
noncomputable def comp {a b c : C} (S₁ : Cospan a b) (S₂ : Cospan b c)
    [HasPushout S₁.right S₂.left] : Cospan a c where
  apex := pushout S₁.right S₂.left
  left := S₁.left ≫ pushout.inl S₁.right S₂.left
  right := S₂.right ≫ pushout.inr S₁.right S₂.left

@[simp]
theorem comp_apex {a b c : C} (S₁ : Cospan a b) (S₂ : Cospan b c)
    [HasPushout S₁.right S₂.left] :
    (S₁.comp S₂).apex = pushout S₁.right S₂.left := (rfl)

@[simp]
theorem comp_left {a b c : C} (S₁ : Cospan a b) (S₂ : Cospan b c)
    [HasPushout S₁.right S₂.left] :
    (S₁.comp S₂).left = S₁.left ≫ pushout.inl S₁.right S₂.left := (rfl)

@[simp]
theorem comp_right {a b c : C} (S₁ : Cospan a b) (S₂ : Cospan b c)
    [HasPushout S₁.right S₂.left] :
    (S₁.comp S₂).right = S₂.right ≫ pushout.inr S₁.right S₂.left := (rfl)

end Cospan

/-- A framed cospan cell from `S₁` to `S₂` with tight frames `f : a ⟶ c` and `g : b ⟶ d`:
a morphism between apexes commuting with both legs. -/
@[ext]
structure Cell {a b c d : C} (S₁ : Cospan a b) (S₂ : Cospan c d) (f : a ⟶ c) (g : b ⟶ d) :
    Type v where
  /-- The underlying morphism between apexes. -/
  hom : S₁.apex ⟶ S₂.apex
  /-- Compatibility with the left legs and left tight frame. -/
  left_hom : S₁.left ≫ hom = f ≫ S₂.left := by cat_disch
  /-- Compatibility with the right legs and right tight frame. -/
  right_hom : S₁.right ≫ hom = g ≫ S₂.right := by cat_disch

attribute [reassoc (attr := simp)] Cell.left_hom Cell.right_hom

end Cospan

/-! ### Pseudo double category operations and axioms -/

section PseudoDoubleCategory

variable {C : Type u} [Category.{v} C] [HasPushouts C]

/-- The pseudo double category operations on `CospanDbl C`. -/
noncomputable instance instPseudoDoubleCategoryStruct :
    PseudoDoubleCategoryStruct.{u, v, max u v, v} (CospanDbl C) where
  Loose a b := Cospan a.obj b.obj
  Cell m n f g := CospanDbl.Cell m n f.hom g.hom
  looseId a := Cospan.id a.obj
  looseComp m n := m.comp n
  cellId m := ⟨𝟙 m.apex, by simp, by simp⟩
  vcomp α β hf hg :=
    ⟨α.hom ≫ β.hom,
      by
        have hhf : _ ≫ _ = _ := congrArg InducedCategory.Hom.hom hf
        rw [Cell.left_hom_assoc, Cell.left_hom, ← Category.assoc, hhf],
      by
        have hhg : _ ≫ _ = _ := congrArg InducedCategory.Hom.hom hg
        rw [Cell.right_hom_assoc, Cell.right_hom, ← Category.assoc, hhg]⟩
  unitCell f := ⟨f.hom, by simp, by simp⟩
  hcomp α β :=
    ⟨pushout.map _ _ _ _ α.hom β.hom _ α.right_hom.symm β.left_hom.symm, by simp, by simp⟩
  leftUnitor m := ⟨pushout.desc m.left (𝟙 m.apex) (by simp), by simp, by simp⟩
  leftUnitorInv m :=
    ⟨pushout.inr (Cospan.id _).right m.left,
      by
        simp only [Cospan.comp_left, Cospan.id_left, Category.id_comp]
        exact (pushout.condition (f := (Cospan.id _).right) (g := m.left)).symm,
      by simp⟩
  rightUnitor m := ⟨pushout.desc (𝟙 m.apex) m.right (by simp), by simp, by simp⟩
  rightUnitorInv m :=
    ⟨pushout.inl m.right (Cospan.id _).left,
      by simp,
      by
        simp only [Cospan.comp_right, Cospan.id_right, Category.id_comp]
        exact pushout.condition (f := m.right) (g := (Cospan.id _).left)⟩
  associator m n p :=
    ⟨pushout.desc
        (pushout.desc (pushout.inl m.right (n.comp p).left)
          (pushout.inl n.right p.left ≫ pushout.inr m.right (n.comp p).left)
          (by simp only [Cospan.comp_left, ← Category.assoc, pushout.condition]))
        (pushout.inr n.right p.left ≫ pushout.inr m.right (n.comp p).left)
        (by simp [pushout.condition_assoc]),
      by simp, by simp⟩
  associatorInv m n p :=
    ⟨pushout.desc
        (pushout.inl m.right n.left ≫ pushout.inl (m.comp n).right p.left)
        (pushout.desc
          (pushout.inr m.right n.left ≫ pushout.inl (m.comp n).right p.left)
          (pushout.inr (m.comp n).right p.left)
          (by rw [← Category.assoc]; exact pushout.condition (f := (m.comp n).right) (g := p.left)))
        (by simp [pushout.condition_assoc]),
      by simp, by simp⟩

/-- Two cells in `CospanDbl C` are equal when their underlying apex morphisms agree. -/
@[ext]
theorem cell_ext {a b c d : CospanDbl C}
    {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    {α β : PseudoDoubleCategoryStruct.Cell m n f g} (h : α.hom = β.hom) : α = β :=
  Cell.ext h

@[simp]
theorem looseId_apex (a : CospanDbl C) : (looseId a).apex = a.obj := (rfl)

@[simp]
theorem looseId_left (a : CospanDbl C) : (looseId a).left = 𝟙 a.obj := (rfl)

@[simp]
theorem looseId_right (a : CospanDbl C) : (looseId a).right = 𝟙 a.obj := (rfl)

@[simp]
theorem looseComp_apex {a b c : CospanDbl C} (m : Loose a b) (n : Loose b c) :
    (m ⊙ n).apex = pushout m.right n.left := (rfl)

@[simp]
theorem looseComp_left {a b c : CospanDbl C} (m : Loose a b) (n : Loose b c) :
    (m ⊙ n).left = m.left ≫ pushout.inl m.right n.left := (rfl)

@[simp]
theorem looseComp_right {a b c : CospanDbl C} (m : Loose a b) (n : Loose b c) :
    (m ⊙ n).right = n.right ≫ pushout.inr m.right n.left := (rfl)

@[simp]
theorem cellId_hom {a b : CospanDbl C} (m : Loose a b) : (cellId m).hom = 𝟙 m.apex := (rfl)

@[simp]
theorem vcomp_hom {a b c d e e' : CospanDbl C} {m : Loose a b} {n : Loose c d}
    {p : Loose e e'} {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'}
    {f'' : a ⟶ e} {g'' : b ⟶ e'} (α : PseudoDoubleCategoryStruct.Cell m n f g)
    (β : PseudoDoubleCategoryStruct.Cell n p f' g') (hf : f ≫ f' = f'') (hg : g ≫ g' = g'') :
    (vcomp α β hf hg).hom = α.hom ≫ β.hom := (rfl)

@[simp]
theorem unitCell_hom {a c : CospanDbl C} (f : a ⟶ c) : (unitCell f).hom = f.hom := (rfl)

@[simp]
theorem hcomp_hom {a b c a' b' c' : CospanDbl C}
    {m : Loose a b} {m' : Loose b c} {n : Loose a' b'} {n' : Loose b' c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (α : PseudoDoubleCategoryStruct.Cell m n f g)
    (β : PseudoDoubleCategoryStruct.Cell m' n' g h) :
    (hcomp α β).hom =
      pushout.map m.right m'.left n.right n'.left α.hom β.hom g.hom
        α.right_hom.symm β.left_hom.symm := (rfl)

@[simp]
theorem leftUnitor_hom {a b : CospanDbl C} (m : Loose a b) :
    (leftUnitor m).hom = pushout.desc m.left (𝟙 m.apex) (by simp) := (rfl)

@[simp]
theorem leftUnitorInv_hom {a b : CospanDbl C} (m : Loose a b) :
    (leftUnitorInv m).hom = pushout.inr (looseId a).right m.left := (rfl)

@[simp]
theorem rightUnitor_hom {a b : CospanDbl C} (m : Loose a b) :
    (rightUnitor m).hom = pushout.desc (𝟙 m.apex) m.right (by simp) := (rfl)

@[simp]
theorem rightUnitorInv_hom {a b : CospanDbl C} (m : Loose a b) :
    (rightUnitorInv m).hom = pushout.inl m.right (looseId b).left := (rfl)

@[simp]
theorem associator_hom {a b c d : CospanDbl C}
    (m : Loose a b) (n : Loose b c) (p : Loose c d) :
    (associator m n p).hom =
      pushout.desc
        (pushout.desc (pushout.inl m.right (n ⊙ p).left)
          (pushout.inl n.right p.left ≫ pushout.inr m.right (n ⊙ p).left)
          (by simp only [looseComp_left, ← Category.assoc, pushout.condition]))
        (pushout.inr n.right p.left ≫ pushout.inr m.right (n ⊙ p).left)
        (by simp [pushout.condition_assoc]) := (rfl)

@[simp]
theorem associatorInv_hom {a b c d : CospanDbl C}
    (m : Loose a b) (n : Loose b c) (p : Loose c d) :
    (associatorInv m n p).hom =
      pushout.desc
        (pushout.inl m.right n.left ≫ pushout.inl (m ⊙ n).right p.left)
        (pushout.desc
          (pushout.inr m.right n.left ≫ pushout.inl (m ⊙ n).right p.left)
          (pushout.inr (m ⊙ n).right p.left)
          (by rw [← Category.assoc]; exact pushout.condition (f := (m ⊙ n).right) (g := p.left)))
        (by simp [pushout.condition_assoc]) := (rfl)

@[simp]
theorem cast_hom {a b c d : CospanDbl C} {m : Loose a b} {n : Loose c d}
    {f f' : a ⟶ c} {g g' : b ⟶ d} (α : PseudoDoubleCategoryStruct.Cell m n f g)
    (hf : f = f') (hg : g = g') : (α.cast hf hg).hom = α.hom := by
  subst hf hg
  rw [Cell.cast_rfl]

private theorem associator_naturality_aux {a b c d a' b' c' d' : CospanDbl C}
    {m : Loose a b} {m' : Loose b c} {m'' : Loose c d}
    {n : Loose a' b'} {n' : Loose b' c'} {n'' : Loose c' d'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'} {k : d ⟶ d'}
    (α : PseudoDoubleCategoryStruct.Cell m n f g)
    (β : PseudoDoubleCategoryStruct.Cell m' n' g h)
    (γ : PseudoDoubleCategoryStruct.Cell m'' n'' h k) :
    (hcomp (hcomp α β) γ).hom ≫ (associator n n' n'').hom =
      (associator m m' m'').hom ≫ (hcomp α (hcomp β γ)).hom := by
  apply pushout.hom_ext
  · apply pushout.hom_ext <;> simp
  · simp

private theorem pentagon_aux {a b c d e : CospanDbl C}
    (m : Loose a b) (n : Loose b c) (p : Loose c d) (q : Loose d e) :
    ((hcomp (associator m n p) (cellId q)).hom ≫ (associator m (n ⊙ p) q).hom) ≫
        (hcomp (cellId m) (associator n p q)).hom =
      (associator (m ⊙ n) p q).hom ≫ (associator m n (p ⊙ q)).hom := by
  apply pushout.hom_ext
  · apply pushout.hom_ext
    · apply pushout.hom_ext <;> simp
    · simp
  · simp

private theorem triangle_aux {a b c : CospanDbl C} (m : Loose a b) (n : Loose b c) :
    (associator m (looseId b) n).hom ≫ (hcomp (cellId m) (leftUnitor n)).hom =
      (hcomp (rightUnitor m) (cellId n)).hom := by
  apply pushout.hom_ext
  · apply pushout.hom_ext
    · simp
    · simp [pushout.condition.symm]
  · simp

private theorem cellId_looseComp_hom {a b c : CospanDbl C} (m : Loose a b) (n : Loose b c) :
    (cellId (m ⊙ n)).hom = 𝟙 (pushout m.right n.left) := rfl

/-- `CospanDbl C` is a pseudo double category whenever `C` has pushouts. -/
noncomputable instance instPseudoDoubleCategory :
    PseudoDoubleCategory.{u, v, max u v, v} (CospanDbl C) where
  id_vcomp α := by ext; simp
  vcomp_id α := by ext; simp
  vcomp_assoc α β γ _ _ _ _ _ _ _ _ := by ext; simp
  unitCell_id a := by ext; simp; rfl
  unitCell_comp f g h := by ext; exact congrArg InducedCategory.Hom.hom h
  hcomp_cellId m m' := by
    ext
    rw [cellId_looseComp_hom]
    apply pushout.hom_ext <;> simp
  interchange α α' β β' _ _ _ := by ext; apply pushout.hom_ext <;> simp
  leftUnitor_vcomp_inv {a _} m := by
    ext
    rw [cellId_looseComp_hom]
    apply pushout.hom_ext
    · simp only [vcomp_hom, leftUnitor_hom, leftUnitorInv_hom, pushout.inl_desc_assoc,
        Category.comp_id]
      simpa using (pushout.condition (f := (looseId a).right) (g := m.left)).symm
    · simp
  leftUnitorInv_vcomp m := by ext; simp
  rightUnitor_vcomp_inv {_ b} m := by
    ext
    rw [cellId_looseComp_hom]
    apply pushout.hom_ext
    · simp
    · simp only [vcomp_hom, rightUnitor_hom, rightUnitorInv_hom, pushout.inr_desc_assoc,
        Category.comp_id]
      simpa using pushout.condition (f := m.right) (g := (looseId b).left)
  rightUnitorInv_vcomp m := by ext; simp
  associator_vcomp_inv m n p := by
    ext
    rw [cellId_looseComp_hom]
    apply pushout.hom_ext
    · apply pushout.hom_ext <;> simp
    · simp
  associatorInv_vcomp m n p := by
    ext
    rw [cellId_looseComp_hom]
    apply pushout.hom_ext
    · simp
    · apply pushout.hom_ext <;> simp
  leftUnitor_naturality α := by ext; apply pushout.hom_ext <;> simp
  rightUnitor_naturality α := by ext; apply pushout.hom_ext <;> simp
  associator_naturality α β γ := by ext; exact associator_naturality_aux α β γ
  pentagon m n p q := by ext; exact pentagon_aux m n p q
  triangle m n := by ext; exact triangle_aux m n

/-- The identity morphism in `LooseHom a b` has identity apex morphism. -/
theorem globular_id_hom {a b : CospanDbl C} (m : LooseHom a b) :
    (𝟙 m : m ⟶ m).hom = 𝟙 m.apex := by
  simp [LooseHom.id_def]

/-- Composition in `LooseHom a b` acts by composition of apex morphisms. -/
theorem globular_comp_hom {a b : CospanDbl C} {m n p : LooseHom a b}
    (α : m ⟶ n) (β : n ⟶ p) : (α ≫ β).hom = α.hom ≫ β.hom := by
  simp [LooseHom.comp_def]

@[simp]
theorem globular_whiskerLeft_hom {a b c : CospanDbl C} (m : Loose a b) {n n' : Loose b c}
    (β : Globular n n') :
    (Globular.whiskerLeft m β).hom =
      pushout.map m.right n.left m.right n'.left (𝟙 m.apex) β.hom (𝟙 b.obj)
        (by simp) (by simp) := by
  simp [Globular.whiskerLeft_def]

@[simp]
theorem globular_whiskerRight_hom {a b c : CospanDbl C} {m m' : Loose a b}
    (α : Globular m m') (n : Loose b c) :
    (Globular.whiskerRight α n).hom =
      pushout.map m.right n.left m'.right n.left α.hom (𝟙 n.apex) (𝟙 b.obj)
        (by simp) (by simp) := by
  simp [Globular.whiskerRight_def]

/-! ### Invertibility of cells -/

section Iso

/-- A cell over invertible tight frames whose apex morphism is an isomorphism is invertible. -/
theorem isIsoCell_of_isIso_hom {a b c d : CospanDbl C} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} [IsIso f] [IsIso g]
    (α : PseudoDoubleCategoryStruct.Cell m n f g) [IsIso α.hom] :
    IsIsoCell α := by
  refine ⟨⟨⟨inv α.hom, ?_, ?_⟩, ?_, ?_⟩⟩
  · rw [IsIso.comp_inv_eq, Category.assoc, Cell.left_hom]
    simp
  · rw [IsIso.comp_inv_eq, Category.assoc, Cell.right_hom]
    simp
  · ext; simp
  · ext; simp

/-- A cell over invertible tight frames is invertible iff its apex morphism is an isomorphism. -/
@[simp]
theorem isIsoCell_iff {a b c d : CospanDbl C} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} [IsIso f] [IsIso g]
    (α : PseudoDoubleCategoryStruct.Cell m n f g) :
    IsIsoCell α ↔ IsIso α.hom := by
  constructor
  · intro h
    refine ⟨⟨(invCell α).hom, ?_, ?_⟩⟩
    · exact congrArg Cell.hom (vcomp_invCell α)
    · exact congrArg Cell.hom (invCell_vcomp α)
  · intro _
    exact isIsoCell_of_isIso_hom α

/-- A globular cell is an isomorphism in `LooseHom a b` iff its apex morphism is an isomorphism.
-/
@[simp]
theorem isIso_globular_iff {a b : CospanDbl C} {m n : LooseHom a b} (α : m ⟶ n) :
    IsIso α ↔ IsIso α.hom := by
  constructor
  · intro _
    refine ⟨⟨(inv α).hom, ?_, ?_⟩⟩
    · have h := congrArg Cell.hom (IsIso.hom_inv_id α)
      simpa only [globular_comp_hom, globular_id_hom] using h
    · have h := congrArg Cell.hom (IsIso.inv_hom_id α)
      simpa only [globular_comp_hom, globular_id_hom] using h
  · intro _
    refine ⟨⟨⟨inv α.hom,
      by rw [IsIso.comp_inv_eq]; simp,
      by rw [IsIso.comp_inv_eq]; simp⟩,
      cell_ext (by simp), cell_ext (by simp)⟩⟩

end Iso

end PseudoDoubleCategory

/-! ### Opposite duality with spans -/

section SpanDuality

open Opposite

variable {C : Type u} [Category.{v} C]

/-- View a cospan `a ⟶ apex ⟵ b` in `C` as a span `op a ⟵ op apex ⟶ op b` in `Cᵒᵖ`.
Exposed and `implicit_reducible` so its apex and legs compute in `looseHomToSpanOp`. -/
@[expose, implicit_reducible]
def Cospan.toSpanOp {a b : C} (S : Cospan a b) : Span ⊤ ⊤ (op a) (op b) where
  apex := op S.apex
  l := S.left.op
  r := S.right.op
  wl := trivial
  wr := trivial

/-- View a span `op a ⟵ apex ⟶ op b` in `Cᵒᵖ` as a cospan `a ⟶ unop apex ⟵ b` in `C`.
Exposed and `implicit_reducible` so its apex and legs compute in `looseHomOfSpanOp`. -/
@[expose, implicit_reducible]
def Cospan.ofSpanOp {a b : C} (S : Span ⊤ ⊤ (op a) (op b)) : Cospan a b where
  apex := S.apex.unop
  left := S.l.unop
  right := S.r.unop

@[simp]
theorem Cospan.toSpanOp_apex {a b : C} (S : Cospan a b) : S.toSpanOp.apex = op S.apex := (rfl)

@[simp]
theorem Cospan.toSpanOp_l {a b : C} (S : Cospan a b) : S.toSpanOp.l = S.left.op := (rfl)

@[simp]
theorem Cospan.toSpanOp_r {a b : C} (S : Cospan a b) : S.toSpanOp.r = S.right.op := (rfl)

@[simp]
theorem Cospan.ofSpanOp_apex {a b : C} (S : Span ⊤ ⊤ (op a) (op b)) :
    (Cospan.ofSpanOp S).apex = S.apex.unop := (rfl)

@[simp]
theorem Cospan.ofSpanOp_left {a b : C} (S : Span ⊤ ⊤ (op a) (op b)) :
    (Cospan.ofSpanOp S).left = S.l.unop := (rfl)

@[simp]
theorem Cospan.ofSpanOp_right {a b : C} (S : Span ⊤ ⊤ (op a) (op b)) :
    (Cospan.ofSpanOp S).right = S.r.unop := (rfl)

/-- Cospans in `C` from `a` to `b` are equivalent to spans in `Cᵒᵖ` from `op a` to `op b`. -/
def cospanEquivSpanOp (a b : C) : Cospan a b ≃ Span ⊤ ⊤ (op a) (op b) where
  toFun := Cospan.toSpanOp
  invFun := Cospan.ofSpanOp
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem cospanEquivSpanOp_apply {a b : C} (S : Cospan a b) :
    cospanEquivSpanOp a b S = S.toSpanOp := (rfl)

@[simp]
theorem cospanEquivSpanOp_symm_apply {a b : C} (S : Span ⊤ ⊤ (op a) (op b)) :
    (cospanEquivSpanOp a b).symm S = Cospan.ofSpanOp S := (rfl)

section HomCategory

variable [HasPushouts C]

/-- The functor from `LooseHom a b` in `CospanDbl C` to
`(Span ⊤ ⊤ (op a.obj) (op b.obj))ᵒᵖ`. The body is exposed so its object and morphism maps
compute in `IsoCat.toEquivalence`. -/
@[expose]
def looseHomToSpanOp (a b : CospanDbl C) :
    LooseHom a b ⥤ (Span ⊤ ⊤ (op a.obj) (op b.obj))ᵒᵖ where
  obj S := op (Cospan.toSpanOp S)
  map {S₁ S₂} α := Quiver.Hom.op
    { hom := α.hom.op
      hom_l := Quiver.Hom.unop_inj (by simp)
      hom_r := Quiver.Hom.unop_inj (by simp) }
  map_id _ := Quiver.Hom.unop_inj (Span.hom_ext (by dsimp [Cospan.toSpanOp]; simp))
  map_comp _ _ := Quiver.Hom.unop_inj (Span.hom_ext (by simp))

/-- The inverse functor from `(Span ⊤ ⊤ (op a.obj) (op b.obj))ᵒᵖ` to `LooseHom a b` in
`CospanDbl C`. The body is exposed so its object and morphism maps compute in
`IsoCat.toEquivalence`. -/
@[expose]
def looseHomOfSpanOp (a b : CospanDbl C) :
    (Span ⊤ ⊤ (op a.obj) (op b.obj))ᵒᵖ ⥤ LooseHom a b where
  obj S := Cospan.ofSpanOp S.unop
  map {S₁ S₂} φ :=
    { hom := φ.unop.hom.unop
      left_hom := by
        simp only [hom_id, Category.id_comp, Cospan.ofSpanOp_left]
        rw [← unop_comp, φ.unop.hom_l]
      right_hom := by
        simp only [hom_id, Category.id_comp, Cospan.ofSpanOp_right]
        rw [← unop_comp, φ.unop.hom_r] }
  map_id _ := cell_ext (by dsimp [Cospan.ofSpanOp]; simp [globular_id_hom])
  map_comp _ _ := cell_ext (by simp [globular_comp_hom])

@[simp]
theorem looseHomToSpanOp_obj (a b : CospanDbl C) (S : LooseHom a b) :
    (looseHomToSpanOp a b).obj S = op (Cospan.toSpanOp S) := (rfl)

@[simp]
theorem looseHomToSpanOp_map {a b : CospanDbl C} {S₁ S₂ : LooseHom a b} (α : S₁ ⟶ S₂) :
    ((looseHomToSpanOp a b).map α).unop.hom = α.hom.op := (rfl)

@[simp]
theorem looseHomOfSpanOp_obj (a b : CospanDbl C) (S : (Span ⊤ ⊤ (op a.obj) (op b.obj))ᵒᵖ) :
    (looseHomOfSpanOp a b).obj S = Cospan.ofSpanOp S.unop := (rfl)

@[simp]
theorem looseHomOfSpanOp_map {a b : CospanDbl C}
    {S₁ S₂ : (Span ⊤ ⊤ (op a.obj) (op b.obj))ᵒᵖ} (φ : S₁ ⟶ S₂) :
    ((looseHomOfSpanOp a b).map φ).hom = φ.unop.hom.unop := (rfl)

/-- Each globular hom-category `LooseHom a b` in `CospanDbl C` is equivalent (indeed isomorphic)
to the opposite of the category of spans in `Cᵒᵖ` between `op a.obj` and `op b.obj`. -/
noncomputable def looseHomEquivSpanOp (a b : CospanDbl C) :
    LooseHom a b ≌ (Span ⊤ ⊤ (op a.obj) (op b.obj))ᵒᵖ :=
  IsoCat.toEquivalence
    { functor := looseHomToSpanOp a b
      inverse := looseHomOfSpanOp a b
      unit_eq := Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)
      counit_eq := Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl) }

@[simp]
theorem looseHomEquivSpanOp_functor (a b : CospanDbl C) :
    (looseHomEquivSpanOp a b).functor = looseHomToSpanOp a b := (rfl)

@[simp]
theorem looseHomEquivSpanOp_inverse (a b : CospanDbl C) :
    (looseHomEquivSpanOp a b).inverse = looseHomOfSpanOp a b := (rfl)

end HomCategory

end SpanDuality

end CospanDbl

end TauCeti
