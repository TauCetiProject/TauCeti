/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Examples.Cospan.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.LooseArrow.Basic
public import TauCeti.CategoryTheory.FiberedCategory.Opposite
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
public import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Companions, conjoints, restrictions, and extensions in cospans

For a category `C` with pushouts, `TauCeti.CospanDbl C` has all companions and conjoints, and
its source–target functor `srcTgt (CospanDbl C)` is both a fibration and an opfibration:

* The **companion** of `f : a ⟶ b` is the cospan `a —f→ b ←𝟙— b`, and its **conjoint** is
  `b —𝟙→ b ←f— a`, with `companion f.hom ⊣ conjoint f.hom` in `LooseBicat (CospanDbl C)`.
* The **restriction** of `S : Loose c d` along `(f, g)` is obtained by precomposing its legs
  with `f` and `g`, yielding strongly cartesian cells and
  `Functor.IsFibered (srcTgt (CospanDbl C))`.
* The **extension** of `S : Loose a b` along `(f, g)` is the pushout `f^* ⊙ S ⊙ g_!`, yielding
  strongly cocartesian cells and `Functor.IsFibered (srcTgt (CospanDbl C)).op`.
* In any category with binary coproducts and pushouts, the loose composite of coproduct cospans
  `a ⟶ a ⨿ b ⟵ b` and `b ⟶ b ⨿ c ⟵ c` has apex isomorphic to `a ⨿ (b ⨿ c)`, and in
  `CospanDbl (Type u)` the composite of `X → X ⊕ Y ← Y` and `Y → Y ⊕ Z ← Z` has apex isomorphic
  to `X ⊕ Y ⊕ Z`.

## References

* S. Niefield, *Span, cospan, and other double categories*, Theory and Applications of
  Categories **26** (2012), no. 26, 729–742 ([arXiv:1201.3789](https://arxiv.org/abs/1201.3789)),
  Example 2.7 and §3.
* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  §4.
-/

public section

universe u v

namespace TauCeti.CospanDbl

open CategoryTheory Limits PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

/-! ### Companions and conjoints -/

section CompanionsConjoints

variable {C : Type u} [Category.{v} C]

/-- The companion cospan `a —f→ b ←𝟙— b` of a morphism `f : a ⟶ b`. Exposed and
`implicit_reducible` so its apex and legs compute in cell boundaries. -/
@[expose, implicit_reducible]
def companion {a b : C} (f : a ⟶ b) : Cospan a b where
  apex := b
  left := f
  right := 𝟙 b

@[simp]
theorem companion_apex {a b : C} (f : a ⟶ b) : (companion f).apex = b := (rfl)

@[simp]
theorem companion_left {a b : C} (f : a ⟶ b) : (companion f).left = f := (rfl)

@[simp]
theorem companion_right {a b : C} (f : a ⟶ b) : (companion f).right = 𝟙 b := (rfl)

/-- The conjoint cospan `b —𝟙→ b ←f— a` of a morphism `f : a ⟶ b`. Exposed and
`implicit_reducible` so its apex and legs compute in cell boundaries. -/
@[expose, implicit_reducible]
def conjoint {a b : C} (f : a ⟶ b) : Cospan b a where
  apex := b
  left := 𝟙 b
  right := f

@[simp]
theorem conjoint_apex {a b : C} (f : a ⟶ b) : (conjoint f).apex = b := (rfl)

@[simp]
theorem conjoint_left {a b : C} (f : a ⟶ b) : (conjoint f).left = 𝟙 b := (rfl)

@[simp]
theorem conjoint_right {a b : C} (f : a ⟶ b) : (conjoint f).right = f := (rfl)

variable [HasPushouts C]

/-- The unit cell `Cell (looseId a) (companion f.hom) (𝟙 a) f` of the companion of `f`. -/
def companionUnit {a b : CospanDbl C} (f : a ⟶ b) :
    PseudoDoubleCategoryStruct.Cell (looseId a) (companion f.hom) (𝟙 a) f where
  hom := f.hom
  left_hom := by dsimp [companion]; simp
  right_hom := by dsimp [companion]; simp

@[simp]
theorem companionUnit_hom {a b : CospanDbl C} (f : a ⟶ b) :
    (companionUnit f).hom = f.hom := (rfl)

/-- The counit cell `Cell (companion f.hom) (looseId b) f (𝟙 b)` of the companion of `f`. -/
def companionCounit {a b : CospanDbl C} (f : a ⟶ b) :
    PseudoDoubleCategoryStruct.Cell (companion f.hom) (looseId b) f (𝟙 b) where
  hom := 𝟙 b.obj
  left_hom := by dsimp [companion]; simp
  right_hom := by dsimp [companion]; simp

@[simp]
theorem companionCounit_hom {a b : CospanDbl C} (f : a ⟶ b) :
    (companionCounit f).hom = 𝟙 b.obj := (rfl)

/-- Tight composition of the companion unit and counit is the unit cell of `f`. -/
@[simp]
theorem companionUnit_vcomp_counit {a b : CospanDbl C} (f : a ⟶ b) :
    vcomp (companionUnit f) (companionCounit f) (Category.id_comp f) (Category.comp_id f) =
      unitCell f := by
  apply cell_ext
  dsimp [companion]
  simp

/-- Loose composition of the companion unit and counit, conjugated by unitors, is the identity
cell on `companion f.hom`. -/
@[simp]
theorem companionUnit_hcomp_counit {a b : CospanDbl C} (f : a ⟶ b) :
    vcomp
        (vcomp (leftUnitorInv (a := a) (b := b) (companion f.hom))
          (hcomp (companionUnit f) (companionCounit f))
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
        (rightUnitor (a := a) (b := b) (companion f.hom))
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)) =
      cellId (a := a) (b := b) (companion f.hom) := by
  apply cell_ext
  dsimp [companion]
  simp

/-- The unit cell `Cell (looseId a) (conjoint f.hom) f (𝟙 a)` of the conjoint of `f`. -/
def conjointUnit {a b : CospanDbl C} (f : a ⟶ b) :
    PseudoDoubleCategoryStruct.Cell (looseId a) (conjoint f.hom) f (𝟙 a) where
  hom := f.hom
  left_hom := by dsimp [conjoint]; simp
  right_hom := by dsimp [conjoint]; simp

@[simp]
theorem conjointUnit_hom {a b : CospanDbl C} (f : a ⟶ b) :
    (conjointUnit f).hom = f.hom := (rfl)

/-- The counit cell `Cell (conjoint f.hom) (looseId b) (𝟙 b) f` of the conjoint of `f`. -/
def conjointCounit {a b : CospanDbl C} (f : a ⟶ b) :
    PseudoDoubleCategoryStruct.Cell (conjoint f.hom) (looseId b) (𝟙 b) f where
  hom := 𝟙 b.obj
  left_hom := by dsimp [conjoint]; simp
  right_hom := by dsimp [conjoint]; simp

@[simp]
theorem conjointCounit_hom {a b : CospanDbl C} (f : a ⟶ b) :
    (conjointCounit f).hom = 𝟙 b.obj := (rfl)

/-- Tight composition of the conjoint unit and counit is the unit cell of `f`. -/
@[simp]
theorem conjointUnit_vcomp_counit {a b : CospanDbl C} (f : a ⟶ b) :
    vcomp (conjointUnit f) (conjointCounit f) (Category.comp_id f) (Category.id_comp f) =
      unitCell f := by
  apply cell_ext
  dsimp [conjoint]
  simp

/-- Loose composition of the conjoint counit and unit, conjugated by unitors, is the identity
cell on `conjoint f.hom`. -/
@[simp]
theorem conjointCounit_hcomp_unit {a b : CospanDbl C} (f : a ⟶ b) :
    vcomp
        (vcomp (rightUnitorInv (a := b) (b := a) (conjoint f.hom))
          (hcomp (conjointCounit f) (conjointUnit f))
          (Category.id_comp (𝟙 b)) (Category.id_comp (𝟙 a)))
        (leftUnitor (a := b) (b := a) (conjoint f.hom))
        (Category.id_comp (𝟙 b)) (Category.id_comp (𝟙 a)) =
      cellId (a := b) (b := a) (conjoint f.hom) := by
  apply cell_ext
  dsimp [conjoint]
  simp

private noncomputable def companionAdjunctionUnit {a b : CospanDbl C} (f : a ⟶ b) :
    Globular (looseId a)
      (looseComp (a := a) (b := b) (c := a) (companion f.hom) (conjoint f.hom)) where
  hom := f.hom ≫ pushout.inl (𝟙 b.obj) (𝟙 b.obj)
  left_hom := by dsimp [companion, conjoint]; simp
  right_hom := by
    dsimp [companion, conjoint]
    simpa [Category.assoc] using
      congrArg (f.hom ≫ ·) (pushout.condition (f := 𝟙 b.obj) (g := 𝟙 b.obj))

private noncomputable def companionAdjunctionCounit {a b : CospanDbl C} (f : a ⟶ b) :
    Globular
      (looseComp (a := b) (b := a) (c := b) (conjoint f.hom) (companion f.hom))
      (looseId b) where
  hom := pushout.desc (𝟙 b.obj) (𝟙 b.obj) rfl
  left_hom := by dsimp [companion, conjoint]; simp
  right_hom := by dsimp [companion, conjoint]; simp

private theorem companionAdjunction_left_triangle {a b : CospanDbl C} (f : a ⟶ b) :
    Bicategory.leftZigzag (B := LooseBicat (CospanDbl C)) (a := { obj := a }) (b := { obj := b })
      (f := companion f.hom) (g := conjoint f.hom)
      (companionAdjunctionUnit f) (companionAdjunctionCounit f) =
        (Bicategory.leftUnitor (B := LooseBicat (CospanDbl C)) (a := { obj := a })
          (b := { obj := b }) (companion f.hom)).hom ≫
          (Bicategory.rightUnitor (B := LooseBicat (CospanDbl C)) (a := { obj := a })
            (b := { obj := b }) (companion f.hom)).inv := by
  let fc : ({ obj := a } : LooseBicat (CospanDbl C)) ⟶ { obj := b } := companion f.hom
  let fg : ({ obj := b } : LooseBicat (CospanDbl C)) ⟶ { obj := a } := conjoint f.hom
  have hzig : ∀ {η : 𝟙 ({ obj := a } : LooseBicat (CospanDbl C)) ⟶ fc ≫ fg}
      {ε : fg ≫ fc ⟶ 𝟙 ({ obj := b } : LooseBicat (CospanDbl C))},
      Bicategory.leftZigzag η ε =
        Bicategory.whiskerRight η fc ≫ (Bicategory.associator fc fg fc).hom ≫
          Bicategory.whiskerLeft fc ε := by
    intro η ε; dsimp only [Bicategory.leftZigzag]; bicategory
  rw [hzig]
  apply cell_ext
  -- Normalize the bicategory's induced hom-category before applying the cell API.
  -- Its category projections do not match LooseHom.comp_def under simp's transparency.
  dsimp only [Quiver.Hom, CategoryStruct.comp, Category.toCategoryStruct, Bicategory.homCategory,
    LooseHom.category, Bicategory.toCategoryStruct, LooseBicat.categoryStruct]
  simp only [LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def, LooseBicat.leftUnitor_hom,
    LooseBicat.rightUnitor_inv, LooseBicat.associator_hom, Globular.comp_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def, vcomp_hom, hcomp_hom, cellId_hom,
    associator_hom, leftUnitor_hom, rightUnitorInv_hom]
  dsimp [fc, fg, companionAdjunctionUnit, companionAdjunctionCounit, companion, conjoint,
    CategoryStruct.id, LooseBicat.categoryStruct, PseudoDoubleCategoryStruct.looseId, Cospan.id]
  apply pushout.hom_ext <;> simp [inl_eq_inr_of_epi_eq]

private theorem companionAdjunction_right_triangle {a b : CospanDbl C} (f : a ⟶ b) :
    Bicategory.rightZigzag (B := LooseBicat (CospanDbl C)) (a := { obj := a }) (b := { obj := b })
      (f := companion f.hom) (g := conjoint f.hom)
      (companionAdjunctionUnit f) (companionAdjunctionCounit f) =
        (Bicategory.rightUnitor (B := LooseBicat (CospanDbl C)) (a := { obj := b })
          (b := { obj := a }) (conjoint f.hom)).hom ≫
          (Bicategory.leftUnitor (B := LooseBicat (CospanDbl C)) (a := { obj := b })
            (b := { obj := a }) (conjoint f.hom)).inv := by
  let fc : ({ obj := a } : LooseBicat (CospanDbl C)) ⟶ { obj := b } := companion f.hom
  let fg : ({ obj := b } : LooseBicat (CospanDbl C)) ⟶ { obj := a } := conjoint f.hom
  have hzig : ∀ {η : 𝟙 ({ obj := a } : LooseBicat (CospanDbl C)) ⟶ fc ≫ fg}
      {ε : fg ≫ fc ⟶ 𝟙 ({ obj := b } : LooseBicat (CospanDbl C))},
      Bicategory.rightZigzag η ε =
        Bicategory.whiskerLeft fg η ≫ (Bicategory.associator fg fc fg).inv ≫
          Bicategory.whiskerRight ε fg := by
    intro η ε; dsimp only [Bicategory.rightZigzag]; bicategory
  rw [hzig]
  apply cell_ext
  -- Normalize the bicategory's induced hom-category before applying the cell API.
  -- Its category projections do not match LooseHom.comp_def under simp's transparency.
  dsimp only [Quiver.Hom, CategoryStruct.comp, Category.toCategoryStruct, Bicategory.homCategory,
    LooseHom.category, Bicategory.toCategoryStruct, LooseBicat.categoryStruct]
  simp only [LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def, LooseBicat.rightUnitor_hom,
    LooseBicat.leftUnitor_inv, LooseBicat.associator_inv, Globular.comp_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def, vcomp_hom, hcomp_hom, cellId_hom,
    associatorInv_hom, rightUnitor_hom, leftUnitorInv_hom]
  dsimp [fc, fg, companionAdjunctionUnit, companionAdjunctionCounit, companion, conjoint,
    CategoryStruct.id, LooseBicat.categoryStruct, PseudoDoubleCategoryStruct.looseId, Cospan.id]
  apply pushout.hom_ext <;> simp [inl_eq_inr_of_epi_eq]

/-- The companion `f_!` is left adjoint to the conjoint `f^*` in `LooseBicat (CospanDbl C)`. -/
noncomputable def companionAdjunction {a b : CospanDbl C} (f : a ⟶ b) :
    Bicategory.Adjunction (B := LooseBicat (CospanDbl C)) (a := ⟨a⟩) (b := ⟨b⟩)
      (companion f.hom) (conjoint f.hom) where
  unit := companionAdjunctionUnit f
  counit := companionAdjunctionCounit f
  left_triangle := companionAdjunction_left_triangle f
  right_triangle := companionAdjunction_right_triangle f

@[simp]
theorem companionAdjunction_unit_hom {a b : CospanDbl C} (f : a ⟶ b) :
    (companionAdjunction f).unit.hom = f.hom ≫ pushout.inl (𝟙 b.obj) (𝟙 b.obj) := (rfl)

@[simp]
theorem companionAdjunction_counit_hom {a b : CospanDbl C} (f : a ⟶ b) :
    (companionAdjunction f).counit.hom = pushout.desc (𝟙 b.obj) (𝟙 b.obj) rfl := (rfl)

end CompanionsConjoints

/-! ### Restriction by precomposition and fibrancy -/

section Restriction

variable {C : Type u} [Category.{v} C]

/-- The restriction of a cospan `S` along `(f, g)`, obtained by precomposing both legs.
Exposed and `implicit_reducible` so its apex and legs compute in cell boundaries. -/
@[expose, implicit_reducible]
def restrict {a b c d : C} (f : a ⟶ c) (S : Cospan c d) (g : b ⟶ d) : Cospan a b where
  apex := S.apex
  left := f ≫ S.left
  right := g ≫ S.right

@[simp]
theorem restrict_apex {a b c d : C} (f : a ⟶ c) (S : Cospan c d) (g : b ⟶ d) :
    (restrict f S g).apex = S.apex := (rfl)

@[simp]
theorem restrict_left {a b c d : C} (f : a ⟶ c) (S : Cospan c d) (g : b ⟶ d) :
    (restrict f S g).left = f ≫ S.left := (rfl)

@[simp]
theorem restrict_right {a b c d : C} (f : a ⟶ c) (S : Cospan c d) (g : b ⟶ d) :
    (restrict f S g).right = g ≫ S.right := (rfl)

variable [HasPushouts C]

/-- The cartesian cell from `restrict f.hom S g.hom` to `S` over frames `(f, g)`. -/
def restrictCell {a b c d : CospanDbl C} (f : a ⟶ c) (S : Loose c d) (g : b ⟶ d) :
    PseudoDoubleCategoryStruct.Cell (restrict f.hom S g.hom) S f g where
  hom := 𝟙 S.apex
  left_hom := by dsimp [restrict]; simp
  right_hom := by dsimp [restrict]; simp

@[simp]
theorem restrictCell_hom {a b c d : CospanDbl C} (f : a ⟶ c) (S : Loose c d) (g : b ⟶ d) :
    (restrictCell f S g).hom = 𝟙 S.apex := (rfl)

/-- Factorization of a cell `θ` into `S` through `restrictCell f S g`. -/
def restrictLift {a b c d a' b' : CospanDbl C} (f : a ⟶ c) (S : Loose c d) (g : b ⟶ d)
    {P : Loose a' b'} {h : a' ⟶ a} {k : b' ⟶ b} {f' : a' ⟶ c} {g' : b' ⟶ d}
    (hf : h ≫ f = f') (hg : k ≫ g = g') (θ : PseudoDoubleCategoryStruct.Cell P S f' g') :
    PseudoDoubleCategoryStruct.Cell P (restrict f.hom S g.hom) h k where
  hom := θ.hom
  left_hom := by
    have hhf : h.hom ≫ f.hom = f'.hom := congrArg InducedCategory.Hom.hom hf
    dsimp [restrict]
    simp [← Category.assoc, hhf]
  right_hom := by
    have hhg : k.hom ≫ g.hom = g'.hom := congrArg InducedCategory.Hom.hom hg
    dsimp [restrict]
    simp [← Category.assoc, hhg]

@[simp]
theorem restrictLift_hom {a b c d a' b' : CospanDbl C} (f : a ⟶ c) (S : Loose c d) (g : b ⟶ d)
    {P : Loose a' b'} {h : a' ⟶ a} {k : b' ⟶ b} {f' : a' ⟶ c} {g' : b' ⟶ d}
    (hf : h ≫ f = f') (hg : k ≫ g = g') (θ : PseudoDoubleCategoryStruct.Cell P S f' g') :
    (restrictLift f S g hf hg θ).hom = θ.hom := (rfl)

@[simp]
theorem restrictLift_vcomp {a b c d a' b' : CospanDbl C} (f : a ⟶ c) (S : Loose c d) (g : b ⟶ d)
    {P : Loose a' b'} {h : a' ⟶ a} {k : b' ⟶ b} {f' : a' ⟶ c} {g' : b' ⟶ d}
    (hf : h ≫ f = f') (hg : k ≫ g = g') (θ : PseudoDoubleCategoryStruct.Cell P S f' g') :
    vcomp (restrictLift f S g hf hg θ) (restrictCell f S g) hf hg = θ := by
  apply cell_ext
  dsimp [restrict]
  simp

theorem restrictLift_unique {a b c d a' b' : CospanDbl C} (f : a ⟶ c) (S : Loose c d) (g : b ⟶ d)
    {P : Loose a' b'} {h : a' ⟶ a} {k : b' ⟶ b} {f' : a' ⟶ c} {g' : b' ⟶ d}
    (hf : h ≫ f = f') (hg : k ≫ g = g') (θ : PseudoDoubleCategoryStruct.Cell P S f' g')
    (φ : PseudoDoubleCategoryStruct.Cell P (restrict f.hom S g.hom) h k)
    (hφ : vcomp φ (restrictCell f S g) hf hg = θ) :
    φ = restrictLift f S g hf hg θ := by
  apply cell_ext
  have hc := congrArg Cell.hom hφ
  simp only [vcomp_hom, restrictCell_hom] at hc
  dsimp [restrict] at hc
  simpa using hc

/-- The morphism in `LooseArrow (CospanDbl C)` exhibiting `restrict f.hom S g.hom` as a
cartesian restriction of `S` along `(f, g)`. Exposed so its frames and cell compute in
`IsHomLift` and `IsStronglyCartesian` proofs. -/
@[expose, implicit_reducible]
def restrictHom {a b c d : CospanDbl C} (f : a ⟶ c) (S : Loose c d) (g : b ⟶ d) :
    (⟨a, b, restrict f.hom S g.hom⟩ : LooseArrow (CospanDbl C)) ⟶ ⟨c, d, S⟩ :=
  ⟨f, g, restrictCell f S g⟩

@[simp]
theorem restrictHom_left {a b c d : CospanDbl C} (f : a ⟶ c) (S : Loose c d) (g : b ⟶ d) :
    (restrictHom f S g).left = f := (rfl)

@[simp]
theorem restrictHom_right {a b c d : CospanDbl C} (f : a ⟶ c) (S : Loose c d) (g : b ⟶ d) :
    (restrictHom f S g).right = g := (rfl)

@[simp]
theorem restrictHom_cell {a b c d : CospanDbl C} (f : a ⟶ c) (S : Loose c d) (g : b ⟶ d) :
    (restrictHom f S g).cell = restrictCell f S g := (rfl)

/-- Every `restrictHom f S g` lifts `(f, g)` along `srcTgt (CospanDbl C)`. -/
instance isHomLift_restrictHom {a b c d : CospanDbl C}
    (f : a ⟶ c) (S : Loose c d) (g : b ⟶ d) :
    (PseudoDoubleCategory.srcTgt (CospanDbl C)).IsHomLift
      (CategoryTheory.Prod.mkHom f g) (restrictHom f S g) :=
  (LooseArrow.isHomLift_srcTgt_iff f g (restrictHom f S g)).mpr ⟨rfl, rfl⟩

/-- Every `restrictHom f S g` is strongly cartesian for `srcTgt (CospanDbl C)`. -/
instance isStronglyCartesian_restrictHom {a b c d : CospanDbl C}
    (f : a ⟶ c) (S : Loose c d) (g : b ⟶ d) :
    (PseudoDoubleCategory.srcTgt (CospanDbl C)).IsStronglyCartesian
      (CategoryTheory.Prod.mkHom f g) (restrictHom f S g) where
  universal_property' {X'} hk φ' hφ' := by
    rcases X' with ⟨a', b', P⟩
    rcases hk with ⟨(hk₁ : a' ⟶ a), (hk₂ : b' ⟶ b)⟩
    have hfg := (LooseArrow.isHomLift_srcTgt_iff (hk₁ ≫ f) (hk₂ ≫ g) φ').mp hφ'
    let ψ₀ : (⟨a', b', P⟩ : LooseArrow (CospanDbl C)) ⟶ ⟨a, b, restrict f.hom S g.hom⟩ :=
      ⟨hk₁, hk₂, restrictLift f S g rfl rfl (φ'.cell.cast hfg.1 hfg.2)⟩
    refine ⟨ψ₀, ⟨(LooseArrow.isHomLift_srcTgt_iff hk₁ hk₂ ψ₀).mpr ⟨rfl, rfl⟩, ?_⟩, ?_⟩
    · refine LooseArrow.Hom.ext hfg.1.symm hfg.2.symm ?_
      dsimp only [ψ₀, restrictHom]
      rw [LooseArrow.comp_cell, PseudoDoubleCategory.cast_vcomp]
      apply cell_ext
      simp only [vcomp_hom, restrictLift_hom, cast_hom, restrictCell_hom]
      dsimp [restrict]
      simp
    · rintro ψ ⟨hψ₁, hψ₂⟩
      have hhk := (LooseArrow.isHomLift_srcTgt_iff hk₁ hk₂ ψ).mp hψ₁
      refine LooseArrow.Hom.ext hhk.1 hhk.2 ?_
      have hc := congrArg (fun ξ : (⟨a', b', P⟩ : LooseArrow (CospanDbl C)) ⟶ ⟨c, d, S⟩ =>
        ξ.cell.hom) hψ₂
      dsimp only [restrictHom] at hc
      rw [LooseArrow.comp_cell, vcomp_hom] at hc
      exact restrictLift_unique f S g rfl rfl (φ'.cell.cast hfg.1 hfg.2)
        (ψ.cell.cast hhk.1 hhk.2) (by apply cell_ext; simpa [cast_hom] using hc)

/-- The source–target functor `srcTgt (CospanDbl C)` is a fibration. -/
instance isFibered_srcTgt : (PseudoDoubleCategory.srcTgt (CospanDbl C)).IsFibered :=
  Functor.IsFibered.of_exists_isStronglyCartesian fun X R f => by
    rcases X with ⟨c, d, S⟩
    rcases R with ⟨a, b⟩
    rcases f with ⟨f₁, f₂⟩
    exact ⟨⟨a, b, restrict f₁.hom S f₂.hom⟩, restrictHom f₁ S f₂,
      isStronglyCartesian_restrictHom f₁ S f₂⟩

private theorem restrict_right_inl {a b c d : CospanDbl C}
    (f : a ⟶ c) (S : Loose c d) (g : b ⟶ d) :
    S.right ≫ pushout.inr (companion f.hom).right S.left ≫
        pushout.inl (looseComp (a := a) (b := c) (c := d) (companion f.hom) S).right
          (conjoint g.hom).left =
      pushout.inr
        (looseComp (a := a) (b := c) (c := d) (companion f.hom) S).right
        (conjoint g.hom).left := by
  rw [← Category.assoc, ← looseComp_right, pushout.condition]
  simp

private noncomputable def restrictCompanionConjointHom {a b c d : CospanDbl C}
    (f : a ⟶ c) (S : Loose c d) (g : b ⟶ d) :
    Globular (a := a) (b := b) (restrict f.hom S g.hom)
      ((companion f.hom ⊙ S) ⊙ conjoint g.hom) where
  hom := pushout.inr (companion f.hom).right S.left ≫
    pushout.inl (looseComp (a := a) (b := c) (c := d) (companion f.hom) S).right
      (conjoint g.hom).left
  left_hom := by
    dsimp [restrict]
    simp only [looseComp_left, Category.assoc]
    rw [← pushout.condition_assoc]
    simp [companion]
  right_hom := by
    simp only [restrict_right, looseComp_right, conjoint_right, hom_id, Category.id_comp]
    simpa [Category.assoc] using congrArg (g.hom ≫ ·) (restrict_right_inl f S g)

private noncomputable def restrictCompanionConjointInv {a b c d : CospanDbl C}
    (f : a ⟶ c) (S : Loose c d) (g : b ⟶ d) :
    Globular (a := a) (b := b) ((companion f.hom ⊙ S) ⊙ conjoint g.hom)
      (restrict f.hom S g.hom) where
  hom := pushout.desc
    (pushout.desc S.left (𝟙 S.apex) (by dsimp [companion]; simp))
    S.right (by dsimp [conjoint]; simp [looseComp_right])
  left_hom := by dsimp [restrict]; simp
  right_hom := by dsimp [restrict]; simp

/-- Precomposition restriction `restrict f.hom S g.hom` is canonically globular-isomorphic to
`(companion f.hom ⊙ S) ⊙ conjoint g.hom`. -/
noncomputable def restrictIsoCompanionConjoint {a b c d : CospanDbl C}
    (f : a ⟶ c) (S : Loose c d) (g : b ⟶ d) :
    GlobularIso (a := a) (b := b) (restrict f.hom S g.hom)
      (looseComp (a := a) (b := d) (c := b)
        (looseComp (a := a) (b := c) (c := d) (companion f.hom) S) (conjoint g.hom)) where
  hom := restrictCompanionConjointHom f S g
  inv := restrictCompanionConjointInv f S g
  hom_inv_id := by
    apply cell_ext
    simp [restrictCompanionConjointHom, restrictCompanionConjointInv, restrict]
  inv_hom_id := by
    apply cell_ext
    simp only [vcomp_hom, cellId_hom]
    dsimp only [restrictCompanionConjointHom, restrictCompanionConjointInv]
    apply pushout.hom_ext
    · apply pushout.hom_ext
      · have hc := pushout.condition (f := (companion f.hom).right) (g := S.left)
        simp only [pushout.inl_desc_assoc]
        rw [← Category.assoc, ← hc]
        dsimp [PseudoDoubleCategoryStruct.looseComp, Cospan.comp, companion]
        simp
      · simp only [pushout.inl_desc_assoc, pushout.inr_desc_assoc]
        dsimp [PseudoDoubleCategoryStruct.looseComp, Cospan.comp]
        simp
    · simp only [pushout.inr_desc_assoc]
      rw [restrict_right_inl f S g]
      dsimp [PseudoDoubleCategoryStruct.looseComp, Cospan.comp]
      simp

@[simp]
theorem restrictIsoCompanionConjoint_hom_hom {a b c d : CospanDbl C}
    (f : a ⟶ c) (S : Loose c d) (g : b ⟶ d) :
    (restrictIsoCompanionConjoint f S g).hom.hom =
      pushout.inr (companion f.hom).right S.left ≫
        pushout.inl (looseComp (a := a) (b := c) (c := d) (companion f.hom) S).right
          (conjoint g.hom).left := (rfl)

@[simp]
theorem restrictIsoCompanionConjoint_inv_hom {a b c d : CospanDbl C}
    (f : a ⟶ c) (S : Loose c d) (g : b ⟶ d) :
    (restrictIsoCompanionConjoint f S g).inv.hom =
      pushout.desc
        (pushout.desc S.left (𝟙 S.apex) (by dsimp [companion]; simp))
        S.right (by dsimp [conjoint]; simp [looseComp_right]) := (rfl)

end Restriction

/-! ### Extension by pushout and opfibrancy -/

section Extension

variable {C : Type u} [Category.{v} C] [HasPushouts C]

/-- The extension of a cospan `S : Cospan a b` along `(f, g)`, given by the iterated pushout
`(conjoint f).comp S |>.comp (companion g)`. Exposed and `implicit_reducible` so its apex and
legs compute in cell boundaries. -/
@[expose, implicit_reducible]
noncomputable def extend {a b c d : C} (f : a ⟶ c) (S : Cospan a b) (g : b ⟶ d) : Cospan c d :=
  ((conjoint f).comp S).comp (companion g)

@[simp]
theorem extend_eq {a b c d : CospanDbl C} (f : a ⟶ c) (S : Loose a b) (g : b ⟶ d) :
    extend f.hom S g.hom = (conjoint f.hom ⊙ S) ⊙ companion g.hom := (rfl)

@[simp]
theorem extend_left {a b c d : C} (f : a ⟶ c) (S : Cospan a b) (g : b ⟶ d) :
    (extend f S g).left = pushout.inl (conjoint f).right S.left ≫
      pushout.inl ((conjoint f).comp S).right (companion g).left := by
  simp [extend, Cospan.comp_left]

@[simp]
theorem extend_right {a b c d : C} (f : a ⟶ c) (S : Cospan a b) (g : b ⟶ d) :
    (extend f S g).right = pushout.inr ((conjoint f).comp S).right (companion g).left := by
  simp [extend, Cospan.comp_right]

private theorem extend_right_inl {a b c d : C} (f : a ⟶ c) (S : Cospan a b) (g : b ⟶ d) :
    S.right ≫ pushout.inr (conjoint f).right S.left ≫
        pushout.inl ((conjoint f).comp S).right (companion g).left =
      g ≫ pushout.inr ((conjoint f).comp S).right (companion g).left := by
  rw [← Category.assoc, ← Cospan.comp_right, pushout.condition]
  rfl

/-- The opcartesian cell from `S` to `extend f.hom S g.hom` over frames `(f, g)`. -/
noncomputable def extendCell {a b c d : CospanDbl C} (f : a ⟶ c) (S : Loose a b) (g : b ⟶ d) :
    PseudoDoubleCategoryStruct.Cell S (extend f.hom S g.hom) f g where
  hom := pushout.inr (conjoint f.hom).right S.left ≫
    pushout.inl ((conjoint f.hom).comp S).right (companion g.hom).left
  left_hom := by
    simp only [extend_left]
    rw [← pushout.condition_assoc]
    simp
  right_hom := by
    rw [extend_right]
    exact extend_right_inl f.hom S g.hom

@[simp]
theorem extendCell_hom {a b c d : CospanDbl C} (f : a ⟶ c) (S : Loose a b) (g : b ⟶ d) :
    (extendCell f S g).hom =
      pushout.inr (conjoint f.hom).right S.left ≫
        pushout.inl ((conjoint f.hom).comp S).right (companion g.hom).left :=
  (rfl)

/-- Factorization of a cell `θ` out of `S` through `extendCell f S g`. -/
noncomputable def extendDesc {a b c d c' d' : CospanDbl C}
    (f : a ⟶ c) (S : Loose a b) (g : b ⟶ d)
    {T : Loose c' d'} {h : c ⟶ c'} {k : d ⟶ d'} {f' : a ⟶ c'} {g' : b ⟶ d'}
    (hf : f ≫ h = f') (hg : g ≫ k = g') (θ : PseudoDoubleCategoryStruct.Cell S T f' g') :
    PseudoDoubleCategoryStruct.Cell (extend f.hom S g.hom) T h k where
  hom := pushout.desc
    (pushout.desc (h.hom ≫ T.left) θ.hom
      (by
        have hhf : f.hom ≫ h.hom = f'.hom := congrArg InducedCategory.Hom.hom hf
        dsimp [conjoint]
        simp only [← Category.assoc, hhf, Cell.left_hom]))
    (k.hom ≫ T.right)
    (by
      have hhg : g.hom ≫ k.hom = g'.hom := congrArg InducedCategory.Hom.hom hg
      dsimp [Cospan.comp, companion, conjoint]
      simp only [Category.assoc, pushout.inr_desc, Cell.right_hom]
      rw [← hhg, Category.assoc])
  left_hom := by dsimp [extend, Cospan.comp, conjoint, companion]; simp
  right_hom := by dsimp [extend, Cospan.comp, conjoint, companion]; simp

@[reassoc (attr := simp)]
theorem inl_inl_extendDesc_hom {a b c d c' d' : CospanDbl C}
    (f : a ⟶ c) (S : Loose a b) (g : b ⟶ d)
    {T : Loose c' d'} {h : c ⟶ c'} {k : d ⟶ d'} {f' : a ⟶ c'} {g' : b ⟶ d'}
    (hf : f ≫ h = f') (hg : g ≫ k = g') (θ : PseudoDoubleCategoryStruct.Cell S T f' g') :
    pushout.inl (conjoint f.hom).right S.left ≫
        pushout.inl ((conjoint f.hom).comp S).right (companion g.hom).left ≫
        (extendDesc f S g hf hg θ).hom = h.hom ≫ T.left := by
  simp [extendDesc]

@[reassoc (attr := simp)]
theorem inr_inl_extendDesc_hom {a b c d c' d' : CospanDbl C}
    (f : a ⟶ c) (S : Loose a b) (g : b ⟶ d)
    {T : Loose c' d'} {h : c ⟶ c'} {k : d ⟶ d'} {f' : a ⟶ c'} {g' : b ⟶ d'}
    (hf : f ≫ h = f') (hg : g ≫ k = g') (θ : PseudoDoubleCategoryStruct.Cell S T f' g') :
    pushout.inr (conjoint f.hom).right S.left ≫
        pushout.inl ((conjoint f.hom).comp S).right (companion g.hom).left ≫
        (extendDesc f S g hf hg θ).hom = θ.hom := by
  simp [extendDesc]

@[reassoc (attr := simp)]
theorem inr_extendDesc_hom {a b c d c' d' : CospanDbl C}
    (f : a ⟶ c) (S : Loose a b) (g : b ⟶ d)
    {T : Loose c' d'} {h : c ⟶ c'} {k : d ⟶ d'} {f' : a ⟶ c'} {g' : b ⟶ d'}
    (hf : f ≫ h = f') (hg : g ≫ k = g') (θ : PseudoDoubleCategoryStruct.Cell S T f' g') :
    pushout.inr ((conjoint f.hom).comp S).right (companion g.hom).left ≫
        (extendDesc f S g hf hg θ).hom = k.hom ≫ T.right := by
  simp [extendDesc]

@[simp]
theorem vcomp_extendDesc {a b c d c' d' : CospanDbl C}
    (f : a ⟶ c) (S : Loose a b) (g : b ⟶ d)
    {T : Loose c' d'} {h : c ⟶ c'} {k : d ⟶ d'} {f' : a ⟶ c'} {g' : b ⟶ d'}
    (hf : f ≫ h = f') (hg : g ≫ k = g') (θ : PseudoDoubleCategoryStruct.Cell S T f' g') :
    vcomp (extendCell f S g) (extendDesc f S g hf hg θ) hf hg = θ := by
  apply cell_ext
  simp only [vcomp_hom, extendCell_hom, Category.assoc, inr_inl_extendDesc_hom]

theorem extendDesc_unique {a b c d c' d' : CospanDbl C}
    (f : a ⟶ c) (S : Loose a b) (g : b ⟶ d)
    {T : Loose c' d'} {h : c ⟶ c'} {k : d ⟶ d'} {f' : a ⟶ c'} {g' : b ⟶ d'}
    (hf : f ≫ h = f') (hg : g ≫ k = g') (θ : PseudoDoubleCategoryStruct.Cell S T f' g')
    (φ : PseudoDoubleCategoryStruct.Cell (extend f.hom S g.hom) T h k)
    (hφ : vcomp (extendCell f S g) φ hf hg = θ) :
    φ = extendDesc f S g hf hg θ := by
  apply cell_ext
  apply pushout.hom_ext
  · apply pushout.hom_ext
    · simpa only [Category.assoc, inl_inl_extendDesc_hom, extend_left] using φ.left_hom
    · have hc := congrArg Cell.hom hφ
      simpa only [vcomp_hom, extendCell_hom, Category.assoc, inr_inl_extendDesc_hom] using hc
  · simpa only [inr_extendDesc_hom, extend_right] using φ.right_hom

/-- The morphism in `LooseArrow (CospanDbl C)` exhibiting `extend f.hom S g.hom` as an
opcartesian extension of `S` along `(f, g)`. Exposed so its frames and cell compute in
`IsHomLift` and `IsStronglyCocartesian` proofs. -/
@[expose, implicit_reducible]
noncomputable def extendHom {a b c d : CospanDbl C} (f : a ⟶ c) (S : Loose a b) (g : b ⟶ d) :
    (⟨a, b, S⟩ : LooseArrow (CospanDbl C)) ⟶ ⟨c, d, extend f.hom S g.hom⟩ :=
  ⟨f, g, extendCell f S g⟩

@[simp]
theorem extendHom_left {a b c d : CospanDbl C} (f : a ⟶ c) (S : Loose a b) (g : b ⟶ d) :
    (extendHom f S g).left = f := (rfl)

@[simp]
theorem extendHom_right {a b c d : CospanDbl C} (f : a ⟶ c) (S : Loose a b) (g : b ⟶ d) :
    (extendHom f S g).right = g := (rfl)

@[simp]
theorem extendHom_cell {a b c d : CospanDbl C} (f : a ⟶ c) (S : Loose a b) (g : b ⟶ d) :
    (extendHom f S g).cell = extendCell f S g := (rfl)

/-- Every `extendHom f S g` lifts `(f, g)` along `srcTgt (CospanDbl C)`. -/
instance isHomLift_extendHom {a b c d : CospanDbl C}
    (f : a ⟶ c) (S : Loose a b) (g : b ⟶ d) :
    (PseudoDoubleCategory.srcTgt (CospanDbl C)).IsHomLift
      (CategoryTheory.Prod.mkHom f g) (extendHom f S g) :=
  (LooseArrow.isHomLift_srcTgt_iff f g (extendHom f S g)).mpr ⟨rfl, rfl⟩

/-- Every `extendHom f S g` is strongly cocartesian for `srcTgt (CospanDbl C)`. -/
instance isStronglyCocartesian_extendHom {a b c d : CospanDbl C}
    (f : a ⟶ c) (S : Loose a b) (g : b ⟶ d) :
    (PseudoDoubleCategory.srcTgt (CospanDbl C)).IsStronglyCocartesian
      (CategoryTheory.Prod.mkHom f g) (extendHom f S g) where
  universal_property' {Y'} hk φ' hφ' := by
    rcases Y' with ⟨c', d', T⟩
    rcases hk with ⟨(hk₁ : c ⟶ c'), (hk₂ : d ⟶ d')⟩
    have hfg := (LooseArrow.isHomLift_srcTgt_iff (f ≫ hk₁) (g ≫ hk₂) φ').mp hφ'
    let ψ₀ : (⟨c, d, extend f.hom S g.hom⟩ : LooseArrow (CospanDbl C)) ⟶ ⟨c', d', T⟩ :=
      ⟨hk₁, hk₂, extendDesc f S g rfl rfl (φ'.cell.cast hfg.1 hfg.2)⟩
    refine ⟨ψ₀, ⟨(LooseArrow.isHomLift_srcTgt_iff hk₁ hk₂ ψ₀).mpr ⟨rfl, rfl⟩, ?_⟩, ?_⟩
    · refine LooseArrow.Hom.ext hfg.1.symm hfg.2.symm ?_
      dsimp only [ψ₀, extendHom]
      rw [LooseArrow.comp_cell, PseudoDoubleCategory.cast_vcomp]
      apply cell_ext
      simp [vcomp_hom]
    · rintro ψ ⟨hψ₁, hψ₂⟩
      have hhk := (LooseArrow.isHomLift_srcTgt_iff hk₁ hk₂ ψ).mp hψ₁
      refine LooseArrow.Hom.ext hhk.1 hhk.2 ?_
      have hc := congrArg (fun ξ : (⟨a, b, S⟩ : LooseArrow (CospanDbl C)) ⟶ ⟨c', d', T⟩ =>
        ξ.cell.hom) hψ₂
      dsimp only [extendHom] at hc
      rw [LooseArrow.comp_cell, vcomp_hom] at hc
      exact extendDesc_unique f S g rfl rfl (φ'.cell.cast hfg.1 hfg.2)
        (ψ.cell.cast hhk.1 hhk.2) (by apply cell_ext; simpa [cast_hom] using hc)

/-- The opposite of `srcTgt (CospanDbl C)` is a fibration (`srcTgt` is an opfibration). -/
instance isFibered_srcTgt_op : (PseudoDoubleCategory.srcTgt (CospanDbl C)).op.IsFibered :=
  (Functor.IsFibered.op_iff_exists_isStronglyCocartesian _).mpr fun X S f => by
    rcases X with ⟨a, b, m⟩
    rcases S with ⟨c, d⟩
    rcases f with ⟨f₁, f₂⟩
    exact ⟨⟨c, d, extend f₁.hom m f₂.hom⟩, extendHom f₁ m f₂,
      isStronglyCocartesian_extendHom f₁ m f₂⟩

end Extension

/-! ### Coproduct cospans and composition in `Type u` -/

section Coproduct

section General

variable {C : Type u} [Category.{v} C] [HasBinaryCoproducts C]

/-- The binary coproduct cospan `a —coprod.inl→ a ⨿ b ←coprod.inr— b`. Exposed and
`implicit_reducible` so its apex and legs compute in cell boundaries. -/
@[expose, implicit_reducible]
noncomputable def coprodCospan (a b : C) : Cospan a b where
  apex := a ⨿ b
  left := coprod.inl
  right := coprod.inr

@[simp]
theorem coprodCospan_apex (a b : C) : (coprodCospan a b).apex = (a ⨿ b) := (rfl)

@[simp]
theorem coprodCospan_left (a b : C) : (coprodCospan a b).left = coprod.inl := (rfl)

@[simp]
theorem coprodCospan_right (a b : C) : (coprodCospan a b).right = coprod.inr := (rfl)

variable [HasPushouts C]

/-- The apex of the composite of two binary coproduct cospans is canonically isomorphic to the
iterated binary coproduct `a ⨿ (b ⨿ c)`. -/
noncomputable def coprodCospanCompApexIso (a b c : C) :
    (Cospan.comp (coprodCospan a b) (coprodCospan b c)).apex ≅ a ⨿ (b ⨿ c) where
  hom := pushout.desc
    (coprod.desc (coprod.inl : a ⟶ a ⨿ (b ⨿ c)) (coprod.inl ≫ coprod.inr))
    (coprod.inr : b ⨿ c ⟶ a ⨿ (b ⨿ c))
    (by dsimp [coprodCospan]; simp)
  inv := coprod.desc ((coprodCospan a b).left ≫ pushout.inl (coprodCospan a b).right
      (coprodCospan b c).left)
    (pushout.inr (coprodCospan a b).right (coprodCospan b c).left)
  hom_inv_id := by
    apply pushout.hom_ext
    · apply coprod.hom_ext
      · dsimp [Cospan.comp]; simp
      · dsimp [coprodCospan, Cospan.comp]
        simp only [pushout.inl_desc_assoc, coprod.inr_desc_assoc, Category.assoc, coprod.inr_desc,
          Category.comp_id]
        exact (pushout.condition (f := (coprod.inr : b ⟶ a ⨿ b))
          (g := (coprod.inl : b ⟶ b ⨿ c))).symm
    · dsimp [Cospan.comp]; simp
  inv_hom_id := by
    apply coprod.hom_ext <;> simp

@[reassoc (attr := simp)]
theorem inl_coprodCospanCompApexIso_hom (a b c : C) :
    pushout.inl (coprodCospan a b).right (coprodCospan b c).left ≫
        (coprodCospanCompApexIso a b c).hom =
      coprod.desc (coprod.inl : a ⟶ a ⨿ (b ⨿ c)) (coprod.inl ≫ coprod.inr) := by
  simp [coprodCospanCompApexIso]

@[reassoc (attr := simp)]
theorem inr_coprodCospanCompApexIso_hom (a b c : C) :
    pushout.inr (coprodCospan a b).right (coprodCospan b c).left ≫
        (coprodCospanCompApexIso a b c).hom = (coprod.inr : b ⨿ c ⟶ a ⨿ (b ⨿ c)) := by
  simp [coprodCospanCompApexIso]

@[reassoc (attr := simp)]
theorem inl_coprodCospanCompApexIso_inv (a b c : C) :
    (coprod.inl : a ⟶ a ⨿ (b ⨿ c)) ≫ (coprodCospanCompApexIso a b c).inv =
      (coprodCospan a b).left ≫ pushout.inl (coprodCospan a b).right (coprodCospan b c).left := by
  simp [coprodCospanCompApexIso]

@[reassoc (attr := simp)]
theorem inr_coprodCospanCompApexIso_inv (a b c : C) :
    (coprod.inr : b ⨿ c ⟶ a ⨿ (b ⨿ c)) ≫ (coprodCospanCompApexIso a b c).inv =
      pushout.inr (coprodCospan a b).right (coprodCospan b c).left := by
  simp [coprodCospanCompApexIso]

/-- In `CospanDbl C`, the loose composite of `coprodCospan a.obj b.obj` and
`coprodCospan b.obj c.obj` is globular-isomorphic to the coproduct cospan with apex
`a.obj ⨿ (b.obj ⨿ c.obj)`. -/
noncomputable def coprodCospanCompIso (a b c : CospanDbl C) :
    GlobularIso (a := a) (b := c)
      (looseComp (a := a) (b := b) (c := c) (coprodCospan a.obj b.obj) (coprodCospan b.obj c.obj))
      ({ apex := a.obj ⨿ (b.obj ⨿ c.obj),
         left := (coprod.inl : a.obj ⟶ a.obj ⨿ (b.obj ⨿ c.obj)),
         right := (coprod.inr : c.obj ⟶ b.obj ⨿ c.obj) ≫
           (coprod.inr : b.obj ⨿ c.obj ⟶ a.obj ⨿ (b.obj ⨿ c.obj)) } : Loose a c) where
  hom :=
    { hom := (coprodCospanCompApexIso a.obj b.obj c.obj).hom
      left_hom := by simp
      right_hom := by simp }
  inv :=
    { hom := (coprodCospanCompApexIso a.obj b.obj c.obj).inv
      left_hom := by simp
      right_hom := by simp }
  hom_inv_id := by apply cell_ext; simp
  inv_hom_id := by apply cell_ext; simp

end General

section Types

/-- The sum cospan `X —Sum.inl→ X ⊕ Y ←Sum.inr— Y` in `Type u`. Exposed and
`implicit_reducible` so its apex and legs compute in cell boundaries. -/
@[expose, implicit_reducible]
def sumCospan (X Y : Type u) : Cospan X Y where
  apex := X ⊕ Y
  left := TypeCat.ofHom Sum.inl
  right := TypeCat.ofHom Sum.inr

@[simp]
theorem sumCospan_apex (X Y : Type u) : (sumCospan X Y).apex = (X ⊕ Y) := (rfl)

@[simp]
theorem sumCospan_left (X Y : Type u) : (sumCospan X Y).left = TypeCat.ofHom Sum.inl := (rfl)

@[simp]
theorem sumCospan_right (X Y : Type u) : (sumCospan X Y).right = TypeCat.ofHom Sum.inr := (rfl)

/-- In `CospanDbl (Type u)`, `sumCospan X Y` is globular-isomorphic to `coprodCospan X Y`. -/
noncomputable def sumCospanIsoCoprodCospan (X Y : Type u) :
    GlobularIso (D := CospanDbl (Type u)) (a := ⟨X⟩) (b := ⟨Y⟩)
      (sumCospan X Y) (coprodCospan X Y) where
  hom :=
    { hom := (Types.binaryCoproductIso X Y).inv
      left_hom := by
        dsimp [sumCospan, coprodCospan]
        simp [Types.binaryCoproductIso_inl_comp_inv]
      right_hom := by
        dsimp [sumCospan, coprodCospan]
        simp [Types.binaryCoproductIso_inr_comp_inv] }
  inv :=
    { hom := (Types.binaryCoproductIso X Y).hom
      left_hom := by
        dsimp [sumCospan, coprodCospan]
        simp [Types.binaryCoproductIso_inl_comp_hom]
      right_hom := by
        dsimp [sumCospan, coprodCospan]
        simp [Types.binaryCoproductIso_inr_comp_hom] }
  hom_inv_id := by apply cell_ext; simp
  inv_hom_id := by apply cell_ext; simp

@[simp]
theorem sumCospanIsoCoprodCospan_hom_hom (X Y : Type u) :
    (sumCospanIsoCoprodCospan X Y).hom.hom = (Types.binaryCoproductIso X Y).inv := (rfl)

@[simp]
theorem sumCospanIsoCoprodCospan_inv_hom (X Y : Type u) :
    (sumCospanIsoCoprodCospan X Y).inv.hom = (Types.binaryCoproductIso X Y).hom := (rfl)

/-- In `CospanDbl (Type u)`, the loose composite of `X → X ⊕ Y ← Y` and `Y → Y ⊕ Z ← Z` has
apex isomorphic to `X ⊕ Y ⊕ Z`. -/
noncomputable def sumCospanCompApexIso (X Y Z : Type u) :
    (Cospan.comp (sumCospan X Y) (sumCospan Y Z)).apex ≅ X ⊕ Y ⊕ Z :=
  have hcomp :
      GlobularIso (D := CospanDbl (Type u)) (a := ⟨X⟩) (b := ⟨Z⟩)
        (sumCospan X Y ⊙ sumCospan Y Z) (coprodCospan X Y ⊙ coprodCospan Y Z) :=
    CellIso.hcomp (sumCospanIsoCoprodCospan X Y) (sumCospanIsoCoprodCospan Y Z)
  hcomp.apexIso ≪≫ coprodCospanCompApexIso X Y Z ≪≫
    coprod.mapIso (Iso.refl X) (Types.binaryCoproductIso Y Z) ≪≫
    Types.binaryCoproductIso X (Y ⊕ Z)

@[reassoc (attr := simp)]
theorem inl_sumCospanCompApexIso_hom (X Y Z : Type u) :
    pushout.inl (sumCospan X Y).right (sumCospan Y Z).left ≫
        (sumCospanCompApexIso X Y Z).hom =
      TypeCat.ofHom (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) := by
  suffices h : (Types.binaryCoproductIso X Y).inv ≫
      coprod.desc (TypeCat.ofHom Sum.inl)
        (coprod.inl ≫ (Types.binaryCoproductIso Y Z).hom ≫ TypeCat.ofHom Sum.inr) =
        TypeCat.ofHom (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) by
    simpa [sumCospanCompApexIso, hcomp_hom] using h
  apply (cancel_epi (Types.binaryCoproductIso X Y).hom).mp
  simp only [Iso.hom_inv_id_assoc]
  apply coprod.hom_ext
  · rw [coprod.inl_desc, ← Category.assoc, Types.binaryCoproductIso_inl_comp_hom]
    ext x
    rfl
  · rw [coprod.inr_desc, ← Category.assoc, Types.binaryCoproductIso_inl_comp_hom,
      ← Category.assoc, Types.binaryCoproductIso_inr_comp_hom]
    ext y
    rfl

@[reassoc (attr := simp)]
theorem inr_sumCospanCompApexIso_hom (X Y Z : Type u) :
    pushout.inr (sumCospan X Y).right (sumCospan Y Z).left ≫
        (sumCospanCompApexIso X Y Z).hom = TypeCat.ofHom Sum.inr := by
  simp [sumCospanCompApexIso, CellIso.hcomp_hom, hcomp_hom]

/-- Type equivalence witnessing `(sumCospan X Y ⊙ sumCospan Y Z).apex ≃ X ⊕ Y ⊕ Z`. -/
noncomputable def sumCospanCompApexEquiv (X Y Z : Type u) :
    (Cospan.comp (sumCospan X Y) (sumCospan Y Z)).apex ≃ X ⊕ Y ⊕ Z :=
  (sumCospanCompApexIso X Y Z).toEquiv

@[simp]
theorem sumCospanCompApexEquiv_apply_inl_inl (X Y Z : Type u) (x : X) :
    sumCospanCompApexEquiv X Y Z
        (pushout.inl (sumCospan X Y).right (sumCospan Y Z).left (Sum.inl x)) = Sum.inl x := by
  exact types_congr_hom (inl_sumCospanCompApexIso_hom X Y Z) (Sum.inl x)

@[simp]
theorem sumCospanCompApexEquiv_apply_inl_inr (X Y Z : Type u) (y : Y) :
    sumCospanCompApexEquiv X Y Z
        (pushout.inl (sumCospan X Y).right (sumCospan Y Z).left (Sum.inr y)) =
      Sum.inr (Sum.inl y) := by
  exact types_congr_hom (inl_sumCospanCompApexIso_hom X Y Z) (Sum.inr y)

@[simp]
theorem sumCospanCompApexEquiv_apply_inr_inl (X Y Z : Type u) (y : Y) :
    sumCospanCompApexEquiv X Y Z
        (pushout.inr (sumCospan X Y).right (sumCospan Y Z).left (Sum.inl y)) =
      Sum.inr (Sum.inl y) := by
  exact types_congr_hom (inr_sumCospanCompApexIso_hom X Y Z) (Sum.inl y)

@[simp]
theorem sumCospanCompApexEquiv_apply_inr_inr (X Y Z : Type u) (z : Z) :
    sumCospanCompApexEquiv X Y Z
        (pushout.inr (sumCospan X Y).right (sumCospan Y Z).left (Sum.inr z)) =
      Sum.inr (Sum.inr z) := by
  exact types_congr_hom (inr_sumCospanCompApexIso_hom X Y Z) (Sum.inr z)

end Types

end Coproduct

end TauCeti.CospanDbl
