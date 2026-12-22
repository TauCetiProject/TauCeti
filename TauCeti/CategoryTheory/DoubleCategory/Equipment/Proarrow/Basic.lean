/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.ProarrowEquipment.Basic
public import TauCeti.CategoryTheory.Bicategory.ProarrowEquipment.Framed
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.TightBicat
public import TauCeti.CategoryTheory.FiberedCategory.Opposite
public import TauCeti.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.CategoryTheory.IsoCat
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Basic

/-!
# Pseudo double categories from proarrow equipments

Given a pseudofunctor `F : K ⥤ᵖ M` out of a strict bicategory `K`, its framed-cell calculus
assembles into a pseudo double category `TauCeti.ProarrowDouble F` whose tight category is `K`
(via `InducedCategory`), whose loose arrows from `a` to `b` are 1-morphisms
`F.obj a ⟶ F.obj b` in `M`,
and whose cells `Cell m n f g` are 2-morphisms `m ≫ F.map g ⟶ F.map f ≫ n` in `M`.

When `F` is a proarrow equipment (`CategoryTheory.Pseudofunctor.IsProarrowEquipment`), the
source–target functor `srcTgt (ProarrowDouble F)` is
both a fibration and an opfibration (`IsFibered` and `.op.IsFibered`), so `ProarrowDouble F` is an
equipment (`IsEquipment`). The loose bicategory
`LooseBicat (ProarrowDouble F)` compares strictly with `M` (isomorphic when `F.obj` is bijective),
and when `F` is locally full and faithful, the tight 2-category `TightBicat (ProarrowDouble F)` is
strictly isomorphic to `K`.

## Main declarations

* `TauCeti.ProarrowDouble`: the object wrapper and `PseudoDoubleCategory` instance induced by a
  pseudofunctor `F : K ⥤ᵖ M` out of a strict bicategory `K`.
* `TauCeti.ProarrowDouble.restrictHom` and `TauCeti.ProarrowDouble.extendHom`: strongly cartesian
  restriction lifts and strongly cocartesian extension lifts, yielding `IsFibered` instances for
  `srcTgt (ProarrowDouble F)` and `(srcTgt (ProarrowDouble F)).op` whenever every `F.map f` has a
  right adjoint.
* `TauCeti.ProarrowDouble.isEquipment_of_isLeftAdjoint` and
  `TauCeti.ProarrowDouble.instIsEquipment`: `ProarrowDouble F` is an equipment whenever every
  `F.map f` has a right adjoint (in particular whenever `F.IsProarrowEquipment`).
* `TauCeti.ProarrowDouble.looseBicatToTarget` and `TauCeti.ProarrowDouble.looseBicatOfTarget`:
  strict pseudofunctors comparing `LooseBicat (ProarrowDouble F)` with `M`, mutually inverse when
  `F.obj` is bijective.
* `TauCeti.ProarrowDouble.tightBicatToDomain` and `TauCeti.ProarrowDouble.tightBicatOfDomain`:
  mutually inverse strict pseudofunctors comparing `TightBicat (ProarrowDouble F)` with `K` when
  `F` is locally full and faithful.
* `TauCeti.ProarrowDouble.full_unit_iff_isLocallyDiscrete`: characterization of when
  `PseudoDoubleCategory.unit (ProarrowDouble F)` is full.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Definition C.1 and Propositions C.2–C.3.
* R. J. Wood, *Abstract proarrows I*, Cahiers de Topologie et Géométrie Différentielle
  Catégoriques **23** (1982), no. 3, 279–290, Axioms 2–4.
-/

public section

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace TauCeti

open CategoryTheory _root_.CategoryTheory.Bicategory PseudoDoubleCategoryStruct

/-- Object wrapper for the pseudo double category induced by a pseudofunctor `F : K ⥤ᵖ M`. -/
@[ext]
structure ProarrowDouble {K : Type u₁} [Bicategory.{w₁, v₁} K]
    {M : Type u₂} [Bicategory.{w₂, v₂} M] (F : K ⥤ᵖ M) : Type u₁ where
  /-- The underlying object of the tight bicategory `K`. -/
  obj : K

namespace ProarrowDouble

section PseudoDoubleCategory

variable {K : Type u₁} [Bicategory.{w₁, v₁} K] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  (F : K ⥤ᵖ M) [Bicategory.Strict K]

/-- The tight category of `ProarrowDouble F`, induced from the strict bicategory `K`. -/
instance instCategory : Category.{v₁} (ProarrowDouble F) :=
  inferInstanceAs (Category (InducedCategory K (ProarrowDouble.obj (F := F))))

/-- The pseudo double category operations on `ProarrowDouble F`, using framed cells
`F.ProarrowCell`. -/
instance instPseudoDoubleCategoryStruct :
    PseudoDoubleCategoryStruct.{u₁, v₁, v₂, w₂} (ProarrowDouble F) where
  Loose a b := F.obj a.obj ⟶ F.obj b.obj
  Cell m n f g := F.ProarrowCell m n f.hom g.hom
  looseId a := 𝟙 (F.obj a.obj)
  looseComp m n := m ≫ n
  cellId m := Pseudofunctor.ProarrowCell.cellId F m
  vcomp α β hf hg :=
    Pseudofunctor.ProarrowCell.vcomp α β
      (congrArg InducedCategory.Hom.hom hf) (congrArg InducedCategory.Hom.hom hg)
  unitCell f := Pseudofunctor.ProarrowCell.unitCell F f.hom
  hcomp α β := Pseudofunctor.ProarrowCell.hcomp α β
  leftUnitor m := Pseudofunctor.ProarrowCell.leftUnitorCell F m
  leftUnitorInv m := Pseudofunctor.ProarrowCell.leftUnitorInvCell F m
  rightUnitor m := Pseudofunctor.ProarrowCell.rightUnitorCell F m
  rightUnitorInv m := Pseudofunctor.ProarrowCell.rightUnitorInvCell F m
  associator m n p := Pseudofunctor.ProarrowCell.associatorCell F m n p
  associatorInv m n p := Pseudofunctor.ProarrowCell.associatorInvCell F m n p

/-- The pseudo double category on `ProarrowDouble F` constructed from a pseudofunctor out of a
strict bicategory `K`. -/
instance instPseudoDoubleCategory :
    PseudoDoubleCategory.{u₁, v₁, v₂, w₂} (ProarrowDouble F) where
  toPseudoDoubleCategoryStruct := instPseudoDoubleCategoryStruct F
  id_vcomp α := Pseudofunctor.ProarrowCell.cellId_vcomp α
  vcomp_id α := Pseudofunctor.ProarrowCell.vcomp_cellId α
  vcomp_assoc α β γ _ _ _ _ _ _ _ _ :=
    Pseudofunctor.ProarrowCell.vcomp_assoc α β γ _ _ _ _ _ _ _ _
  unitCell_id _ := Pseudofunctor.ProarrowCell.unitCell_id
  unitCell_comp f g h :=
    Pseudofunctor.ProarrowCell.unitCell_comp f.hom g.hom _ (congrArg InducedCategory.Hom.hom h)
  hcomp_cellId := Pseudofunctor.ProarrowCell.hcomp_cellId
  interchange α α' β β' _ _ _ := Pseudofunctor.ProarrowCell.interchange α α' β β' _ _ _
  leftUnitor_vcomp_inv := fun m => Pseudofunctor.ProarrowCell.leftUnitorCell_vcomp_inv F m
  leftUnitorInv_vcomp := fun m => Pseudofunctor.ProarrowCell.leftUnitorInvCell_vcomp F m
  rightUnitor_vcomp_inv := fun m => Pseudofunctor.ProarrowCell.rightUnitorCell_vcomp_inv F m
  rightUnitorInv_vcomp := fun m => Pseudofunctor.ProarrowCell.rightUnitorInvCell_vcomp F m
  associator_vcomp_inv := fun m n p => Pseudofunctor.ProarrowCell.associatorCell_vcomp_inv F m n p
  associatorInv_vcomp := fun m n p => Pseudofunctor.ProarrowCell.associatorInvCell_vcomp F m n p
  leftUnitor_naturality := fun α => Pseudofunctor.ProarrowCell.leftUnitor_naturality (F := F) α
  rightUnitor_naturality := fun α => Pseudofunctor.ProarrowCell.rightUnitor_naturality (F := F) α
  associator_naturality := fun α β γ =>
    Pseudofunctor.ProarrowCell.associator_naturality (F := F) α β γ
  pentagon := fun m n p q => Pseudofunctor.ProarrowCell.pentagon (F := F) m n p q
  triangle := fun m n => Pseudofunctor.ProarrowCell.triangle (F := F) m n

variable {F}

@[ext]
theorem cell_ext {a b c d : ProarrowDouble F} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} {α β : Cell m n f g} (h : α.hom = β.hom) : α = β :=
  Pseudofunctor.ProarrowCell.ext h

@[simp]
theorem looseId_def (a : ProarrowDouble F) : looseId a = 𝟙 (F.obj a.obj) := (rfl)

@[simp]
theorem looseComp_def {a b c : ProarrowDouble F} (m : Loose a b) (n : Loose b c) :
    m ⊙ n = m ≫ n := (rfl)

@[simp]
theorem cellId_def {a b : ProarrowDouble F} (m : Loose a b) :
    cellId m = Pseudofunctor.ProarrowCell.cellId F m := (rfl)

@[simp]
theorem vcomp_def {a b c d e e' : ProarrowDouble F} {m : Loose a b} {n : Loose c d}
    {p : Loose e e'} {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'}
    {f'' : a ⟶ e} {g'' : b ⟶ e'} (α : Cell m n f g) (β : Cell n p f' g')
    (hf : f ≫ f' = f'') (hg : g ≫ g' = g'') :
    vcomp α β hf hg = Pseudofunctor.ProarrowCell.vcomp α β
      (congrArg InducedCategory.Hom.hom hf) (congrArg InducedCategory.Hom.hom hg) := (rfl)

@[simp]
theorem unitCell_def {a c : ProarrowDouble F} (f : a ⟶ c) :
    unitCell f = Pseudofunctor.ProarrowCell.unitCell F f.hom := (rfl)

@[simp]
theorem hcomp_def {a b c a' b' c' : ProarrowDouble F} {m : Loose a b} {m' : Loose b c}
    {n : Loose a' b'} {n' : Loose b' c'} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (α : Cell m n f g) (β : Cell m' n' g h) :
    hcomp α β = Pseudofunctor.ProarrowCell.hcomp α β := (rfl)

@[simp]
theorem leftUnitor_def {a b : ProarrowDouble F} (m : Loose a b) :
    PseudoDoubleCategoryStruct.leftUnitor m = Pseudofunctor.ProarrowCell.leftUnitorCell F m :=
  (rfl)

@[simp]
theorem leftUnitorInv_def {a b : ProarrowDouble F} (m : Loose a b) :
    leftUnitorInv m = Pseudofunctor.ProarrowCell.leftUnitorInvCell F m := (rfl)

@[simp]
theorem rightUnitor_def {a b : ProarrowDouble F} (m : Loose a b) :
    PseudoDoubleCategoryStruct.rightUnitor m = Pseudofunctor.ProarrowCell.rightUnitorCell F m :=
  (rfl)

@[simp]
theorem rightUnitorInv_def {a b : ProarrowDouble F} (m : Loose a b) :
    rightUnitorInv m = Pseudofunctor.ProarrowCell.rightUnitorInvCell F m := (rfl)

@[simp]
theorem associator_def {a b c d : ProarrowDouble F}
    (m : Loose a b) (n : Loose b c) (p : Loose c d) :
    PseudoDoubleCategoryStruct.associator m n p =
      Pseudofunctor.ProarrowCell.associatorCell F m n p := (rfl)

@[simp]
theorem associatorInv_def {a b c d : ProarrowDouble F}
    (m : Loose a b) (n : Loose b c) (p : Loose c d) :
    associatorInv m n p = Pseudofunctor.ProarrowCell.associatorInvCell F m n p := (rfl)

end PseudoDoubleCategory

section Fibration

variable {K : Type u₁} [Bicategory.{w₁, v₁} K] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  (F : K ⥤ᵖ M) [Bicategory.Strict K]

/-- The cartesian restriction lift in `LooseArrow (ProarrowDouble F)` of `n` along `(f, g)`
associated to a right adjoint `r_g` of `F.map g.hom`. -/
-- Dependent projection statements need the object and boundary maps to reduce.
@[expose]
def restrictHom {a b c d : ProarrowDouble F} (f : a ⟶ c) (n : Loose c d) (g : b ⟶ d)
    {r_g : F.obj d.obj ⟶ F.obj b.obj} (adj_g : F.map g.hom ⊣ r_g) :
    (⟨a, b, (F.map f.hom ≫ n) ≫ r_g⟩ : LooseArrow (ProarrowDouble F)) ⟶ ⟨c, d, n⟩ :=
  ⟨f, g, Pseudofunctor.ProarrowCell.restrictCell F f.hom n adj_g⟩

@[simp]
theorem restrictHom_left {a b c d : ProarrowDouble F} (f : a ⟶ c) (n : Loose c d) (g : b ⟶ d)
    {r_g : F.obj d.obj ⟶ F.obj b.obj} (adj_g : F.map g.hom ⊣ r_g) :
    (restrictHom F f n g adj_g).left = f := (rfl)

@[simp]
theorem restrictHom_right {a b c d : ProarrowDouble F} (f : a ⟶ c) (n : Loose c d) (g : b ⟶ d)
    {r_g : F.obj d.obj ⟶ F.obj b.obj} (adj_g : F.map g.hom ⊣ r_g) :
    (restrictHom F f n g adj_g).right = g := (rfl)

@[simp]
theorem restrictHom_cell {a b c d : ProarrowDouble F} (f : a ⟶ c) (n : Loose c d) (g : b ⟶ d)
    {r_g : F.obj d.obj ⟶ F.obj b.obj} (adj_g : F.map g.hom ⊣ r_g) :
    (restrictHom F f n g adj_g).cell =
      Pseudofunctor.ProarrowCell.restrictCell F f.hom n adj_g := (rfl)

instance isHomLift_restrictHom {a b c d : ProarrowDouble F} (f : a ⟶ c) (n : Loose c d)
    (g : b ⟶ d) {r_g : F.obj d.obj ⟶ F.obj b.obj} (adj_g : F.map g.hom ⊣ r_g) :
    (PseudoDoubleCategory.srcTgt (ProarrowDouble F)).IsHomLift
      (CategoryTheory.Prod.mkHom f g) (restrictHom F f n g adj_g) :=
  (LooseArrow.isHomLift_srcTgt_iff _ _ _).mpr ⟨rfl, rfl⟩

instance isStronglyCartesian_restrictHom {a b c d : ProarrowDouble F} (f : a ⟶ c) (n : Loose c d)
    (g : b ⟶ d) {r_g : F.obj d.obj ⟶ F.obj b.obj} (adj_g : F.map g.hom ⊣ r_g) :
    (PseudoDoubleCategory.srcTgt (ProarrowDouble F)).IsStronglyCartesian
      (CategoryTheory.Prod.mkHom f g) (restrictHom F f n g adj_g) where
  universal_property' {X'} fg' φ' hφ' := by
    rcases X' with ⟨x₁, x₂, m'⟩
    rcases fg' with ⟨f', g'⟩
    -- Product hom components are tight arrows; these ascriptions expose their endpoints.
    let l' : x₁ ⟶ a := f'
    let r' : x₂ ⟶ b := g'
    obtain ⟨hleft, hright⟩ := (LooseArrow.isHomLift_srcTgt_iff _ _ φ').mp hφ'
    have hleft' : φ'.left = l' ≫ f := hleft
    have hright' : φ'.right = r' ≫ g := hright
    let liftCell : Cell m' ((F.map f.hom ≫ n) ≫ r_g) l' r' :=
      Pseudofunctor.ProarrowCell.restrictLift F f.hom n adj_g
        (congrArg InducedCategory.Hom.hom hleft').symm
        (congrArg InducedCategory.Hom.hom hright').symm φ'.cell
    refine ⟨⟨l', r', liftCell⟩, ⟨Functor.isHomLift_iff_map_eq.mpr rfl, ?_⟩, ?_⟩
    · refine LooseArrow.Hom.ext' hleft'.symm hright'.symm ?_
      simp only [LooseArrow.comp_cell, restrictHom_cell]
      rw [← Pseudofunctor.ProarrowCell.restrictLift_vcomp_restrictCell
          F f.hom n adj_g (congrArg InducedCategory.Hom.hom hleft').symm
          (congrArg InducedCategory.Hom.hom hright').symm φ'.cell,
        ← ProarrowDouble.vcomp_def]
      exact PseudoDoubleCategory.vcomp_heq_vcomp liftCell _ rfl rfl hleft'.symm hright'.symm
    · rintro χ ⟨hχlift, hχcomp⟩
      obtain ⟨hχl, hχr⟩ := (LooseArrow.isHomLift_srcTgt_iff _ _ χ).mp hχlift
      have hχl' : χ.left = l' := hχl
      have hχr' : χ.right = r' := hχr
      refine LooseArrow.hom_ext hχl' hχr' ?_
      have hcell : (χ ≫ restrictHom F f n g adj_g).cell ≍ φ'.cell :=
        congr_arg_heq LooseArrow.Hom.cell hχcomp
      simp only [LooseArrow.comp_cell, restrictHom_cell] at hcell
      refine Pseudofunctor.ProarrowCell.restrictLift_unique F f.hom n adj_g _ _ φ'.cell _ ?_
      refine eq_of_heq (HEq.trans ?_ hcell)
      rw [← ProarrowDouble.vcomp_def]
      exact (PseudoDoubleCategory.vcomp_cast_left χ.cell _ hχl' hχr'
        hleft'.symm hright'.symm).heq.trans
          (PseudoDoubleCategory.vcomp_heq_vcomp χ.cell _ _ _ rfl rfl)

/-- If every 1-morphism in the image of `F` has a right adjoint in `M`, then
`srcTgt (ProarrowDouble F)` is a fibration. -/
theorem isFibered_srcTgt_of_isLeftAdjoint
    (h : ∀ {a b : K} (f : a ⟶ b), IsLeftAdjoint (F.map f)) :
    (PseudoDoubleCategory.srcTgt (ProarrowDouble F)).IsFibered :=
  Functor.IsFibered.of_exists_isStronglyCartesian fun X Y fg => by
    rcases X with ⟨s, t, m⟩
    rcases Y with ⟨a, b⟩
    rcases fg with ⟨f, g⟩
    -- Product hom components have the same underlying tight arrows.
    let f' : a ⟶ s := f
    let g' : b ⟶ t := g
    have : IsLeftAdjoint (F.map g'.hom) := h g'.hom
    exact ⟨⟨a, b, (F.map f'.hom ≫ m) ≫ Bicategory.rightAdjoint (F.map g'.hom)⟩,
      restrictHom F f' m g' (Bicategory.Adjunction.ofIsLeftAdjoint (F.map g'.hom)),
      isStronglyCartesian_restrictHom F f' m g' _⟩

instance isFibered_srcTgt [F.IsProarrowEquipment] :
    (PseudoDoubleCategory.srcTgt (ProarrowDouble F)).IsFibered :=
  isFibered_srcTgt_of_isLeftAdjoint F fun _ => inferInstance

/-- If every `1`-morphism in the image of `F` has a right adjoint in `M`, then `ProarrowDouble F`
is an equipment. -/
theorem isEquipment_of_isLeftAdjoint
    (h : ∀ {a b : K} (f : a ⟶ b), Bicategory.IsLeftAdjoint (F.map f)) :
    IsEquipment (ProarrowDouble F) :=
  (isEquipment_iff_isFibered_srcTgt (ProarrowDouble F)).mpr
    (ProarrowDouble.isFibered_srcTgt_of_isLeftAdjoint F h)

/-- When `F` is a proarrow equipment out of a strict bicategory, `ProarrowDouble F` is an
equipment. -/
instance instIsEquipment [F.IsProarrowEquipment] :
    IsEquipment (ProarrowDouble F) :=
  isEquipment_of_isLeftAdjoint F fun _ => inferInstance

/-- The cocartesian extension lift in `LooseArrow (ProarrowDouble F)` of `m` along `(f, g)`
associated to a right adjoint `r_f` of `F.map f.hom`. -/
-- Dependent projection statements need the object and boundary maps to reduce.
@[expose]
def extendHom {a b c d : ProarrowDouble F} {f : a ⟶ c} {r_f : F.obj c.obj ⟶ F.obj a.obj}
    (adj_f : F.map f.hom ⊣ r_f) (m : Loose a b) (g : b ⟶ d) :
    (⟨a, b, m⟩ : LooseArrow (ProarrowDouble F)) ⟶ ⟨c, d, (r_f ≫ m) ≫ F.map g.hom⟩ :=
  ⟨f, g, Pseudofunctor.ProarrowCell.extendCell F adj_f m g.hom⟩

@[simp]
theorem extendHom_left {a b c d : ProarrowDouble F} {f : a ⟶ c} {r_f : F.obj c.obj ⟶ F.obj a.obj}
    (adj_f : F.map f.hom ⊣ r_f) (m : Loose a b) (g : b ⟶ d) :
    (extendHom F adj_f m g).left = f := (rfl)

@[simp]
theorem extendHom_right {a b c d : ProarrowDouble F} {f : a ⟶ c} {r_f : F.obj c.obj ⟶ F.obj a.obj}
    (adj_f : F.map f.hom ⊣ r_f) (m : Loose a b) (g : b ⟶ d) :
    (extendHom F adj_f m g).right = g := (rfl)

@[simp]
theorem extendHom_cell {a b c d : ProarrowDouble F} {f : a ⟶ c} {r_f : F.obj c.obj ⟶ F.obj a.obj}
    (adj_f : F.map f.hom ⊣ r_f) (m : Loose a b) (g : b ⟶ d) :
    (extendHom F adj_f m g).cell =
      Pseudofunctor.ProarrowCell.extendCell F adj_f m g.hom := (rfl)

instance isHomLift_extendHom {a b c d : ProarrowDouble F} {f : a ⟶ c}
    {r_f : F.obj c.obj ⟶ F.obj a.obj} (adj_f : F.map f.hom ⊣ r_f) (m : Loose a b) (g : b ⟶ d) :
    (PseudoDoubleCategory.srcTgt (ProarrowDouble F)).IsHomLift
      (CategoryTheory.Prod.mkHom f g) (extendHom F adj_f m g) :=
  (LooseArrow.isHomLift_srcTgt_iff _ _ _).mpr ⟨rfl, rfl⟩

instance isStronglyCocartesian_extendHom {a b c d : ProarrowDouble F} {f : a ⟶ c}
    {r_f : F.obj c.obj ⟶ F.obj a.obj} (adj_f : F.map f.hom ⊣ r_f) (m : Loose a b) (g : b ⟶ d) :
    (PseudoDoubleCategory.srcTgt (ProarrowDouble F)).IsStronglyCocartesian
      (CategoryTheory.Prod.mkHom f g) (extendHom F adj_f m g) where
  universal_property' {Y'} fg' φ' hφ' := by
    rcases Y' with ⟨y₁, y₂, p'⟩
    rcases fg' with ⟨f', g'⟩
    -- Product hom components are tight arrows; these ascriptions expose their endpoints.
    let l' : c ⟶ y₁ := f'
    let r' : d ⟶ y₂ := g'
    obtain ⟨hleft, hright⟩ := (LooseArrow.isHomLift_srcTgt_iff _ _ φ').mp hφ'
    have hleft' : φ'.left = f ≫ l' := hleft
    have hright' : φ'.right = g ≫ r' := hright
    let descCell : Cell ((r_f ≫ m) ≫ F.map g.hom) p' l' r' :=
      Pseudofunctor.ProarrowCell.extendDesc F adj_f m g.hom
        (congrArg InducedCategory.Hom.hom hleft').symm
        (congrArg InducedCategory.Hom.hom hright').symm φ'.cell
    refine ⟨⟨l', r', descCell⟩, ⟨Functor.isHomLift_iff_map_eq.mpr rfl, ?_⟩, ?_⟩
    · refine LooseArrow.Hom.ext' hleft'.symm hright'.symm ?_
      simp only [LooseArrow.comp_cell, extendHom_cell]
      rw [← Pseudofunctor.ProarrowCell.extendCell_vcomp_extendDesc
          F adj_f m g.hom (congrArg InducedCategory.Hom.hom hleft').symm
          (congrArg InducedCategory.Hom.hom hright').symm φ'.cell,
        ← ProarrowDouble.vcomp_def]
      exact PseudoDoubleCategory.vcomp_heq_vcomp _ descCell rfl rfl hleft'.symm hright'.symm
    · rintro χ ⟨hχlift, hχcomp⟩
      obtain ⟨hχl, hχr⟩ := (LooseArrow.isHomLift_srcTgt_iff _ _ χ).mp hχlift
      have hχl' : χ.left = l' := hχl
      have hχr' : χ.right = r' := hχr
      refine LooseArrow.hom_ext hχl' hχr' ?_
      have hcell : (extendHom F adj_f m g ≫ χ).cell ≍ φ'.cell :=
        congr_arg_heq LooseArrow.Hom.cell hχcomp
      simp only [LooseArrow.comp_cell, extendHom_cell] at hcell
      refine Pseudofunctor.ProarrowCell.extendDesc_unique F adj_f m g.hom _ _ φ'.cell _ ?_
      refine eq_of_heq (HEq.trans ?_ hcell)
      rw [← ProarrowDouble.vcomp_def]
      exact (PseudoDoubleCategory.vcomp_cast_right _ χ.cell hχl' hχr'
        hleft'.symm hright'.symm).heq.trans
          (PseudoDoubleCategory.vcomp_heq_vcomp _ χ.cell _ _ rfl rfl)

/-- If every 1-morphism in the image of `F` has a right adjoint in `M`, then
`srcTgt (ProarrowDouble F)` is an opfibration (its opposite is fibered). -/
theorem isFibered_srcTgt_op_of_isLeftAdjoint
    (h : ∀ {a b : K} (f : a ⟶ b), IsLeftAdjoint (F.map f)) :
    (PseudoDoubleCategory.srcTgt (ProarrowDouble F)).op.IsFibered :=
  (Functor.IsFibered.op_iff_exists_isStronglyCocartesian _).mpr fun X Y fg => by
    rcases X with ⟨s, t, m⟩
    rcases Y with ⟨c, d⟩
    rcases fg with ⟨f, g⟩
    -- Product hom components have the same underlying tight arrows.
    let f' : s ⟶ c := f
    let g' : t ⟶ d := g
    have : IsLeftAdjoint (F.map f'.hom) := h f'.hom
    exact ⟨⟨c, d, (Bicategory.rightAdjoint (F.map f'.hom) ≫ m) ≫ F.map g'.hom⟩,
      extendHom F (Bicategory.Adjunction.ofIsLeftAdjoint (F.map f'.hom)) m g',
      isStronglyCocartesian_extendHom F _ m g'⟩

instance isFibered_srcTgt_op [F.IsProarrowEquipment] :
    (PseudoDoubleCategory.srcTgt (ProarrowDouble F)).op.IsFibered :=
  isFibered_srcTgt_op_of_isLeftAdjoint F fun _ => inferInstance

end Fibration

section LooseComparison

variable {K : Type u₁} [Bicategory.{w₁, v₁} K] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  (F : K ⥤ᵖ M) [Bicategory.Strict K]

/-- The strict pseudofunctor from `LooseBicat (ProarrowDouble F)` to `M`, sending `a` to
`F.obj a.obj.obj`, 1-cells to themselves, and globular cells to their underlying 2-morphisms. -/
-- Dependent projection statements need the object and boundary maps to reduce.
@[expose]
def looseBicatToTarget : StrictPseudofunctor (LooseBicat (ProarrowDouble F)) M :=
  StrictPseudofunctor.mk'
    { obj := fun a => F.obj a.obj.obj
      map := fun {a b} (m : F.obj a.obj.obj ⟶ F.obj b.obj.obj) => m
      map₂ := fun {a b} {m n} (α : F.ProarrowCell m n (𝟙 a.obj.obj) (𝟙 b.obj.obj)) =>
        Pseudofunctor.ProarrowCell.toHom₂ F α
      map₂_id := fun {a b} (m : F.obj a.obj.obj ⟶ F.obj b.obj.obj) => by
        rw [LooseHom.id_def (a := a.obj) (b := b.obj) m, cellId_def,
          ← Pseudofunctor.ProarrowCell.ofHom₂_id, Pseudofunctor.ProarrowCell.toHom₂_ofHom₂]
      map₂_comp := fun {a b} {m n p}
          (α : F.ProarrowCell m n (𝟙 a.obj.obj) (𝟙 b.obj.obj))
          (β : F.ProarrowCell n p (𝟙 a.obj.obj) (𝟙 b.obj.obj)) => by
        rw [LooseHom.comp_def (a := a.obj) (b := b.obj) α β, vcomp_def,
          ← Pseudofunctor.ProarrowCell.ofHom₂_toHom₂ F α,
          ← Pseudofunctor.ProarrowCell.ofHom₂_toHom₂ F β,
          Pseudofunctor.ProarrowCell.ofHom₂_comp]
        simp only [Pseudofunctor.ProarrowCell.toHom₂_ofHom₂]
      map₂_whisker_left := fun {a b c} (m : F.obj a.obj.obj ⟶ F.obj b.obj.obj) {g g'}
          (η : F.ProarrowCell g g' (𝟙 b.obj.obj) (𝟙 c.obj.obj)) => by
        have hη := (Pseudofunctor.ProarrowCell.ofHom₂_toHom₂ F η).symm
        simp only [LooseBicat.whiskerLeft_def, Globular.whiskerLeft_def, cellId_def, hcomp_def,
          eqToHom_refl, Category.id_comp, Category.comp_id]
        rw [hη, ← Pseudofunctor.ProarrowCell.ofHom₂_id,
          Pseudofunctor.ProarrowCell.hcomp_ofHom₂, Pseudofunctor.ProarrowCell.toHom₂_ofHom₂]
        simp
      map₂_whisker_right := fun {a b c} {f f'}
          (η : F.ProarrowCell f f' (𝟙 a.obj.obj) (𝟙 b.obj.obj))
          (g : F.obj b.obj.obj ⟶ F.obj c.obj.obj) => by
        have hη := (Pseudofunctor.ProarrowCell.ofHom₂_toHom₂ F η).symm
        simp only [LooseBicat.whiskerRight_def, Globular.whiskerRight_def, cellId_def, hcomp_def,
          eqToHom_refl, Category.id_comp, Category.comp_id]
        rw [hη, ← Pseudofunctor.ProarrowCell.ofHom₂_id,
          Pseudofunctor.ProarrowCell.hcomp_ofHom₂, Pseudofunctor.ProarrowCell.toHom₂_ofHom₂]
        simp
      map₂_left_unitor := fun {a b} (m : F.obj a.obj.obj ⟶ F.obj b.obj.obj) => by
        simp [LooseBicat.leftUnitor_hom, leftUnitor_def]
      map₂_right_unitor := fun {a b} (m : F.obj a.obj.obj ⟶ F.obj b.obj.obj) => by
        simp [LooseBicat.rightUnitor_hom, rightUnitor_def]
      map₂_associator := fun {a b c d} (m : F.obj a.obj.obj ⟶ F.obj b.obj.obj)
          (n : F.obj b.obj.obj ⟶ F.obj c.obj.obj)
          (p : F.obj c.obj.obj ⟶ F.obj d.obj.obj) => by
        simp [LooseBicat.associator_hom, associator_def] }

@[simp]
theorem looseBicatToTarget_obj (a : LooseBicat (ProarrowDouble F)) :
    (looseBicatToTarget F).obj a = F.obj a.obj.obj := (rfl)

@[simp]
theorem looseBicatToTarget_map {a b : LooseBicat (ProarrowDouble F)}
    (m : F.obj a.obj.obj ⟶ F.obj b.obj.obj) :
    (looseBicatToTarget F).map (X := a) (Y := b) m = m := (rfl)

@[simp]
theorem looseBicatToTarget_map₂ {a b : LooseBicat (ProarrowDouble F)}
    {m n : F.obj a.obj.obj ⟶ F.obj b.obj.obj}
    (α : F.ProarrowCell m n (𝟙 a.obj.obj) (𝟙 b.obj.obj)) :
    (looseBicatToTarget F).map₂ (a := a) (b := b) (f := m) (g := n) α =
      Pseudofunctor.ProarrowCell.toHom₂ F α := (rfl)

/-- The inverse hom-category functor `(F.obj a.obj ⟶ F.obj b.obj) ⥤ LooseHom a b` on
`ProarrowDouble F`. -/
-- Dependent projection statements need the object and boundary maps to reduce.
@[expose]
def looseHomOfTarget (a b : ProarrowDouble F) :
    (F.obj a.obj ⟶ F.obj b.obj) ⥤ LooseHom a b where
  obj m := (m : LooseHom a b)
  map φ := (Pseudofunctor.ProarrowCell.ofHom₂ F φ : _ ⟶ _)
  map_id m := by
    rw [LooseHom.id_def (a := a) (b := b) m, cellId_def]
    exact Pseudofunctor.ProarrowCell.ofHom₂_id F m
  map_comp {m n p} ψ θ := by
    rw [LooseHom.comp_def (a := a) (b := b) (m := m) (n := n) (p := p), vcomp_def]
    exact (Pseudofunctor.ProarrowCell.ofHom₂_comp (F := F) ψ θ).symm

@[simp]
theorem looseHomOfTarget_obj (a b : ProarrowDouble F) (m : F.obj a.obj ⟶ F.obj b.obj) :
    (looseHomOfTarget F a b).obj m = (m : LooseHom a b) := (rfl)

@[simp]
theorem looseHomOfTarget_map (a b : ProarrowDouble F) {m n : F.obj a.obj ⟶ F.obj b.obj}
    (φ : m ⟶ n) :
    (looseHomOfTarget F a b).map φ = Pseudofunctor.ProarrowCell.ofHom₂ F φ := (rfl)

/-- `looseBicatToTarget F` induces a strict isomorphism on every hom-category. -/
def looseHomIsoCat (a b : ProarrowDouble F) :
    IsoCat (LooseHom a b) (F.obj a.obj ⟶ F.obj b.obj) where
  functor := (looseBicatToTarget F).mapFunctor ⟨a⟩ ⟨b⟩
  inverse := looseHomOfTarget F a b
  unit_eq := Functor.hext (fun _ => rfl) fun _ _ α =>
    heq_of_eq (Pseudofunctor.ProarrowCell.ofHom₂_toHom₂ F α).symm
  counit_eq := Functor.hext (fun _ => rfl) fun _ _ φ =>
    heq_of_eq (Pseudofunctor.ProarrowCell.toHom₂_ofHom₂ F φ)

/-- The loose comparison induces an isomorphism on every hom-category. -/
instance isIso_looseBicatToTarget_mapFunctor (a b : LooseBicat (ProarrowDouble F)) :
    ((looseBicatToTarget F).mapFunctor a b).IsIso :=
  (looseHomIsoCat F a.obj b.obj).isIso_functor

/-- The loose comparison is bijective on 2-cells. -/
theorem looseBicatToTarget_map₂_bijective {a b : LooseBicat (ProarrowDouble F)}
    (m n : F.obj a.obj.obj ⟶ F.obj b.obj.obj) :
    Function.Bijective
      ((looseBicatToTarget F).map₂ (a := a) (b := b) (f := m) (g := n)) :=
  (Functor.FullyFaithful.ofFullyFaithful ((looseBicatToTarget F).mapFunctor a b)).map_bijective m n

/-- If `M` is a strict bicategory, then `LooseBicat (ProarrowDouble F)` is strict. -/
theorem strict_looseBicat_of_strict [Bicategory.Strict M] :
    Bicategory.Strict (LooseBicat (ProarrowDouble F)) :=
  (looseBicatToTarget F).strict_of_injective (fun _ _ _ _ h => h)

section BijectiveObj

/-- When `F.obj` is bijective, `looseBicatToTarget F` is bijective on objects. -/
theorem looseBicatToTarget_obj_bijective (hobj : Function.Bijective F.obj) :
    Function.Bijective (looseBicatToTarget F).obj :=
  ⟨fun a b h => by
      have ha : a.obj.obj = b.obj.obj := hobj.injective h
      cases a with | mk a =>
      cases b with | mk b =>
      cases a; cases b; cases ha; rfl,
    fun y =>
      ⟨LooseBicat.mk (ProarrowDouble.mk (Classical.choose (hobj.surjective y))),
        Classical.choose_spec (hobj.surjective y)⟩⟩

private theorem castHom_id_functor (hobj : Function.Surjective F.obj) (x : M) :
    (castHom (B := M) (Classical.choose_spec (hobj x)).symm
        (Classical.choose_spec (hobj x)).symm (𝟙 x) :
        LooseBicat.mk (ProarrowDouble.mk (Classical.choose (hobj x))) ⟶
          LooseBicat.mk (ProarrowDouble.mk (Classical.choose (hobj x)))) =
      𝟙 (LooseBicat.mk (ProarrowDouble.mk (Classical.choose (hobj x)))) := by
  rw [LooseBicat.id_def, looseId_def]
  exact castHom_id (Classical.choose_spec (hobj x)).symm

omit [Bicategory.Strict K] in
private theorem castHom_comp_functor (hobj : Function.Surjective F.obj) {x y z : M}
    (m : x ⟶ y) (n : y ⟶ z) :
    (castHom (B := M) (Classical.choose_spec (hobj x)).symm
        (Classical.choose_spec (hobj z)).symm (m ≫ n) :
        F.obj (Classical.choose (hobj x)) ⟶
          F.obj (Classical.choose (hobj z))) =
      (castHom (B := M) (Classical.choose_spec (hobj x)).symm
          (Classical.choose_spec (hobj y)).symm m) ≫
        (castHom (B := M) (Classical.choose_spec (hobj y)).symm
          (Classical.choose_spec (hobj z)).symm n) :=
  castHom_comp _ _ _ m n

private theorem toHom₂_eqToHom {a b : ProarrowDouble F} {m n : LooseHom a b} (h : m = n) :
    Pseudofunctor.ProarrowCell.toHom₂ F (eqToHom h : m ⟶ n) =
      @eqToHom (F.obj a.obj ⟶ F.obj b.obj)
        (Bicategory.homCategory (F.obj a.obj) (F.obj b.obj)).toCategoryStruct m n h := by
  subst h
  rw [eqToHom_refl, eqToHom_refl, LooseHom.id_def, cellId_def,
    ← Pseudofunctor.ProarrowCell.ofHom₂_id, Pseudofunctor.ProarrowCell.toHom₂_ofHom₂]

private theorem toHom₂_comp {a b : ProarrowDouble F} {m n p : LooseHom a b}
    (α : m ⟶ n) (β : n ⟶ p) :
    Pseudofunctor.ProarrowCell.toHom₂ F (α ≫ β) =
      Pseudofunctor.ProarrowCell.toHom₂ F α ≫ Pseudofunctor.ProarrowCell.toHom₂ F β :=
  (looseBicatToTarget F).map₂_comp (a := ⟨a⟩) (b := ⟨b⟩) α β

private noncomputable abbrev targetObj (hobj : Function.Surjective F.obj) (x : M) :
    LooseBicat (ProarrowDouble F) := ⟨⟨Classical.choose (hobj x)⟩⟩

private noncomputable abbrev targetMap (hobj : Function.Surjective F.obj) {x y : M} (m : x ⟶ y) :
    targetObj F hobj x ⟶ targetObj F hobj y :=
  castHom (B := M) (Classical.choose_spec (hobj x)).symm (Classical.choose_spec (hobj y)).symm m

private theorem looseBicatOfTarget_whiskerLeft (hobj : Function.Surjective F.obj)
    {x y z : M} (m : x ⟶ y) {n n' : y ⟶ z} (η : n ⟶ n') :
    let η' : targetMap F hobj n ⟶ targetMap F hobj n' :=
      Pseudofunctor.ProarrowCell.ofHom₂ F
        (castHom₂ (B := M) (Classical.choose_spec (hobj y)).symm
          (Classical.choose_spec (hobj z)).symm η)
    (Pseudofunctor.ProarrowCell.ofHom₂ F
        (castHom₂ (B := M) (Classical.choose_spec (hobj x)).symm
          (Classical.choose_spec (hobj z)).symm (m ◁ η)) :
        targetMap F hobj (m ≫ n) ⟶ targetMap F hobj (m ≫ n')) =
      (eqToHom (castHom_comp_functor F hobj m n) :
        targetMap F hobj (m ≫ n) ⟶ targetMap F hobj m ≫ targetMap F hobj n) ≫
        (targetMap F hobj m ◁ η') ≫
        (eqToHom (castHom_comp_functor F hobj m n').symm :
        targetMap F hobj m ≫ targetMap F hobj n' ⟶ targetMap F hobj (m ≫ n')) := by
  intro η'
  dsimp only [targetMap, η']
  apply (Pseudofunctor.ProarrowCell.globularEquiv F _ _).injective
  rw [Pseudofunctor.ProarrowCell.globularEquiv_apply,
    Pseudofunctor.ProarrowCell.globularEquiv_apply,
    Pseudofunctor.ProarrowCell.toHom₂_ofHom₂,
    castHom₂_whiskerLeft (hy := (Classical.choose_spec (hobj y)).symm),
    toHom₂_comp, toHom₂_comp, toHom₂_eqToHom, toHom₂_eqToHom]
  simp [LooseBicat.whiskerLeft_def, Globular.whiskerLeft_def, cellId_def, hcomp_def,
    ← Pseudofunctor.ProarrowCell.ofHom₂_id, Pseudofunctor.ProarrowCell.hcomp_ofHom₂]

private theorem looseBicatOfTarget_whiskerRight (hobj : Function.Surjective F.obj)
    {x y z : M} {m m' : x ⟶ y} (η : m ⟶ m') (n : y ⟶ z) :
    let η' : targetMap F hobj m ⟶ targetMap F hobj m' :=
      Pseudofunctor.ProarrowCell.ofHom₂ F
        (castHom₂ (B := M) (Classical.choose_spec (hobj x)).symm
          (Classical.choose_spec (hobj y)).symm η)
    (Pseudofunctor.ProarrowCell.ofHom₂ F
        (castHom₂ (B := M) (Classical.choose_spec (hobj x)).symm
          (Classical.choose_spec (hobj z)).symm (η ▷ n)) :
        targetMap F hobj (m ≫ n) ⟶ targetMap F hobj (m' ≫ n)) =
      (eqToHom (castHom_comp_functor F hobj m n) :
        targetMap F hobj (m ≫ n) ⟶ targetMap F hobj m ≫ targetMap F hobj n) ≫
        (η' ▷ targetMap F hobj n) ≫
        (eqToHom (castHom_comp_functor F hobj m' n).symm :
        targetMap F hobj m' ≫ targetMap F hobj n ⟶ targetMap F hobj (m' ≫ n)) := by
  intro η'
  dsimp only [targetMap, η']
  apply (Pseudofunctor.ProarrowCell.globularEquiv F _ _).injective
  rw [Pseudofunctor.ProarrowCell.globularEquiv_apply,
    Pseudofunctor.ProarrowCell.globularEquiv_apply,
    Pseudofunctor.ProarrowCell.toHom₂_ofHom₂,
    castHom₂_whiskerRight (hy := (Classical.choose_spec (hobj y)).symm),
    toHom₂_comp, toHom₂_comp, toHom₂_eqToHom, toHom₂_eqToHom]
  simp [LooseBicat.whiskerRight_def, Globular.whiskerRight_def, cellId_def, hcomp_def,
    ← Pseudofunctor.ProarrowCell.ofHom₂_id, Pseudofunctor.ProarrowCell.hcomp_ofHom₂]

private theorem looseBicatOfTarget_associator (hobj : Function.Surjective F.obj)
    {x y z w : M} (m : x ⟶ y) (n : y ⟶ z) (p : z ⟶ w) :
    (Pseudofunctor.ProarrowCell.ofHom₂ F
        (castHom₂ (B := M) (Classical.choose_spec (hobj x)).symm
          (Classical.choose_spec (hobj w)).symm (α_ m n p).hom) :
        targetMap F hobj ((m ≫ n) ≫ p) ⟶ targetMap F hobj (m ≫ n ≫ p)) =
      (eqToHom (by
          dsimp only [targetMap, targetObj, LooseBicat.comp_def, looseComp_def]
          rw [castHom_comp_functor F hobj (m ≫ n) p, castHom_comp_functor F hobj m n]
          rfl) :
          targetMap F hobj ((m ≫ n) ≫ p) ⟶
          (targetMap F hobj m ≫ targetMap F hobj n) ≫ targetMap F hobj p) ≫
        (α_ (targetMap F hobj m) (targetMap F hobj n) (targetMap F hobj p)).hom ≫
        (eqToHom (by
          dsimp only [targetMap, targetObj, LooseBicat.comp_def, looseComp_def]
          rw [castHom_comp_functor F hobj m (n ≫ p), castHom_comp_functor F hobj n p]
          rfl) :
          targetMap F hobj m ≫ targetMap F hobj n ≫ targetMap F hobj p ⟶
          targetMap F hobj (m ≫ n ≫ p)) := by
  dsimp only [targetMap]
  apply (Pseudofunctor.ProarrowCell.globularEquiv F _ _).injective
  rw [Pseudofunctor.ProarrowCell.globularEquiv_apply,
    Pseudofunctor.ProarrowCell.globularEquiv_apply,
    Pseudofunctor.ProarrowCell.toHom₂_ofHom₂,
    castHom₂_associator (hy := (Classical.choose_spec (hobj y)).symm)
      (hz := (Classical.choose_spec (hobj z)).symm),
    toHom₂_comp, toHom₂_comp, toHom₂_eqToHom, toHom₂_eqToHom]
  simp [LooseBicat.associator_hom, associator_def]

/-- When `F.obj` is surjective, a section strict pseudofunctor `M ⥤ LooseBicat (ProarrowDouble F)`.
-/
noncomputable def looseBicatOfTarget (hobj : Function.Surjective F.obj) :
    StrictPseudofunctor M (LooseBicat (ProarrowDouble F)) :=
  let pre (x : M) : K := Classical.choose (hobj x)
  let hpre (x : M) : F.obj (pre x) = x := Classical.choose_spec (hobj x)
  StrictPseudofunctor.mk'
    { obj := targetObj F hobj
      map := targetMap F hobj
      map_id := fun x => castHom_id_functor F hobj x
      map_comp := fun {x y z} m n => by
        rw [LooseBicat.comp_def, looseComp_def]
        exact castHom_comp_functor F hobj m n
      map₂ := fun {x y} {m n} η =>
        Pseudofunctor.ProarrowCell.ofHom₂ F (castHom₂ (B := M) (hpre x).symm (hpre y).symm η)
      map₂_id := fun {x y} m => by
        rw [LooseHom.id_def (a := ProarrowDouble.mk (pre x)) (b := ProarrowDouble.mk (pre y)),
          cellId_def, castHom₂_id, Pseudofunctor.ProarrowCell.ofHom₂_id]
      map₂_comp := fun {x y} {m n p} η θ => by
        rw [LooseHom.comp_def (a := ProarrowDouble.mk (pre x)) (b := ProarrowDouble.mk (pre y)),
          vcomp_def, castHom₂_comp]
        exact (Pseudofunctor.ProarrowCell.ofHom₂_comp (F := F) _ _).symm
      map₂_whisker_left := fun {_ _ _} m {_ _} η =>
        looseBicatOfTarget_whiskerLeft F hobj m η
      map₂_whisker_right := fun {_ _ _} {_ _} η n =>
        looseBicatOfTarget_whiskerRight F hobj η n
      map₂_left_unitor := fun {x y} m => by
        apply (Pseudofunctor.ProarrowCell.globularEquiv F _ _).injective
        rw [Pseudofunctor.ProarrowCell.globularEquiv_apply,
          Pseudofunctor.ProarrowCell.globularEquiv_apply,
          Pseudofunctor.ProarrowCell.toHom₂_ofHom₂,
          castHom₂_left_unitor,
          toHom₂_comp, toHom₂_eqToHom]
        simp only [LooseBicat.leftUnitor_hom, leftUnitor_def, targetMap,
          Pseudofunctor.ProarrowCell.leftUnitorCell_eq,
          Pseudofunctor.ProarrowCell.toHom₂_ofHom₂]
        rfl
      map₂_right_unitor := fun {x y} m => by
        apply (Pseudofunctor.ProarrowCell.globularEquiv F _ _).injective
        rw [Pseudofunctor.ProarrowCell.globularEquiv_apply,
          Pseudofunctor.ProarrowCell.globularEquiv_apply,
          Pseudofunctor.ProarrowCell.toHom₂_ofHom₂,
          castHom₂_right_unitor,
          toHom₂_comp, toHom₂_eqToHom]
        simp only [LooseBicat.rightUnitor_hom, rightUnitor_def, targetMap,
          Pseudofunctor.ProarrowCell.rightUnitorCell_eq,
          Pseudofunctor.ProarrowCell.toHom₂_ofHom₂]
        rfl
      map₂_associator := fun {_ _ _ _} m n p =>
        looseBicatOfTarget_associator F hobj m n p }

/-- The section chooses an object preimage. -/
@[simp]
theorem looseBicatOfTarget_obj (hobj : Function.Surjective F.obj) (x : M) :
    (looseBicatOfTarget F hobj).obj x = ⟨⟨Classical.choose (hobj x)⟩⟩ := (rfl)

/-- The chosen object maps back to the original target object. -/
theorem looseBicatToTarget_obj_looseBicatOfTarget_obj
    (hobj : Function.Surjective F.obj) (x : M) :
    (looseBicatToTarget F).obj ((looseBicatOfTarget F hobj).obj x) = x :=
  Classical.choose_spec (hobj x)

/-- The section transports arrows along the chosen endpoint equalities. -/
theorem looseBicatOfTarget_map (hobj : Function.Surjective F.obj) {x y : M} (m : x ⟶ y) :
    (looseBicatOfTarget F hobj).map m ≍
      castHom (Classical.choose_spec (hobj x)).symm (Classical.choose_spec (hobj y)).symm m :=
  HEq.rfl

/-- The section turns transported 2-cells into globular framed cells. -/
theorem looseBicatOfTarget_map₂ (hobj : Function.Surjective F.obj) {x y : M}
    {m n : x ⟶ y} (η : m ⟶ n) :
    (looseBicatOfTarget F hobj).map₂ η ≍
      Pseudofunctor.ProarrowCell.ofHom₂ F
        (castHom₂ (Classical.choose_spec (hobj x)).symm
          (Classical.choose_spec (hobj y)).symm η) := HEq.rfl

omit [Bicategory.Strict K] in
private theorem ofHom₂_castHom₂_heq {a₁ a₂ b₁ b₂ : K} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {m n : F.obj a₁ ⟶ F.obj b₁} (η : m ⟶ n) :
    Pseudofunctor.ProarrowCell.ofHom₂ F (castHom₂ (congrArg F.obj ha) (congrArg F.obj hb) η) ≍
      Pseudofunctor.ProarrowCell.ofHom₂ F η := by
  subst ha hb
  rfl

/-- `looseBicatToTarget F` followed by the section for `hobj.surjective` is the identity. -/
theorem looseBicatToTarget_comp_looseBicatOfTarget (hobj : Function.Bijective F.obj) :
    (looseBicatToTarget F).comp (looseBicatOfTarget F hobj.surjective) =
      StrictPseudofunctor.id (LooseBicat (ProarrowDouble F)) := by
  refine StrictPseudofunctor.hext (fun a => ?_) (fun {a b} m => ?_) (fun {a b} {m n} α => ?_)
  · have ha : Classical.choose (hobj.surjective (F.obj a.obj.obj)) = a.obj.obj :=
      hobj.injective (Classical.choose_spec (hobj.surjective (F.obj a.obj.obj)))
    exact congrArg (fun k => LooseBicat.mk (ProarrowDouble.mk k)) ha
  · simp only [StrictPseudofunctor.comp_map, StrictPseudofunctor.id_map,
      looseBicatToTarget_map]
    dsimp only [looseBicatOfTarget]
    exact castHom_heq (B := M) _ _ m
  · have ha : a.obj.obj = Classical.choose (hobj.surjective (F.obj a.obj.obj)) :=
      (hobj.injective (Classical.choose_spec (hobj.surjective (F.obj a.obj.obj)))).symm
    have hb : b.obj.obj = Classical.choose (hobj.surjective (F.obj b.obj.obj)) :=
      (hobj.injective (Classical.choose_spec (hobj.surjective (F.obj b.obj.obj)))).symm
    simp only [StrictPseudofunctor.comp_map₂, StrictPseudofunctor.id_map₂,
      looseBicatToTarget_map₂]
    dsimp only [looseBicatOfTarget]
    exact (ofHom₂_castHom₂_heq F ha hb (Pseudofunctor.ProarrowCell.toHom₂ F α)).trans
      (heq_of_eq (Pseudofunctor.ProarrowCell.ofHom₂_toHom₂ F α))

/-- `looseBicatOfTarget F hobj` followed by `looseBicatToTarget F` is strictly the identity. -/
theorem looseBicatOfTarget_comp_looseBicatToTarget (hobj : Function.Surjective F.obj) :
    (looseBicatOfTarget F hobj).comp (looseBicatToTarget F) = StrictPseudofunctor.id M := by
  refine StrictPseudofunctor.hext (fun x => Classical.choose_spec (hobj x))
    (fun {x y} m => ?_) (fun {x y} {m n} η => ?_)
  · simp only [StrictPseudofunctor.comp_map, StrictPseudofunctor.id_map,
      looseBicatToTarget_map]
    dsimp only [looseBicatOfTarget]
    exact castHom_heq (B := M) _ _ m
  · simp only [StrictPseudofunctor.comp_map₂, StrictPseudofunctor.id_map₂,
      looseBicatToTarget_map₂]
    dsimp only [looseBicatOfTarget]
    exact (heq_of_eq (Pseudofunctor.ProarrowCell.toHom₂_ofHom₂ F _)).trans (castHom₂_heq _ _ η)

/-- When `F.obj` is surjective, `LooseBicat (ProarrowDouble F)` is strict iff `M` is strict. -/
theorem strict_looseBicat_iff (hobj : Function.Surjective F.obj) :
    Bicategory.Strict (LooseBicat (ProarrowDouble F)) ↔ Bicategory.Strict M :=
  ⟨fun _ => (looseBicatOfTarget F hobj).strict_of_comp_eq_id (looseBicatToTarget F)
    (looseBicatOfTarget_comp_looseBicatToTarget F hobj),
    fun _ => strict_looseBicat_of_strict F⟩

end BijectiveObj

end LooseComparison

section TightComparison

variable {K : Type u₁} [Bicategory.{w₁, v₁} K] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  (F : K ⥤ᵖ M) [Bicategory.Strict K]
  [∀ a b : K, (F.mapFunctor a b).Full] [∀ a b : K, (F.mapFunctor a b).Faithful]

/-- Extracting tight 2-cells preserves vertical composition of 2-cells in
`TightBicat (ProarrowDouble F)`. -/
@[simp]
theorem unitBoundaryCellEquiv_comp₂ {a b : TightBicat (ProarrowDouble F)} {f g h : a ⟶ b}
    (α : f ⟶ g) (β : g ⟶ h) :
    Pseudofunctor.ProarrowCell.unitBoundaryCellEquiv F h.hom.hom f.hom.hom (α ≫ β) =
      Pseudofunctor.ProarrowCell.unitBoundaryCellEquiv F g.hom.hom f.hom.hom α ≫
        Pseudofunctor.ProarrowCell.unitBoundaryCellEquiv F h.hom.hom g.hom.hom β := by
  apply (F.mapFunctor a.obj.obj b.obj.obj).map_injective
  simp only [PrelaxFunctor.mapFunctor_map,
    Pseudofunctor.ProarrowCell.map₂_unitBoundaryCellEquiv, F.map₂_comp,
    TightBicat.comp₂_def, ProarrowDouble.vcomp_def, ProarrowDouble.hcomp_def,
    ProarrowDouble.leftUnitorInv_def, ProarrowDouble.leftUnitor_def,
    Pseudofunctor.ProarrowCell.leftUnitorInvCell_eq,
    Pseudofunctor.ProarrowCell.leftUnitorCell_eq]
  rw [Pseudofunctor.ProarrowCell.vcomp_ofHom₂_hom,
    Pseudofunctor.ProarrowCell.ofHom₂_vcomp_hom,
    Pseudofunctor.ProarrowCell.hcomp_hom]
  simp only [Category.assoc]
  bicategory

/-- Extracting tight 2-cells commutes with left whiskering by a tight 1-morphism. -/
@[simp]
theorem unitBoundaryCellEquiv_whiskerLeft {a b c : TightBicat (ProarrowDouble F)}
    (p : a ⟶ b) {f g : b ⟶ c} (α : f ⟶ g) :
    Pseudofunctor.ProarrowCell.unitBoundaryCellEquiv F (p ≫ g).hom.hom (p ≫ f).hom.hom (p ◁ α) =
      p.hom.hom ◁ Pseudofunctor.ProarrowCell.unitBoundaryCellEquiv F g.hom.hom f.hom.hom α := by
  have h := Pseudofunctor.ProarrowCell.unitBoundaryCellEquiv_vcomp F
    (Pseudofunctor.ProarrowCell.unitCell F p.hom.hom) α
  simp only [Pseudofunctor.ProarrowCell.unitBoundaryCellEquiv_unitCell, id_whiskerRight,
    Category.id_comp] at h ⊢
  rw [TightBicat.whiskerLeft_def, ProarrowDouble.vcomp_def, ProarrowDouble.unitCell_def]
  exact h

/-- Extracting tight 2-cells commutes with right whiskering by a tight 1-morphism. -/
@[simp]
theorem unitBoundaryCellEquiv_whiskerRight {a b c : TightBicat (ProarrowDouble F)}
    {f g : a ⟶ b} (α : f ⟶ g) (q : b ⟶ c) :
    Pseudofunctor.ProarrowCell.unitBoundaryCellEquiv F (g ≫ q).hom.hom (f ≫ q).hom.hom (α ▷ q) =
      Pseudofunctor.ProarrowCell.unitBoundaryCellEquiv F g.hom.hom f.hom.hom α ▷ q.hom.hom := by
  have h := Pseudofunctor.ProarrowCell.unitBoundaryCellEquiv_vcomp F
    α (Pseudofunctor.ProarrowCell.unitCell F q.hom.hom)
  simp only [Pseudofunctor.ProarrowCell.unitBoundaryCellEquiv_unitCell, whiskerLeft_id,
    Category.comp_id] at h ⊢
  rw [TightBicat.whiskerRight_def, ProarrowDouble.vcomp_def, ProarrowDouble.unitCell_def]
  exact h

/-- The strict pseudofunctor `TightBicat (ProarrowDouble F) ⥤ K` when `F` is locally full and
faithful. -/
-- Dependent projection statements need the object and boundary maps to reduce.
@[expose]
noncomputable def tightBicatToDomain :
    StrictPseudofunctor (TightBicat (ProarrowDouble F)) K :=
  StrictPseudofunctor.mk''
    { obj := fun a => a.obj.obj
      map := fun f => f.hom.hom
      map₂ := fun {a b} {f g} (α : f ⟶ g) =>
        Pseudofunctor.ProarrowCell.unitBoundaryCellEquiv F g.hom.hom f.hom.hom α
      map₂_id := fun f => Pseudofunctor.ProarrowCell.unitBoundaryCellEquiv_unitCell F f.hom.hom
      map₂_comp := fun {a b} {f g h} (α : f ⟶ g) (β : g ⟶ h) =>
        unitBoundaryCellEquiv_comp₂ F α β
      map₂_whisker_left := fun {a b c} p {f g} (α : f ⟶ g) =>
        by simp
      map₂_whisker_right := fun {a b c} {f g} (α : f ⟶ g) q =>
        by simp }

@[simp]
theorem tightBicatToDomain_obj (a : TightBicat (ProarrowDouble F)) :
    (tightBicatToDomain F).obj a = a.obj.obj := (rfl)

@[simp]
theorem tightBicatToDomain_map {a b : TightBicat (ProarrowDouble F)} (f : a ⟶ b) :
    (tightBicatToDomain F).map f = f.hom.hom := (rfl)

@[simp]
theorem tightBicatToDomain_map₂ {a b : TightBicat (ProarrowDouble F)} {f g : a ⟶ b}
    (α : f ⟶ g) :
    (tightBicatToDomain F).map₂ (a := a) (b := b) (f := f) (g := g) α =
      Pseudofunctor.ProarrowCell.unitBoundaryCellEquiv F g.hom.hom f.hom.hom α := (rfl)

omit [∀ a b : K, (F.mapFunctor a b).Full] [∀ a b : K, (F.mapFunctor a b).Faithful] in
private abbrev tightObj (a : K) : TightBicat (ProarrowDouble F) := ⟨⟨a⟩⟩

omit [∀ a b : K, (F.mapFunctor a b).Full] [∀ a b : K, (F.mapFunctor a b).Faithful] in
private abbrev tightMap {a b : K} (f : a ⟶ b) : tightObj F a ⟶ tightObj F b :=
  ⟨InducedCategory.homMk f⟩

omit [∀ a b : K, (F.mapFunctor a b).Full] [∀ a b : K, (F.mapFunctor a b).Faithful] in
private def tightMap₂ {a b : K} {f g : a ⟶ b} (η : f ⟶ g) :
    tightMap F f ⟶ tightMap F g :=
  ⟨(λ_ (F.map f)).hom ≫ F.map₂ η ≫ (ρ_ (F.map g)).inv⟩

omit [∀ a b : K, (F.mapFunctor a b).Full] [∀ a b : K, (F.mapFunctor a b).Faithful] in
private theorem tightBicatOfDomain_map₂_comp {a b : K} {f g h : a ⟶ b}
    (η : f ⟶ g) (θ : g ⟶ h) :
    tightMap₂ F (η ≫ θ) = tightMap₂ F η ≫ tightMap₂ F θ := by
  apply Pseudofunctor.ProarrowCell.ext
  simp only [tightMap₂, TightBicat.comp₂_def, ProarrowDouble.vcomp_def,
    ProarrowDouble.hcomp_def, ProarrowDouble.leftUnitorInv_def, ProarrowDouble.leftUnitor_def,
    Pseudofunctor.ProarrowCell.leftUnitorInvCell_eq,
    Pseudofunctor.ProarrowCell.leftUnitorCell_eq, F.map₂_comp]
  rw [Pseudofunctor.ProarrowCell.vcomp_ofHom₂_hom,
    Pseudofunctor.ProarrowCell.ofHom₂_vcomp_hom,
    Pseudofunctor.ProarrowCell.hcomp_hom]
  dsimp only [tightMap]
  bicategory

omit [∀ a b : K, (F.mapFunctor a b).Full] [∀ a b : K, (F.mapFunctor a b).Faithful] in
private theorem tightBicatOfDomain_map₂_whiskerLeft {a b c : K} (p : a ⟶ b) {f g : b ⟶ c}
    (η : f ⟶ g) :
    tightMap₂ F (p ◁ η) = tightMap F p ◁ tightMap₂ F η := by
  apply Pseudofunctor.ProarrowCell.ext
  -- State the framed-cell equality before rewriting, so the induced-category wrappers
  -- cannot hide the literal composite frames from the mapComp' rewrite.
  change (λ_ (F.map (p ≫ f))).hom ≫ F.map₂ (p ◁ η) ≫ (ρ_ (F.map (p ≫ g))).inv =
    (Pseudofunctor.ProarrowCell.vcomp (Pseudofunctor.ProarrowCell.unitCell F p)
      (⟨(λ_ (F.map f)).hom ≫ F.map₂ η ≫ (ρ_ (F.map g)).inv⟩ :
        F.ProarrowCell (𝟙 (F.obj b)) (𝟙 (F.obj c)) g f) rfl rfl).hom
  simp only [Pseudofunctor.ProarrowCell.vcomp_hom,
    Pseudofunctor.ProarrowCell.unitCell_hom, F.map₂_whisker_left, F.mapComp'_eq_mapComp]
  bicategory

omit [∀ a b : K, (F.mapFunctor a b).Full] [∀ a b : K, (F.mapFunctor a b).Faithful] in
private theorem tightBicatOfDomain_map₂_whiskerRight {a b c : K} {f g : a ⟶ b}
    (η : f ⟶ g) (q : b ⟶ c) :
    tightMap₂ F (η ▷ q) = tightMap₂ F η ▷ tightMap F q := by
  apply Pseudofunctor.ProarrowCell.ext
  -- Expose literal framed-cell composites before simplifying their comparison maps.
  change (λ_ (F.map (f ≫ q))).hom ≫ F.map₂ (η ▷ q) ≫ (ρ_ (F.map (g ≫ q))).inv =
    (Pseudofunctor.ProarrowCell.vcomp
      (⟨(λ_ (F.map f)).hom ≫ F.map₂ η ≫ (ρ_ (F.map g)).inv⟩ :
        F.ProarrowCell (𝟙 (F.obj a)) (𝟙 (F.obj b)) g f)
      (Pseudofunctor.ProarrowCell.unitCell F q) rfl rfl).hom
  simp only [Pseudofunctor.ProarrowCell.vcomp_hom,
    Pseudofunctor.ProarrowCell.unitCell_hom, F.map₂_whisker_right, F.mapComp'_eq_mapComp]
  bicategory

omit [∀ a b : K, (F.mapFunctor a b).Full] [∀ a b : K, (F.mapFunctor a b).Faithful] in
/-- The forward strict comparison from `K` to its induced tight 2-category. -/
-- Dependent projection statements need the object and boundary maps to reduce.
@[expose]
noncomputable def tightBicatOfDomain : StrictPseudofunctor K (TightBicat (ProarrowDouble F)) :=
  StrictPseudofunctor.mk''
    { obj := fun a => TightBicat.mk (ProarrowDouble.mk (F := F) a)
      map := fun {a b} f =>
        ⟨InducedCategory.homMk (X := ProarrowDouble.mk (F := F) a)
          (Y := ProarrowDouble.mk (F := F) b) f⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
      map₂ := fun {a b} {f g} η =>
        ⟨(λ_ (F.map f)).hom ≫ F.map₂ η ≫ (ρ_ (F.map g)).inv⟩
      map₂_id := fun f => by
        apply Pseudofunctor.ProarrowCell.ext
        -- The identity in the induced tight category has underlying arrow f.
        change (λ_ (F.map f)).hom ≫ F.map₂ (𝟙 f) ≫ (ρ_ (F.map f)).inv =
          (Pseudofunctor.ProarrowCell.unitCell F f).hom
        simp
      map₂_comp := fun {_ _} {_ _ _} η θ => by
        exact tightBicatOfDomain_map₂_comp F η θ
      map₂_whisker_left := fun {a b c} p {f g} η => by
        apply (conj_eqToHom_iff_heq' (C := (tightObj F a ⟶ tightObj F c)) _ _ _ _).2
        exact (tightBicatOfDomain_map₂_whiskerLeft F p η).heq
      map₂_whisker_right := fun {a b c} {f g} η q => by
        apply (conj_eqToHom_iff_heq' (C := (tightObj F a ⟶ tightObj F c)) _ _ _ _).2
        exact (tightBicatOfDomain_map₂_whiskerRight F η q).heq }

omit [∀ a b : K, (F.mapFunctor a b).Full] [∀ a b : K, (F.mapFunctor a b).Faithful] in
@[simp]
theorem tightBicatOfDomain_obj (a : K) :
    (tightBicatOfDomain F).obj a = TightBicat.mk (ProarrowDouble.mk (F := F) a) := (rfl)

omit [∀ a b : K, (F.mapFunctor a b).Full] [∀ a b : K, (F.mapFunctor a b).Faithful] in
@[simp]
theorem tightBicatOfDomain_map {a b : K} (f : a ⟶ b) :
    (tightBicatOfDomain F).map f =
      ⟨InducedCategory.homMk (X := ProarrowDouble.mk (F := F) a)
        (Y := ProarrowDouble.mk (F := F) b) f⟩ := (rfl)

omit [∀ a b : K, (F.mapFunctor a b).Full] [∀ a b : K, (F.mapFunctor a b).Faithful] in
@[simp]
theorem tightBicatOfDomain_map₂ {a b : K} {f g : a ⟶ b} (η : f ⟶ g) :
    ((tightBicatOfDomain F).map₂ η).hom =
      (λ_ (F.map f)).hom ≫ F.map₂ η ≫ (ρ_ (F.map g)).inv := (rfl)

private theorem tightBicatOfDomain_map₂_eq {a b : K} {f g : a ⟶ b} (η : f ⟶ g) :
    (tightBicatOfDomain F).map₂ η =
      (Pseudofunctor.ProarrowCell.unitBoundaryCellEquiv F g f).symm η := by
  apply Pseudofunctor.ProarrowCell.ext
  simp only [tightBicatOfDomain_map₂, Pseudofunctor.ProarrowCell.unitBoundaryCellEquiv_symm_hom]
  rfl

/-- `tightBicatToDomain F` followed by `tightBicatOfDomain F` is strictly the identity. -/
theorem tightBicatToDomain_comp_tightBicatOfDomain :
    (tightBicatToDomain F).comp (tightBicatOfDomain F) =
      StrictPseudofunctor.id (TightBicat (ProarrowDouble F)) := by
  refine StrictPseudofunctor.hext (fun a => ?_) (fun {a b} f => ?_) (fun {a b} {f g} α => ?_)
  · cases a with | mk a => cases a; rfl
  · cases f with | mk f => cases f; rfl
  · exact (tightBicatOfDomain_map₂_eq F
      (Pseudofunctor.ProarrowCell.unitBoundaryCellEquiv F g.hom.hom f.hom.hom α)).heq.trans
        ((Pseudofunctor.ProarrowCell.unitBoundaryCellEquiv F g.hom.hom f.hom.hom).symm_apply_apply
          α).heq

/-- `tightBicatOfDomain F` followed by `tightBicatToDomain F` is strictly the identity. -/
theorem tightBicatOfDomain_comp_tightBicatToDomain :
    (tightBicatOfDomain F).comp (tightBicatToDomain F) = StrictPseudofunctor.id K :=
  StrictPseudofunctor.hext (fun _ => rfl) (fun _ => HEq.rfl) fun {_ _} {f g} η => by
    exact heq_of_eq ((congrArg (Pseudofunctor.ProarrowCell.unitBoundaryCellEquiv F g f)
      (tightBicatOfDomain_map₂_eq F η)).trans
        ((Pseudofunctor.ProarrowCell.unitBoundaryCellEquiv F g f).apply_symm_apply η))

/-- `tightBicatToDomain F` induces a strict isomorphism on every hom-category of
`TightBicat (ProarrowDouble F)`. -/
noncomputable def tightHomIsoCat (a b : TightBicat (ProarrowDouble F)) :
    IsoCat (a ⟶ b) (a.obj.obj ⟶ b.obj.obj) where
  functor := (tightBicatToDomain F).mapFunctor a b
  inverse := (tightBicatOfDomain F).mapFunctor a.obj.obj b.obj.obj
  unit_eq := Functor.hext (fun f => by cases f with | mk f => cases f; rfl)
    fun f g α => by
      exact ((tightBicatOfDomain_map₂_eq F
        (Pseudofunctor.ProarrowCell.unitBoundaryCellEquiv F g.hom.hom f.hom.hom α)).heq.trans
          ((Pseudofunctor.ProarrowCell.unitBoundaryCellEquiv F g.hom.hom f.hom.hom).symm_apply_apply
            α).heq).symm
  counit_eq := Functor.hext (fun _ => rfl) fun f g η => by
    exact heq_of_eq ((congrArg (Pseudofunctor.ProarrowCell.unitBoundaryCellEquiv F g f)
      (tightBicatOfDomain_map₂_eq F η)).trans
        ((Pseudofunctor.ProarrowCell.unitBoundaryCellEquiv F g f).apply_symm_apply η))

/-- The tight comparison is bijective on objects. -/
theorem tightBicatToDomain_obj_bijective :
    Function.Bijective (tightBicatToDomain F).obj :=
  ⟨fun a b h => by cases a with | mk a => cases b with | mk b => cases a; cases b; cases h; rfl,
    fun x => ⟨⟨⟨x⟩⟩, rfl⟩⟩

/-- The tight comparison is bijective on 2-cells. -/
theorem tightBicatToDomain_map₂_bijective {a b : TightBicat (ProarrowDouble F)} (f g : a ⟶ b) :
    Function.Bijective
      ((tightBicatToDomain F).map₂ (a := a) (b := b) (f := f) (g := g)) :=
  (Pseudofunctor.ProarrowCell.unitBoundaryCellEquiv F g.hom.hom f.hom.hom).bijective

/-- When `F` is locally full and faithful, `PseudoDoubleCategory.unit (ProarrowDouble F)` is full
iff `K` is locally discrete. -/
theorem full_unit_iff_isLocallyDiscrete :
    (PseudoDoubleCategory.unit (ProarrowDouble F)).Full ↔ Bicategory.IsLocallyDiscrete K := by
  rw [← TightBicat.isLocallyDiscrete_iff_full_unit]
  constructor
  · intro _ a b
    refine
      { subsingleton := fun f g => ⟨fun η θ => by
          have h : (tightBicatOfDomain F).map₂ η = (tightBicatOfDomain F).map₂ θ :=
            Subsingleton.elim _ _
          simp only [tightBicatOfDomain_map₂_eq] at h
          exact (Pseudofunctor.ProarrowCell.unitBoundaryCellEquiv F g f).symm.injective h⟩
        eq_of_hom := fun {f g} η => by
          have hfg := IsDiscrete.eq_of_hom ((tightBicatOfDomain F).map₂ η)
          exact congrArg (fun u : (tightBicatOfDomain F).obj a ⟶ (tightBicatOfDomain F).obj b =>
            u.hom.hom) hfg }
  · intro _ a b
    refine
      { subsingleton := fun f g => ⟨fun α β =>
          (tightBicatToDomain_map₂_bijective F f g).injective (Subsingleton.elim _ _)⟩
        eq_of_hom := fun {f g} α => by
          have hfg := IsDiscrete.eq_of_hom ((tightBicatToDomain F).map₂ α)
          exact TightBicat.hom_ext (InducedCategory.hom_ext hfg) }

end TightComparison

section Witnesses

/-- For any category `C`, the unit functor of `ProarrowDouble (Core.inclusion C).toPseudofunctor`
is full. -/
theorem full_unit_coreInclusion (C : Type u₁) [Category.{v₁} C] :
    (PseudoDoubleCategory.unit (ProarrowDouble (Core.inclusion C).toPseudofunctor)).Full :=
  (full_unit_iff_isLocallyDiscrete (Core.inclusion C).toPseudofunctor).mpr inferInstance

end Witnesses

end ProarrowDouble

end TauCeti
