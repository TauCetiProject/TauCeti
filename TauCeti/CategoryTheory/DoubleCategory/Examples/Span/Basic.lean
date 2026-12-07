/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Iso
public import TauCeti.CategoryTheory.Bicategory.Span.Framed
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import Mathlib.CategoryTheory.IsoCat

/-!
# The pseudo double category of spans: basic structure

Given a category `C` with pullbacks, this file constructs the pseudo double category
`TauCeti.SpanDbl C` and compares its loose bicategory with Mathlib's `SpanBicat C ⊤ ⊤`:
* `TauCeti.SpanDbl` and `TauCeti.SpanDbl.Hom`: one-field wrapper around `C` avoiding multiple
  `Category` or `PseudoDoubleCategoryStruct` instances on `C`, together with `isoCat` and `equiv`;
* `TauCeti.SpanDbl.instPseudoDoubleCategory`: the lawful pseudo double category whose loose arrows
  are spans (`CategoryTheory.Span ⊤ ⊤ a.of b.of`) and whose cells are `FramedHom`;
* `TauCeti.SpanDbl.toSpanBicatStrict` and `TauCeti.SpanDbl.ofSpanBicatStrict`: strict
  pseudofunctors identifying `LooseBicat (SpanDbl C)` with `SpanBicat C ⊤ ⊤`, bijective on
  objects (`toSpanBicat_obj_bijective`) and inducing strict category isomorphisms on every
  hom-category (`toSpanBicatMapIsoCat`, `isIso_globular_iff_isIso_hom`).

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286v2](https://arxiv.org/abs/0706.1286v2)),
  Examples 2.4, 4.15.
-/

public section

universe v u

namespace TauCeti

open CategoryTheory CategoryTheory.Limits CategoryTheory.Span
open PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

/-- Wrapper around a category `C` carrying the pseudo double category of spans in `C`. -/
@[ext]
structure SpanDbl (C : Type u) where
  /-- The underlying object of `C`. -/
  of : C

namespace SpanDbl

/-! ### The tight category -/

section Tight

variable {C : Type u} [Category.{v} C]

/-- Tight morphisms in `SpanDbl C` are morphisms in `C`. -/
@[ext]
structure Hom (a b : SpanDbl C) where
  /-- The underlying morphism in `C`. -/
  hom : a.of ⟶ b.of

instance instCategory : Category.{v} (SpanDbl C) where
  Hom a b := Hom a b
  id a := ⟨𝟙 a.of⟩
  comp f g := ⟨f.hom ≫ g.hom⟩

@[ext]
theorem hom_ext {a b : SpanDbl C} {f g : a ⟶ b} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[simp]
theorem id_hom (a : SpanDbl C) : (𝟙 a : a ⟶ a).hom = 𝟙 a.of := (rfl)

@[simp]
theorem comp_hom {a b c : SpanDbl C} (f : a ⟶ b) (g : b ⟶ c) : (f ≫ g).hom = f.hom ≫ g.hom := (rfl)

/-- Construct a tight morphism in `SpanDbl C` from a morphism in `C`. -/
def homMk {a b : SpanDbl C} (f : a.of ⟶ b.of) : a ⟶ b :=
  ⟨f⟩

@[simp]
theorem homMk_hom {a b : SpanDbl C} (f : a.of ⟶ b.of) : (homMk f).hom = f := (rfl)

@[simp]
theorem homMk_eq_iff {a b : SpanDbl C} (f g : a.of ⟶ b.of) : homMk f = homMk g ↔ f = g :=
  ⟨congrArg Hom.hom, congrArg homMk⟩

@[simp]
theorem homMk_id (a : SpanDbl C) : homMk (𝟙 a.of) = (𝟙 a : a ⟶ a) := (rfl)

@[simp]
theorem homMk_comp {a b c : SpanDbl C} (f : a.of ⟶ b.of) (g : b.of ⟶ c.of) :
    homMk (f ≫ g) = homMk f ≫ homMk g := (rfl)

/-- Bijection between tight morphisms in `SpanDbl C` and morphisms in `C`. -/
def homEquiv {a b : SpanDbl C} : (a ⟶ b) ≃ (a.of ⟶ b.of) where
  toFun := Hom.hom
  invFun := homMk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem homEquiv_apply {a b : SpanDbl C} (f : a ⟶ b) : homEquiv f = f.hom := (rfl)

@[simp]
theorem homEquiv_symm_apply {a b : SpanDbl C} (f : a.of ⟶ b.of) :
    homEquiv.symm f = homMk f := (rfl)

/-- Construct a tight isomorphism in `SpanDbl C` from an isomorphism in `C`. -/
def isoMk {a b : SpanDbl C} (e : a.of ≅ b.of) : a ≅ b where
  hom := homMk e.hom
  inv := homMk e.inv

@[simp]
theorem isoMk_hom_hom {a b : SpanDbl C} (e : a.of ≅ b.of) : (isoMk e).hom.hom = e.hom := (rfl)

@[simp]
theorem isoMk_inv_hom {a b : SpanDbl C} (e : a.of ≅ b.of) : (isoMk e).inv.hom = e.inv := (rfl)

-- The object maps must reduce in the types of toCat_map and ofCat_map.
variable (C) in
/-- The forgetful functor `SpanDbl C ⥤ C`. -/
@[expose]
def toCat : SpanDbl C ⥤ C where
  obj := SpanDbl.of
  map := Hom.hom

variable (C) in
/-- The wrapping functor `C ⥤ SpanDbl C`. -/
@[expose]
def ofCat : C ⥤ SpanDbl C where
  obj := SpanDbl.mk
  map := homMk

@[simp]
theorem toCat_obj (a : SpanDbl C) : (toCat C).obj a = a.of := (rfl)

@[simp]
theorem toCat_map {a b : SpanDbl C} (f : a ⟶ b) : (toCat C).map f = f.hom := (rfl)

@[simp]
theorem ofCat_obj (a : C) : (ofCat C).obj a = ⟨a⟩ := (rfl)

@[simp]
theorem ofCat_map {a b : C} (f : a ⟶ b) : (ofCat C).map f = homMk f := (rfl)

variable (C) in
/-- The tight category `SpanDbl C` is strictly isomorphic to `C`. -/
def isoCat : IsoCat (SpanDbl C) C where
  functor := toCat C
  inverse := ofCat C
  unit_eq := rfl
  counit_eq := rfl

@[simp]
theorem isoCat_functor : (isoCat C).functor = toCat C := (rfl)

@[simp]
theorem isoCat_inverse : (isoCat C).inverse = ofCat C := (rfl)

variable (C) in
/-- The tight category `SpanDbl C` is equivalent to `C`. -/
def equiv : SpanDbl C ≌ C :=
  (isoCat C).toEquivalence

@[simp]
theorem equiv_functor : (equiv C).functor = toCat C := (rfl)

@[simp]
theorem equiv_inverse : (equiv C).inverse = ofCat C := (rfl)

instance isIso_hom_of_isIso {a b : SpanDbl C} (f : a ⟶ b) [IsIso f] : IsIso f.hom :=
  (toCat C).map_isIso f

theorem isIso_of_isIso_hom {a b : SpanDbl C} (f : a ⟶ b) [IsIso f.hom] : IsIso f :=
  (isoMk (asIso f.hom)).isIso_hom

/-- A tight morphism in `SpanDbl C` is an isomorphism iff its underlying morphism in `C` is. -/
theorem isIso_iff {a b : SpanDbl C} (f : a ⟶ b) : IsIso f ↔ IsIso f.hom :=
  ⟨fun _ => inferInstance, fun _ => isIso_of_isIso_hom f⟩

@[simp]
theorem inv_hom {a b : SpanDbl C} (f : a ⟶ b) [IsIso f] : (inv f).hom = inv f.hom :=
  (toCat C).map_inv f

/-- A tight morphism in `SpanDbl C` is a monomorphism iff its underlying morphism in `C` is. -/
theorem mono_iff {a b : SpanDbl C} (f : a ⟶ b) : Mono f ↔ Mono f.hom :=
  ((equiv C).functor.mono_map_iff_mono f).symm

end Tight

/-! ### Pseudo double category structure -/

section PseudoDoubleCategory

variable {C : Type u} [Category.{v} C] [HasPullbacks C]

noncomputable instance instPseudoDoubleCategory :
    PseudoDoubleCategory.{u, v, max u v, v} (SpanDbl C) where
  Loose a b := Span (⊤ : MorphismProperty C) ⊤ a.of b.of
  Cell m n f g := FramedHom m n f.hom g.hom
  looseId a := Span.id a.of
  looseComp {a b c} m n := @CategoryStruct.comp (SpanBicat C ⊤ ⊤) _ ⟨a.of⟩ ⟨b.of⟩ ⟨c.of⟩ m n
  cellId m := FramedHom.id m
  vcomp α β hf hg := FramedHom.vcomp α β (congrArg Hom.hom hf) (congrArg Hom.hom hg)
  unitCell f := FramedHom.unitCell f.hom
  hcomp α β := FramedHom.hcomp α β
  leftUnitor {a b} m :=
    (FramedHom.globularEquiv _ _).symm
      (@Bicategory.leftUnitor (SpanBicat C ⊤ ⊤) _ ⟨a.of⟩ ⟨b.of⟩ m).hom
  leftUnitorInv {a b} m :=
    (FramedHom.globularEquiv _ _).symm
      (@Bicategory.leftUnitor (SpanBicat C ⊤ ⊤) _ ⟨a.of⟩ ⟨b.of⟩ m).inv
  rightUnitor {a b} m :=
    (FramedHom.globularEquiv _ _).symm
      (@Bicategory.rightUnitor (SpanBicat C ⊤ ⊤) _ ⟨a.of⟩ ⟨b.of⟩ m).hom
  rightUnitorInv {a b} m :=
    (FramedHom.globularEquiv _ _).symm
      (@Bicategory.rightUnitor (SpanBicat C ⊤ ⊤) _ ⟨a.of⟩ ⟨b.of⟩ m).inv
  associator {a b c d} m n p :=
    (FramedHom.globularEquiv _ _).symm
      (@Bicategory.associator (SpanBicat C ⊤ ⊤) _ ⟨a.of⟩ ⟨b.of⟩ ⟨c.of⟩ ⟨d.of⟩ m n p).hom
  associatorInv {a b c d} m n p :=
    (FramedHom.globularEquiv _ _).symm
      (@Bicategory.associator (SpanBicat C ⊤ ⊤) _ ⟨a.of⟩ ⟨b.of⟩ ⟨c.of⟩ ⟨d.of⟩ m n p).inv
  id_vcomp α := by exact FramedHom.id_vcomp α
  vcomp_id α := by exact FramedHom.vcomp_id α
  vcomp_assoc α β γ hf₁₂ hg₁₂ hf₂₃ hg₂₃ hf hg hf' hg' := by
    exact FramedHom.vcomp_assoc α β γ (congrArg Hom.hom hf₁₂) (congrArg Hom.hom hg₁₂)
      (congrArg Hom.hom hf₂₃) (congrArg Hom.hom hg₂₃) (congrArg Hom.hom hf)
      (congrArg Hom.hom hg) (congrArg Hom.hom hf') (congrArg Hom.hom hg')
  unitCell_id a := by exact FramedHom.unitCell_id a.of
  unitCell_comp f g h := by exact FramedHom.unitCell_comp f.hom g.hom _ (congrArg Hom.hom h)
  hcomp_cellId m m' := by exact FramedHom.id_hcomp_id m m'
  interchange α α' β β' hf hg hh := by
    exact FramedHom.interchange α α' β β' (congrArg Hom.hom hf) (congrArg Hom.hom hg)
      (congrArg Hom.hom hh)
  leftUnitor_vcomp_inv {a b} m := by
    exact FramedHom.ext (SpanBicat.hom_inv_id_hom
      (@Bicategory.leftUnitor (SpanBicat C ⊤ ⊤) _ ⟨a.of⟩ ⟨b.of⟩ m))
  leftUnitorInv_vcomp {a b} m := by
    exact FramedHom.ext (SpanBicat.inv_hom_id_hom
      (@Bicategory.leftUnitor (SpanBicat C ⊤ ⊤) _ ⟨a.of⟩ ⟨b.of⟩ m))
  rightUnitor_vcomp_inv {a b} m := by
    exact FramedHom.ext (SpanBicat.hom_inv_id_hom
      (@Bicategory.rightUnitor (SpanBicat C ⊤ ⊤) _ ⟨a.of⟩ ⟨b.of⟩ m))
  rightUnitorInv_vcomp {a b} m := by
    exact FramedHom.ext (SpanBicat.inv_hom_id_hom
      (@Bicategory.rightUnitor (SpanBicat C ⊤ ⊤) _ ⟨a.of⟩ ⟨b.of⟩ m))
  associator_vcomp_inv {a b c d} m n p := by
    exact FramedHom.ext (SpanBicat.hom_inv_id_hom
      (@Bicategory.associator (SpanBicat C ⊤ ⊤) _ ⟨a.of⟩ ⟨b.of⟩ ⟨c.of⟩ ⟨d.of⟩ m n p))
  associatorInv_vcomp {a b c d} m n p := by
    exact FramedHom.ext (SpanBicat.inv_hom_id_hom
      (@Bicategory.associator (SpanBicat C ⊤ ⊤) _ ⟨a.of⟩ ⟨b.of⟩ ⟨c.of⟩ ⟨d.of⟩ m n p))
  leftUnitor_naturality α := by exact FramedHom.leftUnitor_naturality α
  rightUnitor_naturality α := by exact FramedHom.rightUnitor_naturality α
  associator_naturality α β γ := by exact FramedHom.associator_naturality α β γ
  pentagon {a b c d e} m n p q := by
    apply FramedHom.ext
    apply SpanBicat.comp_hom_ext_apex (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨e.of⟩)
    · simp only [FramedHom.globularEquiv_symm_apply_hom,
        FramedHom.vcomp_hom, FramedHom.hcomp_hom_πₗ_assoc, FramedHom.hcomp_hom_πₗ,
        FramedHom.id_hom, Category.assoc, Category.comp_id, SpanBicat.associator_hom_hom_πₗ_assoc,
        SpanBicat.associator_hom_hom_πₗ]
    · apply SpanBicat.comp_hom_ext_apex (X := ⟨b.of⟩) (Y := ⟨c.of⟩) (Z := ⟨e.of⟩)
      · simp only [FramedHom.globularEquiv_symm_apply_hom,
          FramedHom.vcomp_hom, Category.assoc, FramedHom.hcomp_hom_πᵣ_assoc,
          SpanBicat.associator_hom_hom_πₗ, SpanBicat.associator_hom_hom_πᵣ_πₗ_assoc,
          FramedHom.hcomp_hom_πₗ_assoc, SpanBicat.associator_hom_hom_πₗ_assoc,
          SpanBicat.associator_hom_hom_πᵣ_πₗ]
      · apply SpanBicat.comp_hom_ext_apex (X := ⟨c.of⟩) (Y := ⟨d.of⟩) (Z := ⟨e.of⟩) <;>
          simp only [FramedHom.globularEquiv_symm_apply_hom,
            FramedHom.vcomp_hom, FramedHom.hcomp_hom_πᵣ, FramedHom.id_hom, Category.assoc,
            Category.comp_id, SpanBicat.associator_hom_hom_πᵣ_πₗ_assoc,
            FramedHom.hcomp_hom_πₗ_assoc, SpanBicat.associator_hom_hom_πᵣ_πᵣ,
            SpanBicat.associator_hom_hom_πᵣ_πₗ]
  triangle {a b c} m n := by
    apply FramedHom.ext
    apply SpanBicat.comp_hom_ext_apex (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩)
    · simp only [FramedHom.globularEquiv_symm_apply_hom,
        FramedHom.vcomp_hom, Category.assoc, FramedHom.hcomp_hom_πₗ,
        FramedHom.id_hom, Category.comp_id, SpanBicat.rightUnitor_hom_hom,
        SpanBicat.associator_hom_hom_πₗ]
      -- The double-category associator was transported by globularEquiv above, which
      -- preserves the apex map; this is the SpanBicat associator projection verbatim.
      rfl
    · simp only [FramedHom.globularEquiv_symm_apply_hom,
        FramedHom.vcomp_hom, Category.assoc, FramedHom.hcomp_hom_πᵣ,
        SpanBicat.leftUnitor_hom_hom, FramedHom.id_hom, Category.comp_id]
      exact SpanBicat.associator_hom_hom_πᵣ_πᵣ (W := ⟨a.of⟩) (X := ⟨b.of⟩)
        (Y := ⟨b.of⟩) (Z := ⟨c.of⟩) m (𝟙 (⟨b.of⟩ : SpanBicat C ⊤ ⊤)) n

@[ext]
theorem cell_ext {a b c d : SpanDbl C} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    {α β : Cell m n f g} (h : FramedHom.hom α = FramedHom.hom β) : α = β :=
  FramedHom.ext h

@[simp]
theorem cell_cast_hom {a b c d : SpanDbl C} {m : Loose a b} {n : Loose c d}
    {f f' : a ⟶ c} {g g' : b ⟶ d} (α : Cell m n f g) (hf : f = f') (hg : g = g') :
    FramedHom.hom (α.cast hf hg) = FramedHom.hom α := by
  subst hf hg
  simp

@[simp]
theorem cellId_hom {a b : SpanDbl C} (m : Loose a b) :
    FramedHom.hom (cellId m) = 𝟙 m.apex := (rfl)

@[simp]
theorem vcomp_hom {a b c d e e' : SpanDbl C} {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'} {f'' : a ⟶ e} {g'' : b ⟶ e'}
    (α : Cell m n f g) (β : Cell n p f' g') (hf : f ≫ f' = f'') (hg : g ≫ g' = g'') :
    FramedHom.hom (vcomp α β hf hg) = FramedHom.hom α ≫ FramedHom.hom β := (rfl)

@[simp]
theorem unitCell_hom {a c : SpanDbl C} (f : a ⟶ c) : FramedHom.hom (unitCell f) = f.hom := (rfl)

@[reassoc (attr := simp)]
theorem hcomp_hom_πₗ {a b c a' b' c' : SpanDbl C} {m : Loose a b} {m' : Loose b c}
    {n : Loose a' b'} {n' : Loose b' c'} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (α : Cell m n f g) (β : Cell m' n' g h) :
    FramedHom.hom (hcomp α β) ≫
        SpanBicat.πₗ (X := ⟨a'.of⟩) (Y := ⟨b'.of⟩) (Z := ⟨c'.of⟩) n n' =
      SpanBicat.πₗ (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩) m m' ≫ FramedHom.hom α :=
  FramedHom.hcomp_hom_πₗ α β

@[reassoc (attr := simp)]
theorem hcomp_hom_πᵣ {a b c a' b' c' : SpanDbl C} {m : Loose a b} {m' : Loose b c}
    {n : Loose a' b'} {n' : Loose b' c'} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (α : Cell m n f g) (β : Cell m' n' g h) :
    FramedHom.hom (hcomp α β) ≫
        SpanBicat.πᵣ (X := ⟨a'.of⟩) (Y := ⟨b'.of⟩) (Z := ⟨c'.of⟩) n n' =
      SpanBicat.πᵣ (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩) m m' ≫ FramedHom.hom β :=
  FramedHom.hcomp_hom_πᵣ α β

@[simp]
theorem leftUnitor_hom {a b : SpanDbl C} (m : Loose a b) :
    FramedHom.hom (leftUnitor m) =
      (@Bicategory.leftUnitor (SpanBicat C ⊤ ⊤) _ ⟨a.of⟩ ⟨b.of⟩ m).hom.hom := (rfl)

@[simp]
theorem leftUnitorInv_hom {a b : SpanDbl C} (m : Loose a b) :
    FramedHom.hom (leftUnitorInv m) =
      (@Bicategory.leftUnitor (SpanBicat C ⊤ ⊤) _ ⟨a.of⟩ ⟨b.of⟩ m).inv.hom := (rfl)

@[simp]
theorem rightUnitor_hom {a b : SpanDbl C} (m : Loose a b) :
    FramedHom.hom (rightUnitor m) =
      (@Bicategory.rightUnitor (SpanBicat C ⊤ ⊤) _ ⟨a.of⟩ ⟨b.of⟩ m).hom.hom := (rfl)

@[simp]
theorem rightUnitorInv_hom {a b : SpanDbl C} (m : Loose a b) :
    FramedHom.hom (rightUnitorInv m) =
      (@Bicategory.rightUnitor (SpanBicat C ⊤ ⊤) _ ⟨a.of⟩ ⟨b.of⟩ m).inv.hom := (rfl)

@[simp]
theorem associator_hom {a b c d : SpanDbl C} (m : Loose a b) (n : Loose b c) (p : Loose c d) :
    FramedHom.hom (associator m n p) =
      (@Bicategory.associator (SpanBicat C ⊤ ⊤) _ ⟨a.of⟩ ⟨b.of⟩ ⟨c.of⟩ ⟨d.of⟩ m n p).hom.hom :=
  (rfl)

@[simp]
theorem associatorInv_hom {a b c d : SpanDbl C} (m : Loose a b) (n : Loose b c) (p : Loose c d) :
    FramedHom.hom (associatorInv m n p) =
      (@Bicategory.associator (SpanBicat C ⊤ ⊤) _ ⟨a.of⟩ ⟨b.of⟩ ⟨c.of⟩ ⟨d.of⟩ m n p).inv.hom :=
  (rfl)

@[simp]
theorem globular_comp_hom {a b : SpanDbl C} {m n p : Loose a b}
    (α : Globular m n) (β : Globular n p) :
    FramedHom.hom (Globular.comp α β) = FramedHom.hom α ≫ FramedHom.hom β := by
  rw [Globular.comp_def]
  rfl

@[reassoc (attr := simp)]
theorem globular_whiskerLeft_hom_πₗ {a b c : SpanDbl C} (m : Loose a b) {n n' : Loose b c}
    (β : Globular n n') :
    FramedHom.hom (Globular.whiskerLeft m β) ≫
        SpanBicat.πₗ (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩) m n' =
      SpanBicat.πₗ (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩) m n := by
  simp [Globular.whiskerLeft_def]

@[reassoc (attr := simp)]
theorem globular_whiskerLeft_hom_πᵣ {a b c : SpanDbl C} (m : Loose a b) {n n' : Loose b c}
    (β : Globular n n') :
    FramedHom.hom (Globular.whiskerLeft m β) ≫
        SpanBicat.πᵣ (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩) m n' =
      SpanBicat.πᵣ (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩) m n ≫ FramedHom.hom β := by
  rw [Globular.whiskerLeft_def]
  exact hcomp_hom_πᵣ (cellId m) β

@[reassoc (attr := simp)]
theorem globular_whiskerRight_hom_πₗ {a b c : SpanDbl C} {m m' : Loose a b}
    (α : Globular m m') (n : Loose b c) :
    FramedHom.hom (Globular.whiskerRight α n) ≫
        SpanBicat.πₗ (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩) m' n =
      SpanBicat.πₗ (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩) m n ≫ FramedHom.hom α := by
  rw [Globular.whiskerRight_def]
  exact hcomp_hom_πₗ α (cellId n)

@[reassoc (attr := simp)]
theorem globular_whiskerRight_hom_πᵣ {a b c : SpanDbl C} {m m' : Loose a b}
    (α : Globular m m') (n : Loose b c) :
    FramedHom.hom (Globular.whiskerRight α n) ≫
        SpanBicat.πᵣ (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩) m' n =
      SpanBicat.πᵣ (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩) m n := by
  simp [Globular.whiskerRight_def]

/-- A cell over invertible frames in `SpanDbl C` is invertible iff its underlying apex morphism in
`C` is an isomorphism. -/
theorem isIsoCell_iff_isIso_hom {a b c d : SpanDbl C} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} [IsIso f] [IsIso g] (α : Cell m n f g) :
    IsIsoCell α ↔ IsIso (FramedHom.hom α) := by
  constructor
  · rintro ⟨⟨β, h₁, h₂⟩⟩
    exact ⟨FramedHom.hom β, congrArg FramedHom.hom h₁, congrArg FramedHom.hom h₂⟩
  · intro _
    refine ⟨⟨⟨inv (FramedHom.hom α), ?_, ?_⟩, cell_ext (IsIso.hom_inv_id (FramedHom.hom α)),
      cell_ext (IsIso.inv_hom_id (FramedHom.hom α))⟩⟩
    · rw [IsIso.inv_comp_eq, ← Category.assoc, FramedHom.hom_l α, Category.assoc]
      simp [inv_hom f]
    · rw [IsIso.inv_comp_eq, ← Category.assoc, FramedHom.hom_r α, Category.assoc]
      simp [inv_hom g]

end PseudoDoubleCategory

variable {C : Type u} [Category.{v} C] [HasPullbacks C]

/-! ### Comparison with `SpanBicat C ⊤ ⊤` -/

section SpanBicatComparison

@[simp]
theorem looseHom_id_hom {a b : LooseBicat (SpanDbl C)} (m : a ⟶ b) :
    FramedHom.hom (𝟙 m) = 𝟙 m.apex :=
  congrArg FramedHom.hom (LooseHom.id_def m)

@[simp]
theorem looseHom_comp_hom {a b : LooseBicat (SpanDbl C)} {m n p : a ⟶ b}
    (f : m ⟶ n) (g : n ⟶ p) :
    FramedHom.hom (f ≫ g) = FramedHom.hom f ≫ FramedHom.hom g :=
  (congrArg FramedHom.hom (LooseHom.comp_def f g)).trans (vcomp_hom f g _ _)

/-- Left whiskering preserves equality of apex maps under the span-bicategory
comparison. -/
theorem looseBicat_whiskerLeft_hom_eq {x y z : LooseBicat (SpanDbl C)} (p : x ⟶ y)
    {q₁ q₂ : y ⟶ z} {η : q₁ ⟶ q₂}
    {η' : Quiver.Hom (V := (⟨y.obj.of⟩ : SpanBicat C ⊤ ⊤) ⟶ ⟨z.obj.of⟩) q₁ q₂}
    (hη : FramedHom.hom η = η'.hom) : FramedHom.hom (Bicategory.whiskerLeft p η) =
      (@Bicategory.whiskerLeft (SpanBicat C ⊤ ⊤) _ ⟨x.obj.of⟩ ⟨y.obj.of⟩ ⟨z.obj.of⟩
        p q₁ q₂ η').hom := by
  apply SpanBicat.comp_hom_ext_apex (X := ⟨x.obj.of⟩) (Y := ⟨y.obj.of⟩) (Z := ⟨z.obj.of⟩)
  · rw [LooseBicat.whiskerLeft_def, globular_whiskerLeft_hom_πₗ, SpanBicat.whiskerLeft_hom_πₗ]
  · rw [LooseBicat.whiskerLeft_def, globular_whiskerLeft_hom_πᵣ, SpanBicat.whiskerLeft_hom_πᵣ, hη]

/-- Right whiskering preserves equality of apex maps under the span-bicategory
comparison. -/
theorem looseBicat_whiskerRight_hom_eq {x y z : LooseBicat (SpanDbl C)} {p₁ p₂ : x ⟶ y}
    (q : y ⟶ z) {η : p₁ ⟶ p₂}
    {η' : Quiver.Hom (V := (⟨x.obj.of⟩ : SpanBicat C ⊤ ⊤) ⟶ ⟨y.obj.of⟩) p₁ p₂}
    (hη : FramedHom.hom η = η'.hom) : FramedHom.hom (Bicategory.whiskerRight η q) =
      (@Bicategory.whiskerRight (SpanBicat C ⊤ ⊤) _ ⟨x.obj.of⟩ ⟨y.obj.of⟩ ⟨z.obj.of⟩
        p₁ p₂ η' q).hom := by
  apply SpanBicat.comp_hom_ext_apex (X := ⟨x.obj.of⟩) (Y := ⟨y.obj.of⟩) (Z := ⟨z.obj.of⟩)
  · rw [LooseBicat.whiskerRight_def, globular_whiskerRight_hom_πₗ,
      SpanBicat.whiskerRight_hom_πₗ, hη]
  · rw [LooseBicat.whiskerRight_def, globular_whiskerRight_hom_πᵣ,
      SpanBicat.whiskerRight_hom_πᵣ]

variable (C)

/-- Strict pseudofunctor from `LooseBicat (SpanDbl C)` to Mathlib's `SpanBicat C ⊤ ⊤`. -/
@[expose]
noncomputable def toSpanBicatStrict :
    StrictPseudofunctor (LooseBicat (SpanDbl C)) (SpanBicat C ⊤ ⊤) where
  obj a := ⟨a.obj.of⟩
  map m := m
  mapId _ := Iso.refl _
  map₂ α := FramedHom.globularEquiv _ _ α
  map₂_id := fun {a b} m => by
    apply Span.hom_ext
    exact (looseHom_id_hom m).trans
      (SpanBicat.hom₂_id_hom (X := ⟨a.obj.of⟩) (Y := ⟨b.obj.of⟩) m).symm
  map₂_comp := fun {a b m n p} f g => by
    apply Span.hom_ext
    exact (looseHom_comp_hom f g).trans
      (SpanBicat.hom₂_comp_hom (X := ⟨a.obj.of⟩) (Y := ⟨b.obj.of⟩)
        ((FramedHom.globularEquiv m n) f) ((FramedHom.globularEquiv n p) g)).symm
  mapComp _ _ := Iso.refl _
  map_id _ := rfl
  mapId_eq_eqToIso _ := rfl
  map_comp _ _ := rfl
  mapComp_eq_eqToIso _ _ := rfl
  map₂_whisker_left := fun {a b c} f g h η => by
    apply Span.hom_ext
    simp only [Iso.refl_hom, Iso.refl_inv, Category.id_comp, LooseBicat.whiskerLeft_def]
    rw [SpanBicat.hom₂_comp_hom (X := ⟨a.obj.of⟩) (Y := ⟨c.obj.of⟩),
      SpanBicat.hom₂_id_hom (X := ⟨a.obj.of⟩) (Y := ⟨c.obj.of⟩)]
    refine Eq.trans ?_ (Category.comp_id _).symm
    apply SpanBicat.comp_hom_ext_apex <;> simp
  map₂_whisker_right := fun {a b c f g} η h => by
    apply Span.hom_ext
    simp only [Iso.refl_hom, Iso.refl_inv, Category.id_comp, LooseBicat.whiskerRight_def]
    rw [SpanBicat.hom₂_comp_hom (X := ⟨a.obj.of⟩) (Y := ⟨c.obj.of⟩),
      SpanBicat.hom₂_id_hom (X := ⟨a.obj.of⟩) (Y := ⟨c.obj.of⟩)]
    refine Eq.trans ?_ (Category.comp_id _).symm
    apply SpanBicat.comp_hom_ext_apex <;> simp
  map₂_left_unitor f := by apply Span.hom_ext; simp [Iso.refl_hom, LooseBicat.leftUnitor_hom]
  map₂_right_unitor f := by apply Span.hom_ext; simp [Iso.refl_hom, LooseBicat.rightUnitor_hom]
  map₂_associator := fun {a b c d} f g h => by
    simp only [Iso.refl_hom, Iso.refl_inv, Bicategory.id_whiskerRight, Category.id_comp]
    apply Span.hom_ext
    rw [SpanBicat.hom₂_comp_hom (X := ⟨a.obj.of⟩) (Y := ⟨d.obj.of⟩),
      SpanBicat.hom₂_comp_hom (X := ⟨a.obj.of⟩) (Y := ⟨d.obj.of⟩),
      SpanBicat.hom₂_id_hom (X := ⟨a.obj.of⟩) (Y := ⟨d.obj.of⟩)]
    dsimp only [LooseBicat.comp_def, looseComp]
    simp only [LooseBicat.associator_hom]
    let f' : (⟨a.obj.of⟩ : SpanBicat C ⊤ ⊤) ⟶ ⟨b.obj.of⟩ := f
    let g' : (⟨b.obj.of⟩ : SpanBicat C ⊤ ⊤) ⟶ ⟨c.obj.of⟩ := g
    let h' : (⟨c.obj.of⟩ : SpanBicat C ⊤ ⊤) ⟶ ⟨d.obj.of⟩ := h
    let gh' : (⟨b.obj.of⟩ : SpanBicat C ⊤ ⊤) ⟶ ⟨d.obj.of⟩ := g' ≫ h'
    apply SpanBicat.comp_hom_ext_apex
    · rw [Category.assoc, Category.assoc]
      refine Eq.trans ?_ (congrArg (_ ≫ _ ≫ ·) (Category.id_comp _).symm)
      have hw := SpanBicat.whiskerLeft_hom_πₗ f' (𝟙 gh')
      -- looseComp is SpanBicat composition, and the associator is transported by
      -- globularEquiv without changing its apex map.
      exact Eq.trans (by rfl) (congrArg (_ ≫ ·) hw.symm)
    · rw [Category.assoc, Category.assoc]
      refine Eq.trans ?_ (congrArg (_ ≫ _ ≫ ·) (Category.id_comp _).symm)
      have hw : (Bicategory.whiskerLeft f' (𝟙 gh')).hom ≫ SpanBicat.πᵣ f' gh' =
          SpanBicat.πᵣ f' gh' :=
        (SpanBicat.whiskerLeft_hom_πᵣ f' (𝟙 gh')).trans
          ((congrArg (SpanBicat.πᵣ f' gh' ≫ ·) (SpanBicat.hom₂_id_hom gh')).trans
            (Category.comp_id _))
      -- looseComp is SpanBicat composition, and the associator is transported by
      -- globularEquiv without changing its apex map.
      exact Eq.trans (by rfl) (congrArg (_ ≫ ·) hw.symm)

/-- Pseudofunctor from `LooseBicat (SpanDbl C)` to Mathlib's `SpanBicat C ⊤ ⊤`. -/
@[expose]
noncomputable def toSpanBicat :
    Pseudofunctor (LooseBicat (SpanDbl C)) (SpanBicat C ⊤ ⊤) :=
  (toSpanBicatStrict C).toPseudofunctor

/-- Strict pseudofunctor from Mathlib's `SpanBicat C ⊤ ⊤` to `LooseBicat (SpanDbl C)`. -/
@[expose]
noncomputable def ofSpanBicatStrict :
    StrictPseudofunctor (SpanBicat C ⊤ ⊤) (LooseBicat (SpanDbl C)) where
  obj a := ⟨⟨a.of⟩⟩
  map m := m
  mapId _ := Iso.refl _
  map₂ φ := (FramedHom.globularEquiv _ _).symm φ
  map₂_id := fun {a b} m => by
    apply FramedHom.ext
    exact (SpanBicat.hom₂_id_hom m).trans
      (looseHom_id_hom (a := ⟨⟨a.of⟩⟩) (b := ⟨⟨b.of⟩⟩) m).symm
  map₂_comp := fun {a b m n p} f g => by
    apply FramedHom.ext
    exact (SpanBicat.hom₂_comp_hom f g).trans
      (looseHom_comp_hom (a := ⟨⟨a.of⟩⟩) (b := ⟨⟨b.of⟩⟩)
        ((FramedHom.globularEquiv m n).symm f) ((FramedHom.globularEquiv n p).symm g)).symm
  mapComp _ _ := Iso.refl _
  map_id _ := rfl
  mapId_eq_eqToIso _ := rfl
  map_comp _ _ := rfl
  mapComp_eq_eqToIso _ _ := rfl
  map₂_whisker_left := fun {a b c} f g h η => by
    apply FramedHom.ext
    simp only [Iso.refl_hom, Iso.refl_inv, looseHom_comp_hom (a := ⟨⟨a.of⟩⟩) (b := ⟨⟨c.of⟩⟩),
      looseHom_id_hom (a := ⟨⟨a.of⟩⟩) (b := ⟨⟨c.of⟩⟩), Category.id_comp,
      LooseBicat.whiskerLeft_def, Globular.whiskerLeft_def]
    refine Eq.trans ?_ (Category.comp_id _).symm
    apply SpanBicat.comp_hom_ext_apex <;> simp
  map₂_whisker_right := fun {a b c f g} η h => by
    apply FramedHom.ext
    simp only [Iso.refl_hom, Iso.refl_inv, looseHom_comp_hom (a := ⟨⟨a.of⟩⟩) (b := ⟨⟨c.of⟩⟩),
      looseHom_id_hom (a := ⟨⟨a.of⟩⟩) (b := ⟨⟨c.of⟩⟩), Category.id_comp,
      LooseBicat.whiskerRight_def, Globular.whiskerRight_def]
    refine Eq.trans ?_ (Category.comp_id _).symm
    apply SpanBicat.comp_hom_ext_apex <;> simp
  map₂_left_unitor f := by apply FramedHom.ext; simp [Iso.refl_hom, LooseBicat.leftUnitor_hom]
  map₂_right_unitor f := by apply FramedHom.ext; simp [Iso.refl_hom, LooseBicat.rightUnitor_hom]
  map₂_associator := fun {a b c d} f g h => by
    simp only [Iso.refl_hom, Iso.refl_inv, Bicategory.id_whiskerRight, Category.id_comp]
    apply FramedHom.ext
    rw [looseHom_comp_hom (a := ⟨⟨a.of⟩⟩) (b := ⟨⟨d.of⟩⟩),
      looseHom_comp_hom (a := ⟨⟨a.of⟩⟩) (b := ⟨⟨d.of⟩⟩),
      looseHom_id_hom (a := ⟨⟨a.of⟩⟩) (b := ⟨⟨d.of⟩⟩)]
    dsimp only [LooseBicat.comp_def, looseComp]
    rw [LooseBicat.whiskerLeft_def, Globular.whiskerLeft_def, LooseBicat.associator_hom]
    apply SpanBicat.comp_hom_ext_apex
    · have hid : 𝟙 (f ≫ g ≫ h).apex ≫ SpanBicat.πₗ f (g ≫ h) = SpanBicat.πₗ f (g ≫ h) :=
        Category.id_comp _
      rw [Category.assoc, Category.assoc, hid, hcomp_hom_πₗ, cellId_hom, Category.comp_id]
      -- globularEquiv preserves the apex map of the SpanBicat associator.
      rfl
    · have hid : 𝟙 (f ≫ g ≫ h).apex ≫ SpanBicat.πᵣ f (g ≫ h) = SpanBicat.πᵣ f (g ≫ h) :=
        Category.id_comp _
      rw [Category.assoc, Category.assoc, hid, hcomp_hom_πᵣ,
        looseHom_id_hom (a := ⟨⟨b.of⟩⟩) (b := ⟨⟨d.of⟩⟩)]
      -- The remaining apex map is definitionally the same SpanBicat associator.
      exact (congrArg _ (Category.comp_id _)).symm.trans rfl

/-- Pseudofunctor from Mathlib's `SpanBicat C ⊤ ⊤` to `LooseBicat (SpanDbl C)`. -/
@[expose]
noncomputable def ofSpanBicat :
    Pseudofunctor (SpanBicat C ⊤ ⊤) (LooseBicat (SpanDbl C)) :=
  (ofSpanBicatStrict C).toPseudofunctor

variable {C}

@[simp]
theorem toSpanBicatStrict_obj (a : LooseBicat (SpanDbl C)) :
    (toSpanBicatStrict C).obj a = ⟨a.obj.of⟩ := (rfl)

@[simp]
theorem toSpanBicatStrict_map {a b : LooseBicat (SpanDbl C)} (m : a ⟶ b) :
    (toSpanBicatStrict C).map m = m := (rfl)

@[simp]
theorem toSpanBicatStrict_map₂ {a b : LooseBicat (SpanDbl C)} {m n : a ⟶ b} (α : m ⟶ n) :
    (toSpanBicatStrict C).map₂ α = FramedHom.globularEquiv _ _ α := (rfl)

@[simp]
theorem toSpanBicatStrict_mapId (a : LooseBicat (SpanDbl C)) :
    (toSpanBicatStrict C).mapId a = Iso.refl _ := (rfl)

@[simp]
theorem toSpanBicatStrict_mapComp {a b c : LooseBicat (SpanDbl C)}
    (m : a ⟶ b) (n : b ⟶ c) :
    (toSpanBicatStrict C).mapComp m n = Iso.refl _ := (rfl)

@[simp]
theorem toSpanBicat_obj (a : LooseBicat (SpanDbl C)) :
    (toSpanBicat C).obj a = ⟨a.obj.of⟩ := (rfl)

@[simp]
theorem toSpanBicat_map {a b : LooseBicat (SpanDbl C)} (m : a ⟶ b) :
    (toSpanBicat C).map m = m := (rfl)

@[simp]
theorem toSpanBicat_map₂ {a b : LooseBicat (SpanDbl C)} {m n : a ⟶ b} (α : m ⟶ n) :
    (toSpanBicat C).map₂ α = FramedHom.globularEquiv _ _ α := (rfl)

@[simp]
theorem toSpanBicat_mapId (a : LooseBicat (SpanDbl C)) :
    (toSpanBicat C).mapId a = Iso.refl _ := (rfl)

@[simp]
theorem toSpanBicat_mapComp {a b c : LooseBicat (SpanDbl C)} (m : a ⟶ b) (n : b ⟶ c) :
    (toSpanBicat C).mapComp m n = Iso.refl _ := (rfl)

@[simp]
theorem ofSpanBicatStrict_obj (a : SpanBicat C ⊤ ⊤) :
    (ofSpanBicatStrict C).obj a = ⟨⟨a.of⟩⟩ := (rfl)

@[simp]
theorem ofSpanBicatStrict_map {a b : SpanBicat C ⊤ ⊤} (m : a ⟶ b) :
    (ofSpanBicatStrict C).map m = m := (rfl)

@[simp]
theorem ofSpanBicatStrict_map₂ {a b : SpanBicat C ⊤ ⊤} {m n : a ⟶ b} (φ : m ⟶ n) :
    (ofSpanBicatStrict C).map₂ φ = (FramedHom.globularEquiv _ _).symm φ := (rfl)

@[simp]
theorem ofSpanBicatStrict_mapId (a : SpanBicat C ⊤ ⊤) :
    (ofSpanBicatStrict C).mapId a = Iso.refl _ := (rfl)

@[simp]
theorem ofSpanBicatStrict_mapComp {a b c : SpanBicat C ⊤ ⊤} (m : a ⟶ b) (n : b ⟶ c) :
    (ofSpanBicatStrict C).mapComp m n = Iso.refl _ := (rfl)

@[simp]
theorem ofSpanBicat_obj (a : SpanBicat C ⊤ ⊤) :
    (ofSpanBicat C).obj a = ⟨⟨a.of⟩⟩ := (rfl)

@[simp]
theorem ofSpanBicat_map {a b : SpanBicat C ⊤ ⊤} (m : a ⟶ b) :
    (ofSpanBicat C).map m = m := (rfl)

@[simp]
theorem ofSpanBicat_map₂ {a b : SpanBicat C ⊤ ⊤} {m n : a ⟶ b} (φ : m ⟶ n) :
    (ofSpanBicat C).map₂ φ = (FramedHom.globularEquiv _ _).symm φ := (rfl)

@[simp]
theorem ofSpanBicat_mapId (a : SpanBicat C ⊤ ⊤) :
    (ofSpanBicat C).mapId a = Iso.refl _ := (rfl)

@[simp]
theorem ofSpanBicat_mapComp {a b c : SpanBicat C ⊤ ⊤} (m : a ⟶ b) (n : b ⟶ c) :
    (ofSpanBicat C).mapComp m n = Iso.refl _ := (rfl)

variable (C) in
/-- `toSpanBicat C` is bijective on objects. -/
theorem toSpanBicat_obj_bijective : Function.Bijective (toSpanBicat C).obj :=
  ⟨fun _ _ h => congrArg (fun x : SpanBicat C ⊤ ⊤ => (⟨⟨x.of⟩⟩ : LooseBicat (SpanDbl C))) h,
    fun x => ⟨⟨⟨x.of⟩⟩, rfl⟩⟩

/-- On each hom-category, `toSpanBicat C` induces a strict isomorphism of categories onto the
corresponding hom-category of `SpanBicat C ⊤ ⊤`. -/
@[expose]
noncomputable def toSpanBicatMapIsoCat (a b : LooseBicat (SpanDbl C)) :
    IsoCat (a ⟶ b) ((toSpanBicat C).obj a ⟶ (toSpanBicat C).obj b) where
  functor := (toSpanBicat C).mapFunctor a b
  inverse := (ofSpanBicat C).mapFunctor ⟨a.obj.of⟩ ⟨b.obj.of⟩
  unit_eq := rfl
  counit_eq := rfl

instance toSpanBicat_mapFunctor_isIso (a b : LooseBicat (SpanDbl C)) :
    ((toSpanBicat C).mapFunctor a b).IsIso :=
  (toSpanBicatMapIsoCat a b).isIso_functor

/-- A globular cell in `LooseBicat (SpanDbl C)` is an isomorphism iff its underlying apex morphism
is an isomorphism in `C`. -/
theorem isIso_globular_iff_isIso_hom {a b : LooseBicat (SpanDbl C)} {m n : a ⟶ b} (α : m ⟶ n) :
    IsIso α ↔ IsIso (FramedHom.hom α) := by
  constructor
  · intro _
    have : IsIso ((toSpanBicatMapIsoCat a b).functor.map α) := inferInstance
    exact (Span.isIso_iff_isIso_hom _).mp this
  · intro hα
    have : IsIso ((toSpanBicat C).map₂ α) :=
      (Span.isIso_iff_isIso_hom ((toSpanBicat C).map₂ α)).mpr hα
    exact (toSpanBicatMapIsoCat a b).inverse.map_isIso ((toSpanBicat C).map₂ α)

end SpanBicatComparison

end SpanDbl

end TauCeti
