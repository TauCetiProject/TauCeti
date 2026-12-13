/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import Mathlib.CategoryTheory.Products.Basic

/-!
# Internal pseudo double categories

A pseudo double category on a category `D₀` can be packaged internally as a category `D₁` of
loose arrows and cells equipped with source and target functors `src, tgt : D₁ ⥤ D₀`, a loose
unit functor `unit : D₀ ⥤ D₁`, a loose composition functor `comp : D₁ ×_{D₀} D₁ ⥤ D₁` on the
strict fiber product `ComposablePair src tgt`, and natural isomorphisms `leftUnitor`,
`rightUnitor`, and `associator` whose components project to identities in `D₀` and satisfy the
pentagon and triangle identities (Shulman, Definition 2.1).

## Main declarations

* `TauCeti.InternalPseudoDoubleCategory.ComposablePair` and
  `TauCeti.InternalPseudoDoubleCategory.ComposableTriple`: the strict fiber-product categories of
  composable pairs and triples of morphisms in `D₁` over `src` and `tgt`.
* `TauCeti.InternalPseudoDoubleCategoryData` and `TauCeti.InternalPseudoDoubleCategory`: the
  internal presentation of a pseudo double category on `(D₀, D₁)`.
* Inverse globularity and `Functor.IsHomLift` lemmas for `leftUnitor`, `rightUnitor`, and
  `associator`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Definition 2.1.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory

namespace InternalPseudoDoubleCategory

/-! ### Strict fiber-product categories of composable pairs and triples -/

section FiberProduct

variable {D₀ : Type u} [Category.{v} D₀] {D₁ : Type w} [Category.{x} D₁]
variable {src tgt : D₁ ⥤ D₀}

/-- A composable pair of loose arrows in `D₁` matching on `tgt.obj fst = src.obj snd`. -/
@[ext]
structure ComposablePair (src tgt : D₁ ⥤ D₀) where
  /-- The first object of `D₁`. -/
  fst : D₁
  /-- The second object of `D₁`. -/
  snd : D₁
  /-- Matching condition on the middle object in `D₀`. -/
  eq : tgt.obj fst = src.obj snd

/-- A morphism of composable pairs in `D₁`, commuting with the middle object identification. -/
@[ext]
structure ComposablePair.Hom (X Y : ComposablePair src tgt) where
  /-- The morphism on the first component. -/
  fst : X.fst ⟶ Y.fst
  /-- The morphism on the second component. -/
  snd : X.snd ⟶ Y.snd
  /-- Compatibility of the middle frames in `D₀`. -/
  eq : tgt.map fst ≫ eqToHom Y.eq = eqToHom X.eq ≫ src.map snd := by cat_disch

attribute [reassoc (attr := simp)] ComposablePair.Hom.eq

/-- The strict fiber-product category `D₁ ×_{D₀} D₁` over `tgt` and `src`. -/
instance ComposablePair.category : Category.{x} (ComposablePair src tgt) where
  Hom X Y := ComposablePair.Hom X Y
  id X := ⟨𝟙 X.fst, 𝟙 X.snd, by simp⟩
  comp φ ψ := ⟨φ.fst ≫ ψ.fst, φ.snd ≫ ψ.snd, by simp⟩

/-- Two morphisms in `ComposablePair src tgt` are equal when their components agree. -/
@[ext]
theorem ComposablePair.hom_ext {X Y : ComposablePair src tgt} {φ ψ : X ⟶ Y}
    (hf : φ.fst = ψ.fst) (hs : φ.snd = ψ.snd) : φ = ψ :=
  ComposablePair.Hom.ext hf hs

@[simp]
theorem ComposablePair.id_fst (X : ComposablePair src tgt) :
    (𝟙 X : X ⟶ X).fst = 𝟙 X.fst := (rfl)

@[simp]
theorem ComposablePair.id_snd (X : ComposablePair src tgt) :
    (𝟙 X : X ⟶ X).snd = 𝟙 X.snd := (rfl)

@[simp]
theorem ComposablePair.comp_fst {X Y Z : ComposablePair src tgt} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (φ ≫ ψ).fst = φ.fst ≫ ψ.fst := (rfl)

@[simp]
theorem ComposablePair.comp_snd {X Y Z : ComposablePair src tgt} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (φ ≫ ψ).snd = φ.snd ≫ ψ.snd := (rfl)

@[simp]
theorem ComposablePair.eqToHom_fst {P Q : ComposablePair src tgt} (h : P = Q) :
    (eqToHom h).fst = eqToHom (congrArg ComposablePair.fst h) := by
  subst h; rfl

@[simp]
theorem ComposablePair.eqToHom_snd {P Q : ComposablePair src tgt} (h : P = Q) :
    (eqToHom h).snd = eqToHom (congrArg ComposablePair.snd h) := by
  subst h; rfl

variable (src tgt) in
/-- First projection from `ComposablePair src tgt` to `D₁`. -/
@[expose]
def ComposablePair.fstFunctor : ComposablePair src tgt ⥤ D₁ where
  obj X := X.fst
  map φ := φ.fst

variable (src tgt) in
/-- Second projection from `ComposablePair src tgt` to `D₁`. -/
@[expose]
def ComposablePair.sndFunctor : ComposablePair src tgt ⥤ D₁ where
  obj X := X.snd
  map φ := φ.snd

@[simp]
theorem ComposablePair.fstFunctor_obj (X : ComposablePair src tgt) :
    (ComposablePair.fstFunctor src tgt).obj X = X.fst := (rfl)

@[simp]
theorem ComposablePair.fstFunctor_map {X Y : ComposablePair src tgt} (φ : X ⟶ Y) :
    (ComposablePair.fstFunctor src tgt).map φ = φ.fst := (rfl)

@[simp]
theorem ComposablePair.sndFunctor_obj (X : ComposablePair src tgt) :
    (ComposablePair.sndFunctor src tgt).obj X = X.snd := (rfl)

@[simp]
theorem ComposablePair.sndFunctor_map {X Y : ComposablePair src tgt} (φ : X ⟶ Y) :
    (ComposablePair.sndFunctor src tgt).map φ = φ.snd := (rfl)

/-- The strict fiber-product square commutes. -/
theorem ComposablePair.fstFunctor_comp_tgt_eq_sndFunctor_comp_src :
    ComposablePair.fstFunctor src tgt ⋙ tgt = ComposablePair.sndFunctor src tgt ⋙ src := by
  refine Functor.ext (fun X => X.eq) fun X Y φ => ?_
  dsimp [ComposablePair.fstFunctor, ComposablePair.sndFunctor]
  have h' := congrArg (· ≫ eqToHom Y.eq.symm) φ.eq
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h'
  exact h'

/-- A composable triple of loose arrows in `D₁`. -/
@[ext]
structure ComposableTriple (src tgt : D₁ ⥤ D₀) where
  /-- The first object of `D₁`. -/
  fst : D₁
  /-- The second object of `D₁`. -/
  snd : D₁
  /-- The third object of `D₁`. -/
  thd : D₁
  /-- Matching condition between `fst` and `snd`. -/
  eq₁₂ : tgt.obj fst = src.obj snd
  /-- Matching condition between `snd` and `thd`. -/
  eq₂₃ : tgt.obj snd = src.obj thd

/-- A morphism of composable triples in `D₁`. -/
@[ext]
structure ComposableTriple.Hom (X Y : ComposableTriple src tgt) where
  /-- The morphism on the first component. -/
  fst : X.fst ⟶ Y.fst
  /-- The morphism on the second component. -/
  snd : X.snd ⟶ Y.snd
  /-- The morphism on the third component. -/
  thd : X.thd ⟶ Y.thd
  /-- Compatibility between the first and second frames. -/
  eq₁₂ : tgt.map fst ≫ eqToHom Y.eq₁₂ = eqToHom X.eq₁₂ ≫ src.map snd := by cat_disch
  /-- Compatibility between the second and third frames. -/
  eq₂₃ : tgt.map snd ≫ eqToHom Y.eq₂₃ = eqToHom X.eq₂₃ ≫ src.map thd := by cat_disch

attribute [reassoc (attr := simp)] ComposableTriple.Hom.eq₁₂ ComposableTriple.Hom.eq₂₃

/-- The category of composable triples of loose arrows in `D₁`. -/
instance ComposableTriple.category : Category.{x} (ComposableTriple src tgt) where
  Hom X Y := ComposableTriple.Hom X Y
  id X := ⟨𝟙 X.fst, 𝟙 X.snd, 𝟙 X.thd, by simp, by simp⟩
  comp φ ψ := ⟨φ.fst ≫ ψ.fst, φ.snd ≫ ψ.snd, φ.thd ≫ ψ.thd, by simp, by simp⟩

/-- Two morphisms in `ComposableTriple src tgt` are equal when their three components agree. -/
@[ext]
theorem ComposableTriple.hom_ext {X Y : ComposableTriple src tgt} {φ ψ : X ⟶ Y}
    (hf : φ.fst = ψ.fst) (hs : φ.snd = ψ.snd) (ht : φ.thd = ψ.thd) : φ = ψ :=
  ComposableTriple.Hom.ext hf hs ht

@[simp]
theorem ComposableTriple.id_fst (X : ComposableTriple src tgt) :
    (𝟙 X : X ⟶ X).fst = 𝟙 X.fst := (rfl)

@[simp]
theorem ComposableTriple.id_snd (X : ComposableTriple src tgt) :
    (𝟙 X : X ⟶ X).snd = 𝟙 X.snd := (rfl)

@[simp]
theorem ComposableTriple.id_thd (X : ComposableTriple src tgt) :
    (𝟙 X : X ⟶ X).thd = 𝟙 X.thd := (rfl)

@[simp]
theorem ComposableTriple.comp_fst {X Y Z : ComposableTriple src tgt} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (φ ≫ ψ).fst = φ.fst ≫ ψ.fst := (rfl)

@[simp]
theorem ComposableTriple.comp_snd {X Y Z : ComposableTriple src tgt} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (φ ≫ ψ).snd = φ.snd ≫ ψ.snd := (rfl)

@[simp]
theorem ComposableTriple.comp_thd {X Y Z : ComposableTriple src tgt} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (φ ≫ ψ).thd = φ.thd ≫ ψ.thd := (rfl)

/-- Projection of equality transport onto the `fst` component. -/
@[simp]
theorem ComposableTriple.eqToHom_fst {P Q : ComposableTriple src tgt} (h : P = Q) :
    (eqToHom h).fst = eqToHom (congrArg ComposableTriple.fst h) := by
  subst h; rfl

/-- Projection of equality transport onto the `snd` component. -/
@[simp]
theorem ComposableTriple.eqToHom_snd {P Q : ComposableTriple src tgt} (h : P = Q) :
    (eqToHom h).snd = eqToHom (congrArg ComposableTriple.snd h) := by
  subst h; rfl

/-- Projection of equality transport onto the `thd` component. -/
@[simp]
theorem ComposableTriple.eqToHom_thd {P Q : ComposableTriple src tgt} (h : P = Q) :
    (eqToHom h).thd = eqToHom (congrArg ComposableTriple.thd h) := by
  subst h; rfl

end FiberProduct

end InternalPseudoDoubleCategory

/-! ### Internal pseudo double category data and axioms -/

/-- The underlying category-and-functor data of an internal pseudo double category on `(D₀, D₁)`,
before the coherence natural isomorphisms. -/
structure InternalPseudoDoubleCategoryData (D₀ : Type u) [Category.{v} D₀]
    (D₁ : Type w) [Category.{x} D₁] where
  /-- The source functor `D₁ ⥤ D₀`. -/
  src : D₁ ⥤ D₀
  /-- The target functor `D₁ ⥤ D₀`. -/
  tgt : D₁ ⥤ D₀
  /-- The loose unit functor `D₀ ⥤ D₁`. -/
  unit : D₀ ⥤ D₁
  /-- The loose composition functor `ComposablePair src tgt ⥤ D₁`. -/
  comp : InternalPseudoDoubleCategory.ComposablePair src tgt ⥤ D₁
  /-- The loose unit on `a` has source `a`: `unit ⋙ src = 𝟭 D₀`. -/
  unit_comp_src : unit ⋙ src = 𝟭 D₀
  /-- The loose unit on `a` has target `a`: `unit ⋙ tgt = 𝟭 D₀`. -/
  unit_comp_tgt : unit ⋙ tgt = 𝟭 D₀
  /-- Strict source equation for `comp`. -/
  comp_comp_src :
    comp ⋙ src = InternalPseudoDoubleCategory.ComposablePair.fstFunctor src tgt ⋙ src
  /-- Strict target equation for `comp`. -/
  comp_comp_tgt :
    comp ⋙ tgt = InternalPseudoDoubleCategory.ComposablePair.sndFunctor src tgt ⋙ tgt

namespace InternalPseudoDoubleCategoryData

open InternalPseudoDoubleCategory

section

variable {D₀ : Type u} [Category.{v} D₀] {D₁ : Type w} [Category.{x} D₁]
variable (I : InternalPseudoDoubleCategoryData.{u, v, w, x} D₀ D₁)

/-- The combined source–target functor `D₁ ⥤ D₀ × D₀`. -/
abbrev srcTgt : D₁ ⥤ D₀ × D₀ := I.src.prod' I.tgt

theorem srcTgt_comp_fst : I.srcTgt ⋙ CategoryTheory.Prod.fst D₀ D₀ = I.src := rfl

theorem srcTgt_comp_snd : I.srcTgt ⋙ CategoryTheory.Prod.snd D₀ D₀ = I.tgt := rfl

@[simp]
theorem src_unit_obj (a : D₀) : I.src.obj (I.unit.obj a) = a :=
  Functor.congr_obj I.unit_comp_src a

@[simp]
theorem tgt_unit_obj (a : D₀) : I.tgt.obj (I.unit.obj a) = a :=
  Functor.congr_obj I.unit_comp_tgt a

@[simp]
theorem src_comp_obj (X : ComposablePair I.src I.tgt) :
    I.src.obj (I.comp.obj X) = I.src.obj X.fst :=
  Functor.congr_obj I.comp_comp_src X

@[simp]
theorem tgt_comp_obj (X : ComposablePair I.src I.tgt) :
    I.tgt.obj (I.comp.obj X) = I.tgt.obj X.snd :=
  Functor.congr_obj I.comp_comp_tgt X

@[simp]
theorem src_unit_map {a b : D₀} (f : a ⟶ b) :
    I.src.map (I.unit.map f) = eqToHom (I.src_unit_obj a) ≫ f ≫ eqToHom (I.src_unit_obj b).symm :=
  Functor.congr_hom I.unit_comp_src f

@[simp]
theorem tgt_unit_map {a b : D₀} (f : a ⟶ b) :
    I.tgt.map (I.unit.map f) = eqToHom (I.tgt_unit_obj a) ≫ f ≫ eqToHom (I.tgt_unit_obj b).symm :=
  Functor.congr_hom I.unit_comp_tgt f

@[simp]
theorem src_comp_map {X Y : ComposablePair I.src I.tgt} (φ : X ⟶ Y) :
    I.src.map (I.comp.map φ) =
      eqToHom (I.src_comp_obj X) ≫ I.src.map φ.fst ≫ eqToHom (I.src_comp_obj Y).symm :=
  Functor.congr_hom I.comp_comp_src φ

@[simp]
theorem tgt_comp_map {X Y : ComposablePair I.src I.tgt} (φ : X ⟶ Y) :
    I.tgt.map (I.comp.map φ) =
      eqToHom (I.tgt_comp_obj X) ≫ I.tgt.map φ.snd ≫ eqToHom (I.tgt_comp_obj Y).symm :=
  Functor.congr_hom I.comp_comp_tgt φ

/-- The loose unit functor lands over the diagonal. -/
theorem unit_comp_srcTgt : I.unit ⋙ I.srcTgt = Functor.diag D₀ := by
  refine Functor.ext (fun a => Prod.ext (I.src_unit_obj a) (I.tgt_unit_obj a))
    fun a b f => ?_
  ext <;> simp [CategoryTheory.eqToHom_fst, CategoryTheory.eqToHom_snd]

/-- The functor sending `m : D₁` to the composable pair `(unit (src m), m)`. -/
@[expose, reducible]
def leftUnitorPair : D₁ ⥤ ComposablePair I.src I.tgt where
  obj m := ⟨I.unit.obj (I.src.obj m), m, I.tgt_unit_obj (I.src.obj m)⟩
  map φ := ⟨I.unit.map (I.src.map φ), φ, by simp⟩
  map_id _ := ComposablePair.hom_ext (by simp) rfl
  map_comp _ _ := ComposablePair.hom_ext (by simp) rfl

/-- The functor sending `m : D₁` to the composable pair `(m, unit (tgt m))`. -/
@[expose, reducible]
def rightUnitorPair : D₁ ⥤ ComposablePair I.src I.tgt where
  obj m := ⟨m, I.unit.obj (I.tgt.obj m), (I.src_unit_obj (I.tgt.obj m)).symm⟩
  map φ := ⟨φ, I.unit.map (I.tgt.map φ), by simp⟩
  map_id _ := ComposablePair.hom_ext rfl (by simp)
  map_comp _ _ := ComposablePair.hom_ext rfl (by simp)

/-- The functor associating a composable triple `(m, n, p)` to `(m ⊙ n, p)`. -/
@[expose, reducible]
def pairLeft : ComposableTriple I.src I.tgt ⥤ ComposablePair I.src I.tgt where
  obj X := ⟨I.comp.obj ⟨X.fst, X.snd, X.eq₁₂⟩, X.thd, (I.tgt_comp_obj _).trans X.eq₂₃⟩
  map φ := ⟨I.comp.map ⟨φ.fst, φ.snd, φ.eq₁₂⟩, φ.thd, by simp⟩
  map_id X := ComposablePair.hom_ext (I.comp.map_id ⟨X.fst, X.snd, X.eq₁₂⟩) rfl
  map_comp {X Y Z} φ ψ := ComposablePair.hom_ext
    (I.comp.map_comp
      (⟨φ.fst, φ.snd, φ.eq₁₂⟩ : ComposablePair.Hom ⟨X.fst, X.snd, X.eq₁₂⟩ ⟨Y.fst, Y.snd, Y.eq₁₂⟩)
      (⟨ψ.fst, ψ.snd, ψ.eq₁₂⟩ : ComposablePair.Hom ⟨Y.fst, Y.snd, Y.eq₁₂⟩ ⟨Z.fst, Z.snd, Z.eq₁₂⟩))
    rfl

/-- Frame compatibility in `D₀` for the morphism action of `pairRight`. -/
theorem pairRight_map_eq {X Y : ComposableTriple I.src I.tgt} (φ : X ⟶ Y) :
    I.tgt.map φ.fst ≫
        eqToHom (Y.eq₁₂.trans (I.src_comp_obj ⟨Y.snd, Y.thd, Y.eq₂₃⟩).symm) =
      eqToHom (X.eq₁₂.trans (I.src_comp_obj ⟨X.snd, X.thd, X.eq₂₃⟩).symm) ≫
        I.src.map (I.comp.map ⟨φ.snd, φ.thd, φ.eq₂₃⟩) := by
  rw [src_comp_map, ← Category.assoc, ← Category.assoc]
  have hX : eqToHom (X.eq₁₂.trans (I.src_comp_obj ⟨X.snd, X.thd, X.eq₂₃⟩).symm) ≫
      eqToHom (I.src_comp_obj ⟨X.snd, X.thd, X.eq₂₃⟩) = eqToHom X.eq₁₂ := by simp
  rw [hX, ← φ.eq₁₂]
  simp only [Category.assoc, eqToHom_trans]

/-- The functor associating a composable triple `(m, n, p)` to `(m, n ⊙ p)`. -/
@[expose, reducible]
def pairRight : ComposableTriple I.src I.tgt ⥤ ComposablePair I.src I.tgt where
  obj X := ⟨X.fst, I.comp.obj ⟨X.snd, X.thd, X.eq₂₃⟩,
    X.eq₁₂.trans (I.src_comp_obj ⟨X.snd, X.thd, X.eq₂₃⟩).symm⟩
  map φ := ⟨φ.fst, I.comp.map ⟨φ.snd, φ.thd, φ.eq₂₃⟩, I.pairRight_map_eq φ⟩
  map_id X := ComposablePair.hom_ext rfl (I.comp.map_id ⟨X.snd, X.thd, X.eq₂₃⟩)
  map_comp {X Y Z} φ ψ := ComposablePair.hom_ext rfl
    (I.comp.map_comp
      (⟨φ.snd, φ.thd, φ.eq₂₃⟩ : ComposablePair.Hom ⟨X.snd, X.thd, X.eq₂₃⟩ ⟨Y.snd, Y.thd, Y.eq₂₃⟩)
      (⟨ψ.snd, ψ.thd, ψ.eq₂₃⟩ : ComposablePair.Hom ⟨Y.snd, Y.thd, Y.eq₂₃⟩ ⟨Z.snd, Z.thd, Z.eq₂₃⟩))

@[simp]
theorem leftUnitorPair_obj (m : D₁) :
    I.leftUnitorPair.obj m = ⟨I.unit.obj (I.src.obj m), m, I.tgt_unit_obj (I.src.obj m)⟩ := (rfl)

@[simp]
theorem leftUnitorPair_map {m n : D₁} (φ : m ⟶ n) :
    I.leftUnitorPair.map φ = ⟨I.unit.map (I.src.map φ), φ, by simp⟩ :=
  ComposablePair.hom_ext rfl rfl

@[simp]
theorem rightUnitorPair_obj (m : D₁) :
    I.rightUnitorPair.obj m =
      ⟨m, I.unit.obj (I.tgt.obj m), (I.src_unit_obj (I.tgt.obj m)).symm⟩ := (rfl)

@[simp]
theorem rightUnitorPair_map {m n : D₁} (φ : m ⟶ n) :
    I.rightUnitorPair.map φ = ⟨φ, I.unit.map (I.tgt.map φ), by simp⟩ :=
  ComposablePair.hom_ext rfl rfl

@[simp]
theorem pairLeft_obj (X : ComposableTriple I.src I.tgt) :
    I.pairLeft.obj X =
      ⟨I.comp.obj ⟨X.fst, X.snd, X.eq₁₂⟩, X.thd, (I.tgt_comp_obj _).trans X.eq₂₃⟩ :=
  ComposablePair.ext rfl rfl

@[simp]
theorem pairLeft_map {X Y : ComposableTriple I.src I.tgt} (φ : X ⟶ Y) :
    I.pairLeft.map φ = ⟨I.comp.map ⟨φ.fst, φ.snd, φ.eq₁₂⟩, φ.thd, by simp⟩ :=
  ComposablePair.hom_ext rfl rfl

@[simp]
theorem pairRight_obj (X : ComposableTriple I.src I.tgt) :
    I.pairRight.obj X =
      ⟨X.fst, I.comp.obj ⟨X.snd, X.thd, X.eq₂₃⟩,
        X.eq₁₂.trans (I.src_comp_obj ⟨X.snd, X.thd, X.eq₂₃⟩).symm⟩ :=
  ComposablePair.ext rfl rfl

@[simp]
theorem pairRight_map {X Y : ComposableTriple I.src I.tgt} (φ : X ⟶ Y) :
    I.pairRight.map φ =
      ⟨φ.fst, I.comp.map ⟨φ.snd, φ.thd, φ.eq₂₃⟩, I.pairRight_map_eq φ⟩ :=
  ComposablePair.hom_ext rfl rfl

theorem src_leftUnitorPair_comp_obj (m : D₁) :
    I.src.obj ((I.leftUnitorPair ⋙ I.comp).obj m) = I.src.obj m := by
  simp

theorem tgt_leftUnitorPair_comp_obj (m : D₁) :
    I.tgt.obj ((I.leftUnitorPair ⋙ I.comp).obj m) = I.tgt.obj m := by
  simp

theorem src_rightUnitorPair_comp_obj (m : D₁) :
    I.src.obj ((I.rightUnitorPair ⋙ I.comp).obj m) = I.src.obj m := by
  simp

theorem tgt_rightUnitorPair_comp_obj (m : D₁) :
    I.tgt.obj ((I.rightUnitorPair ⋙ I.comp).obj m) = I.tgt.obj m := by
  simp

theorem src_pairLeft_comp_eq_pairRight_comp_obj (X : ComposableTriple I.src I.tgt) :
    I.src.obj ((I.pairLeft ⋙ I.comp).obj X) = I.src.obj ((I.pairRight ⋙ I.comp).obj X) := by
  simp

theorem tgt_pairLeft_comp_eq_pairRight_comp_obj (X : ComposableTriple I.src I.tgt) :
    I.tgt.obj ((I.pairLeft ⋙ I.comp).obj X) = I.tgt.obj ((I.pairRight ⋙ I.comp).obj X) := by
  simp

/-- The composable triple `(X.fst, unit (tgt X.fst), X.snd)` with middle unit on the target of
`X.fst`, used in stating the triangle identity. -/
@[expose, reducible]
def leftUnitTriple (X : ComposablePair I.src I.tgt) : ComposableTriple I.src I.tgt :=
  ⟨X.fst, I.unit.obj (I.tgt.obj X.fst), X.snd,
    (I.src_unit_obj _).symm, (I.tgt_unit_obj _).trans X.eq⟩

/-- The composable triple `(X.fst, unit (src X.snd), X.snd)` with middle unit on the source of
`X.snd`; the triangle identity identifies it with `leftUnitTriple X` via
`leftUnitTriple_eq_rightUnitTriple`. -/
@[expose, reducible]
def rightUnitTriple (X : ComposablePair I.src I.tgt) : ComposableTriple I.src I.tgt :=
  ⟨X.fst, I.unit.obj (I.src.obj X.snd), X.snd,
    X.eq.trans (I.src_unit_obj _).symm, I.tgt_unit_obj _⟩

/-- The two choices of middle unit give equal composable triples. -/
theorem leftUnitTriple_eq_rightUnitTriple (X : ComposablePair I.src I.tgt) :
    I.leftUnitTriple X = I.rightUnitTriple X := by
  ext <;> simp [X.eq]

end

end InternalPseudoDoubleCategoryData

/-- An internal pseudo double category on categories `D₀` and `D₁` (Shulman, Definition 2.1):
source, target, unit, and loose composition functors satisfying strict boundary equations,
together with globular unitor and associator natural isomorphisms satisfying the pentagon and
triangle identities. -/
structure InternalPseudoDoubleCategory (D₀ : Type u) [Category.{v} D₀]
    (D₁ : Type w) [Category.{x} D₁] extends
    InternalPseudoDoubleCategoryData.{u, v, w, x} D₀ D₁ where
  /-- The left unitor natural isomorphism. -/
  leftUnitor : toInternalPseudoDoubleCategoryData.leftUnitorPair ⋙ comp ≅ 𝟭 D₁
  /-- The right unitor natural isomorphism. -/
  rightUnitor : toInternalPseudoDoubleCategoryData.rightUnitorPair ⋙ comp ≅ 𝟭 D₁
  /-- The associator natural isomorphism. -/
  associator :
    toInternalPseudoDoubleCategoryData.pairLeft ⋙ comp ≅
      toInternalPseudoDoubleCategoryData.pairRight ⋙ comp
  /-- Components of `leftUnitor` project to identities under `src`. -/
  src_map_leftUnitor : ∀ m : D₁,
    src.map (leftUnitor.hom.app m) =
      eqToHom (toInternalPseudoDoubleCategoryData.src_leftUnitorPair_comp_obj m)
  /-- Components of `leftUnitor` project to identities under `tgt`. -/
  tgt_map_leftUnitor : ∀ m : D₁,
    tgt.map (leftUnitor.hom.app m) =
      eqToHom (toInternalPseudoDoubleCategoryData.tgt_leftUnitorPair_comp_obj m)
  /-- Components of `rightUnitor` project to identities under `src`. -/
  src_map_rightUnitor : ∀ m : D₁,
    src.map (rightUnitor.hom.app m) =
      eqToHom (toInternalPseudoDoubleCategoryData.src_rightUnitorPair_comp_obj m)
  /-- Components of `rightUnitor` project to identities under `tgt`. -/
  tgt_map_rightUnitor : ∀ m : D₁,
    tgt.map (rightUnitor.hom.app m) =
      eqToHom (toInternalPseudoDoubleCategoryData.tgt_rightUnitorPair_comp_obj m)
  /-- Components of `associator` project to identities under `src`. -/
  src_map_associator : ∀ X : InternalPseudoDoubleCategory.ComposableTriple src tgt,
    src.map (associator.hom.app X) =
      eqToHom (toInternalPseudoDoubleCategoryData.src_pairLeft_comp_eq_pairRight_comp_obj X)
  /-- Components of `associator` project to identities under `tgt`. -/
  tgt_map_associator : ∀ X : InternalPseudoDoubleCategory.ComposableTriple src tgt,
    tgt.map (associator.hom.app X) =
      eqToHom (toInternalPseudoDoubleCategoryData.tgt_pairLeft_comp_eq_pairRight_comp_obj X)
  /-- The pentagon identity for `associator`. -/
  pentagon : ∀ {m n p q : D₁}
    (h₁ : tgt.obj m = src.obj n) (h₂ : tgt.obj n = src.obj p) (h₃ : tgt.obj p = src.obj q),
    comp.map (⟨associator.hom.app ⟨m, n, p, h₁, h₂⟩, 𝟙 q,
        by dsimp only [toInternalPseudoDoubleCategoryData]; simp [tgt_map_associator]⟩ :
      InternalPseudoDoubleCategory.ComposablePair.Hom
        (toInternalPseudoDoubleCategoryData.pairLeft.obj
          ⟨comp.obj ⟨m, n, h₁⟩, p, q,
            (toInternalPseudoDoubleCategoryData.tgt_comp_obj ⟨m, n, h₁⟩).trans h₂, h₃⟩)
        (toInternalPseudoDoubleCategoryData.pairLeft.obj
          ⟨m, comp.obj ⟨n, p, h₂⟩, q,
            h₁.trans (toInternalPseudoDoubleCategoryData.src_comp_obj ⟨n, p, h₂⟩).symm,
            (toInternalPseudoDoubleCategoryData.tgt_comp_obj ⟨n, p, h₂⟩).trans h₃⟩)) ≫
      associator.hom.app ⟨m, comp.obj ⟨n, p, h₂⟩, q,
        h₁.trans (toInternalPseudoDoubleCategoryData.src_comp_obj ⟨n, p, h₂⟩).symm,
        (toInternalPseudoDoubleCategoryData.tgt_comp_obj ⟨n, p, h₂⟩).trans h₃⟩ ≫
      comp.map (⟨𝟙 m, associator.hom.app ⟨n, p, q, h₂, h₃⟩,
        by dsimp only [toInternalPseudoDoubleCategoryData]; simp [src_map_associator]⟩ :
      InternalPseudoDoubleCategory.ComposablePair.Hom
        (toInternalPseudoDoubleCategoryData.pairRight.obj
          ⟨m, comp.obj ⟨n, p, h₂⟩, q,
            h₁.trans (toInternalPseudoDoubleCategoryData.src_comp_obj ⟨n, p, h₂⟩).symm,
            (toInternalPseudoDoubleCategoryData.tgt_comp_obj ⟨n, p, h₂⟩).trans h₃⟩)
        (toInternalPseudoDoubleCategoryData.pairRight.obj
          ⟨m, n, comp.obj ⟨p, q, h₃⟩, h₁,
            h₂.trans (toInternalPseudoDoubleCategoryData.src_comp_obj ⟨p, q, h₃⟩).symm⟩)) =
    associator.hom.app ⟨comp.obj ⟨m, n, h₁⟩, p, q,
        (toInternalPseudoDoubleCategoryData.tgt_comp_obj ⟨m, n, h₁⟩).trans h₂, h₃⟩ ≫
      associator.hom.app ⟨m, n, comp.obj ⟨p, q, h₃⟩, h₁,
        h₂.trans (toInternalPseudoDoubleCategoryData.src_comp_obj ⟨p, q, h₃⟩).symm⟩
  /-- The triangle identity for `associator`, `leftUnitor`, and `rightUnitor`. -/
  triangle : ∀ (X : InternalPseudoDoubleCategory.ComposablePair src tgt),
    associator.hom.app (toInternalPseudoDoubleCategoryData.leftUnitTriple X) ≫
      eqToHom (congrArg (toInternalPseudoDoubleCategoryData.pairRight ⋙ comp).obj
        (toInternalPseudoDoubleCategoryData.leftUnitTriple_eq_rightUnitTriple X)) ≫
      comp.map (⟨𝟙 X.fst, leftUnitor.hom.app X.snd,
        by dsimp only [toInternalPseudoDoubleCategoryData]; simp [src_map_leftUnitor]⟩ :
      InternalPseudoDoubleCategory.ComposablePair.Hom
        (toInternalPseudoDoubleCategoryData.pairRight.obj
          (toInternalPseudoDoubleCategoryData.rightUnitTriple X)) X) =
    comp.map (⟨rightUnitor.hom.app X.fst, 𝟙 X.snd,
        by dsimp only [toInternalPseudoDoubleCategoryData]; simp [tgt_map_rightUnitor]⟩ :
      InternalPseudoDoubleCategory.ComposablePair.Hom
        (toInternalPseudoDoubleCategoryData.pairLeft.obj
          (toInternalPseudoDoubleCategoryData.leftUnitTriple X)) X)

namespace InternalPseudoDoubleCategory

section API

variable {D₀ : Type u} [Category.{v} D₀] {D₁ : Type w} [Category.{x} D₁]
variable (I : _root_.TauCeti.InternalPseudoDoubleCategory.{u, v, w, x} D₀ D₁)

/-- The inverse leftUnitor component projects under `src` to equality transport. -/
theorem src_map_leftUnitor_inv (m : D₁) :
    I.src.map (I.leftUnitor.inv.app m) =
      eqToHom (I.src_leftUnitorPair_comp_obj m).symm :=
  Iso.inv_ext (f := I.src.mapIso (I.leftUnitor.app m))
    (by simp [I.src_map_leftUnitor])

/-- The inverse leftUnitor component projects under `tgt` to equality transport. -/
theorem tgt_map_leftUnitor_inv (m : D₁) :
    I.tgt.map (I.leftUnitor.inv.app m) =
      eqToHom (I.tgt_leftUnitorPair_comp_obj m).symm :=
  Iso.inv_ext (f := I.tgt.mapIso (I.leftUnitor.app m))
    (by simp [I.tgt_map_leftUnitor])

/-- The inverse rightUnitor component projects under `src` to equality transport. -/
theorem src_map_rightUnitor_inv (m : D₁) :
    I.src.map (I.rightUnitor.inv.app m) =
      eqToHom (I.src_rightUnitorPair_comp_obj m).symm :=
  Iso.inv_ext (f := I.src.mapIso (I.rightUnitor.app m))
    (by simp [I.src_map_rightUnitor])

/-- The inverse rightUnitor component projects under `tgt` to equality transport. -/
theorem tgt_map_rightUnitor_inv (m : D₁) :
    I.tgt.map (I.rightUnitor.inv.app m) =
      eqToHom (I.tgt_rightUnitorPair_comp_obj m).symm :=
  Iso.inv_ext (f := I.tgt.mapIso (I.rightUnitor.app m))
    (by simp [I.tgt_map_rightUnitor])

/-- The inverse associator component projects under `src` to equality transport. -/
theorem src_map_associator_inv (X : ComposableTriple I.src I.tgt) :
    I.src.map (I.associator.inv.app X) =
      eqToHom (I.src_pairLeft_comp_eq_pairRight_comp_obj X).symm :=
  Iso.inv_ext (f := I.src.mapIso (I.associator.app X))
    (by simp [I.src_map_associator])

/-- The inverse associator component projects under `tgt` to equality transport. -/
theorem tgt_map_associator_inv (X : ComposableTriple I.src I.tgt) :
    I.tgt.map (I.associator.inv.app X) =
      eqToHom (I.tgt_pairLeft_comp_eq_pairRight_comp_obj X).symm :=
  Iso.inv_ext (f := I.tgt.mapIso (I.associator.app X))
    (by simp [I.tgt_map_associator])

theorem isHomLift_src_leftUnitor_hom (m : D₁) :
    I.src.IsHomLift (𝟙 (I.src.obj m)) (I.leftUnitor.hom.app m) :=
  IsHomLift.of_fac' _ _ _ (I.src_leftUnitorPair_comp_obj m) rfl
    (by simp [I.src_map_leftUnitor])

theorem isHomLift_tgt_leftUnitor_hom (m : D₁) :
    I.tgt.IsHomLift (𝟙 (I.tgt.obj m)) (I.leftUnitor.hom.app m) :=
  IsHomLift.of_fac' _ _ _ (I.tgt_leftUnitorPair_comp_obj m) rfl
    (by simp [I.tgt_map_leftUnitor])

theorem isHomLift_src_leftUnitor_inv (m : D₁) :
    I.src.IsHomLift (𝟙 (I.src.obj m)) (I.leftUnitor.inv.app m) := by
  have : I.src.IsHomLift (𝟙 (I.src.obj m)) (I.leftUnitor.app m).hom :=
    I.isHomLift_src_leftUnitor_hom m
  exact IsHomLift.lift_id_inv I.src (I.src.obj m) (I.leftUnitor.app m)

theorem isHomLift_tgt_leftUnitor_inv (m : D₁) :
    I.tgt.IsHomLift (𝟙 (I.tgt.obj m)) (I.leftUnitor.inv.app m) := by
  have : I.tgt.IsHomLift (𝟙 (I.tgt.obj m)) (I.leftUnitor.app m).hom :=
    I.isHomLift_tgt_leftUnitor_hom m
  exact IsHomLift.lift_id_inv I.tgt (I.tgt.obj m) (I.leftUnitor.app m)

theorem isHomLift_src_rightUnitor_hom (m : D₁) :
    I.src.IsHomLift (𝟙 (I.src.obj m)) (I.rightUnitor.hom.app m) :=
  IsHomLift.of_fac' _ _ _ (I.src_rightUnitorPair_comp_obj m) rfl
    (by simp [I.src_map_rightUnitor])

theorem isHomLift_tgt_rightUnitor_hom (m : D₁) :
    I.tgt.IsHomLift (𝟙 (I.tgt.obj m)) (I.rightUnitor.hom.app m) :=
  IsHomLift.of_fac' _ _ _ (I.tgt_rightUnitorPair_comp_obj m) rfl
    (by simp [I.tgt_map_rightUnitor])

theorem isHomLift_src_rightUnitor_inv (m : D₁) :
    I.src.IsHomLift (𝟙 (I.src.obj m)) (I.rightUnitor.inv.app m) := by
  have : I.src.IsHomLift (𝟙 (I.src.obj m)) (I.rightUnitor.app m).hom :=
    I.isHomLift_src_rightUnitor_hom m
  exact IsHomLift.lift_id_inv I.src (I.src.obj m) (I.rightUnitor.app m)

theorem isHomLift_tgt_rightUnitor_inv (m : D₁) :
    I.tgt.IsHomLift (𝟙 (I.tgt.obj m)) (I.rightUnitor.inv.app m) := by
  have : I.tgt.IsHomLift (𝟙 (I.tgt.obj m)) (I.rightUnitor.app m).hom :=
    I.isHomLift_tgt_rightUnitor_hom m
  exact IsHomLift.lift_id_inv I.tgt (I.tgt.obj m) (I.rightUnitor.app m)

theorem isHomLift_src_associator_hom (X : ComposableTriple I.src I.tgt) :
    I.src.IsHomLift (𝟙 (I.src.obj X.fst)) (I.associator.hom.app X) :=
  IsHomLift.of_fac' _ _ _ (by simp) (by simp)
    (by simp [I.src_map_associator])

theorem isHomLift_tgt_associator_hom (X : ComposableTriple I.src I.tgt) :
    I.tgt.IsHomLift (𝟙 (I.tgt.obj X.thd)) (I.associator.hom.app X) :=
  IsHomLift.of_fac' _ _ _ (by simp) (by simp)
    (by simp [I.tgt_map_associator])

theorem isHomLift_src_associator_inv (X : ComposableTriple I.src I.tgt) :
    I.src.IsHomLift (𝟙 (I.src.obj X.fst)) (I.associator.inv.app X) := by
  have : I.src.IsHomLift (𝟙 (I.src.obj X.fst)) (I.associator.app X).hom :=
    I.isHomLift_src_associator_hom X
  exact IsHomLift.lift_id_inv I.src (I.src.obj X.fst) (I.associator.app X)

theorem isHomLift_tgt_associator_inv (X : ComposableTriple I.src I.tgt) :
    I.tgt.IsHomLift (𝟙 (I.tgt.obj X.thd)) (I.associator.inv.app X) := by
  have : I.tgt.IsHomLift (𝟙 (I.tgt.obj X.thd)) (I.associator.app X).hom :=
    I.isHomLift_tgt_associator_hom X
  exact IsHomLift.lift_id_inv I.tgt (I.tgt.obj X.thd) (I.associator.app X)

end API

end InternalPseudoDoubleCategory

end TauCeti
