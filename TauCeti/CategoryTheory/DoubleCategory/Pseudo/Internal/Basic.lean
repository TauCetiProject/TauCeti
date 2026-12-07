/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.LooseArrow

/-!
# Internal pseudo double categories and the round-trip comparison

A pseudo double category can equivalently be presented internally to `Cat` as two categories `D₀`
and `D₁`, source and target functors `src, tgt : D₁ ⥤ D₀`, a unit functor `unit : D₀ ⥤ D₁`
satisfying `unit ⋙ src = 𝟭 D₀` and `unit ⋙ tgt = 𝟭 D₀`, a composition functor
`comp : ComposablePair src tgt ⥤ D₁` satisfying `comp ⋙ src = fst ⋙ src` and
`comp ⋙ tgt = snd ⋙ tgt`, and coherent globular natural isomorphisms for the unitors and
associator.

## Main declarations

* `TauCeti.InternalPseudoDoubleCategory`: the internal presentation of a pseudo double category
  with categories `D₀` and `D₁`, together with its composable-pair and composable-triple
  categories `InternalPseudoDoubleCategory.ComposablePair` and
  `InternalPseudoDoubleCategory.ComposableTriple`.
* `TauCeti.PseudoDoubleCategory.ofInternal`: the `PseudoDoubleCategory` structure on `D₀` induced
  by an `InternalPseudoDoubleCategory D₀ D₁`.
* `TauCeti.InternalPseudoDoubleCategory.looseArrowToInternal`,
  `TauCeti.InternalPseudoDoubleCategory.internalToLooseArrow`, and
  `TauCeti.InternalPseudoDoubleCategory.looseArrowEquivalence`: the mutually inverse functors
  between `LooseArrow D₀` (for `ofInternal I`) and `D₁`, commuting strictly with `src`, `tgt`,
  and `srcTgt`.
The inverse construction `TauCeti.PseudoDoubleCategory.toInternal` is provided in
`TauCeti.CategoryTheory.DoubleCategory.Pseudo.Internal.ToInternal`.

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

/-! ### Composable pairs and triples for internal pseudo double categories -/

namespace InternalPseudoDoubleCategory

section PairsAndTriples

variable {D₀ : Type u} {D₁ : Type w} [Category.{v} D₀] [Category.{x} D₁]
  (src tgt : D₁ ⥤ D₀)

/-- A composable pair of objects in `D₁`: `fst` and `snd` with `tgt.obj fst = src.obj snd`. -/
@[ext]
structure ComposablePair where
  /-- The first arrow. -/
  fst : D₁
  /-- The second arrow. -/
  snd : D₁
  /-- Matching midpoint condition `tgt.obj fst = src.obj snd`. -/
  eq : tgt.obj fst = src.obj snd

variable {src tgt}

/-- A morphism of composable pairs in `D₁`, commuting with the midpoint equality. -/
@[ext]
structure ComposablePair.Hom (X Y : ComposablePair src tgt) where
  /-- The first morphism. -/
  fst : X.fst ⟶ Y.fst
  /-- The second morphism. -/
  snd : X.snd ⟶ Y.snd
  /-- Compatibility at the shared endpoint. -/
  compat : tgt.map fst ≫ eqToHom Y.eq = eqToHom X.eq ≫ src.map snd

instance ComposablePair.category : Category.{x} (ComposablePair src tgt) where
  Hom X Y := ComposablePair.Hom X Y
  id X := ⟨𝟙 X.fst, 𝟙 X.snd, by simp⟩
  comp φ ψ := ⟨φ.fst ≫ ψ.fst, φ.snd ≫ ψ.snd, by
    simp only [Functor.map_comp, Category.assoc, ψ.compat]
    simp [← Category.assoc, φ.compat]⟩
  id_comp φ := ComposablePair.Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id φ := ComposablePair.Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc φ ψ χ := ComposablePair.Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

@[simp]
theorem ComposablePair.id_fst (X : ComposablePair src tgt) : (𝟙 X : X ⟶ X).fst = 𝟙 X.fst := (rfl)

@[simp]
theorem ComposablePair.id_snd (X : ComposablePair src tgt) : (𝟙 X : X ⟶ X).snd = 𝟙 X.snd := (rfl)

@[simp]
theorem ComposablePair.comp_fst {X Y Z : ComposablePair src tgt} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (φ ≫ ψ).fst = φ.fst ≫ ψ.fst := (rfl)

@[simp]
theorem ComposablePair.comp_snd {X Y Z : ComposablePair src tgt} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (φ ≫ ψ).snd = φ.snd ≫ ψ.snd := (rfl)

variable (src tgt)

/-- First projection from composable pairs in `D₁` to `D₁`. -/
@[expose]
def ComposablePair.fstFunctor : ComposablePair src tgt ⥤ D₁ where
  obj X := X.fst
  map φ := φ.fst

/-- Second projection from composable pairs in `D₁` to `D₁`. -/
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

/-- A composable triple of objects in `D₁`. -/
@[ext]
structure ComposableTriple where
  /-- The first arrow. -/
  fst : D₁
  /-- The second arrow. -/
  snd : D₁
  /-- The third arrow. -/
  thd : D₁
  /-- Matching midpoint between `fst` and `snd`. -/
  eq₁₂ : tgt.obj fst = src.obj snd
  /-- Matching midpoint between `snd` and `thd`. -/
  eq₂₃ : tgt.obj snd = src.obj thd

variable {src tgt}

/-- A morphism of composable triples in `D₁`. -/
@[ext]
structure ComposableTriple.Hom (X Y : ComposableTriple src tgt) where
  /-- The first morphism. -/
  fst : X.fst ⟶ Y.fst
  /-- The second morphism. -/
  snd : X.snd ⟶ Y.snd
  /-- The third morphism. -/
  thd : X.thd ⟶ Y.thd
  /-- Compatibility between `fst` and `snd`. -/
  compat₁₂ : tgt.map fst ≫ eqToHom Y.eq₁₂ = eqToHom X.eq₁₂ ≫ src.map snd
  /-- Compatibility between `snd` and `thd`. -/
  compat₂₃ : tgt.map snd ≫ eqToHom Y.eq₂₃ = eqToHom X.eq₂₃ ≫ src.map thd

instance ComposableTriple.category : Category.{x} (ComposableTriple src tgt) where
  Hom X Y := ComposableTriple.Hom X Y
  id X := ⟨𝟙 X.fst, 𝟙 X.snd, 𝟙 X.thd, by simp, by simp⟩
  comp φ ψ := ⟨φ.fst ≫ ψ.fst, φ.snd ≫ ψ.snd, φ.thd ≫ ψ.thd,
    by
      simp only [Functor.map_comp, Category.assoc, ψ.compat₁₂]
      simp [← Category.assoc, φ.compat₁₂],
    by
      simp only [Functor.map_comp, Category.assoc, ψ.compat₂₃]
      simp [← Category.assoc, φ.compat₂₃]⟩
  id_comp φ :=
    ComposableTriple.Hom.ext (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
  comp_id φ :=
    ComposableTriple.Hom.ext (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
  assoc φ ψ χ :=
    ComposableTriple.Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _) (Category.assoc _ _ _)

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

end PairsAndTriples

section PairFunctors

variable {D₀ : Type u} {D₁ : Type w} [Category.{v} D₀] [Category.{x} D₁]
  (src tgt : D₁ ⥤ D₀)

/-- The functor `m ↦ (unit (src m), m)` into `ComposablePair src tgt`. -/
@[expose]
def leftUnitorPair (unit : D₀ ⥤ D₁) (unit_tgt : unit ⋙ tgt = 𝟭 D₀) :
    D₁ ⥤ ComposablePair src tgt where
  obj m := ⟨unit.obj (src.obj m), m, Functor.congr_obj unit_tgt (src.obj m)⟩
  map φ := ⟨unit.map (src.map φ), φ, by
    rw [← Functor.comp_map, Functor.congr_hom unit_tgt (src.map φ)]
    simp⟩
  map_id m := ComposablePair.Hom.ext (by simp) rfl
  map_comp φ ψ := ComposablePair.Hom.ext (by simp) rfl

/-- The functor `m ↦ (m, unit (tgt m))` into `ComposablePair src tgt`. -/
@[expose]
def rightUnitorPair (unit : D₀ ⥤ D₁) (unit_src : unit ⋙ src = 𝟭 D₀) :
    D₁ ⥤ ComposablePair src tgt where
  obj m := ⟨m, unit.obj (tgt.obj m), (Functor.congr_obj unit_src (tgt.obj m)).symm⟩
  map φ := ⟨φ, unit.map (tgt.map φ), by
    rw [← Functor.comp_map, Functor.congr_hom unit_src (tgt.map φ)]
    simp⟩
  map_id m := ComposablePair.Hom.ext rfl (by simp)
  map_comp φ ψ := ComposablePair.Hom.ext rfl (by simp)

/-- Strictly extracting the target of a composable-pair composite from `comp_tgt`. -/
theorem ComposablePair.comp_tgt_obj (comp : ComposablePair src tgt ⥤ D₁)
    (comp_tgt : comp ⋙ tgt = ComposablePair.sndFunctor src tgt ⋙ tgt)
    (X : ComposablePair src tgt) :
    tgt.obj (comp.obj X) = tgt.obj X.snd := by
  simpa using Functor.congr_obj comp_tgt X

/-- Strictly extracting the source of a composable-pair composite from `comp_src`. -/
theorem ComposablePair.comp_src_obj (comp : ComposablePair src tgt ⥤ D₁)
    (comp_src : comp ⋙ src = ComposablePair.fstFunctor src tgt ⋙ src)
    (X : ComposablePair src tgt) :
    src.obj (comp.obj X) = src.obj X.fst := by
  simpa using Functor.congr_obj comp_src X

/-- Strictly extracting the target of a composable-pair composite morphism from `comp_tgt`. -/
theorem ComposablePair.comp_tgt_map (comp : ComposablePair src tgt ⥤ D₁)
    (comp_tgt : comp ⋙ tgt = ComposablePair.sndFunctor src tgt ⋙ tgt)
    {X Y : ComposablePair src tgt} (φ : X ⟶ Y) :
    tgt.map (comp.map φ) = eqToHom (ComposablePair.comp_tgt_obj src tgt comp comp_tgt X) ≫
      tgt.map φ.snd ≫ eqToHom (ComposablePair.comp_tgt_obj src tgt comp comp_tgt Y).symm :=
  Functor.congr_hom comp_tgt φ

/-- Strictly extracting the source of a composable-pair composite morphism from `comp_src`. -/
theorem ComposablePair.comp_src_map (comp : ComposablePair src tgt ⥤ D₁)
    (comp_src : comp ⋙ src = ComposablePair.fstFunctor src tgt ⋙ src)
    {X Y : ComposablePair src tgt} (φ : X ⟶ Y) :
    src.map (comp.map φ) = eqToHom (ComposablePair.comp_src_obj src tgt comp comp_src X) ≫
      src.map φ.fst ≫ eqToHom (ComposablePair.comp_src_obj src tgt comp comp_src Y).symm :=
  Functor.congr_hom comp_src φ

/-- The functor `(m, n, p) ↦ (m ⊙ n, p)` into `ComposablePair src tgt`. -/
@[expose]
def pairLeft (comp : ComposablePair src tgt ⥤ D₁)
    (comp_tgt : comp ⋙ tgt = ComposablePair.sndFunctor src tgt ⋙ tgt) :
    ComposableTriple src tgt ⥤ ComposablePair src tgt where
  obj X := ⟨comp.obj ⟨X.fst, X.snd, X.eq₁₂⟩, X.thd,
    (ComposablePair.comp_tgt_obj src tgt comp comp_tgt ⟨X.fst, X.snd, X.eq₁₂⟩).trans X.eq₂₃⟩
  map {X Y} φ := ⟨comp.map ⟨φ.fst, φ.snd, φ.compat₁₂⟩, φ.thd, by
    have hc := ComposablePair.comp_tgt_map src tgt comp comp_tgt
      (⟨φ.fst, φ.snd, φ.compat₁₂⟩ :
        (⟨X.fst, X.snd, X.eq₁₂⟩ : ComposablePair src tgt) ⟶ ⟨Y.fst, Y.snd, Y.eq₁₂⟩)
    rw [hc, Category.assoc, Category.assoc, eqToHom_trans, φ.compat₂₃, ← Category.assoc,
      eqToHom_trans]⟩
  map_id X := ComposablePair.Hom.ext
    (by dsimp; exact comp.map_id ⟨X.fst, X.snd, X.eq₁₂⟩) rfl
  map_comp {X Y Z} φ ψ := ComposablePair.Hom.ext (by
    dsimp
    exact comp.map_comp
      (⟨φ.fst, φ.snd, φ.compat₁₂⟩ :
        (⟨X.fst, X.snd, X.eq₁₂⟩ : ComposablePair src tgt) ⟶ ⟨Y.fst, Y.snd, Y.eq₁₂⟩)
      (⟨ψ.fst, ψ.snd, ψ.compat₁₂⟩ :
        (⟨Y.fst, Y.snd, Y.eq₁₂⟩ : ComposablePair src tgt) ⟶ ⟨Z.fst, Z.snd, Z.eq₁₂⟩)) rfl

/-- The functor `(m, n, p) ↦ (m, n ⊙ p)` into `ComposablePair src tgt`. -/
@[expose]
def pairRight (comp : ComposablePair src tgt ⥤ D₁)
    (comp_src : comp ⋙ src = ComposablePair.fstFunctor src tgt ⋙ src) :
    ComposableTriple src tgt ⥤ ComposablePair src tgt where
  obj X := ⟨X.fst, comp.obj ⟨X.snd, X.thd, X.eq₂₃⟩,
    X.eq₁₂.trans
      (ComposablePair.comp_src_obj src tgt comp comp_src ⟨X.snd, X.thd, X.eq₂₃⟩).symm⟩
  map {X Y} φ := ⟨φ.fst, comp.map ⟨φ.snd, φ.thd, φ.compat₂₃⟩, by
    have hc := ComposablePair.comp_src_map src tgt comp comp_src
      (⟨φ.snd, φ.thd, φ.compat₂₃⟩ :
        (⟨X.snd, X.thd, X.eq₂₃⟩ : ComposablePair src tgt) ⟶ ⟨Y.snd, Y.thd, Y.eq₂₃⟩)
    rw [hc, ← Category.assoc, ← Category.assoc, eqToHom_trans]
    dsimp only
    rw [← φ.compat₁₂, Category.assoc, eqToHom_trans]⟩
  map_id X := ComposablePair.Hom.ext rfl
    (by dsimp; exact comp.map_id ⟨X.snd, X.thd, X.eq₂₃⟩)
  map_comp {X Y Z} φ ψ := ComposablePair.Hom.ext rfl (by
    dsimp
    exact comp.map_comp
      (⟨φ.snd, φ.thd, φ.compat₂₃⟩ :
        (⟨X.snd, X.thd, X.eq₂₃⟩ : ComposablePair src tgt) ⟶ ⟨Y.snd, Y.thd, Y.eq₂₃⟩)
      (⟨ψ.snd, ψ.thd, ψ.compat₂₃⟩ :
        (⟨Y.snd, Y.thd, Y.eq₂₃⟩ : ComposablePair src tgt) ⟶ ⟨Z.snd, Z.thd, Z.eq₂₃⟩))

end PairFunctors

end InternalPseudoDoubleCategory

/-! ### Internal pseudo double categories -/

open InternalPseudoDoubleCategory

/-- An internal pseudo double category on categories `D₀` and `D₁`, following Shulman [Sh,
Definition 2.1]. -/
structure InternalPseudoDoubleCategory (D₀ : Type u) (D₁ : Type w)
    [Category.{v} D₀] [Category.{x} D₁] where
  /-- The source functor `D₁ ⥤ D₀`. -/
  src : D₁ ⥤ D₀
  /-- The target functor `D₁ ⥤ D₀`. -/
  tgt : D₁ ⥤ D₀
  /-- The loose-unit functor `D₀ ⥤ D₁`. -/
  unit : D₀ ⥤ D₁
  /-- The loose composition functor `ComposablePair src tgt ⥤ D₁`. -/
  comp : ComposablePair src tgt ⥤ D₁
  /-- Strict source equation for `unit`. -/
  unit_src : unit ⋙ src = 𝟭 D₀
  /-- Strict target equation for `unit`. -/
  unit_tgt : unit ⋙ tgt = 𝟭 D₀
  /-- Strict source equation for `comp`. -/
  comp_src : comp ⋙ src = ComposablePair.fstFunctor src tgt ⋙ src
  /-- Strict target equation for `comp`. -/
  comp_tgt : comp ⋙ tgt = ComposablePair.sndFunctor src tgt ⋙ tgt
  /-- The left unitor natural isomorphism. -/
  leftUnitor : leftUnitorPair src tgt unit unit_tgt ⋙ comp ≅ 𝟭 D₁
  /-- The right unitor natural isomorphism. -/
  rightUnitor : rightUnitorPair src tgt unit unit_src ⋙ comp ≅ 𝟭 D₁
  /-- The associator natural isomorphism. -/
  associator : pairLeft src tgt comp comp_tgt ⋙ comp ≅ pairRight src tgt comp comp_src ⋙ comp
  /-- Components of `leftUnitor` lift identities under `src`. -/
  leftUnitor_src : ∀ m : D₁, src.IsHomLift (𝟙 (src.obj m)) (leftUnitor.hom.app m)
  /-- Components of `leftUnitor` lift identities under `tgt`. -/
  leftUnitor_tgt : ∀ m : D₁, tgt.IsHomLift (𝟙 (tgt.obj m)) (leftUnitor.hom.app m)
  /-- Components of `rightUnitor` lift identities under `src`. -/
  rightUnitor_src : ∀ m : D₁, src.IsHomLift (𝟙 (src.obj m)) (rightUnitor.hom.app m)
  /-- Components of `rightUnitor` lift identities under `tgt`. -/
  rightUnitor_tgt : ∀ m : D₁, tgt.IsHomLift (𝟙 (tgt.obj m)) (rightUnitor.hom.app m)
  /-- Components of `associator` lift identities under `src`. -/
  associator_src :
    ∀ X : ComposableTriple src tgt, src.IsHomLift (𝟙 (src.obj X.fst)) (associator.hom.app X)
  /-- Components of `associator` lift identities under `tgt`. -/
  associator_tgt :
    ∀ X : ComposableTriple src tgt, tgt.IsHomLift (𝟙 (tgt.obj X.thd)) (associator.hom.app X)
  /-- The pentagon coherence axiom. -/
  pentagon : ∀ {m n p q : D₁} (h₁ : tgt.obj m = src.obj n) (h₂ : tgt.obj n = src.obj p)
      (h₃ : tgt.obj p = src.obj q),
    comp.map
        (⟨associator.hom.app ⟨m, n, p, h₁, h₂⟩, 𝟙 q, by
          have hl := associator_tgt ⟨m, n, p, h₁, h₂⟩
          rw [@CategoryTheory.IsHomLift.fac' _ _ _ _ tgt _ _ _ _ _ _ hl]
          simp⟩ :
          (⟨(pairLeft src tgt comp comp_tgt ⋙ comp).obj ⟨m, n, p, h₁, h₂⟩, q, by
              simpa [pairLeft] using
                (ComposablePair.comp_tgt_obj src tgt comp comp_tgt
                  ⟨comp.obj ⟨m, n, h₁⟩, p,
                    (ComposablePair.comp_tgt_obj src tgt comp comp_tgt ⟨m, n, h₁⟩).trans h₂⟩).trans
                  h₃⟩ :
              ComposablePair src tgt) ⟶
            ⟨(pairRight src tgt comp comp_src ⋙ comp).obj ⟨m, n, p, h₁, h₂⟩, q, by
              simpa [pairRight] using
                (ComposablePair.comp_tgt_obj src tgt comp comp_tgt ⟨m, comp.obj ⟨n, p, h₂⟩,
                  h₁.trans (ComposablePair.comp_src_obj src tgt comp comp_src
                    ⟨n, p, h₂⟩).symm⟩).trans
                  ((ComposablePair.comp_tgt_obj src tgt comp comp_tgt ⟨n, p, h₂⟩).trans h₃)⟩) ≫
      associator.hom.app ⟨m, comp.obj ⟨n, p, h₂⟩, q,
        h₁.trans (ComposablePair.comp_src_obj src tgt comp comp_src ⟨n, p, h₂⟩).symm,
        (ComposablePair.comp_tgt_obj src tgt comp comp_tgt ⟨n, p, h₂⟩).trans h₃⟩ ≫
      comp.map
        (⟨𝟙 m, associator.hom.app ⟨n, p, q, h₂, h₃⟩, by
          have hl := associator_src ⟨n, p, q, h₂, h₃⟩
          rw [@CategoryTheory.IsHomLift.fac' _ _ _ _ src _ _ _ _ _ _ hl]
          simp⟩ :
          (⟨m, (pairLeft src tgt comp comp_tgt ⋙ comp).obj ⟨n, p, q, h₂, h₃⟩, by
              simpa [pairLeft] using
                h₁.trans (ComposablePair.comp_src_obj src tgt comp comp_src
                  ⟨n, p, h₂⟩).symm |>.trans
                  (ComposablePair.comp_src_obj src tgt comp comp_src
                    ⟨comp.obj ⟨n, p, h₂⟩, q,
                      (ComposablePair.comp_tgt_obj src tgt comp comp_tgt
                        ⟨n, p, h₂⟩).trans h₃⟩).symm⟩ : ComposablePair src tgt) ⟶
            ⟨m, (pairRight src tgt comp comp_src ⋙ comp).obj ⟨n, p, q, h₂, h₃⟩, by
              simpa [pairRight] using
                h₁.trans (ComposablePair.comp_src_obj src tgt comp comp_src
                  ⟨n, comp.obj ⟨p, q, h₃⟩,
                    h₂.trans (ComposablePair.comp_src_obj src tgt comp comp_src
                      ⟨p, q, h₃⟩).symm⟩).symm⟩) =
      associator.hom.app ⟨comp.obj ⟨m, n, h₁⟩, p, q,
        (ComposablePair.comp_tgt_obj src tgt comp comp_tgt ⟨m, n, h₁⟩).trans h₂, h₃⟩ ≫
      associator.hom.app ⟨m, n, comp.obj ⟨p, q, h₃⟩, h₁,
        h₂.trans (ComposablePair.comp_src_obj src tgt comp comp_src ⟨p, q, h₃⟩).symm⟩
  /-- The triangle coherence axiom. -/
  triangle : ∀ {m n : D₁} (h : tgt.obj m = src.obj n),
    associator.hom.app ⟨m, unit.obj (tgt.obj m), n,
        (Functor.congr_obj unit_src (tgt.obj m)).symm,
        (Functor.congr_obj unit_tgt (tgt.obj m)).trans h⟩ ≫
      comp.map
        (⟨𝟙 m,
          eqToHom (congrArg comp.obj (ComposablePair.ext (congrArg unit.obj h) rfl) :
            comp.obj ⟨unit.obj (tgt.obj m), n,
              (Functor.congr_obj unit_tgt (tgt.obj m)).trans h⟩ =
            (leftUnitorPair src tgt unit unit_tgt ⋙ comp).obj n) ≫
            leftUnitor.hom.app n,
          by
            have hl := leftUnitor_src n
            rw [Functor.map_comp, @CategoryTheory.IsHomLift.fac' _ _ _ _ src _ _ _ _ _ _ hl]
            simp [eqToHom_map]⟩ :
          (⟨m, comp.obj ⟨unit.obj (tgt.obj m), n,
              (Functor.congr_obj unit_tgt (tgt.obj m)).trans h⟩,
              (Functor.congr_obj unit_src (tgt.obj m)).symm.trans
                (ComposablePair.comp_src_obj src tgt comp comp_src
                  ⟨unit.obj (tgt.obj m), n,
                    (Functor.congr_obj unit_tgt (tgt.obj m)).trans h⟩).symm⟩ :
              ComposablePair src tgt) ⟶ ⟨m, n, h⟩) =
      comp.map
        (⟨rightUnitor.hom.app m, 𝟙 n, by
          have hl := rightUnitor_tgt m
          rw [@CategoryTheory.IsHomLift.fac' _ _ _ _ tgt _ _ _ _ _ _ hl]
          simp⟩ :
          (⟨(rightUnitorPair src tgt unit unit_src ⋙ comp).obj m, n, by
              simpa [rightUnitorPair] using
                (ComposablePair.comp_tgt_obj src tgt comp comp_tgt
                  ⟨m, unit.obj (tgt.obj m), (Functor.congr_obj unit_src (tgt.obj m)).symm⟩).trans
                  ((Functor.congr_obj unit_tgt (tgt.obj m)).trans h)⟩ :
              ComposablePair src tgt) ⟶ ⟨m, n, h⟩)

namespace InternalPseudoDoubleCategory

variable {D₀ : Type u} {D₁ : Type w} [Category.{v} D₀] [Category.{x} D₁]

/-- The source–target functor `D₁ ⥤ D₀ × D₀` of an internal pseudo double category. -/
@[expose]
def srcTgt (I : InternalPseudoDoubleCategory.{u, v, w, x} D₀ D₁) : D₁ ⥤ D₀ × D₀ :=
  Functor.prod' I.src I.tgt

@[simp]
theorem srcTgt_obj (I : InternalPseudoDoubleCategory.{u, v, w, x} D₀ D₁) (m : D₁) :
    I.srcTgt.obj m = (I.src.obj m, I.tgt.obj m) := (rfl)

@[simp]
theorem srcTgt_map (I : InternalPseudoDoubleCategory.{u, v, w, x} D₀ D₁) {m n : D₁} (φ : m ⟶ n) :
    I.srcTgt.map φ = CategoryTheory.Prod.mkHom (I.src.map φ) (I.tgt.map φ) := (rfl)

end InternalPseudoDoubleCategory

/-! ### Constructing a `PseudoDoubleCategory` from internal data -/

section OfInternal

open CategoryTheory.IsHomLift

variable {D₀ : Type u} {D₁ : Type w} [Category.{v} D₀] [Category.{x} D₁]

/-- The unit functor maps every object morphism `f` to a simultaneous lift for `I.src` and
`I.tgt`. -/
theorem InternalPseudoDoubleCategory.isHomLift_unit_map
    (I : InternalPseudoDoubleCategory.{u, v, w, x} D₀ D₁) {a c : D₀} (f : a ⟶ c) :
    I.src.IsHomLift f (I.unit.map f) ∧ I.tgt.IsHomLift f (I.unit.map f) := by
  refine ⟨of_fac' I.src f (I.unit.map f)
      (Functor.congr_obj I.unit_src a) (Functor.congr_obj I.unit_src c) ?_,
      of_fac' I.tgt f (I.unit.map f)
      (Functor.congr_obj I.unit_tgt a) (Functor.congr_obj I.unit_tgt c) ?_⟩
  · simpa [← Functor.comp_map] using Functor.congr_hom I.unit_src f
  · simpa [← Functor.comp_map] using Functor.congr_hom I.unit_tgt f

/-- The horizontal composition functor maps compatible lifts `φ` to a lift of `(f, h)`. -/
theorem InternalPseudoDoubleCategory.isHomLift_comp_map
    (I : InternalPseudoDoubleCategory.{u, v, w, x} D₀ D₁)
    {X Y : ComposablePair I.src I.tgt} (φ : X ⟶ Y)
    {R S T U : D₀} {f : R ⟶ S} {h : T ⟶ U}
    (hf : I.src.IsHomLift f φ.fst) (hh : I.tgt.IsHomLift h φ.snd) :
    I.src.IsHomLift f (I.comp.map φ) ∧ I.tgt.IsHomLift h (I.comp.map φ) := by
  have hf_dom := domain_eq I.src f φ.fst
  have hf_cod := codomain_eq I.src f φ.fst
  have hh_dom := domain_eq I.tgt h φ.snd
  have hh_cod := codomain_eq I.tgt h φ.snd
  subst hf_dom hf_cod hh_dom hh_cod
  refine ⟨of_fac' I.src f (I.comp.map φ)
      (ComposablePair.comp_src_obj I.src I.tgt I.comp I.comp_src X)
      (ComposablePair.comp_src_obj I.src I.tgt I.comp I.comp_src Y) ?_,
      of_fac' I.tgt h (I.comp.map φ)
      (ComposablePair.comp_tgt_obj I.src I.tgt I.comp I.comp_tgt X)
      (ComposablePair.comp_tgt_obj I.src I.tgt I.comp I.comp_tgt Y) ?_⟩
  · have := hf
    rw [eq_of_isHomLift I.src f φ.fst]
    exact ComposablePair.comp_src_map I.src I.tgt I.comp I.comp_src φ
  · have := hh
    rw [eq_of_isHomLift I.tgt h φ.snd]
    exact ComposablePair.comp_tgt_map I.src I.tgt I.comp I.comp_tgt φ

private theorem isHomLift_eqToHom_comp_id (F : D₁ ⥤ D₀) {x : D₀} {m₁ m₂ n : D₁}
    (hsrc : F.obj m₁ = x) (hdst : F.obj n = x)
    (hp : m₁ = m₂) {u : m₂ ⟶ n} (hu : F.IsHomLift (𝟙 (F.obj n)) u) :
    F.IsHomLift (𝟙 x) (eqToHom hp ≫ u) := by
  subst hdst
  refine of_fac' F (𝟙 (F.obj n)) _ hsrc rfl ?_
  rw [Functor.map_comp, @fac' _ _ _ _ F _ _ _ _ _ _ hu]
  simp [eqToHom_map]

private theorem isHomLift_inv_comp_eqToHom_id (F : D₁ ⥤ D₀) {x : D₀} {m n₁ n₂ : D₁}
    (hsrc : F.obj m = x) (hdst : F.obj n₂ = x)
    (e : n₁ ≅ m) (hp : n₁ = n₂) (hu : F.IsHomLift (𝟙 (F.obj m)) e.hom) :
    F.IsHomLift (𝟙 x) (e.inv ≫ eqToHom hp) := by
  subst hsrc
  have hinv : F.IsHomLift (𝟙 (F.obj m)) e.inv :=
    @IsHomLift.lift_id_inv _ _ _ _ F (F.obj m) _ _ e hu
  refine of_fac' F (𝟙 (F.obj m)) _ rfl hdst ?_
  rw [Functor.map_comp, @fac' _ _ _ _ F _ _ _ _ _ _ hinv]
  simp [eqToHom_map]

/-- The `PseudoDoubleCategoryStruct` operations induced by an `InternalPseudoDoubleCategory`. -/
@[expose, instance_reducible]
def _root_.TauCeti.InternalPseudoDoubleCategory.toPseudoDoubleCategoryStruct
    (I : InternalPseudoDoubleCategory.{u, v, w, x} D₀ D₁) :
    PseudoDoubleCategoryStruct.{u, v, w, x} D₀ where
  Loose a b := { m : D₁ // I.src.obj m = a ∧ I.tgt.obj m = b }
  Cell m n f g := { φ : m.val ⟶ n.val // I.src.IsHomLift f φ ∧ I.tgt.IsHomLift g φ }
  looseId a := ⟨I.unit.obj a, Functor.congr_obj I.unit_src a, Functor.congr_obj I.unit_tgt a⟩
  looseComp m n := ⟨I.comp.obj ⟨m.val, n.val, m.property.2.trans n.property.1.symm⟩,
    (ComposablePair.comp_src_obj I.src I.tgt I.comp I.comp_src _).trans m.property.1,
    (ComposablePair.comp_tgt_obj I.src I.tgt I.comp I.comp_tgt _).trans n.property.2⟩
  cellId m := ⟨𝟙 m.val, IsHomLift.id m.property.1, IsHomLift.id m.property.2⟩
  vcomp α β hf hg := ⟨α.val ≫ β.val,
    hf ▸ @IsHomLift.comp _ _ _ _ I.src _ _ _ _ _ _ _ _ α.val β.val α.property.1 β.property.1,
    hg ▸ @IsHomLift.comp _ _ _ _ I.tgt _ _ _ _ _ _ _ _ α.val β.val α.property.2 β.property.2⟩
  unitCell f := ⟨I.unit.map f, InternalPseudoDoubleCategory.isHomLift_unit_map I f⟩
  hcomp α β :=
    ⟨I.comp.map
      ⟨α.val, β.val, by
        have h1 := @fac' _ _ _ _ I.tgt _ _ _ _ _ α.val α.property.2
        have h2 := @fac' _ _ _ _ I.src _ _ _ _ _ β.val β.property.1
        rw [h1, h2]
        simp⟩,
      InternalPseudoDoubleCategory.isHomLift_comp_map I _ α.property.1 β.property.2⟩
  leftUnitor m :=
    ⟨(eqToHom (congrArg I.comp.obj
          (ComposablePair.ext (congrArg I.unit.obj m.property.1.symm) rfl) :
        I.comp.obj ⟨I.unit.obj _, m.val, _⟩ =
          (leftUnitorPair I.src I.tgt I.unit I.unit_tgt ⋙ I.comp).obj m.val)) ≫
        I.leftUnitor.hom.app m.val,
      (by
        refine isHomLift_eqToHom_comp_id I.src ?_ m.property.1 _ (I.leftUnitor_src m.val)
        exact (Functor.congr_obj I.comp_src _).trans (Functor.congr_obj I.unit_src _)),
      (by
        refine isHomLift_eqToHom_comp_id I.tgt ?_ m.property.2 _ (I.leftUnitor_tgt m.val)
        exact (Functor.congr_obj I.comp_tgt _).trans m.property.2)⟩
  leftUnitorInv m :=
    ⟨I.leftUnitor.inv.app m.val ≫
        (eqToHom (congrArg I.comp.obj
            (ComposablePair.ext (congrArg I.unit.obj m.property.1) rfl) :
          (leftUnitorPair I.src I.tgt I.unit I.unit_tgt ⋙ I.comp).obj m.val =
            I.comp.obj ⟨I.unit.obj _, m.val, _⟩)),
      (by
        refine isHomLift_inv_comp_eqToHom_id I.src m.property.1 ?_
          (I.leftUnitor.app m.val) _ (I.leftUnitor_src m.val)
        exact (Functor.congr_obj I.comp_src _).trans (Functor.congr_obj I.unit_src _)),
      (by
        refine isHomLift_inv_comp_eqToHom_id I.tgt m.property.2 ?_
          (I.leftUnitor.app m.val) _ (I.leftUnitor_tgt m.val)
        exact (Functor.congr_obj I.comp_tgt _).trans m.property.2)⟩
  rightUnitor m :=
    ⟨(eqToHom (congrArg I.comp.obj
          (ComposablePair.ext rfl (congrArg I.unit.obj m.property.2.symm)) :
        I.comp.obj ⟨m.val, I.unit.obj _,
            m.property.2.trans (Functor.congr_obj I.unit_src _).symm⟩ =
          (rightUnitorPair I.src I.tgt I.unit I.unit_src ⋙ I.comp).obj m.val)) ≫
        I.rightUnitor.hom.app m.val,
      (by
        refine isHomLift_eqToHom_comp_id I.src ?_ m.property.1 _ (I.rightUnitor_src m.val)
        exact (Functor.congr_obj I.comp_src _).trans m.property.1),
      (by
        refine isHomLift_eqToHom_comp_id I.tgt ?_ m.property.2 _ (I.rightUnitor_tgt m.val)
        exact (Functor.congr_obj I.comp_tgt _).trans (Functor.congr_obj I.unit_tgt _))⟩
  rightUnitorInv m :=
    ⟨I.rightUnitor.inv.app m.val ≫
        (eqToHom (congrArg I.comp.obj
            (ComposablePair.ext rfl (congrArg I.unit.obj m.property.2)) :
          (rightUnitorPair I.src I.tgt I.unit I.unit_src ⋙ I.comp).obj m.val =
            I.comp.obj ⟨m.val, I.unit.obj _,
              m.property.2.trans (Functor.congr_obj I.unit_src _).symm⟩)),
      (by
        refine isHomLift_inv_comp_eqToHom_id I.src m.property.1 ?_
          (I.rightUnitor.app m.val) _ (I.rightUnitor_src m.val)
        exact (Functor.congr_obj I.comp_src _).trans m.property.1),
      (by
        refine isHomLift_inv_comp_eqToHom_id I.tgt m.property.2 ?_
          (I.rightUnitor.app m.val) _ (I.rightUnitor_tgt m.val)
        exact (Functor.congr_obj I.comp_tgt _).trans (Functor.congr_obj I.unit_tgt _))⟩
  associator m n p :=
    ⟨I.associator.hom.app ⟨m.val, n.val, p.val, m.property.2.trans n.property.1.symm,
        n.property.2.trans p.property.1.symm⟩,
      (congrArg (fun x => I.src.IsHomLift (𝟙 x) _) m.property.1).mp
        (I.associator_src ⟨m.val, n.val, p.val, m.property.2.trans n.property.1.symm,
          n.property.2.trans p.property.1.symm⟩),
      (congrArg (fun x => I.tgt.IsHomLift (𝟙 x) _) p.property.2).mp
        (I.associator_tgt ⟨m.val, n.val, p.val, m.property.2.trans n.property.1.symm,
          n.property.2.trans p.property.1.symm⟩)⟩
  associatorInv m n p :=
    ⟨I.associator.inv.app ⟨m.val, n.val, p.val, m.property.2.trans n.property.1.symm,
        n.property.2.trans p.property.1.symm⟩,
      (congrArg (fun x => I.src.IsHomLift (𝟙 x) _) m.property.1).mp
        (@IsHomLift.lift_id_inv _ _ _ _ I.src (I.src.obj m.val) _ _
          (I.associator.app ⟨m.val, n.val, p.val, m.property.2.trans n.property.1.symm,
            n.property.2.trans p.property.1.symm⟩)
          (I.associator_src ⟨m.val, n.val, p.val, m.property.2.trans n.property.1.symm,
            n.property.2.trans p.property.1.symm⟩)),
      (congrArg (fun x => I.tgt.IsHomLift (𝟙 x) _) p.property.2).mp
        (@IsHomLift.lift_id_inv _ _ _ _ I.tgt (I.tgt.obj p.val) _ _
          (I.associator.app ⟨m.val, n.val, p.val, m.property.2.trans n.property.1.symm,
            n.property.2.trans p.property.1.symm⟩)
          (I.associator_tgt ⟨m.val, n.val, p.val, m.property.2.trans n.property.1.symm,
            n.property.2.trans p.property.1.symm⟩))⟩

private theorem ofInternal_eqToHom_leftUnitor
    (I : InternalPseudoDoubleCategory.{u, v, w, x} D₀ D₁) (x : D₁)
    (p : I.comp.obj ⟨I.unit.obj (I.src.obj x), x,
        Functor.congr_obj I.unit_tgt (I.src.obj x)⟩ =
      (leftUnitorPair I.src I.tgt I.unit I.unit_tgt ⋙ I.comp).obj x) :
    eqToHom p ≫ I.leftUnitor.hom.app x = I.leftUnitor.hom.app x :=
  (congrArg (· ≫ I.leftUnitor.hom.app x) (eqToHom_refl _ _)).trans (Category.id_comp _)

private theorem ofInternal_eqToHom_rightUnitor
    (I : InternalPseudoDoubleCategory.{u, v, w, x} D₀ D₁) (x : D₁)
    (p : I.comp.obj ⟨x, I.unit.obj (I.tgt.obj x),
        (Functor.congr_obj I.unit_src (I.tgt.obj x)).symm⟩ =
      (rightUnitorPair I.src I.tgt I.unit I.unit_src ⋙ I.comp).obj x) :
    eqToHom p ≫ I.rightUnitor.hom.app x = I.rightUnitor.hom.app x :=
  (congrArg (· ≫ I.rightUnitor.hom.app x) (eqToHom_refl _ _)).trans (Category.id_comp _)

private theorem ofInternal_leftUnitor_naturality
    (I : InternalPseudoDoubleCategory.{u, v, w, x} D₀ D₁) :
    letI := I.toPseudoDoubleCategoryStruct
    ∀ {a b c d : D₀} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
      (α : Cell m n f g),
      vcomp (hcomp (unitCell f) α) (leftUnitor n) (Category.comp_id f) (Category.comp_id g) =
        vcomp (leftUnitor m) α (Category.id_comp f) (Category.id_comp g) := by
  intro a b c d m n f g α
  refine Subtype.ext ?_
  rcases m with ⟨m, rfl, rfl⟩
  rcases n with ⟨n, rfl, rfl⟩
  let _ := α.property.1
  let _ := α.property.2
  have hf := eq_of_isHomLift I.src f α.val
  have hswap : ∀ {f' : I.src.obj m ⟶ I.src.obj n} (_ : f = f') {h₁ h₂},
      (⟨I.unit.map f, α.val, h₁⟩ :
        (⟨I.unit.obj (I.src.obj m), m,
            Functor.congr_obj I.unit_tgt (I.src.obj m)⟩ : ComposablePair I.src I.tgt) ⟶
          ⟨I.unit.obj (I.src.obj n), n, Functor.congr_obj I.unit_tgt (I.src.obj n)⟩) =
        ⟨I.unit.map f', α.val, h₂⟩ := by
    rintro _ rfl _ _; rfl
  dsimp [InternalPseudoDoubleCategory.toPseudoDoubleCategoryStruct,
    PseudoDoubleCategoryStruct.vcomp, PseudoDoubleCategoryStruct.hcomp,
    PseudoDoubleCategoryStruct.unitCell, PseudoDoubleCategoryStruct.leftUnitor]
  refine (congrArg (I.comp.map _ ≫ ·) (ofInternal_eqToHom_leftUnitor I n _)).trans ?_
  refine (congrArg (· ≫ I.leftUnitor.hom.app n)
    (congrArg I.comp.map (hswap hf (h₂ := ((leftUnitorPair I.src I.tgt I.unit I.unit_tgt).map
      α.val).compat)))).trans ?_
  exact (I.leftUnitor.hom.naturality α.val).trans
    (congrArg (· ≫ α.val) (ofInternal_eqToHom_leftUnitor I m _).symm)

private theorem ofInternal_rightUnitor_naturality
    (I : InternalPseudoDoubleCategory.{u, v, w, x} D₀ D₁) :
    letI := I.toPseudoDoubleCategoryStruct
    ∀ {a b c d : D₀} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
      (α : Cell m n f g),
      vcomp (hcomp α (unitCell g)) (rightUnitor n) (Category.comp_id f) (Category.comp_id g) =
        vcomp (rightUnitor m) α (Category.id_comp f) (Category.id_comp g) := by
  intro a b c d m n f g α
  refine Subtype.ext ?_
  rcases m with ⟨m, rfl, rfl⟩
  rcases n with ⟨n, rfl, rfl⟩
  let _ := α.property.1
  let _ := α.property.2
  have hg := eq_of_isHomLift I.tgt g α.val
  have hswap : ∀ {g' : I.tgt.obj m ⟶ I.tgt.obj n} (_ : g = g') {h₁ h₂},
      (⟨α.val, I.unit.map g, h₁⟩ :
        (⟨m, I.unit.obj (I.tgt.obj m),
            (Functor.congr_obj I.unit_src (I.tgt.obj m)).symm⟩ : ComposablePair I.src I.tgt) ⟶
          ⟨n, I.unit.obj (I.tgt.obj n),
            (Functor.congr_obj I.unit_src (I.tgt.obj n)).symm⟩) =
        ⟨α.val, I.unit.map g', h₂⟩ := by
    rintro _ rfl _ _; rfl
  dsimp [InternalPseudoDoubleCategory.toPseudoDoubleCategoryStruct,
    PseudoDoubleCategoryStruct.vcomp, PseudoDoubleCategoryStruct.hcomp,
    PseudoDoubleCategoryStruct.unitCell, PseudoDoubleCategoryStruct.rightUnitor]
  refine (congrArg (I.comp.map _ ≫ ·) (ofInternal_eqToHom_rightUnitor I n _)).trans ?_
  refine (congrArg (· ≫ I.rightUnitor.hom.app n)
    (congrArg I.comp.map (hswap hg (h₂ := ((rightUnitorPair I.src I.tgt I.unit I.unit_src).map
      α.val).compat)))).trans ?_
  exact (I.rightUnitor.hom.naturality α.val).trans
    (congrArg (· ≫ α.val) (ofInternal_eqToHom_rightUnitor I m _).symm)

private theorem ofInternal_associator_naturality
    (I : InternalPseudoDoubleCategory.{u, v, w, x} D₀ D₁) :
    letI := I.toPseudoDoubleCategoryStruct
    ∀ {a b c d a' b' c' d' : D₀} {m : Loose a b} {m' : Loose b c} {m'' : Loose c d}
      {n : Loose a' b'} {n' : Loose b' c'} {n'' : Loose c' d'}
      {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'} {k : d ⟶ d'}
      (α : Cell m n f g) (β : Cell m' n' g h) (γ : Cell m'' n'' h k),
      vcomp (hcomp (hcomp α β) γ) (associator n n' n'')
          (Category.comp_id f) (Category.comp_id k) =
        vcomp (associator m m' m'') (hcomp α (hcomp β γ))
          (Category.id_comp f) (Category.id_comp k) := by
  intro a b c d a' b' c' d' m m' m'' n n' n'' f g h k α β γ
  refine Subtype.ext ?_
  rcases m with ⟨m, rfl, rfl⟩
  rcases m' with ⟨m', hm'1, rfl⟩
  rcases m'' with ⟨m'', hm''1, rfl⟩
  rcases n with ⟨n, rfl, rfl⟩
  rcases n' with ⟨n', hn'1, rfl⟩
  rcases n'' with ⟨n'', hn''1, rfl⟩
  have hcompat12 :
      I.tgt.map α.val ≫ eqToHom hn'1.symm = eqToHom hm'1.symm ≫ I.src.map β.val := by
    rw [@fac' _ _ _ _ I.tgt _ _ _ _ _ α.val α.property.2,
      @fac' _ _ _ _ I.src _ _ _ _ _ β.val β.property.1]
    simp
  have hcompat23 :
      I.tgt.map β.val ≫ eqToHom hn''1.symm = eqToHom hm''1.symm ≫ I.src.map γ.val := by
    rw [@fac' _ _ _ _ I.tgt _ _ _ _ _ β.val β.property.2,
      @fac' _ _ _ _ I.src _ _ _ _ _ γ.val γ.property.1]
    simp
  dsimp [InternalPseudoDoubleCategory.toPseudoDoubleCategoryStruct,
    PseudoDoubleCategoryStruct.vcomp, PseudoDoubleCategoryStruct.hcomp,
    PseudoDoubleCategoryStruct.associator]
  exact I.associator.hom.naturality
    (⟨α.val, β.val, γ.val, hcompat12, hcompat23⟩ :
      ComposableTriple.mk m m' m'' hm'1.symm hm''1.symm ⟶
        ComposableTriple.mk n n' n'' hn'1.symm hn''1.symm)

private theorem ofInternal_pentagon
    (I : InternalPseudoDoubleCategory.{u, v, w, x} D₀ D₁) :
    letI := I.toPseudoDoubleCategoryStruct
    ∀ {a b c d e : D₀} (m : Loose a b) (n : Loose b c) (p : Loose c d) (q : Loose d e),
      vcomp
        (vcomp (hcomp (associator m n p) (cellId q)) (associator m (looseComp n p) q)
          (Category.id_comp _) (Category.id_comp _))
        (hcomp (cellId m) (associator n p q)) (Category.id_comp _) (Category.id_comp _) =
        vcomp (associator (looseComp m n) p q) (associator m n (looseComp p q))
          (Category.id_comp _) (Category.id_comp _) := by
  intro a b c d e m n p q
  refine Subtype.ext ?_
  rcases m with ⟨m, rfl, rfl⟩
  rcases n with ⟨n, hn1, rfl⟩
  rcases p with ⟨p, hp1, rfl⟩
  rcases q with ⟨q, hq1, rfl⟩
  dsimp [InternalPseudoDoubleCategory.toPseudoDoubleCategoryStruct,
    PseudoDoubleCategoryStruct.vcomp, PseudoDoubleCategoryStruct.hcomp,
    PseudoDoubleCategoryStruct.cellId, PseudoDoubleCategoryStruct.associator]
  exact (Category.assoc _ _ _).trans (I.pentagon hn1.symm hp1.symm hq1.symm)

private theorem ofInternal_triangle
    (I : InternalPseudoDoubleCategory.{u, v, w, x} D₀ D₁) :
    letI := I.toPseudoDoubleCategoryStruct
    ∀ {a b c : D₀} (m : Loose a b) (n : Loose b c),
      vcomp (associator m (looseId b) n) (hcomp (cellId m) (leftUnitor n))
        (Category.id_comp _) (Category.id_comp _) =
        hcomp (rightUnitor m) (cellId n) := by
  intro a b c m n
  refine Subtype.ext ?_
  rcases m with ⟨m, rfl, rfl⟩
  rcases n with ⟨n, hn1, rfl⟩
  dsimp [InternalPseudoDoubleCategory.toPseudoDoubleCategoryStruct,
    PseudoDoubleCategoryStruct.vcomp, PseudoDoubleCategoryStruct.hcomp,
    PseudoDoubleCategoryStruct.cellId, PseudoDoubleCategoryStruct.associator,
    PseudoDoubleCategoryStruct.leftUnitor, PseudoDoubleCategoryStruct.rightUnitor]
  exact (I.triangle hn1.symm).trans
    (congrArg I.comp.map (ComposablePair.Hom.ext (ofInternal_eqToHom_rightUnitor I m _).symm rfl))

/-- The `PseudoDoubleCategory` structure on `D₀` induced by an internal pseudo double category
`I : InternalPseudoDoubleCategory D₀ D₁`. -/
@[expose, instance_reducible]
def _root_.TauCeti.PseudoDoubleCategory.ofInternal
    (I : InternalPseudoDoubleCategory.{u, v, w, x} D₀ D₁) :
    PseudoDoubleCategory.{u, v, w, x} D₀ where
  toPseudoDoubleCategoryStruct := I.toPseudoDoubleCategoryStruct
  id_vcomp α := Subtype.ext (Category.id_comp α.val)
  vcomp_id α := Subtype.ext (Category.comp_id α.val)
  vcomp_assoc α β γ _ _ _ _ _ _ _ _ := Subtype.ext (Category.assoc α.val β.val γ.val)
  unitCell_id a := Subtype.ext (I.unit.map_id a)
  unitCell_comp f g h := Subtype.ext <| by subst h; exact (I.unit.map_comp f g).symm
  hcomp_cellId m m' := Subtype.ext (I.comp.map_id _)
  interchange α α' β β' _ _ _ := Subtype.ext <| by
    dsimp [InternalPseudoDoubleCategory.toPseudoDoubleCategoryStruct,
      PseudoDoubleCategoryStruct.hcomp, PseudoDoubleCategoryStruct.vcomp]
    rw [← I.comp.map_comp]
    rfl
  leftUnitor_vcomp_inv m := Subtype.ext <| by
    rcases m with ⟨m, rfl, rfl⟩
    dsimp [InternalPseudoDoubleCategory.toPseudoDoubleCategoryStruct,
      PseudoDoubleCategoryStruct.vcomp, PseudoDoubleCategoryStruct.cellId,
      PseudoDoubleCategoryStruct.leftUnitor, PseudoDoubleCategoryStruct.leftUnitorInv]
    simp
  leftUnitorInv_vcomp m := Subtype.ext <| by
    rcases m with ⟨m, rfl, rfl⟩
    dsimp [InternalPseudoDoubleCategory.toPseudoDoubleCategoryStruct,
      PseudoDoubleCategoryStruct.vcomp, PseudoDoubleCategoryStruct.cellId,
      PseudoDoubleCategoryStruct.leftUnitor, PseudoDoubleCategoryStruct.leftUnitorInv]
    simp
  rightUnitor_vcomp_inv m := Subtype.ext <| by
    rcases m with ⟨m, rfl, rfl⟩
    dsimp [InternalPseudoDoubleCategory.toPseudoDoubleCategoryStruct,
      PseudoDoubleCategoryStruct.vcomp, PseudoDoubleCategoryStruct.cellId,
      PseudoDoubleCategoryStruct.rightUnitor, PseudoDoubleCategoryStruct.rightUnitorInv]
    simp
  rightUnitorInv_vcomp m := Subtype.ext <| by
    rcases m with ⟨m, rfl, rfl⟩
    dsimp [InternalPseudoDoubleCategory.toPseudoDoubleCategoryStruct,
      PseudoDoubleCategoryStruct.vcomp, PseudoDoubleCategoryStruct.cellId,
      PseudoDoubleCategoryStruct.rightUnitor, PseudoDoubleCategoryStruct.rightUnitorInv]
    simp
  associator_vcomp_inv m n p := Subtype.ext <|
    (I.associator.app ⟨m.val, n.val, p.val,
      m.property.2.trans n.property.1.symm, n.property.2.trans p.property.1.symm⟩).hom_inv_id
  associatorInv_vcomp m n p := Subtype.ext <|
    (I.associator.app ⟨m.val, n.val, p.val,
      m.property.2.trans n.property.1.symm, n.property.2.trans p.property.1.symm⟩).inv_hom_id
  leftUnitor_naturality α := by exact ofInternal_leftUnitor_naturality I α
  rightUnitor_naturality α := by exact ofInternal_rightUnitor_naturality I α
  associator_naturality α β γ := by exact ofInternal_associator_naturality I α β γ
  pentagon m n p q := by exact ofInternal_pentagon I m n p q
  triangle m n := by exact ofInternal_triangle I m n

end OfInternal

/-! ### Round-trip isomorphism over `D₀ × D₀` -/

namespace InternalPseudoDoubleCategory

section RoundTrip

variable {D₀ : Type u} {D₁ : Type w} [Category.{v} D₀] [Category.{x} D₁]
  (I : InternalPseudoDoubleCategory.{u, v, w, x} D₀ D₁)

/-- The functor from `LooseArrow D₀` (built from `PseudoDoubleCategory.ofInternal I`) to `D₁`. -/
@[expose]
def looseArrowToInternal :
    letI := PseudoDoubleCategory.ofInternal I
    LooseArrow.{u, v, w, x} D₀ ⥤ D₁ :=
  letI := PseudoDoubleCategory.ofInternal I
  { obj := fun X => X.loose.val
    map := fun φ => φ.cell.val
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }

/-- The functor from `D₁` to `LooseArrow D₀` (built from `PseudoDoubleCategory.ofInternal I`). -/
@[expose]
def internalToLooseArrow :
    letI := PseudoDoubleCategory.ofInternal I
    D₁ ⥤ LooseArrow.{u, v, w, x} D₀ :=
  letI := PseudoDoubleCategory.ofInternal I
  { obj := fun m => ⟨I.src.obj m, I.tgt.obj m, ⟨m, rfl, rfl⟩⟩
    map := fun φ => ⟨I.src.map φ, I.tgt.map φ, ⟨φ, .map φ, .map φ⟩⟩
    map_id := fun m => LooseArrow.Hom.ext' (I.src.map_id m) (I.tgt.map_id m) <| by
      have h : ∀ {f₁ f₂ : I.src.obj m ⟶ I.src.obj m} (_ : f₁ = f₂)
          {g₁ g₂ : I.tgt.obj m ⟶ I.tgt.obj m} (_ : g₁ = g₂)
          (hc₁ : I.src.IsHomLift f₁ (𝟙 m) ∧ I.tgt.IsHomLift g₁ (𝟙 m))
          (hc₂ : I.src.IsHomLift f₂ (𝟙 m) ∧ I.tgt.IsHomLift g₂ (𝟙 m)),
          HEq (⟨𝟙 m, hc₁⟩ : { φ : m ⟶ m // I.src.IsHomLift f₁ φ ∧ I.tgt.IsHomLift g₁ φ })
            (⟨𝟙 m, hc₂⟩ : { φ : m ⟶ m // I.src.IsHomLift f₂ φ ∧ I.tgt.IsHomLift g₂ φ }) := by
        rintro _ _ rfl _ _ rfl _ _; rfl
      exact h (I.src.map_id m) (I.tgt.map_id m) _ _
    map_comp := fun {m n k} φ ψ =>
        LooseArrow.Hom.ext' (I.src.map_comp φ ψ) (I.tgt.map_comp φ ψ) <| by
      have h : ∀ {f₁ f₂ : I.src.obj m ⟶ I.src.obj k} (_ : f₁ = f₂)
          {g₁ g₂ : I.tgt.obj m ⟶ I.tgt.obj k} (_ : g₁ = g₂)
          (hc₁ : I.src.IsHomLift f₁ (φ ≫ ψ) ∧ I.tgt.IsHomLift g₁ (φ ≫ ψ))
          (hc₂ : I.src.IsHomLift f₂ (φ ≫ ψ) ∧ I.tgt.IsHomLift g₂ (φ ≫ ψ)),
          HEq (⟨φ ≫ ψ, hc₁⟩ : { α : m ⟶ k // I.src.IsHomLift f₁ α ∧ I.tgt.IsHomLift g₁ α })
            (⟨φ ≫ ψ, hc₂⟩ : { α : m ⟶ k // I.src.IsHomLift f₂ α ∧ I.tgt.IsHomLift g₂ α }) := by
        rintro _ _ rfl _ _ rfl _ _; rfl
      exact h (I.src.map_comp φ ψ) (I.tgt.map_comp φ ψ) _ _ }

theorem internalToLooseArrow_comp_looseArrowToInternal :
    letI := PseudoDoubleCategory.ofInternal I
    internalToLooseArrow I ⋙ looseArrowToInternal I = 𝟭 D₁ := rfl

theorem looseArrowToInternal_comp_internalToLooseArrow :
    letI := PseudoDoubleCategory.ofInternal I
    looseArrowToInternal I ⋙ internalToLooseArrow I =
      @Functor.id (LooseArrow D₀)
        (by letI := PseudoDoubleCategory.ofInternal I; infer_instance) := by
  let := PseudoDoubleCategory.ofInternal I
  refine Functor.hext (fun X => ?_) (fun X Y φ => ?_)
  · rcases X with ⟨sx, tx, ⟨mx, rfl, rfl⟩⟩
    rfl
  · rcases X with ⟨sx, tx, ⟨mx, rfl, rfl⟩⟩
    rcases Y with ⟨sy, ty, ⟨my, rfl, rfl⟩⟩
    rcases φ with ⟨fl, fr, ⟨fc, hfl, hfr⟩⟩
    have := hfl
    have := hfr
    obtain rfl := CategoryTheory.IsHomLift.eq_of_isHomLift I.src fl fc
    obtain rfl := CategoryTheory.IsHomLift.eq_of_isHomLift I.tgt fr fc
    rfl

theorem internalToLooseArrow_comp_srcTgt :
    letI := PseudoDoubleCategory.ofInternal I
    internalToLooseArrow I ⋙ PseudoDoubleCategory.srcTgt D₀ = I.srcTgt := rfl

theorem looseArrowToInternal_comp_srcTgt :
    letI := PseudoDoubleCategory.ofInternal I
    looseArrowToInternal I ⋙ I.srcTgt = PseudoDoubleCategory.srcTgt D₀ := by
  let := PseudoDoubleCategory.ofInternal I
  refine Functor.hext (fun X => ?_) (fun X Y φ => ?_)
  · rcases X with ⟨sx, tx, ⟨mx, rfl, rfl⟩⟩
    rfl
  · rcases X with ⟨sx, tx, ⟨mx, rfl, rfl⟩⟩
    rcases Y with ⟨sy, ty, ⟨my, rfl, rfl⟩⟩
    rcases φ with ⟨fl, fr, ⟨fc, hfl, hfr⟩⟩
    have := hfl
    have := hfr
    obtain rfl := CategoryTheory.IsHomLift.eq_of_isHomLift I.src fl fc
    obtain rfl := CategoryTheory.IsHomLift.eq_of_isHomLift I.tgt fr fc
    rfl

theorem internalToLooseArrow_comp_src :
    letI := PseudoDoubleCategory.ofInternal I
    internalToLooseArrow I ⋙ PseudoDoubleCategory.src D₀ = I.src := rfl

theorem internalToLooseArrow_comp_tgt :
    letI := PseudoDoubleCategory.ofInternal I
    internalToLooseArrow I ⋙ PseudoDoubleCategory.tgt D₀ = I.tgt := rfl

theorem looseArrowToInternal_comp_src :
    letI := PseudoDoubleCategory.ofInternal I
    looseArrowToInternal I ⋙ I.src = PseudoDoubleCategory.src D₀ :=
  congrArg (· ⋙ CategoryTheory.Prod.fst D₀ D₀) (looseArrowToInternal_comp_srcTgt I)

theorem looseArrowToInternal_comp_tgt :
    letI := PseudoDoubleCategory.ofInternal I
    looseArrowToInternal I ⋙ I.tgt = PseudoDoubleCategory.tgt D₀ :=
  congrArg (· ⋙ CategoryTheory.Prod.snd D₀ D₀) (looseArrowToInternal_comp_srcTgt I)

/-- The canonical equivalence between `LooseArrow D₀` (for `ofInternal I`) and `D₁`. -/
def looseArrowEquivalence :
    letI := PseudoDoubleCategory.ofInternal I
    LooseArrow.{u, v, w, x} D₀ ≌ D₁ :=
  letI := PseudoDoubleCategory.ofInternal I
  CategoryTheory.Equivalence.mk (looseArrowToInternal I) (internalToLooseArrow I)
    (eqToIso (looseArrowToInternal_comp_internalToLooseArrow I).symm)
    (eqToIso (internalToLooseArrow_comp_looseArrowToInternal I))

end RoundTrip

end InternalPseudoDoubleCategory

end TauCeti
