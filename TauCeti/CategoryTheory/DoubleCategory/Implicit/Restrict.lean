/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Quiver.Subquiver
public import TauCeti.CategoryTheory.DoubleCategory.Comap
public import TauCeti.CategoryTheory.DoubleCategory.Implicit.Functor

/-!
# Generator pullbacks and wide-subquiver restrictions of implicit double categories

Pulling back an implicit double category along maps of horizontal and vertical
generating quivers over a shared object map gives a new implicit double category whose
cells on path boundaries are original cells on the mapped paths. Restricting both
generating quivers to wide subquivers is the special case along the subtype inclusions.

These restrictions supply non-representable examples: when a restricted hom-type is empty
but its endpoints admit a path, apply
`ImplicitDoubleCategory.not_horizontallyRepresentable_of_isEmpty_hom` from
`Implicit/Basic.lean`. Emptiness can be obtained from `Set.isEmpty_coe_sort`.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definitions 3.1–3.3.

This module reuses Mathlib's `WideSubquiver` and `Cat.freeMap` together with
`TauCeti.StrictDoubleCategory.comap`.
-/

public section

universe s u u₁ u₂ h h₁ h₂ v v₁ v₂

namespace TauCeti

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct

namespace ImplicitDoubleCategory

section ComapGenerators

variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {V₁ : Quiver.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂} {V₂ : Quiver.{v₂} O₂}
  (D : ImplicitDoubleCategory.{s} O₂ H₂ V₂)
  (obj : O₁ → O₂)
  (hGen : ∀ {a b : O₁}, @Quiver.Hom O₁ H₁ a b → @Quiver.Hom O₂ H₂ (obj a) (obj b))
  (vGen : ∀ {a b : O₁}, @Quiver.Hom O₁ V₁ a b → @Quiver.Hom O₂ V₂ (obj a) (obj b))

/-- Pull back an implicit double category along maps of horizontal and vertical generating
quivers over a common object map. Exposed so path-indexed cell types compute as cells of `D`
on the mapped paths. -/
@[expose]
def comapGenerators : ImplicitDoubleCategory.{s} O₁ H₁ V₁ :=
  D.comap
    (@Cat.freeMap O₁ O₂ H₁ H₂ (@Prefunctor.mk O₁ H₁ O₂ H₂ obj hGen))
    (fun {a b} p ↦ @Prefunctor.mapPath O₁ V₁ O₂ V₂ (@Prefunctor.mk O₁ V₁ O₂ V₂ obj vGen) a b p)
    (fun a ↦ @Prefunctor.mapPath_nil O₁ V₁ O₂ V₂ (@Prefunctor.mk O₁ V₁ O₂ V₂ obj vGen) a)
    (fun {a b c} p q ↦
      @Prefunctor.mapPath_comp O₁ V₁ O₂ V₂ (@Prefunctor.mk O₁ V₁ O₂ V₂ obj vGen) a b p c q)

/-- The canonical projection from a generator-pulled-back implicit double category to the
original implicit double category. Exposed so object and generator maps compute in dependent
cell types. -/
@[expose]
def comapGeneratorsProjection :
    ImplicitDoubleFunctor (D.comapGenerators obj hGen vGen) D where
  toStrictDoubleFunctor := D.comapProjection
    (@Cat.freeMap O₁ O₂ H₁ H₂ (@Prefunctor.mk O₁ H₁ O₂ H₂ obj hGen))
    (fun {a b} p ↦ @Prefunctor.mapPath O₁ V₁ O₂ V₂ (@Prefunctor.mk O₁ V₁ O₂ V₂ obj vGen) a b p)
    (fun a ↦ @Prefunctor.mapPath_nil O₁ V₁ O₂ V₂ (@Prefunctor.mk O₁ V₁ O₂ V₂ obj vGen) a)
    (fun {a b c} p q ↦
      @Prefunctor.mapPath_comp O₁ V₁ O₂ V₂ (@Prefunctor.mk O₁ V₁ O₂ V₂ obj vGen) a b p c q)
  hGenerator := hGen
  vGenerator := vGen
  hMap_toPath f :=
    @Prefunctor.mapPath_toPath O₁ H₁ O₂ H₂ (@Prefunctor.mk O₁ H₁ O₂ H₂ obj hGen) _ _ f
  vMap_toPath f :=
    @Prefunctor.mapPath_toPath O₁ V₁ O₂ V₂ (@Prefunctor.mk O₁ V₁ O₂ V₂ obj vGen) _ _ f

@[simp]
theorem comapGeneratorsProjection_obj (a : O₁) :
    (D.comapGeneratorsProjection obj hGen vGen).obj a = obj a := (rfl)

@[simp]
theorem comapGeneratorsProjection_hGenerator {a b : O₁} (f : @Quiver.Hom O₁ H₁ a b) :
    (D.comapGeneratorsProjection obj hGen vGen).hGenerator f = hGen f := (rfl)

@[simp]
theorem comapGeneratorsProjection_vGenerator {a b : O₁} (f : @Quiver.Hom O₁ V₁ a b) :
    (D.comapGeneratorsProjection obj hGen vGen).vGenerator f = vGen f := (rfl)

@[simp]
theorem comapGeneratorsProjection_map {a b c d : O₁}
    {p : @Quiver.Path O₁ H₁ a b} {q : @Quiver.Path O₁ H₁ c d}
    {l : @Quiver.Path O₁ V₁ a c} {r : @Quiver.Path O₁ V₁ b d}
    (α : (D.comapGenerators obj hGen vGen).Cell p q l r) :
    (D.comapGeneratorsProjection obj hGen vGen).map α = α := (rfl)

/-- Cells on a fixed boundary in `comapGenerators` are in bijection with cells of `D` on the
mapped path boundary. -/
def comapGeneratorsCellEquiv {a b c d : O₁}
    (p : @Quiver.Path O₁ H₁ a b) (q : @Quiver.Path O₁ H₁ c d)
    (l : @Quiver.Path O₁ V₁ a c) (r : @Quiver.Path O₁ V₁ b d) :
    (D.comapGenerators obj hGen vGen).Cell p q l r ≃
      D.Cell
        (@Prefunctor.mapPath O₁ H₁ O₂ H₂ (@Prefunctor.mk O₁ H₁ O₂ H₂ obj hGen) a b p)
        (@Prefunctor.mapPath O₁ H₁ O₂ H₂ (@Prefunctor.mk O₁ H₁ O₂ H₂ obj hGen) c d q)
        (@Prefunctor.mapPath O₁ V₁ O₂ V₂ (@Prefunctor.mk O₁ V₁ O₂ V₂ obj vGen) a c l)
        (@Prefunctor.mapPath O₁ V₁ O₂ V₂ (@Prefunctor.mk O₁ V₁ O₂ V₂ obj vGen) b d r) :=
  D.comapCellEquiv
    (@Cat.freeMap O₁ O₂ H₁ H₂ (@Prefunctor.mk O₁ H₁ O₂ H₂ obj hGen))
    (fun {a b} p ↦ @Prefunctor.mapPath O₁ V₁ O₂ V₂ (@Prefunctor.mk O₁ V₁ O₂ V₂ obj vGen) a b p)
    (fun a ↦ @Prefunctor.mapPath_nil O₁ V₁ O₂ V₂ (@Prefunctor.mk O₁ V₁ O₂ V₂ obj vGen) a)
    (fun {a b c} p q ↦
      @Prefunctor.mapPath_comp O₁ V₁ O₂ V₂ (@Prefunctor.mk O₁ V₁ O₂ V₂ obj vGen) a b p c q) p q l r

/-- Pulling back generators preserves uniqueness of cells on each boundary. -/
noncomputable instance comapGeneratorsUniqueCell
    [_uniqueCell : ∀ (a b c d : O₂) (p : @Quiver.Path O₂ H₂ a b) (q : @Quiver.Path O₂ H₂ c d)
      (l : @Quiver.Path O₂ V₂ a c) (r : @Quiver.Path O₂ V₂ b d), Unique (D.Cell p q l r)]
    {a b c d : O₁} (p : @Quiver.Path O₁ H₁ a b) (q : @Quiver.Path O₁ H₁ c d)
    (l : @Quiver.Path O₁ V₁ a c) (r : @Quiver.Path O₁ V₁ b d) :
    Unique ((D.comapGenerators obj hGen vGen).Cell p q l r) :=
  (D.comapGeneratorsCellEquiv obj hGen vGen p q l r).unique

@[simp]
theorem comapGeneratorsCellEquiv_apply {a b c d : O₁}
    {p : @Quiver.Path O₁ H₁ a b} {q : @Quiver.Path O₁ H₁ c d}
    {l : @Quiver.Path O₁ V₁ a c} {r : @Quiver.Path O₁ V₁ b d}
    (α : (D.comapGenerators obj hGen vGen).Cell p q l r) :
    D.comapGeneratorsCellEquiv obj hGen vGen p q l r α =
      (D.comapGeneratorsProjection obj hGen vGen).map α :=
  D.comapCellEquiv_apply
    (@Cat.freeMap O₁ O₂ H₁ H₂ (@Prefunctor.mk O₁ H₁ O₂ H₂ obj hGen))
    (fun {a b} p ↦ @Prefunctor.mapPath O₁ V₁ O₂ V₂ (@Prefunctor.mk O₁ V₁ O₂ V₂ obj vGen) a b p)
    (fun a ↦ @Prefunctor.mapPath_nil O₁ V₁ O₂ V₂ (@Prefunctor.mk O₁ V₁ O₂ V₂ obj vGen) a)
    (fun {a b c} p q ↦
      @Prefunctor.mapPath_comp O₁ V₁ O₂ V₂ (@Prefunctor.mk O₁ V₁ O₂ V₂ obj vGen) a b p c q) α

@[simp]
theorem comapGeneratorsCellEquiv_symm_apply {a b c d : O₁}
    {p : @Quiver.Path O₁ H₁ a b} {q : @Quiver.Path O₁ H₁ c d}
    {l : @Quiver.Path O₁ V₁ a c} {r : @Quiver.Path O₁ V₁ b d}
    (β : D.Cell
      (@Prefunctor.mapPath O₁ H₁ O₂ H₂ (@Prefunctor.mk O₁ H₁ O₂ H₂ obj hGen) a b p)
      (@Prefunctor.mapPath O₁ H₁ O₂ H₂ (@Prefunctor.mk O₁ H₁ O₂ H₂ obj hGen) c d q)
      (@Prefunctor.mapPath O₁ V₁ O₂ V₂ (@Prefunctor.mk O₁ V₁ O₂ V₂ obj vGen) a c l)
      (@Prefunctor.mapPath O₁ V₁ O₂ V₂ (@Prefunctor.mk O₁ V₁ O₂ V₂ obj vGen) b d r)) :
    (D.comapGeneratorsCellEquiv obj hGen vGen p q l r).symm β = β := by
  apply (D.comapGeneratorsCellEquiv obj hGen vGen p q l r).injective
  rw [Equiv.apply_symm_apply]
  exact (D.comapGeneratorsCellEquiv_apply obj hGen vGen
    (p := p) (q := q) (l := l) (r := r) β).symm

/-- Boundary transport in `comapGenerators` is transport along the mapped path equalities. -/
@[simp]
theorem comapGenerators_cast {a b c d : O₁}
    {p p' : @Quiver.Path O₁ H₁ a b} {q q' : @Quiver.Path O₁ H₁ c d}
    {l l' : @Quiver.Path O₁ V₁ a c} {r r' : @Quiver.Path O₁ V₁ b d}
    (hp : p = p') (hq : q = q') (hl : l = l') (hr : r = r')
    (α : (D.comapGenerators obj hGen vGen).Cell p q l r) :
    Cell.cast (D := (D.comapGenerators obj hGen vGen).toDoubleCategoryStruct)
      hp hq hl hr α =
      Cell.cast (D := D.toDoubleCategoryStruct)
        (congrArg (@Prefunctor.mapPath O₁ H₁ O₂ H₂ (@Prefunctor.mk O₁ H₁ O₂ H₂ obj hGen) a b) hp)
        (congrArg (@Prefunctor.mapPath O₁ H₁ O₂ H₂ (@Prefunctor.mk O₁ H₁ O₂ H₂ obj hGen) c d) hq)
        (congrArg (@Prefunctor.mapPath O₁ V₁ O₂ V₂ (@Prefunctor.mk O₁ V₁ O₂ V₂ obj vGen) a c) hl)
        (congrArg (@Prefunctor.mapPath O₁ V₁ O₂ V₂ (@Prefunctor.mk O₁ V₁ O₂ V₂ obj vGen) b d) hr)
        α :=
  D.toDoubleCategoryStruct.comap_cast
    (@Cat.freeMap O₁ O₂ H₁ H₂ (@Prefunctor.mk O₁ H₁ O₂ H₂ obj hGen))
    (fun {a b} p ↦ @Prefunctor.mapPath O₁ V₁ O₂ V₂ (@Prefunctor.mk O₁ V₁ O₂ V₂ obj vGen) a b p)
    (fun a ↦ @Prefunctor.mapPath_nil O₁ V₁ O₂ V₂ (@Prefunctor.mk O₁ V₁ O₂ V₂ obj vGen) a)
    (fun {a b c} p q ↦
      @Prefunctor.mapPath_comp O₁ V₁ O₂ V₂ (@Prefunctor.mk O₁ V₁ O₂ V₂ obj vGen) a b p c q)
    hp hq hl hr α

/-- Pulling back generators commutes with transposing the implicit double category. -/
theorem comapGenerators_transpose :
    (D.comapGenerators obj hGen vGen).transpose =
      ImplicitDoubleCategory.comapGenerators D.transpose obj vGen hGen := by
  -- Both sides are StrictDoubleCategory values whose data fields agree up to proof irrelevance
  -- of the path-composition equalities in Cell.cast.
  cases D
  rfl

end ComapGenerators

section Restrict

variable {O : Type u} {H : Quiver.{h} O} {V : Quiver.{v} O}
  (D : ImplicitDoubleCategory.{s} O H V)
  (H₀ : @WideSubquiver O H) (V₀ : @WideSubquiver O V)

/-- Restrict an implicit double category to wide subquivers of horizontal and vertical
generators, keeping the same objects and cells on the induced paths. -/
abbrev restrict :
    ImplicitDoubleCategory.{s} O (Quiver.wideSubquiver H H₀) (Quiver.wideSubquiver V V₀) :=
  D.comapGenerators id
    (fun {a b} (f : { f : @Quiver.Hom O H a b // f ∈ H₀ a b }) ↦ f.val)
    (fun {a b} (f : { f : @Quiver.Hom O V a b // f ∈ V₀ a b }) ↦ f.val)

/-- The canonical generator-preserving inclusion from a wide-subquiver restriction back to `D`. -/
abbrev restrictProjection : ImplicitDoubleFunctor (D.restrict H₀ V₀) D :=
  D.comapGeneratorsProjection (H₁ := Quiver.wideSubquiver H H₀) (V₁ := Quiver.wideSubquiver V V₀) id
    (fun {a b} (f : { f : @Quiver.Hom O H a b // f ∈ H₀ a b }) ↦ f.val)
    (fun {a b} (f : { f : @Quiver.Hom O V a b // f ∈ V₀ a b }) ↦ f.val)

/-- Cells of a wide-subquiver restriction are cells of `D` on the coerced path boundaries. -/
abbrev restrictCellEquiv {a b c d : O}
    (p : @Quiver.Path O (Quiver.wideSubquiver H H₀) a b)
    (q : @Quiver.Path O (Quiver.wideSubquiver H H₀) c d)
    (l : @Quiver.Path O (Quiver.wideSubquiver V V₀) a c)
    (r : @Quiver.Path O (Quiver.wideSubquiver V V₀) b d) :=
  D.comapGeneratorsCellEquiv (H₁ := Quiver.wideSubquiver H H₀) (V₁ := Quiver.wideSubquiver V V₀) id
    (fun {a b} (f : { f : @Quiver.Hom O H a b // f ∈ H₀ a b }) ↦ f.val)
    (fun {a b} (f : { f : @Quiver.Hom O V a b // f ∈ V₀ a b }) ↦ f.val) p q l r

end Restrict

end ImplicitDoubleCategory

end TauCeti
