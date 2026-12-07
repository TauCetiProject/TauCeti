/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Quiver.Subquiver
public import TauCeti.CategoryTheory.DoubleCategory.Comap
public import TauCeti.CategoryTheory.DoubleCategory.Implicit.Functor

/-!
# Generator pullbacks and wide-subquiver restrictions of implicit double categories

Pulling back an implicit double category along maps of horizontal and vertical
generating quivers over a shared object map gives a new implicit double category whose
cells on path boundaries are original cells on the mapped paths. Restricting both
generating quivers to wide subquivers is the special case along the subtype inclusions.

Restricting an implicit double category to a wide subquiver that omits all generators
between two endpoints that still admit a path — for example the empty path at an object
whose generating loops are all omitted, such as in the nonidentity wide subquiver of a
category at an object with unique endomorphism — destroys representability while
retaining all strict double-category laws.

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

section Subquiver

variable {O : Type u}

/-- A wide subquiver viewed as an explicit quiver structure on the original object type `O`,
avoiding competing global `Quiver` instances on `O`. Exposed and instance-reducible so
path and hom types compute as subtypes of the ambient generating arrows. -/
@[instance_reducible, expose]
def subquiver (Q : Quiver.{h} O) (S : @WideSubquiver O Q) : Quiver.{h} O where
  Hom a b := { f : @Quiver.Hom O Q a b // f ∈ S a b }

/-- The inclusion prefunctor from a wide subquiver into the ambient quiver. Exposed so
prefunctor object and arrow maps compute in dependent path boundaries. -/
@[expose]
def subquiverIncl (Q : Quiver.{h} O) (S : @WideSubquiver O Q) :
    @Prefunctor O (subquiver Q S) O Q :=
  @Prefunctor.mk O (subquiver Q S) O Q id (fun {_ _} f ↦ f.val)

@[simp]
theorem subquiverIncl_obj (Q : Quiver.{h} O) (S : @WideSubquiver O Q) (a : O) :
    @Prefunctor.obj O (subquiver Q S) O Q (subquiverIncl Q S) a = a := (rfl)

@[simp]
theorem subquiverIncl_map (Q : Quiver.{h} O) (S : @WideSubquiver O Q) {a b : O}
    (f : @Quiver.Hom O (subquiver Q S) a b) :
    @Prefunctor.map O (subquiver Q S) O Q (subquiverIncl Q S) a b f = f.val := (rfl)

/-- A hom-type in a wide subquiver is empty if and only if the subquiver contains no arrow
between those endpoints. -/
theorem isEmpty_subquiver_iff (Q : Quiver.{h} O) (S : @WideSubquiver O Q) (a b : O) :
    IsEmpty (@Quiver.Hom O (subquiver Q S) a b) ↔ S a b = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h f hf ↦ h.false ⟨f, hf⟩, fun h ↦ ⟨fun f ↦ h f.val f.property⟩⟩

/-- The wide subquiver of nonidentity morphisms in an explicitly supplied category `C`:
every morphism between distinct objects is retained, and an endomorphism is retained if and
only if it is not the identity. -/
def nonIdSubquiver (C : Category.{h} O) : @WideSubquiver O C.toQuiver :=
  fun a b ↦ { f : Edge C a b | ∀ hab : a = b, f ≠ hab ▸ edgeId C a }

theorem mem_nonIdSubquiver_iff (C : Category.{h} O) {a b : O} (f : Edge C a b) :
    f ∈ nonIdSubquiver C a b ↔ ∀ hab : a = b, f ≠ hab ▸ edgeId C a := Iff.rfl

@[simp]
theorem mem_nonIdSubquiver_self_iff (C : Category.{h} O) {a : O} (f : Edge C a a) :
    f ∈ nonIdSubquiver C a a ↔ f ≠ edgeId C a :=
  ⟨fun h ↦ h rfl, fun h _ ↦ h⟩

theorem edgeId_notMem_nonIdSubquiver (C : Category.{h} O) (a : O) :
    edgeId C a ∉ nonIdSubquiver C a a := by
  simp

theorem mem_nonIdSubquiver_of_ne (C : Category.{h} O) {a b : O} (hab : a ≠ b)
    (f : Edge C a b) : f ∈ nonIdSubquiver C a b :=
  fun h ↦ (hab h).elim

/-- At an object with a unique endomorphism, the nonidentity wide subquiver has no loops. -/
theorem nonIdSubquiver_self_eq_empty_of_subsingleton (C : Category.{h} O) (a : O)
    [Subsingleton (Edge C a a)] :
    nonIdSubquiver C a a = ∅ := by
  ext f
  simp [Subsingleton.elim f (edgeId C a)]

/-- At an object with a unique endomorphism, the nonidentity subquiver has empty endomorphism
type. -/
instance isEmpty_subquiver_nonIdSubquiver_self (C : Category.{h} O) (a : O)
    [Subsingleton (Edge C a a)] :
    IsEmpty (@Quiver.Hom O (subquiver C.toQuiver (nonIdSubquiver C)) a a) :=
  (isEmpty_subquiver_iff C.toQuiver (nonIdSubquiver C) a a).2
    (nonIdSubquiver_self_eq_empty_of_subsingleton C a)

/-- When `O` is a subsingleton and `Edge C a b` is a subsingleton, the nonidentity subquiver
has empty hom-type from `a` to `b`. -/
theorem isEmpty_subquiver_nonIdSubquiver (C : Category.{h} O) [Subsingleton O] (a b : O)
    [Subsingleton (Edge C a b)] :
    IsEmpty (@Quiver.Hom O (subquiver C.toQuiver (nonIdSubquiver C)) a b) := by
  obtain rfl : a = b := Subsingleton.elim a b
  exact isEmpty_subquiver_nonIdSubquiver_self C a

end Subquiver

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

theorem comapGeneratorsProjection_hMap {a b : O₁} (p : @Quiver.Path O₁ H₁ a b) :
    (D.comapGeneratorsProjection obj hGen vGen).hMap p =
      @Prefunctor.mapPath O₁ H₁ O₂ H₂ (@Prefunctor.mk O₁ H₁ O₂ H₂ obj hGen) a b p := (rfl)

theorem comapGeneratorsProjection_vMap {a b : O₁} (p : @Quiver.Path O₁ V₁ a b) :
    (D.comapGeneratorsProjection obj hGen vGen).vMap p =
      @Prefunctor.mapPath O₁ V₁ O₂ V₂ (@Prefunctor.mk O₁ V₁ O₂ V₂ obj vGen) a b p := (rfl)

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
  Equiv.refl _

@[simp]
theorem comapGeneratorsCellEquiv_apply {a b c d : O₁}
    {p : @Quiver.Path O₁ H₁ a b} {q : @Quiver.Path O₁ H₁ c d}
    {l : @Quiver.Path O₁ V₁ a c} {r : @Quiver.Path O₁ V₁ b d}
    (α : (D.comapGenerators obj hGen vGen).Cell p q l r) :
    D.comapGeneratorsCellEquiv obj hGen vGen p q l r α =
      (D.comapGeneratorsProjection obj hGen vGen).map α := (rfl)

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
abbrev restrict : ImplicitDoubleCategory.{s} O (subquiver H H₀) (subquiver V V₀) :=
  D.comapGenerators id
    (fun {a b} (f : { f : @Quiver.Hom O H a b // f ∈ H₀ a b }) ↦ f.val)
    (fun {a b} (f : { f : @Quiver.Hom O V a b // f ∈ V₀ a b }) ↦ f.val)

/-- The canonical generator-preserving inclusion from a wide-subquiver restriction back to `D`. -/
abbrev restrictProjection : ImplicitDoubleFunctor (D.restrict H₀ V₀) D :=
  D.comapGeneratorsProjection (H₁ := subquiver H H₀) (V₁ := subquiver V V₀) id
    (fun {a b} (f : { f : @Quiver.Hom O H a b // f ∈ H₀ a b }) ↦ f.val)
    (fun {a b} (f : { f : @Quiver.Hom O V a b // f ∈ V₀ a b }) ↦ f.val)

/-- Cells of a wide-subquiver restriction are cells of `D` on the coerced path boundaries. -/
abbrev restrictCellEquiv {a b c d : O}
    (p : @Quiver.Path O (subquiver H H₀) a b) (q : @Quiver.Path O (subquiver H H₀) c d)
    (l : @Quiver.Path O (subquiver V V₀) a c) (r : @Quiver.Path O (subquiver V V₀) b d) :=
  D.comapGeneratorsCellEquiv (H₁ := subquiver H H₀) (V₁ := subquiver V V₀) id
    (fun {a b} (f : { f : @Quiver.Hom O H a b // f ∈ H₀ a b }) ↦ f.val)
    (fun {a b} (f : { f : @Quiver.Hom O V a b // f ∈ V₀ a b }) ↦ f.val) p q l r

end Restrict

end ImplicitDoubleCategory

end TauCeti
