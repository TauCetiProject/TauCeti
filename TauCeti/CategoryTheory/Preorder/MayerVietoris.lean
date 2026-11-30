/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# Mayer–Vietoris exactness for preorder functors

For a functor `F : P ⥤ AddCommGrpCat` from a preorder `P` and a commutative square
`a ≤ b₁ ≤ c`, `a ≤ b₂ ≤ c` in `P`, this file defines the canonical Mayer–Vietoris short complex
`TauCeti.Preorder.mayerVietorisShortComplex F l₁ l₂ h₁ h₂` (`F a ⟶ F b₁ × F b₂ ⟶ F c`), the
pointwise exactness predicate `TauCeti.Preorder.IsMayerVietorisExact F l₁ l₂ h₁ h₂`, and proves
their equivalence (`TauCeti.Preorder.shortExact_mayerVietorisShortComplex_iff`).

## Main definitions

* `TauCeti.Preorder.mayerVietorisShortComplex`: the short complex `F a ⟶ F b₁ × F b₂ ⟶ F c` with
  `x ↦ (F l₁ x, F l₂ x)` and `(x, y) ↦ F h₁ x - F h₂ y`.
* `TauCeti.Preorder.IsMayerVietorisExact`: pointwise exactness of
  `0 → F a → F b₁ × F b₂ → F c → 0` for a functor `F : P ⥤ AddCommGrpCat` from a preorder.

## Main results

* `TauCeti.Preorder.shortExact_mayerVietorisShortComplex_iff`:
  `(mayerVietorisShortComplex …).ShortExact` is equivalent to `IsMayerVietorisExact`.

## Provenance

Adapted from `New.Variety.IsMayerVietorisExact` in
`src/Lib/Cohomology/ProperBaseChange/SubringSplitting.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti.Preorder

open CategoryTheory

universe u v

/-- The canonical Mayer–Vietoris short complex `F a ⟶ F b₁ × F b₂ ⟶ F c` for a functor
`F : P ⥤ AddCommGrpCat` from a preorder `P` and `a ≤ b₁ ≤ c`, `a ≤ b₂ ≤ c`. -/
-- Exposed so `X₁`, `X₂`, `X₃` are definitionally visible in `mayerVietorisShortComplex_f_apply`
-- and `mayerVietorisShortComplex_g_apply` without `eqToHom` under Lean's `module` system.
@[expose]
def mayerVietorisShortComplex {P : Type v} [Preorder P] (F : P ⥤ AddCommGrpCat.{u})
    {a b₁ b₂ c : P} (l₁ : a ≤ b₁) (l₂ : a ≤ b₂) (h₁ : b₁ ≤ c) (h₂ : b₂ ≤ c) :
    ShortComplex AddCommGrpCat.{u} where
  X₁ := F.obj a
  X₂ := AddCommGrpCat.of (F.obj b₁ × F.obj b₂)
  X₃ := F.obj c
  f := AddCommGrpCat.ofHom ((F.map l₁.hom).hom.prod (F.map l₂.hom).hom)
  g := AddCommGrpCat.ofHom
    ((F.map h₁.hom).hom.comp (AddMonoidHom.fst _ _) -
      (F.map h₂.hom).hom.comp (AddMonoidHom.snd _ _))
  zero := by
    ext x
    have hcomp : F.map h₁.hom (F.map l₁.hom x) = F.map h₂.hom (F.map l₂.hom x) := by
      rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← ConcreteCategory.comp_apply, ← F.map_comp,
        Subsingleton.elim (l₁.hom ≫ h₁.hom) (l₂.hom ≫ h₂.hom)]
    simp [hcomp]

/-- The first object of `mayerVietorisShortComplex F l₁ l₂ h₁ h₂` is `F.obj a`. -/
@[simp]
theorem mayerVietorisShortComplex_X₁ {P : Type v} [Preorder P] (F : P ⥤ AddCommGrpCat.{u})
    {a b₁ b₂ c : P} (l₁ : a ≤ b₁) (l₂ : a ≤ b₂) (h₁ : b₁ ≤ c) (h₂ : b₂ ≤ c) :
    (mayerVietorisShortComplex F l₁ l₂ h₁ h₂).X₁ = F.obj a :=
  (rfl)

/-- The middle object of `mayerVietorisShortComplex F l₁ l₂ h₁ h₂` is `F.obj b₁ × F.obj b₂`. -/
@[simp]
theorem mayerVietorisShortComplex_X₂ {P : Type v} [Preorder P] (F : P ⥤ AddCommGrpCat.{u})
    {a b₁ b₂ c : P} (l₁ : a ≤ b₁) (l₂ : a ≤ b₂) (h₁ : b₁ ≤ c) (h₂ : b₂ ≤ c) :
    (mayerVietorisShortComplex F l₁ l₂ h₁ h₂).X₂ = AddCommGrpCat.of (F.obj b₁ × F.obj b₂) :=
  (rfl)

/-- The third object of `mayerVietorisShortComplex F l₁ l₂ h₁ h₂` is `F.obj c`. -/
@[simp]
theorem mayerVietorisShortComplex_X₃ {P : Type v} [Preorder P] (F : P ⥤ AddCommGrpCat.{u})
    {a b₁ b₂ c : P} (l₁ : a ≤ b₁) (l₂ : a ≤ b₂) (h₁ : b₁ ≤ c) (h₂ : b₂ ≤ c) :
    (mayerVietorisShortComplex F l₁ l₂ h₁ h₂).X₃ = F.obj c :=
  (rfl)

/-- The first map of `mayerVietorisShortComplex` sends `x` to `(F.map l₁.hom x, F.map l₂.hom x)`. -/
@[simp]
theorem mayerVietorisShortComplex_f_apply {P : Type v} [Preorder P] (F : P ⥤ AddCommGrpCat.{u})
    {a b₁ b₂ c : P} (l₁ : a ≤ b₁) (l₂ : a ≤ b₂) (h₁ : b₁ ≤ c) (h₂ : b₂ ≤ c) (x : F.obj a) :
    (mayerVietorisShortComplex F l₁ l₂ h₁ h₂).f x = (F.map l₁.hom x, F.map l₂.hom x) :=
  (rfl)

/-- The second map of `mayerVietorisShortComplex` sends `(x, y)` to
`F.map h₁.hom x - F.map h₂.hom y`. -/
@[simp]
theorem mayerVietorisShortComplex_g_apply {P : Type v} [Preorder P] (F : P ⥤ AddCommGrpCat.{u})
    {a b₁ b₂ c : P} (l₁ : a ≤ b₁) (l₂ : a ≤ b₂) (h₁ : b₁ ≤ c) (h₂ : b₂ ≤ c)
    (p : F.obj b₁ × F.obj b₂) :
    (mayerVietorisShortComplex F l₁ l₂ h₁ h₂).g p = F.map h₁.hom p.1 - F.map h₂.hom p.2 :=
  (rfl)

/-- Exactness of the Mayer–Vietoris sequence `0 → F a → F b₁ × F b₂ → F c → 0` for a functor
`F : P ⥤ AddCommGrpCat` from a preorder `P` and `a ≤ b₁ ≤ c`, `a ≤ b₂ ≤ c`. -/
structure IsMayerVietorisExact {P : Type v} [Preorder P] (F : P ⥤ AddCommGrpCat.{u})
    {a b₁ b₂ c : P} (l₁ : a ≤ b₁) (l₂ : a ≤ b₂) (h₁ : b₁ ≤ c) (h₂ : b₂ ≤ c) : Prop where
  /-- Injectivity on the left: an element vanishing in `F b₁` and `F b₂` is zero. -/
  eq_zero (f : F.obj a) (hf₁ : F.map l₁.hom f = 0) (hf₂ : F.map l₂.hom f = 0) : f = 0
  /-- Exactness in the middle: compatible elements of `F b₁` and `F b₂` come from `F a`. -/
  exists_glue (x : F.obj b₁) (y : F.obj b₂) (hxy : F.map h₁.hom x = F.map h₂.hom y) :
    ∃ f : F.obj a, F.map l₁.hom f = x ∧ F.map l₂.hom f = y
  /-- Surjectivity on the right: every element of `F c` is a difference. -/
  exists_eq_sub (z : F.obj c) :
    ∃ (x : F.obj b₁) (y : F.obj b₂), z = F.map h₁.hom x - F.map h₂.hom y

/-- The canonical Mayer–Vietoris short complex is short exact if and only if
`IsMayerVietorisExact` holds. -/
theorem shortExact_mayerVietorisShortComplex_iff {P : Type v} [Preorder P]
    (F : P ⥤ AddCommGrpCat.{u}) {a b₁ b₂ c : P}
    (l₁ : a ≤ b₁) (l₂ : a ≤ b₂) (h₁ : b₁ ≤ c) (h₂ : b₂ ≤ c) :
    (mayerVietorisShortComplex F l₁ l₂ h₁ h₂).ShortExact ↔
      IsMayerVietorisExact F l₁ l₂ h₁ h₂ := by
  let S := mayerVietorisShortComplex F l₁ l₂ h₁ h₂
  constructor
  · intro h
    have hinj : Function.Injective S.f := (AddCommGrpCat.mono_iff_injective S.f).mp h.mono_f
    have hsurj : Function.Surjective S.g := (AddCommGrpCat.epi_iff_surjective S.g).mp h.epi_g
    have hexact := (ShortComplex.ab_exact_iff S).mp h.exact
    refine ⟨fun x hx₁ hx₂ ↦ hinj ?_, fun x y hxy ↦ ?_, fun z ↦ ?_⟩
    · exact Prod.ext (by simpa [S] using hx₁) (by simpa [S] using hx₂)
    · obtain ⟨f, hfx⟩ := hexact (x, y) (by
        rw [mayerVietorisShortComplex_g_apply]; exact sub_eq_zero.mpr hxy)
      exact ⟨f, congrArg Prod.fst hfx, congrArg Prod.snd hfx⟩
    · obtain ⟨⟨x, y⟩, hxy⟩ := hsurj z
      exact ⟨x, y, hxy.symm⟩
  · intro h
    have : Mono S.f := (AddCommGrpCat.mono_iff_injective S.f).mpr <|
      (injective_iff_map_eq_zero S.f.hom).mpr fun x hx ↦
        h.eq_zero x (congrArg Prod.fst hx) (congrArg Prod.snd hx)
    have : Epi S.g := (AddCommGrpCat.epi_iff_surjective S.g).mpr fun z ↦ by
      obtain ⟨x, y, rfl⟩ := h.exists_eq_sub z
      exact ⟨(x, y), rfl⟩
    refine ShortComplex.ShortExact.mk ((ShortComplex.ab_exact_iff S).mpr fun ⟨x, y⟩ hxy ↦ ?_)
    obtain ⟨f, hf₁, hf₂⟩ := h.exists_glue x y (sub_eq_zero.mp hxy)
    exact ⟨f, Prod.ext hf₁ hf₂⟩

end TauCeti.Preorder
