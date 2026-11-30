/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Biproducts
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.Homology.CommSq
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# Mayer–Vietoris exactness for preorder functors

For a functor `F : P ⥤ AddCommGrpCat` from a preorder `P` and a commutative square
`a ≤ b₁ ≤ c`, `a ≤ b₂ ≤ c` in `P`, this file defines the pointwise exactness predicate
`TauCeti.Preorder.IsMayerVietorisExact F l₁ l₂ h₁ h₂` and proves its equivalence with exactness of
the canonical short complex `(F.map_commSq …).shortComplex'`
(`TauCeti.Preorder.shortExact_map_commSq_shortComplex'_iff`).

## Main definitions

* `TauCeti.Preorder.IsMayerVietorisExact`: pointwise exactness of
  `0 → F a → F b₁ × F b₂ → F c → 0` for a functor `F : P ⥤ AddCommGrpCat` from a preorder.

## Main results

* `TauCeti.Preorder.shortExact_map_commSq_shortComplex'_iff`:
  `(F.map_commSq …).shortComplex'.ShortExact` is equivalent to `IsMayerVietorisExact`.

## Provenance

Adapted from `New.Variety.IsMayerVietorisExact` in
`src/Lib/Cohomology/ProperBaseChange/SubringSplitting.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti.Preorder

open CategoryTheory

universe u v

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

/-- The Mayer–Vietoris short complex `(F.map_commSq …).shortComplex'` of a preorder square is
short exact if and only if `IsMayerVietorisExact` holds. -/
theorem shortExact_map_commSq_shortComplex'_iff {P : Type v} [Preorder P]
    (F : P ⥤ AddCommGrpCat.{u}) {a b₁ b₂ c : P}
    (l₁ : a ≤ b₁) (l₂ : a ≤ b₂) (h₁ : b₁ ≤ c) (h₂ : b₂ ≤ c) :
    (CommSq.shortComplex' (F.map_commSq
      (CommSq.mk (Subsingleton.elim (l₁.hom ≫ h₁.hom) (l₂.hom ≫ h₂.hom))))).ShortExact ↔
      IsMayerVietorisExact F l₁ l₂ h₁ h₂ := by
  let S := (F.map_commSq
    (CommSq.mk (Subsingleton.elim (l₁.hom ≫ h₁.hom) (l₂.hom ≫ h₂.hom)))).shortComplex'
  let e := AddCommGrpCat.biprodIsoProd (F.obj b₁) (F.obj b₂)
  have hf_eq (z : F.obj a) : e.hom (S.f z) = (F.map l₁.hom z, F.map l₂.hom z) := by
    have hfst := congrArg (fun φ : F.obj a ⟶ F.obj b₁ ↦ φ z)
      (by simp [S, CommSq.shortComplex'] : S.f ≫ Limits.biprod.fst = F.map l₁.hom)
    have hsnd := congrArg (fun φ : F.obj a ⟶ F.obj b₂ ↦ φ z)
      (by simp [S, CommSq.shortComplex'] : S.f ≫ Limits.biprod.snd = F.map l₂.hom)
    refine Prod.ext ?_ ?_
    · calc (e.hom (S.f z)).1
          = (e.inv ≫ Limits.biprod.fst) (e.hom (S.f z)) := by
            simp [e, AddCommGrpCat.biprodIsoProd_inv_comp_fst]
        _ = (S.f ≫ e.hom ≫ e.inv ≫ Limits.biprod.fst) z := rfl
        _ = (S.f ≫ Limits.biprod.fst) z := by simp
        _ = F.map l₁.hom z := hfst
    · calc (e.hom (S.f z)).2
          = (e.inv ≫ Limits.biprod.snd) (e.hom (S.f z)) := by
            simp [e, AddCommGrpCat.biprodIsoProd_inv_comp_snd]
        _ = (S.f ≫ e.hom ≫ e.inv ≫ Limits.biprod.snd) z := rfl
        _ = (S.f ≫ Limits.biprod.snd) z := by simp
        _ = F.map l₂.hom z := hsnd
  have hg_eq (p : F.obj b₁ × F.obj b₂) : S.g (e.inv p) = F.map h₁.hom p.1 - F.map h₂.hom p.2 := by
    have hcomp : e.inv ≫ S.g = AddCommGrpCat.ofHom (AddMonoidHom.fst _ _) ≫ F.map h₁.hom +
        AddCommGrpCat.ofHom (AddMonoidHom.snd _ _) ≫ (-F.map h₂.hom) := by
      simpa [S, CommSq.shortComplex', e] using
        AddCommGrpCat.biprodIsoProd_inv_comp_desc (F.map h₁.hom) (-F.map h₂.hom)
    have h := congrArg (fun φ : AddCommGrpCat.of (F.obj b₁ × F.obj b₂) ⟶ F.obj c ↦ φ p) hcomp
    simpa [ConcreteCategory.comp_apply, sub_eq_add_neg] using h
  have he_inj : Function.Injective e.hom := fun x y hxy ↦ by
    have := congrArg e.inv hxy
    simpa [← ConcreteCategory.comp_apply] using this
  have he_surj : Function.Surjective e.inv := fun w ↦
    ⟨e.hom w, by simp [← ConcreteCategory.comp_apply]⟩
  constructor
  · intro h
    have hinj : Function.Injective S.f := (AddCommGrpCat.mono_iff_injective S.f).mp h.mono_f
    have hsurj : Function.Surjective S.g := (AddCommGrpCat.epi_iff_surjective S.g).mp h.epi_g
    have hexact := (ShortComplex.ab_exact_iff S).mp h.exact
    refine ⟨fun x hx₁ hx₂ ↦ hinj (he_inj ?_), fun x y hxy ↦ ?_, fun z ↦ ?_⟩
    · rw [hf_eq, hx₁, hx₂, map_zero, map_zero]; rfl
    · obtain ⟨f, hfx⟩ := hexact (e.inv (x, y)) (by rw [hg_eq]; exact sub_eq_zero.mpr hxy)
      have hpair : (F.map l₁.hom f, F.map l₂.hom f) = (x, y) := by
        rw [← hf_eq, hfx]
        simp [← ConcreteCategory.comp_apply]
      exact ⟨f, congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
    · obtain ⟨w, rfl⟩ := hsurj z
      obtain ⟨⟨x, y⟩, rfl⟩ := he_surj w
      exact ⟨x, y, hg_eq (x, y)⟩
  · intro h
    have : Mono S.f := (AddCommGrpCat.mono_iff_injective S.f).mpr <|
      (injective_iff_map_eq_zero S.f.hom).mpr fun x hx ↦ by
        have h0 : (F.map l₁.hom x, F.map l₂.hom x) = (0, 0) := by
          rw [← hf_eq, hx, map_zero]; rfl
        exact h.eq_zero x (congrArg Prod.fst h0) (congrArg Prod.snd h0)
    have : Epi S.g := (AddCommGrpCat.epi_iff_surjective S.g).mpr fun z ↦ by
      obtain ⟨x, y, rfl⟩ := h.exists_eq_sub z
      exact ⟨e.inv (x, y), hg_eq (x, y)⟩
    refine ShortComplex.ShortExact.mk ((ShortComplex.ab_exact_iff S).mpr fun w hw ↦ ?_)
    obtain ⟨⟨x, y⟩, rfl⟩ := he_surj w
    rw [hg_eq] at hw
    obtain ⟨f, hf₁, hf₂⟩ := h.exists_glue x y (sub_eq_zero.mp hw)
    refine ⟨f, he_inj ?_⟩
    rw [hf_eq, hf₁, hf₂]
    symm
    simp [← ConcreteCategory.comp_apply]

end TauCeti.Preorder
