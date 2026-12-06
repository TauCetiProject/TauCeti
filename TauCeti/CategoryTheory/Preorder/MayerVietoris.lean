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
`CategoryTheory.Functor.IsMayerVietorisExact F l₁ l₂ h₁ h₂` and proves its equivalence with
exactness of the canonical short complex `(F.map_commSq …).shortComplex'`
(`CategoryTheory.Functor.shortExact_map_commSq_shortComplex'_iff`).

## Main definitions

* `CategoryTheory.Functor.IsMayerVietorisExact`: pointwise exactness of
  `0 → F a → F b₁ × F b₂ → F c → 0` for a functor `F : P ⥤ AddCommGrpCat` from a preorder.

## Main results

* `CategoryTheory.Functor.shortExact_map_commSq_shortComplex'_iff`:
  `(F.map_commSq …).shortComplex'.ShortExact` is equivalent to `IsMayerVietorisExact`.
* `CategoryTheory.Functor.commSq_map_homOfLE_inf_sup`: the commutative square
  `Q(A ⊓ B) → Q(A), Q(B) → Q(A ⊔ B)` induced by a functor `Q : P ⥤ 𝒜` from a lattice.

## Provenance

Adapted from `New.Variety.IsMayerVietorisExact` in
`src/Lib/Cohomology/ProperBaseChange/SubringSplitting.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace CategoryTheory.Functor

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

/-- Under `biprodIsoProd`, the left map of the Mayer–Vietoris short complex is
`z ↦ (F.map l₁.hom z, F.map l₂.hom z)`. -/
private theorem map_commSq_shortComplex'_f_apply {P : Type v} [Preorder P]
    (F : P ⥤ AddCommGrpCat.{u}) {a b₁ b₂ c : P}
    (l₁ : a ≤ b₁) (l₂ : a ≤ b₂) (h₁ : b₁ ≤ c) (h₂ : b₂ ≤ c) (z : F.obj a) :
    (AddCommGrpCat.biprodIsoProd (F.obj b₁) (F.obj b₂)).hom
        ((F.map_commSq
          (CommSq.mk (Subsingleton.elim (l₁.hom ≫ h₁.hom) (l₂.hom ≫ h₂.hom)))).shortComplex'.f z) =
      (F.map l₁.hom z, F.map l₂.hom z) := by
  let S := (F.map_commSq
    (CommSq.mk (Subsingleton.elim (l₁.hom ≫ h₁.hom) (l₂.hom ≫ h₂.hom)))).shortComplex'
  let e := AddCommGrpCat.biprodIsoProd (F.obj b₁) (F.obj b₂)
  have hproj {X : AddCommGrpCat} (π : F.obj b₁ ⊞ F.obj b₂ ⟶ X) {g : F.obj a ⟶ X}
      (h : S.f ≫ π = g) : (e.inv ≫ π) (e.hom (S.f z)) = g z := by
    rw [← ConcreteCategory.comp_apply, ← Category.assoc, Iso.hom_inv_id, Category.id_comp,
      ← ConcreteCategory.comp_apply, h]
  refine Prod.ext ?_ ?_
  · simpa [S, e, AddCommGrpCat.biprodIsoProd_inv_comp_fst] using
      hproj Limits.biprod.fst (by simp [S, CommSq.shortComplex'])
  · simpa [S, e, AddCommGrpCat.biprodIsoProd_inv_comp_snd] using
      hproj Limits.biprod.snd (by simp [S, CommSq.shortComplex'])

/-- Under `biprodIsoProd`, the right map of the Mayer–Vietoris short complex is
`(x, y) ↦ F.map h₁.hom x - F.map h₂.hom y`. -/
private theorem map_commSq_shortComplex'_g_apply {P : Type v} [Preorder P]
    (F : P ⥤ AddCommGrpCat.{u}) {a b₁ b₂ c : P}
    (l₁ : a ≤ b₁) (l₂ : a ≤ b₂) (h₁ : b₁ ≤ c) (h₂ : b₂ ≤ c) (p : F.obj b₁ × F.obj b₂) :
    (F.map_commSq
        (CommSq.mk (Subsingleton.elim (l₁.hom ≫ h₁.hom) (l₂.hom ≫ h₂.hom)))).shortComplex'.g
        ((AddCommGrpCat.biprodIsoProd (F.obj b₁) (F.obj b₂)).inv p) =
      F.map h₁.hom p.1 - F.map h₂.hom p.2 := by
  let S := (F.map_commSq
    (CommSq.mk (Subsingleton.elim (l₁.hom ≫ h₁.hom) (l₂.hom ≫ h₂.hom)))).shortComplex'
  let e := AddCommGrpCat.biprodIsoProd (F.obj b₁) (F.obj b₂)
  have hcomp : e.inv ≫ S.g = AddCommGrpCat.ofHom (AddMonoidHom.fst _ _) ≫ F.map h₁.hom +
      AddCommGrpCat.ofHom (AddMonoidHom.snd _ _) ≫ (-F.map h₂.hom) := by
    simpa [S, CommSq.shortComplex', e] using
      AddCommGrpCat.biprodIsoProd_inv_comp_desc (F.map h₁.hom) (-F.map h₂.hom)
  have h := congrArg (fun φ : AddCommGrpCat.of (F.obj b₁ × F.obj b₂) ⟶ F.obj c ↦ φ p) hcomp
  simpa [S, e, ConcreteCategory.comp_apply, sub_eq_add_neg] using h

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
  have hf_eq := map_commSq_shortComplex'_f_apply F l₁ l₂ h₁ h₂
  have hg_eq := map_commSq_shortComplex'_g_apply F l₁ l₂ h₁ h₂
  have he_inj : Function.Injective e.hom := fun x y hxy ↦ by
    have := congrArg e.inv hxy
    simpa [← ConcreteCategory.comp_apply] using this
  have he_surj : Function.Surjective e.inv := fun w ↦
    ⟨e.hom w, by simp [← ConcreteCategory.comp_apply]⟩
  constructor
  · -- Forward direction: unpack `ShortExact` through `biprodIsoProd`.
    intro h
    have hinj : Function.Injective S.f := (AddCommGrpCat.mono_iff_injective S.f).mp h.mono_f
    have hsurj : Function.Surjective S.g := (AddCommGrpCat.epi_iff_surjective S.g).mp h.epi_g
    have hexact := (ShortComplex.ab_exact_iff S).mp h.exact
    refine ⟨fun x hx₁ hx₂ ↦ hinj (he_inj ?_), fun x y hxy ↦ ?_, fun z ↦ ?_⟩
    · rw [hf_eq, hx₁, hx₂, map_zero, map_zero, Prod.mk_zero_zero]
    · obtain ⟨f, hfx⟩ := hexact (e.inv (x, y)) (by rw [hg_eq]; exact sub_eq_zero.mpr hxy)
      have hpair : (F.map l₁.hom f, F.map l₂.hom f) = (x, y) := by
        rw [← hf_eq, hfx, ← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]
      exact ⟨f, congrArg _root_.Prod.fst hpair, congrArg _root_.Prod.snd hpair⟩
    · obtain ⟨w, rfl⟩ := hsurj z
      obtain ⟨⟨x, y⟩, rfl⟩ := he_surj w
      exact ⟨x, y, hg_eq (x, y)⟩
  · -- Reverse direction: derive `Mono S.f`, `Epi S.g`, and exactness from `IsMayerVietorisExact`.
    intro h
    have : Mono S.f := (AddCommGrpCat.mono_iff_injective S.f).mpr <|
      (injective_iff_map_eq_zero S.f.hom).mpr fun x hx ↦ by
        have h0 : (F.map l₁.hom x, F.map l₂.hom x) = (0, 0) := by
          rw [← hf_eq, hx, map_zero, Prod.mk_zero_zero]
        exact h.eq_zero x (congrArg _root_.Prod.fst h0) (congrArg _root_.Prod.snd h0)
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

/-- The commutative square `Q(A ⊓ B) → Q(A), Q(B) → Q(A ⊔ B)` induced by a functor `Q : P ⥤ 𝒜`
from a lattice `P`. -/
theorem commSq_map_homOfLE_inf_sup {P : Type*} [Lattice P] {𝒜 : Type*} [Category* 𝒜]
    (Q : P ⥤ 𝒜) (A B : P) :
    CommSq (Q.map (homOfLE (inf_le_left : A ⊓ B ≤ A)))
      (Q.map (homOfLE (inf_le_right : A ⊓ B ≤ B)))
      (Q.map (homOfLE (le_sup_left : A ≤ A ⊔ B)))
      (Q.map (homOfLE (le_sup_right : B ≤ A ⊔ B))) :=
  ⟨by rw [← Q.map_comp, ← Q.map_comp, homOfLE_comp, homOfLE_comp]⟩

end CategoryTheory.Functor
