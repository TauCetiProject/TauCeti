/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
public import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Anticommutativity of `Ext¹` connecting classes in a 3 × 3 diagram

In an abelian category `ℬ` with `[HasExt ℬ]`, a 3 × 3 diagram `D : ShortComplex (ShortComplex ℬ)`
with short exact rows and short exact outer columns has two ways to compose `Ext¹` connecting
classes from `D.X₃.X₃` to `D.X₁.X₁` in `Ext²`. This file proves that those two composites differ
by a sign, and derives the functorial form for an objectwise short exact sequence of functors
`S : ShortComplex (𝒜 ⥤ ℬ)` applied to a short exact sequence `T : ShortComplex 𝒜`.

## Main results

* `CategoryTheory.ShortComplex.ShortExact.exists_cokernel_map_extClass`: given a short exact
  sequence `S` and a commutative square from `S.f` to a monomorphism `α`, there is a morphism
  `c : S.X₃ ⟶ cokernel α` comparing `S.extClass` with the extension class of
  `0 → A → B → cokernel α → 0`.
* `CategoryTheory.ShortComplex.extClass_anticomm`: for a 3 × 3 diagram
  `D : ShortComplex (ShortComplex ℬ)` with short exact rows `hrow₁`, `hrow₂`, `hrow₃` and short
  exact outer columns `hcol₁`, `hcol₃`, the two diagrammatic composites in `Ext²` satisfy
  `hcol₃.extClass.comp hrow₁.extClass rfl = -(hrow₃.extClass.comp hcol₁.extClass rfl)`.
* `CategoryTheory.ShortComplex.ShortExact.extClass_anticomm`: specialization to the 3 × 3 diagram
  obtained by applying an objectwise short exact sequence of functors `S : ShortComplex (𝒜 ⥤ ℬ)`
  (with `S.X₁`, `S.X₃` exact) to a short exact sequence `T : ShortComplex 𝒜`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `src/Lib/PadicComparison/HodgeTate/ExtCocycles.lean`
(`exists_cokernel_map_extClass`, `extClass_anticomm`).
-/

public section

namespace CategoryTheory.ShortComplex

open CategoryTheory Limits Abelian.Ext pushout
open scoped ZeroObject

universe w v₁ u₁ v₂ u₂

section Diagram

variable {ℬ : Type u₂} [Category.{v₂} ℬ] [Abelian ℬ] [HasExt.{w} ℬ]

/-- Given a short exact sequence `S`, a monomorphism `α : A ⟶ B`, and morphisms `a : S.X₁ ⟶ A` and
`b : S.X₂ ⟶ B` with `a ≫ α = S.f ≫ b`, there is a morphism `c : S.X₃ ⟶ cokernel α` commuting with
the quotient maps such that `S.extClass` composed with `mk₀ a` equals `mk₀ c` composed with the
extension class of `0 → A → B → cokernel α → 0`. -/
theorem ShortExact.exists_cokernel_map_extClass {S : ShortComplex ℬ} (hS : S.ShortExact)
    {A B : ℬ} (α : A ⟶ B) [Mono α] (a : S.X₁ ⟶ A) (b : S.X₂ ⟶ B)
    (h_square : a ≫ α = S.f ≫ b) :
    ∃ c : S.X₃ ⟶ cokernel α,
      S.g ≫ c = b ≫ cokernel.π α ∧
      hS.extClass.comp (mk₀ a) (add_zero 1) =
        (mk₀ c).comp (ShortExact.mk (exact_cokernel α)).extClass (zero_add 1) := by
  have hS_epi : Epi S.g := hS.epi_g
  obtain ⟨c, hc⟩ := hS.exact.desc' (b ≫ cokernel.π α)
    (by rw [← reassoc_of% h_square, cokernel.condition, Limits.comp_zero])
  exact ⟨c, hc, hS.extClass_naturality ⟨exact_cokernel α⟩ ⟨a, b, c, h_square, hc.symm⟩⟩

/-- In a 3 × 3 diagram `D : ShortComplex (ShortComplex ℬ)` whose three rows and two outer columns
are short exact, the two composites of `Ext¹` connecting classes from `D.X₃.X₃` to `D.X₁.X₁` in
`Ext²` differ by a sign. -/
theorem extClass_anticomm (D : ShortComplex (ShortComplex ℬ))
    (hrow₁ : D.X₁.ShortExact) (hrow₂ : D.X₂.ShortExact) (hrow₃ : D.X₃.ShortExact)
    (hcol₁ : (D.map π₁).ShortExact) (hcol₃ : (D.map π₃).ShortExact) :
    hcol₃.extClass.comp hrow₁.extClass (rfl : 1 + 1 = 2) =
      -(hrow₃.extClass.comp hcol₁.extClass rfl) := by
  have : Mono D.X₁.f := hrow₁.mono_f
  have : Mono D.X₂.f := hrow₂.mono_f
  have : Mono D.X₃.f := hrow₃.mono_f
  have : Epi D.X₁.g := hrow₁.epi_g
  have : Epi D.X₂.g := hrow₂.epi_g
  have : Mono D.f.τ₁ := hcol₁.mono_f
  -- Factor both `Ext¹` classes ending in `D.X₁.X₁` through the diagonal monomorphism `α`.
  let α : D.X₁.X₁ ⟶ D.X₂.X₂ := D.f.τ₁ ≫ D.X₂.f
  have : Mono α := mono_comp _ _
  obtain ⟨u, hu, hu_class⟩ :=
    hrow₁.exists_cokernel_map_extClass α (𝟙 _) D.f.τ₂ (by simp [α, D.f.comm₁₂])
  obtain ⟨v, hv, hv_class⟩ :=
    hcol₁.exists_cokernel_map_extClass α (𝟙 _) D.X₂.f (Category.id_comp α)
  -- Push the bottom row out along `v` to compare its `Ext¹` class with `inl`.
  obtain ⟨c, hc, hc_class⟩ :=
    hrow₃.exists_cokernel_map_extClass (inl v D.X₃.f) v (inr v D.X₃.f) condition
  -- Descend `π α ≫ inl - D.g.τ₂ ≫ inr` across `D.X₂.g`; this minus sign gives `-c` on the right.
  have h_desc : D.X₂.f ≫ (cokernel.π α ≫ pushout.inl v D.X₃.f -
      D.g.τ₂ ≫ pushout.inr v D.X₃.f) = 0 := by
    rw [Preadditive.comp_sub, ← reassoc_of% hv, condition, ← D.g.comm₁₂_assoc,
      ShortComplex.map_g, ShortComplex.π₁_map, sub_self]
  obtain ⟨b, hb⟩ := hrow₂.exact.desc' _ h_desc
  have hfg₂ : D.f.τ₂ ≫ D.g.τ₂ = 0 := congrArg Hom.τ₂ D.zero
  have h_left : u ≫ pushout.inl v D.X₃.f = D.f.τ₃ ≫ b := by
    rw [← cancel_epi D.X₁.g, ← D.f.comm₂₃_assoc]
    simp [reassoc_of% hu, hb, Preadditive.comp_sub, reassoc_of% hfg₂]
  have h_right : b ≫ cokernel.π (pushout.inl v D.X₃.f) = D.g.τ₃ ≫ (-c) := by
    rw [← cancel_epi D.X₂.g, Preadditive.comp_neg, Preadditive.comp_neg, ← D.g.comm₂₃_assoc]
    simp [reassoc_of% hb, Preadditive.sub_comp, hc]
  have h_column : hcol₃.extClass.comp (mk₀ u) (add_zero 1) =
      (mk₀ (-c)).comp (ShortExact.mk (exact_cokernel (pushout.inl v D.X₃.f))).extClass
        (zero_add 1) :=
    hcol₃.extClass_naturality ⟨exact_cokernel _⟩ ⟨u, b, -c, h_left, h_right⟩
  rw [comp_mk₀_id] at hu_class hv_class
  rw [hu_class, hv_class]
  simp only [← comp_assoc_of_second_deg_zero, h_column, hc_class, mk₀_neg, Abelian.Ext.neg_comp]

end Diagram

section Functor

variable {𝒜 : Type u₁} [Category.{v₁} 𝒜] [Abelian 𝒜]
  {ℬ : Type u₂} [Category.{v₂} ℬ] [Abelian ℬ] [HasExt.{w} ℬ]

/-- Specialization of `ShortComplex.extClass_anticomm` to the 3 × 3 diagram obtained by applying
an objectwise short exact sequence of functors `S : ShortComplex (𝒜 ⥤ ℬ)` (with `S.X₁`, `S.X₃`
exact) to a short exact sequence `T : ShortComplex 𝒜`. -/
theorem ShortExact.extClass_anticomm {T : ShortComplex 𝒜} (hT : T.ShortExact)
    (S : ShortComplex (𝒜 ⥤ ℬ))
    [PreservesFiniteLimits S.X₁] [PreservesFiniteColimits S.X₁]
    [PreservesFiniteLimits S.X₃] [PreservesFiniteColimits S.X₃]
    (hS : ∀ K : 𝒜, (S.map ((evaluation 𝒜 ℬ).obj K)).ShortExact) :
    (hT.map_of_exact S.X₃).extClass.comp (hS T.X₁).extClass (rfl : 1 + 1 = 2) =
      -(hS T.X₃).extClass.comp (hT.map_of_exact S.X₁).extClass rfl := by
  have hzero : IsZero (S.X₂.obj 0) :=
    (hS 0).exact.isZero_X₂
      ((Functor.map_isZero S.X₁ (isZero_zero 𝒜)).eq_of_src _ _)
      ((Functor.map_isZero S.X₃ (isZero_zero 𝒜)).eq_of_tgt _ _)
  have : S.X₂.PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_map_zero_object hzero.isoZero
  let D : ShortComplex (ShortComplex ℬ) :=
    { X₁ := S.map ((evaluation 𝒜 ℬ).obj T.X₁)
      X₂ := S.map ((evaluation 𝒜 ℬ).obj T.X₂)
      X₃ := S.map ((evaluation 𝒜 ℬ).obj T.X₃)
      f := S.mapNatTrans ((evaluation 𝒜 ℬ).map T.f)
      g := S.mapNatTrans ((evaluation 𝒜 ℬ).map T.g)
      zero := by
        ext <;> simp [← Functor.map_comp] }
  exact D.extClass_anticomm (hS T.X₁) (hS T.X₂) (hS T.X₃)
    (hT.map_of_exact S.X₁) (hT.map_of_exact S.X₃)

end Functor

end CategoryTheory.ShortComplex

end
