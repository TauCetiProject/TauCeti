module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
public import Mathlib.CategoryTheory.Abelian.Exact

import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Anticommutativity of `Ext¹` connecting classes in a 3 × 3 diagram

For abelian categories `𝒜` and `ℬ` with `[HasExt ℬ]`, a short complex of functors
`S : ShortComplex (𝒜 ⥤ ℬ)` that is objectwise short exact (with `S.X₁` and `S.X₃` exact) and a
short exact sequence `T : ShortComplex 𝒜` produce a 3 × 3 diagram in `ℬ` whose row and column
extension classes compose in two ways inside `Ext²`. This file shows that those two composites
differ by a sign.

## Main results

* `CategoryTheory.ShortComplex.ShortExact.exists_cokernel_map_extClass`: given a short exact
  sequence `S` and a commutative square from `S.f` to a monomorphism `α`, there is a morphism
  `c : S.X₃ ⟶ cokernel α` comparing `S.extClass` with the extension class of
  `0 → A → B → cokernel α → 0`.
* `CategoryTheory.ShortComplex.ShortExact.extClass_anticomm`: in the 3 × 3 diagram obtained by
  applying an objectwise short exact sequence of functors `S : ShortComplex (𝒜 ⥤ ℬ)` to a short
  exact sequence `T : ShortComplex 𝒜`, the two diagrammatic composites in `Ext²` satisfy
  `(hT.map_of_exact S.X₃).extClass.comp (hS T.X₁).extClass rfl =
    -((hS T.X₃).extClass.comp (hT.map_of_exact S.X₁).extClass rfl)`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `src/Lib/PadicComparison/HodgeTate/ExtCocycles.lean`
(`exists_cokernel_map_extClass`, `extClass_anticomm`).
-/

public section

namespace CategoryTheory.ShortComplex.ShortExact

open CategoryTheory Limits Abelian.Ext pushout
open scoped ZeroObject

universe w v₁ u₁ v₂ u₂

section CokernelMap

variable {ℬ : Type u₂} [Category.{v₂} ℬ] [Abelian ℬ] [HasExt.{w} ℬ]

/-- Given a short exact sequence `S`, a monomorphism `α : A ⟶ B`, and morphisms `a : S.X₁ ⟶ A` and
`b : S.X₂ ⟶ B` with `a ≫ α = S.f ≫ b`, there is a morphism `c : S.X₃ ⟶ cokernel α` commuting with
the quotient maps such that `S.extClass` composed with `mk₀ a` equals `mk₀ c` composed with the
extension class of `0 → A → B → cokernel α → 0`. -/
theorem exists_cokernel_map_extClass {S : ShortComplex ℬ} (hS : S.ShortExact)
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

end CokernelMap

section Anticomm

variable {𝒜 : Type u₁} [Category.{v₁} 𝒜] [Abelian 𝒜]
  {ℬ : Type u₂} [Category.{v₂} ℬ] [Abelian ℬ] [HasExt.{w} ℬ]

/-- Let `S : ShortComplex (𝒜 ⥤ ℬ)` be an objectwise short exact sequence of functors where `S.X₁`
and `S.X₃` preserve finite limits and colimits, and let `T : ShortComplex 𝒜` be short exact. In
the resulting 3 × 3 diagram in `ℬ`, the two composites of `Ext¹` connecting classes from
`S.X₃.obj T.X₃` to `S.X₁.obj T.X₁` in `Ext²` differ by a sign. -/
theorem extClass_anticomm {T : ShortComplex 𝒜} (hT : T.ShortExact)
    (S : ShortComplex (𝒜 ⥤ ℬ))
    [PreservesFiniteLimits S.X₁] [PreservesFiniteColimits S.X₁]
    [PreservesFiniteLimits S.X₃] [PreservesFiniteColimits S.X₃]
    (hS : ∀ K : 𝒜, (S.map ((evaluation 𝒜 ℬ).obj K)).ShortExact) :
    (hT.map_of_exact S.X₃).extClass.comp (hS T.X₁).extClass (rfl : 1 + 1 = 2) =
      -(hS T.X₃).extClass.comp (hT.map_of_exact S.X₁).extClass rfl := by
  -- Exactness of `S.X₁`, `S.X₃` and objectwise short exactness imply `S.X₂` preserves zero.
  have hzero : IsZero (S.X₂.obj 0) :=
    (hS 0).exact.isZero_X₂
      ((Functor.map_isZero S.X₁ (isZero_zero 𝒜)).eq_of_src _ _)
      ((Functor.map_isZero S.X₃ (isZero_zero 𝒜)).eq_of_tgt _ _)
  have : S.X₂.PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_map_zero_object hzero.isoZero
  have h_mono (K : 𝒜) : Mono (S.f.app K) := (hS K).mono_f
  have h_epi (K : 𝒜) : Epi (S.g.app K) := (hS K).epi_g
  have h_epi_map (K : 𝒜) : Epi (S.map ((evaluation 𝒜 ℬ).obj K)).g := (hS K).epi_g
  have hT_mono : Mono T.f := hT.mono_f
  -- Factor both `Ext¹` classes ending in `S.X₁(T.X₁)` through the diagonal monomorphism `α`.
  let α : S.X₁.obj T.X₁ ⟶ S.X₂.obj T.X₂ := S.X₁.map T.f ≫ S.f.app T.X₂
  have hα : Mono α := mono_comp _ _
  obtain ⟨u, hu, hu_class⟩ :=
    (hS T.X₁).exists_cokernel_map_extClass α (𝟙 _) (S.X₂.map T.f) (by simp [α])
  obtain ⟨v, hv, hv_class⟩ :=
    (hT.map_of_exact S.X₁).exists_cokernel_map_extClass α (𝟙 _) (S.f.app T.X₂) (Category.id_comp α)
  -- Push the `T.X₃` row out along `v` to compare its `Ext¹` class with `inl`.
  obtain ⟨c, hc, hc_class⟩ :=
    (hS T.X₃).exists_cokernel_map_extClass (inl v (S.f.app T.X₃)) v (inr v (S.f.app T.X₃)) condition
  -- Descend the difference `π α ≫ inl - S.X₂(T.g) ≫ inr` across `S.g(T.X₂)`; this minus sign
  -- produces `-c` on the right and hence the sign in `Ext²`.
  have h_desc : S.f.app T.X₂ ≫ (cokernel.π α ≫ pushout.inl v (S.f.app T.X₃) -
      S.X₂.map T.g ≫ pushout.inr v (S.f.app T.X₃)) = 0 := by
    rw [Preadditive.comp_sub, ← reassoc_of% hv, condition, ← S.f.naturality_assoc,
      ShortComplex.map_g, sub_self]
  obtain ⟨b, hb⟩ := (hS T.X₂).exact.desc' _ h_desc
  dsimp only [ShortComplex.map_g, evaluation_obj_map] at hu hb hc
  have h_left : u ≫ pushout.inl v (S.f.app T.X₃) = S.X₃.map T.f ≫ b := by
    rw [← cancel_epi (S.g.app T.X₁), ← S.g.naturality_assoc]
    simp [reassoc_of% hu, hb, Preadditive.comp_sub, ← S.X₂.map_comp_assoc]
  have h_right : b ≫ cokernel.π (pushout.inl v (S.f.app T.X₃)) = S.X₃.map T.g ≫ (-c) := by
    rw [← cancel_epi (S.g.app T.X₂), Preadditive.comp_neg, Preadditive.comp_neg,
      ← S.g.naturality_assoc]
    simp [reassoc_of% hb, Preadditive.sub_comp, hc]
  have h_column : (hT.map_of_exact S.X₃).extClass.comp (mk₀ u) (add_zero 1) =
      (mk₀ (-c)).comp (ShortExact.mk (exact_cokernel (pushout.inl v (S.f.app T.X₃)))).extClass
        (zero_add 1) :=
    (hT.map_of_exact S.X₃).extClass_naturality ⟨exact_cokernel _⟩ ⟨u, b, -c, h_left, h_right⟩
  rw [comp_mk₀_id] at hu_class hv_class
  rw [hu_class, hv_class]
  simp only [← comp_assoc_of_second_deg_zero, h_column, hc_class, mk₀_neg, Abelian.Ext.neg_comp]

end Anticomm

end CategoryTheory.ShortComplex.ShortExact

end
