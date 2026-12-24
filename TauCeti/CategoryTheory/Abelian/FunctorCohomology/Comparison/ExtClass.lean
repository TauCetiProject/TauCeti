/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison

/-!
# Comparison maps on boundary classes

Two formulas for the comparison map `Functor.extComparison` along `φ : C' ⥤ C` on Yoneda products
with the class of a short exact sequence `S` of functors on `C`, given a map
`f : S' ⟶ S.map (whiskeringLeft φ)` from a short exact sequence `S'` on `C'`: the restricted class
is computed by `S'` (`ShortComplex.ShortExact.extClass_naturality`).

## Main statements

* `CategoryTheory.Functor.extComparison_extClass_comp_mk₀_comp_extClass`: the comparison of
  `[S] ∘ c ∘ [U]` along `(φ, 𝟙, f.τ₃)` is `[S'] ∘ (f.τ₁ ≫ φ c) ∘ [U restricted to φ]`.
* `CategoryTheory.Functor.extComparison_mk₀_comp_extClass_comp_mk₀`: the comparison of
  `ι ∘ [S] ∘ ω` along `(φ, β, α)`, for `f.τ₃ = α ≫ φ ι`, is `[S'] ∘ (f.τ₁ ≫ φ ω ≫ β)`.
-/

public section

open CategoryTheory Abelian

universe t t' u

namespace CategoryTheory.Functor

open TauCeti

variable {C : Type*} [Category* C] {C' : Type*} [Category* C']
  [HasExt.{t} (C ⥤ AddCommGrpCat.{u})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{u})]

/-- **Restricting a Yoneda product with a boundary class.** Let `S` and `U` be short exact
sequences of functors on `C`, `c : S.X₁ ⟶ U.X₃`, and `f : S' ⟶ S.map (whiskeringLeft φ)` a map
from a short exact sequence on `C'`. Restricting `[S] ∘ c ∘ [U]` along `φ` and pulling back along
`f.τ₃` gives `[S'] ∘ (f.τ₁ ≫ φ c) ∘ [U restricted to φ]`. -/
theorem extComparison_extClass_comp_mk₀_comp_extClass (φ : C' ⥤ C)
    {S U : ShortComplex (C ⥤ AddCommGrpCat.{u})} (hS : S.ShortExact) (hU : U.ShortExact)
    {S' : ShortComplex (C' ⥤ AddCommGrpCat.{u})} (hS' : S'.ShortExact)
    (f : S' ⟶ S.map ((whiskeringLeft C' C AddCommGrpCat.{u}).obj φ)) (c : S.X₁ ⟶ U.X₃) :
    extComparison.{t, t'} φ (𝟙 (φ ⋙ U.X₁)) f.τ₃ 2
        (hS.extClass.comp ((Ext.mk₀ c).comp hU.extClass (zero_add 1)) (by norm_num)) =
      hS'.extClass.comp ((Ext.mk₀ (f.τ₁ ≫ φ.whiskerLeft c)).comp
        (hU.map_of_exact ((whiskeringLeft C' C AddCommGrpCat.{u}).obj φ)).extClass (zero_add 1))
        (by norm_num) := by
  have hnat := hS'.extClass_naturality
    (hS.map_of_exact ((whiskeringLeft C' C AddCommGrpCat.{u}).obj φ)) f
  rw [extComparison_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_extClass]
  -- `𝟙 (φ ⋙ U.X₁)` is the identity of `((whiskeringLeft C' C _).obj φ).obj U.X₁`.
  erw [Ext.comp_mk₀_id]
  rw [← Ext.comp_assoc _ _ _ (zero_add 1) (by norm_num) (by norm_num), ← hnat,
    Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀_assoc, whiskeringLeft_obj_map]

/-- **Restricting a boundary class.** Let `x = ι ∘ [S] ∘ ω` for a short exact sequence `S` of
functors on `C`, `ι : N ⟶ S.X₃` and `ω : S.X₁ ⟶ F`. If `f : S' ⟶ S.map (whiskeringLeft φ)` is a map
from a short exact sequence on `C'` with `f.τ₃ = α ≫ φ ι`, then the comparison of `x` along
`(φ, β, α)` is `[S'] ∘ (f.τ₁ ≫ φ ω ≫ β)`. -/
theorem extComparison_mk₀_comp_extClass_comp_mk₀ (φ : C' ⥤ C)
    {S : ShortComplex (C ⥤ AddCommGrpCat.{u})} (hS : S.ShortExact)
    {S' : ShortComplex (C' ⥤ AddCommGrpCat.{u})} (hS' : S'.ShortExact)
    {N F : C ⥤ AddCommGrpCat.{u}} {F' : C' ⥤ AddCommGrpCat.{u}} (β : φ ⋙ F ⟶ F')
    (α : S'.X₃ ⟶ φ ⋙ N) (ι : N ⟶ S.X₃) (ω : S.X₁ ⟶ F)
    (f : S' ⟶ S.map ((whiskeringLeft C' C AddCommGrpCat.{u}).obj φ))
    (hf : f.τ₃ = α ≫ φ.whiskerLeft ι) :
    extComparison.{t, t'} φ β α 1
        ((Ext.mk₀ ι).comp (hS.extClass.comp (Ext.mk₀ ω) (add_zero 1)) (zero_add 1)) =
      hS'.extClass.comp (Ext.mk₀ (f.τ₁ ≫ φ.whiskerLeft ω ≫ β)) (add_zero 1) := by
  have hnat := hS'.extClass_naturality
    (hS.map_of_exact ((whiskeringLeft C' C AddCommGrpCat.{u}).obj φ)) f
  rw [extComparison_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_extClass,
    Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    Ext.mk₀_comp_mk₀_assoc, whiskeringLeft_obj_map, whiskeringLeft_obj_map, ← hf,
    ← Ext.comp_assoc _ _ _ (zero_add 1) (add_zero 1) (by norm_num), ← hnat,
    Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]

end CategoryTheory.Functor
