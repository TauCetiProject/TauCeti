/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison

/-!
# Comparison maps on boundary classes

The comparison map `Functor.extComparison` along `φ : C' ⥤ C` on a Yoneda product with the class
of a short exact sequence `S` of functors on `C`, given a map `f : S' ⟶ S.map (whiskeringLeft φ)`
from a short exact sequence `S'` on `C'`: the restricted class is computed by `S'`
(`ShortComplex.ShortExact.extClass_naturality`). We also give such maps `f` for the sequences
`ℤ[U] → ℤ[Y] → ℤ[Y] / ℤ[U]` of subfunctors.

## Main definitions and statements

* `CategoryTheory.Functor.extComparison_extClass_comp`: the comparison of `[S] ∘ y` along
  `(φ, β, f.τ₃)` is `[S'] ∘` the comparison of `y` along `(φ, β, f.τ₁)`.
* `CategoryTheory.Functor.extComparison_extClass_comp_mk₀_comp_extClass`: the comparison of
  `[S] ∘ c ∘ [U]` along `(φ, 𝟙, f.τ₃)` is `[S'] ∘ (f.τ₁ ≫ φ c) ∘ [U restricted to φ]`.
* `CategoryTheory.Functor.extComparison_mk₀_comp_extClass_comp_mk₀`: the comparison of
  `ι ∘ [S] ∘ ω` along `(φ, β, α)`, for `f.τ₃ = α ≫ φ ι`, is `[S'] ∘ (f.τ₁ ≫ φ ω ≫ β)`.
* `CategoryTheory.Subfunctor.whiskerLeftFreeShortComplexHom`: for `U : Subfunctor Y` and
  `a : A ⟶ H ⋙ G`, the map from the sequence of `U` restricted along `A` to the sequence of
  `U.whiskerLeft G` restricted along `H`, with legs `whiskerLeftFreeShortComplexHom_τ₁`,
  `whiskerLeftFreeShortComplexHom_τ₂` and `whiskerLeftFreeShortComplexHom_τ₃`.
-/

public section

open CategoryTheory Abelian Limits

universe t t' u

namespace CategoryTheory.Functor

open TauCeti

variable {C : Type*} [Category* C] {C' : Type*} [Category* C']
  [HasExt.{t} (C ⥤ AddCommGrpCat.{u})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{u})]

/-- **Restricting a Yoneda product with a boundary class.** Let `S` be a short exact sequence of
functors on `C` and `f : S' ⟶ S.map (whiskeringLeft φ)` a map from a short exact sequence on `C'`.
The comparison of `[S] ∘ y` along `(φ, β, f.τ₃)` is `[S']` followed by the comparison of `y` along
`(φ, β, f.τ₁)`. -/
theorem extComparison_extClass_comp (φ : C' ⥤ C)
    {S : ShortComplex (C ⥤ AddCommGrpCat.{u})} (hS : S.ShortExact)
    {S' : ShortComplex (C' ⥤ AddCommGrpCat.{u})} (hS' : S'.ShortExact)
    (f : S' ⟶ S.map ((whiskeringLeft C' C AddCommGrpCat.{u}).obj φ))
    {F : C ⥤ AddCommGrpCat.{u}} {F' : C' ⥤ AddCommGrpCat.{u}} (β : φ ⋙ F ⟶ F') {n m : ℕ}
    (y : Ext.{t} S.X₁ F n) (h : 1 + n = m) :
    extComparison.{t, t'} φ β f.τ₃ m (hS.extClass.comp y h) =
      hS'.extClass.comp (extComparison.{t, t'} φ β f.τ₁ n y) h := by
  have hnat := hS'.extClass_naturality
    (hS.map_of_exact ((whiskeringLeft C' C AddCommGrpCat.{u}).obj φ)) f
  rw [extComparison_apply, extComparison_apply, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_extClass, Ext.comp_assoc_of_third_deg_zero,
    ← Ext.comp_assoc _ _ _ (zero_add 1) h (by omega), ← hnat, Ext.comp_assoc_of_second_deg_zero]

/-- **Restricting a degree-two Yoneda product.** Let `S` and `U` be short exact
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
  rw [extComparison_extClass_comp φ hS hS' f, extComparison_apply, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_extClass]
  -- `𝟙 (φ ⋙ U.X₁)` is the identity of `((whiskeringLeft C' C _).obj φ).obj U.X₁`.
  erw [Ext.comp_mk₀_id]
  rw [Ext.mk₀_comp_mk₀_assoc, whiskeringLeft_obj_map]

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
  rw [← mk₀_comp_extComparison φ β (a' := 𝟙 _) (a := f.τ₃) (by rw [Category.id_comp, hf]),
    Ext.mk₀_id_comp, extComparison_extClass_comp φ hS hS' f, extComparison_mk₀]

end CategoryTheory.Functor

namespace CategoryTheory.Subfunctor

variable {C : Type*} [Category* C] {D : Type*} [Category* D] {E : Type*} [Category* E]

/-- For `U : Subfunctor Y` on `C` and `a : A ⟶ H ⋙ G`, the map from the sequence
`ℤ[U] → ℤ[Y] → ℤ[Y] / ℤ[U]` restricted along `A` to the sequence of `U.whiskerLeft G` restricted
along `H`, induced by `a` and `Subfunctor.whiskerLeftCokernelFreeIso`. -/
@[expose]
noncomputable def whiskerLeftFreeShortComplexHom {Y : C ⥤ Type u} (U : Subfunctor Y)
    {A : E ⥤ C} {H : E ⥤ D} {G : D ⥤ C} (a : A ⟶ H ⋙ G) :
    (ShortComplex.mk (Functor.whiskerRight U.ι AddCommGrpCat.free) (cokernel.π _)
        (cokernel.condition _)).map ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj A) ⟶
      (ShortComplex.mk (Functor.whiskerRight (U.whiskerLeft G).ι AddCommGrpCat.free)
        (cokernel.π _) (cokernel.condition _)).map
        ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj H) where
  τ₁ := Functor.whiskerRight a (U.toFunctor ⋙ AddCommGrpCat.free) ≫
    Functor.whiskerLeft H (Functor.whiskerRight (U.whiskerLeftToFunctorIso G).hom
      AddCommGrpCat.free)
  τ₂ := Functor.whiskerRight a (Y ⋙ AddCommGrpCat.free)
  τ₃ := Functor.whiskerRight a (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free)) ≫
    Functor.whiskerLeft H (U.whiskerLeftCokernelFreeIso G).hom
  comm₁₂ := by
    refine NatTrans.ext (funext fun P ↦ AddCommGrpCat.free_hom_ext fun v ↦ ?_)
    simp only [ShortComplex.map_f, Functor.whiskeringLeft_obj_map, NatTrans.comp_app,
      Functor.whiskerRight_app, Functor.whiskerLeft_app, ConcreteCategory.comp_apply,
      Functor.comp_map, Subfunctor.ι_app]
    rw [AddCommGrpCat.free_map_apply, AddCommGrpCat.free_map_apply, AddCommGrpCat.free_map_apply,
      AddCommGrpCat.free_map_apply, AddCommGrpCat.free_map_apply]
    -- Both generators are the point `v` pushed along `a`; the inclusions and the identification
    -- `whiskerLeftToFunctorIso` do not change the underlying point.
    exact congrArg AddCommGrpCat.freeMk (Subfunctor.whiskerLeftToFunctorIso_hom_app_val _ _ _ _)
  comm₂₃ := by
    refine NatTrans.ext (funext fun P ↦ ?_)
    have h₁ := (cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free)).naturality (a.app P)
    have h₂ := NatTrans.congr_app (U.whiskerLeft_cokernel_π_whiskerLeftCokernelFreeIso_hom G)
      (H.obj P)
    simp only [ShortComplex.map_g, Functor.whiskeringLeft_obj_map, NatTrans.comp_app,
      Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.comp_obj,
      Functor.comp_map] at h₁ h₂ ⊢
    rw [← Category.assoc, ← h₁, Category.assoc, h₂]

variable {Y : C ⥤ Type u} (U : Subfunctor Y) {A : E ⥤ C} {H : E ⥤ D} {G : D ⥤ C}
  (a : A ⟶ H ⋙ G)

/-- The leg `τ₁` of `U.whiskerLeftFreeShortComplexHom a` is `a` on `ℤ[U]` followed by the
identification `ℤ[G ⋙ U] ≅ ℤ[U.whiskerLeft G]`. -/
theorem whiskerLeftFreeShortComplexHom_τ₁ :
    (U.whiskerLeftFreeShortComplexHom a).τ₁ =
      Functor.whiskerRight a (U.toFunctor ⋙ AddCommGrpCat.free) ≫
        Functor.whiskerLeft H (Functor.whiskerRight (U.whiskerLeftToFunctorIso G).hom
          AddCommGrpCat.free) :=
  (rfl)

/-- The leg `τ₂` of `U.whiskerLeftFreeShortComplexHom a` is `a` on `ℤ[Y]`. -/
theorem whiskerLeftFreeShortComplexHom_τ₂ :
    (U.whiskerLeftFreeShortComplexHom a).τ₂ = Functor.whiskerRight a (Y ⋙ AddCommGrpCat.free) :=
  (rfl)

/-- The leg `τ₃` of `U.whiskerLeftFreeShortComplexHom a` is `a` on `ℤ[Y] / ℤ[U]` followed by
`Subfunctor.whiskerLeftCokernelFreeIso`. -/
theorem whiskerLeftFreeShortComplexHom_τ₃ :
    (U.whiskerLeftFreeShortComplexHom a).τ₃ =
      Functor.whiskerRight a (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free)) ≫
        Functor.whiskerLeft H (U.whiskerLeftCokernelFreeIso G).hom :=
  (rfl)

end CategoryTheory.Subfunctor
