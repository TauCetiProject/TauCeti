/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import TauCeti.Algebra.Homology.DerivedCategory.Product

/-!
# `Ext` commutes with products in the second variable

Let `C` be an abelian category in which products indexed by `J` exist and are exact, for
instance a functor category with values in abelian groups or modules. For an object `X` and a
family `Y` of objects of `C`, composing with the projections of a product of `Y` identifies
`Extⁿ(X, ∏ⱼ Y j)` with the product of the groups `Extⁿ(X, Y j)`
(`CategoryTheory.Abelian.Ext.bijective_comp_mk₀_fan_proj` for any limit fan,
`CategoryTheory.Abelian.Ext.bijective_comp_mk₀_pi_π` for the chosen product).

`Ext` classes are morphisms in the derived category, and the functor placing an object in degree
`0` followed by the shift by `n` preserves products
(`TauCeti.Algebra.Homology.DerivedCategory.Product`).
-/

public section

noncomputable section

open CategoryTheory Limits

universe w' w v u

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {J : Type w'}
  [HasLimitsOfShape (Discrete J) C] [HasExactLimitsOfShape (Discrete J) C]

/-- **`Ext` commutes with products in the second variable.** If products indexed by `J` are
exact in `C` and `c` is a limit fan of the family `Y`, then composing with the projections of `c`
identifies `Extⁿ(X, c.pt)` with the product of the groups `Extⁿ(X, Y j)`. -/
theorem bijective_comp_mk₀_fan_proj (X : C) {Y : J → C} {c : Fan Y} (hc : IsLimit c) (n : ℕ) :
    Function.Bijective fun (e : Ext X c.pt n) (j : J) ↦ e.comp (mk₀ (c.proj j)) (add_zero n) := by
  let := HasDerivedCategory.standard C
  let G := DerivedCategory.singleFunctor C 0 ⋙ shiftFunctor (DerivedCategory C) (n : ℤ)
  have hG : IsLimit (G.mapCone c) := isLimitOfPreserves G hc
  have key (e : Ext X c.pt n) (j : J) :
      (e.comp (mk₀ (c.proj j)) (add_zero n)).hom = e.hom ≫ G.map (c.proj j) := by
    rw [comp_hom, mk₀_hom, ShiftedHom.comp_mk₀]
    rfl
  constructor
  · intro e₁ e₂ h
    ext
    refine hG.hom_ext fun ⟨j⟩ ↦ ?_
    have := congrArg hom (congrFun h j)
    rw [key, key] at this
    exact this
  · intro φ
    obtain ⟨α, hα⟩ := homEquiv.surjective (hG.lift (Cone.mk
      ((DerivedCategory.singleFunctor C 0).obj X) (Discrete.natTrans fun j ↦ (φ j.as).hom)))
    refine ⟨α, funext fun j ↦ ?_⟩
    ext
    rw [key]
    exact (congrArg (· ≫ G.map (c.proj j)) hα).trans (hG.fac _ ⟨j⟩)

/-- **`Ext` commutes with products in the second variable.** If products indexed by `J` are
exact in `C`, then composing with the projections `∏ᶜ Y ⟶ Y j` identifies `Extⁿ(X, ∏ᶜ Y)` with
the product of the groups `Extⁿ(X, Y j)`. -/
theorem bijective_comp_mk₀_pi_π (X : C) (Y : J → C) (n : ℕ) :
    Function.Bijective fun (e : Ext X (∏ᶜ Y) n) (j : J) ↦ e.comp (mk₀ (Pi.π Y j)) (add_zero n) :=
  bijective_comp_mk₀_fan_proj X (limit.isLimit (Discrete.functor Y)) n

end CategoryTheory.Abelian.Ext
