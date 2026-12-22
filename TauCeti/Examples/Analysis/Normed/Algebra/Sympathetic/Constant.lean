/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import TauCeti.Analysis.Normed.Algebra.Sympathetic.Constant
public import TauCeti.CategoryTheory.Preadditive.Projective.FunctorCategory

/-!
# The constant sympathetic Vector Space `ℚ_p` is projective

Checks for `TauCeti.SympatheticVectorSpace.constHomEquiv` and the projectivity of constant
sympathetic Vector Spaces, over a complete algebraically closed normed field `C`.

* Every constant Vector Space is projective, so `Ext` out of it vanishes in positive degrees, in
  whichever universe `Ext` is taken; `Ext` groups exist in the universe of the objects and
  morphisms of sympathetic Vector Spaces (`CategoryTheory.HasExt.standard`).
* For `𝕍¹ : Λ ↦ Λ`, maps from the constant `ℚ_p` are the elements of `C`, through evaluation at
  `1` over the point, and `Ext¹_VS(ℚ_p, 𝕍¹) = 0`.
-/

public section

open CategoryTheory Limits TauCeti

universe w u

namespace TauCeti.Examples.SympatheticConstant

variable {p : ℕ} [Fact p.Prime] {C : Type u} [NormedField C] [CompleteSpace C] [IsAlgClosed C]

/-- Every constant sympathetic Vector Space is projective. -/
example (V : ModuleCat.{u} ℚ_[p]) :
    Projective ((Functor.const (SympatheticAlgebra.{u, u} p C)).obj V) :=
  inferInstance

/-- Sympathetic Vector Spaces have `Ext` groups in the universe of their objects and morphisms. -/
example : HasExt.{u + 1} (SympatheticVectorSpace.{u, u} p C) :=
  HasExt.standard _

/-- `Ext^(n+1)_VS(V, F) = 0` for a constant Vector Space `V`. -/
example [HasExt.{w} (SympatheticVectorSpace.{u, u} p C)] (V : ModuleCat.{u} ℚ_[p])
    (F : SympatheticVectorSpace.{u, u} p C) (n : ℕ)
    (e : Abelian.Ext ((Functor.const (SympatheticAlgebra.{u, u} p C)).obj V) F (n + 1)) :
    e = 0 :=
  Abelian.Ext.eq_zero_of_projective e

variable {C₀ : Type} [NormedField C₀] [CompleteSpace C₀] [IsAlgClosed C₀] [Algebra ℚ_[p] C₀]

/-- **`Hom_VS(ℚ_p, 𝕍¹) ≃ C`**: evaluation at `1` over the point. -/
noncomputable def constHomAffineOneEquiv :
    ((Functor.const (SympatheticAlgebra.{0, 0} p C₀)).obj (ModuleCat.of ℚ_[p] ℚ_[p]) ⟶
        SympatheticVectorSpace.affine p C₀ 1) ≃ₗ[ℚ_[p]]
      (SympatheticVectorSpace.affine p C₀ 1).obj (SympatheticAlgebra.point p C₀) :=
  SympatheticVectorSpace.constHomEquiv p C₀ _ _ ≪≫ₗ LinearMap.ringLmapEquivSelf ℚ_[p] ℚ_[p] _

/-- The bijection `Hom_VS(ℚ_p, 𝕍¹) ≃ C` is evaluation at `1` over the point. -/
theorem constHomAffineOneEquiv_apply
    (f : (Functor.const (SympatheticAlgebra.{0, 0} p C₀)).obj (ModuleCat.of ℚ_[p] ℚ_[p]) ⟶
      SympatheticVectorSpace.affine p C₀ 1) :
    constHomAffineOneEquiv f = (f.app (SympatheticAlgebra.point p C₀)).hom (1 : ℚ_[p]) := by
  -- `rw`, not `simp`: `simp` first unfolds `𝕍¹ = affineModule ⋙ restrictScalars` inside the
  -- types of `constHomEquiv`, after which the general lemma no longer matches.
  rw [constHomAffineOneEquiv, LinearEquiv.trans_apply, SympatheticVectorSpace.constHomEquiv_apply,
    LinearMap.ringLmapEquivSelf_apply]

/-- `Ext¹_VS(ℚ_p, 𝕍¹) = 0`. -/
example [HasExt.{w} (SympatheticVectorSpace.{0, 0} p C₀)]
    (e : Abelian.Ext ((Functor.const (SympatheticAlgebra.{0, 0} p C₀)).obj
      (ModuleCat.of ℚ_[p] ℚ_[p])) (SympatheticVectorSpace.affine p C₀ 1) 1) :
    e = 0 :=
  Abelian.Ext.eq_zero_of_projective e

end TauCeti.Examples.SympatheticConstant
