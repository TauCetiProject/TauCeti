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

Checks for `TauCeti.SympatheticVectorSpace.constHomLinearEquiv` and the projectivity of constant
sympathetic Vector Spaces, over a complete algebraically closed normed field `C`.

* Every constant Vector Space is projective, so `Ext` out of it vanishes in positive degrees, in
  whichever universe `Ext` is taken; `Ext` groups exist in the universe of the objects and
  morphisms of sympathetic Vector Spaces (`CategoryTheory.HasExt.standard`).
* For `𝕍¹ : Λ ↦ Λ`, maps from the constant `ℚ_p` are the elements of `C`, through evaluation at
  `1` over the point (`TauCeti.SympatheticVectorSpace.constUnitHomLinearEquiv`), and
  `Ext¹_VS(ℚ_p, 𝕍¹) = 0`.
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

variable [Algebra ℚ_[p] C]

/-- **`Hom_VS(ℚ_p, 𝕍¹) ≃ C`**: evaluation at `1` over the point
(`TauCeti.SympatheticVectorSpace.constUnitHomLinearEquiv` at `𝕍¹`). -/
noncomputable example :
    ((Functor.const (SympatheticAlgebra.{u, u} p C)).obj (ModuleCat.of ℚ_[p] (ULift.{u} ℚ_[p])) ⟶
        SympatheticVectorSpace.affine.{u, u} p C 1) ≃ₗ[ℚ_[p]]
      (SympatheticVectorSpace.affine.{u, u} p C 1).obj (SympatheticAlgebra.point p C) :=
  SympatheticVectorSpace.constUnitHomLinearEquiv p C _

/-- The bijection `Hom_VS(ℚ_p, 𝕍¹) ≃ C` evaluates at `1` over the point. -/
example
    (f : (Functor.const (SympatheticAlgebra.{u, u} p C)).obj
      (ModuleCat.of ℚ_[p] (ULift.{u} ℚ_[p])) ⟶ SympatheticVectorSpace.affine.{u, u} p C 1) :
    SympatheticVectorSpace.constUnitHomLinearEquiv p C _ f =
      (f.app (SympatheticAlgebra.point p C)).hom (ULift.up 1) := by
  -- `simp only`: full `simp` first rewrites `𝕍¹(C)` in the types with `Functor.comp_obj`, as
  -- `𝕍¹` is an abbreviation for a composite, after which the general lemma no longer matches.
  simp only [SympatheticVectorSpace.constUnitHomLinearEquiv_apply]

/-- `Ext¹_VS(ℚ_p, 𝕍¹) = 0`. -/
example [HasExt.{w} (SympatheticVectorSpace.{u, u} p C)]
    (e : Abelian.Ext ((Functor.const (SympatheticAlgebra.{u, u} p C)).obj
      (ModuleCat.of ℚ_[p] (ULift.{u} ℚ_[p]))) (SympatheticVectorSpace.affine.{u, u} p C 1) 1) :
    e = 0 :=
  Abelian.Ext.eq_zero_of_projective e

end TauCeti.Examples.SympatheticConstant
