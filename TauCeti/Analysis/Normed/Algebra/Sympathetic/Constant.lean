/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import TauCeti.Analysis.Normed.Algebra.Sympathetic.VectorSpace
public import TauCeti.CategoryTheory.Functor.Const

/-!
# Maps out of constant sympathetic Vector Spaces

Let `C` be a complete algebraically closed normed field. The point `C` is an initial sympathetic
algebra (`TauCeti.SympatheticAlgebra.isInitialPoint`), so a map of sympathetic Vector Spaces out
of the constant Vector Space at a `ℚ_p`-vector space `V` is determined by its component over `C`,
and every `ℚ_p`-linear map `V → F(C)` arises this way, by transport along the structure maps
`C → Λ`. This file records the resulting `ℚ_p`-linear bijection
`Hom_VS(V, F) ≃ Hom_ℚ_p(V, F(C))` (`TauCeti.SympatheticVectorSpace.constHomEquiv`); for `V = ℚ_p`
it is evaluation at `1` over the point, `Hom_VS(ℚ_p, F) ≃ F(C)`.

It is the bijection of the adjunction between the constant functor functor and evaluation at an
initial object (`CategoryTheory.Limits.IsInitial.constEvaluationAdj`). Since a short complex of
sympathetic Vector Spaces is exact exactly when it is exact at every sympathetic algebra, evaluation
at the point preserves epimorphisms, and every constant Vector Space is projective
(`CategoryTheory.preservesProjectiveObjects_const`, every `ℚ_p`-vector space being projective).
Hence `Ext^(n+1)_VS(V, F) = 0` for constant `V`
(`CategoryTheory.Abelian.Ext.eq_zero_of_projective`). For instance `Hom_VS(ℚ_p, 𝕍¹) ≃ C` and
`Ext¹_VS(ℚ_p, 𝕍¹) = 0`, with no inverse-limit argument.

## Main definitions

* `TauCeti.SympatheticVectorSpace.constHomEquiv`: restriction to the point,
  `Hom_VS(V, F) ≃ₗ[ℚ_p] Hom_ℚ_p(V, F(C))`.

## References

* P. Colmez and W. Nizioł, *On the cohomology of `p`-adic analytic spaces, II: The
  `C_st`-conjecture* (2025), Lemma 3.26 and its proof.
-/

public section

universe u

open CategoryTheory Limits

namespace TauCeti.SympatheticVectorSpace

variable (p : ℕ) [Fact p.Prime] (C : Type u) [NormedField C] [CompleteSpace C] [IsAlgClosed C]

/-- **Maps out of a constant Vector Space are its maps into the `C`-points**: for a
`ℚ_p`-vector space `V`, restriction to the point `C` identifies `Hom_VS(V, F)` with
`Hom_ℚ_p(V, F(C))`. The inverse sends `g : V → F(C)` to the map whose component over `Λ` is `g`
followed by `F(C → Λ)`. For `V = ℚ_p` this is evaluation at `1` over the point,
`Hom_VS(ℚ_p, F) ≃ F(C)`, after `LinearMap.ringLmapEquivSelf`. -/
noncomputable def constHomEquiv (V : ModuleCat.{u} ℚ_[p]) (F : SympatheticVectorSpace.{u, u} p C) :
    ((Functor.const (SympatheticAlgebra.{u, u} p C)).obj V ⟶ F) ≃ₗ[ℚ_[p]]
      (V →ₗ[ℚ_[p]] F.obj (SympatheticAlgebra.point p C)) :=
  let adj := (SympatheticAlgebra.isInitialPoint p C).constEvaluationAdj (ModuleCat.{u} ℚ_[p])
  { toFun f := (f.app (SympatheticAlgebra.point p C)).hom
    map_add' _ _ := by simp
    map_smul' _ _ := by simp
    invFun g := (adj.homEquiv V F).symm (ModuleCat.ofHom g)
    left_inv f := by simpa [adj] using (adj.homEquiv V F).symm_apply_apply f
    right_inv g := by simp [adj] }

variable {p C}

/-- `TauCeti.SympatheticVectorSpace.constHomEquiv` takes a map to its component over the point. -/
@[simp]
theorem constHomEquiv_apply {V : ModuleCat.{u} ℚ_[p]} {F : SympatheticVectorSpace.{u, u} p C}
    (f : (Functor.const (SympatheticAlgebra.{u, u} p C)).obj V ⟶ F) :
    constHomEquiv p C V F f = (f.app (SympatheticAlgebra.point p C)).hom := by
  simp [constHomEquiv]

/-- The inverse of `TauCeti.SympatheticVectorSpace.constHomEquiv` transports `g : V → F(C)` to
`Λ` along the structure map `C → Λ`. -/
@[simp]
theorem constHomEquiv_symm_apply_app {V : ModuleCat.{u} ℚ_[p]}
    {F : SympatheticVectorSpace.{u, u} p C} (g : V →ₗ[ℚ_[p]] F.obj (SympatheticAlgebra.point p C))
    (Λ : SympatheticAlgebra.{u, u} p C) :
    ((constHomEquiv p C V F).symm g).app Λ =
      ModuleCat.ofHom g ≫ F.map ((SympatheticAlgebra.isInitialPoint p C).to Λ) := by
  simp [constHomEquiv]

end TauCeti.SympatheticVectorSpace
