/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Biprod
public import TauCeti.AlgebraicGeometry.Modules.Biprod
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Mul
public import TauCeti.LinearAlgebra.ExteriorPower.Prod.Basic

/-!
# Wedge products of sections in the exterior powers of a direct sum

For `𝒪_X`-modules `M` and `N` on a scheme `X` and `i + j = n`, the wedge product `a ⊗ b ↦ a ∧ b` is
the morphism `SheafOfModules.wedgeBiprod : ⋀ⁱ M ⊗ ⋀ʲ N ⟶ ⋀ⁿ (M ⊞ N)`. On sections over an open `U`
it is compatible with the wedge product `TauCeti.exteriorPower.wedgeTensor` of the `Γ(X, U)`-modules
`Γ(M, U)` and `Γ(N, U)`, through the comparison maps from the exterior powers and tensor products of
sections to the sections of the exterior powers and tensor products.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.wedgeBiprod_app_tmulRight`: the value of
  `SheafOfModules.wedgeBiprod` on the tensor product of two sections that come from exterior powers
  of the modules of sections.
-/

public section

open CategoryTheory Limits MonoidalCategory TensorProduct
open TauCeti.exteriorPower (wedgeTensor)

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
  preservesBinaryBiproducts_of_preservesBiproducts

variable {X : Scheme.{u}} (M N : X.Modules)

/-- On sections over `U`, the map `SheafOfModules.wedgeBiprod` is compatible with
`TauCeti.exteriorPower.wedgeTensor` for the `Γ(X, U)`-modules `Γ(M, U)` and `Γ(N, U)`: this is its
value on the tensor product of two sections that come from `⋀ⁱ Γ(M, U)` and `⋀ʲ Γ(N, U)`, under the
comparison maps `exteriorPowerSections` and `Γ(M ⊞ N, U) ≃ Γ(M, U) × Γ(N, U)`. -/
@[simp↓]
theorem wedgeBiprod_app_tmulRight (U : X.Opens) (i j n : ℕ) (h : i + j = n)
    (x : ⋀[Γ(X, U)]^i Γ(M, U)) (y : ⋀[Γ(X, U)]^j Γ(N, U)) :
    Hom.app (X := X) (SheafOfModules.wedgeBiprod (R := X.sheaf) M N i j n h) U
      (tmulRight _ (N.exteriorPowerSections U j y) (M.exteriorPowerSections U i x)) =
    (M ⊞ N).exteriorPowerSections U n (_root_.exteriorPower.map n
      ((sectionsFunctor U).mapBiprodLinearEquiv M N).symm.toLinearMap
        (wedgeTensor Γ(X, U) Γ(M, U) Γ(N, U) i j n h (x ⊗ₜ y))) := by
  subst h
  let F := sectionsFunctor U
  let b := (F.mapBiprodLinearEquiv M N).symm.toLinearMap
  have hx := ConcreteCategory.congr_hom
    (exteriorPowerSections_naturality M (biprod.inl : M ⟶ M ⊞ N) U i) x
  have hy := ConcreteCategory.congr_hom
    (exteriorPowerSections_naturality N (biprod.inr : N ⟶ M ⊞ N) U j) y
  have hl : b ∘ₗ LinearMap.inl _ _ _ = (F.map (biprod.inl : M ⟶ M ⊞ N)).hom :=
    LinearMap.ext fun m ↦ by simp [b]
  have hr : b ∘ₗ LinearMap.inr _ _ _ = (F.map (biprod.inr : N ⟶ M ⊞ N)).hom :=
    LinearMap.ext fun m ↦ by simp [b]
  have hw : _root_.exteriorPower.map (i + j) b
      (wedgeTensor Γ(X, U) Γ(M, U) Γ(N, U) i j _ rfl (x ⊗ₜ y)) =
      _root_.exteriorPower.wedge Γ(X, U) Γ(M ⊞ N, U) i j
        (_root_.exteriorPower.map i (F.map (biprod.inl : M ⟶ M ⊞ N)).hom x)
        (_root_.exteriorPower.map j (F.map (biprod.inr : N ⟶ M ⊞ N)).hom y) := by
    rw [← hl, ← hr]
    exact TauCeti.exteriorPower.map_wedgeTensor_tmul b i j x y
  refine (congrArg (fun φ ↦ Hom.app (X := X) φ U _)
    (SheafOfModules.wedgeBiprod_rfl (R := X.sheaf) M N i j)).trans ?_
  refine (congrArg _ (tensorHom_app_tmulRight ..)).trans ?_
  refine (congrArg₂ (fun s t ↦ Hom.app (X := X)
    (SheafOfModules.exteriorPowerMul (R := X.sheaf) (M ⊞ N : X.Modules) i j) U (tmulRight _ s t))
    hy.symm hx.symm).trans ?_
  exact ((M ⊞ N).exteriorPowerMul_app_tmulRight U i j _ _).trans (congrArg _ hw.symm)

end AlgebraicGeometry.Scheme.Modules
