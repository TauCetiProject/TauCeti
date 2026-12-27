/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Biproducts
public import TauCeti.AlgebraicGeometry.Modules.Biprod
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Mul
public import TauCeti.LinearAlgebra.ExteriorPower.Prod.Basic

/-!
# Wedge products in the exterior powers of a direct sum

For `𝒪_X`-modules `M` and `N` on a scheme `X` and `i + j = n`, the wedge product `a ⊗ b ↦ a ∧ b`
is a morphism `⋀ⁱ M ⊗ ⋀ʲ N ⟶ ⋀ⁿ (M ⊞ N)`. On sections over an open `U` it is the wedge product
`TauCeti.exteriorPower.wedgeTensor` of the `Γ(X, U)`-modules `Γ(M, U)` and `Γ(N, U)`.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.wedgeBiprod`: the wedge product `⋀ⁱ M ⊗ ⋀ʲ N ⟶ ⋀ⁿ (M ⊞ N)`.
* `AlgebraicGeometry.Scheme.Modules.wedgeBiprod_naturality`: it is natural in `M` and `N`.
* `AlgebraicGeometry.Scheme.Modules.wedgeBiprod_app_tmulRight`: its value on sections.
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

/-- The wedge product `⋀ⁱ M ⊗ ⋀ʲ N ⟶ ⋀ⁿ (M ⊞ N)`, `a ⊗ b ↦ a ∧ b`, for `i + j = n`. -/
def wedgeBiprod (i j n : ℕ) (h : i + j = n) :
    (exteriorPower i).obj M ⊗ (exteriorPower j).obj N ⟶ (exteriorPower n).obj (M ⊞ N : X.Modules) :=
  ((exteriorPower i).map (biprod.inl : M ⟶ M ⊞ N) ⊗ₘ
      (exteriorPower j).map (biprod.inr : N ⟶ M ⊞ N)) ≫
    SheafOfModules.exteriorPowerMul (R := X.sheaf) (M ⊞ N : X.Modules) i j ≫
      eqToHom (congrArg (fun k ↦ (exteriorPower k).obj (M ⊞ N : X.Modules)) h)

/-- For `n = i + j`, the map `wedgeBiprod` is the exterior multiplication of `M ⊞ N` after the maps
induced by the two inclusions. -/
theorem wedgeBiprod_rfl (i j : ℕ) : wedgeBiprod M N i j (i + j) rfl =
    ((exteriorPower i).map (biprod.inl : M ⟶ M ⊞ N) ⊗ₘ
      (exteriorPower j).map (biprod.inr : N ⟶ M ⊞ N)) ≫
        SheafOfModules.exteriorPowerMul (R := X.sheaf) (M ⊞ N : X.Modules) i j :=
  congrArg (_ ≫ ·) (Category.comp_id _)

/-- The wedge product `wedgeBiprod` is natural in both modules. -/
@[reassoc]
theorem wedgeBiprod_naturality {M' N' : X.Modules} (φ : M ⟶ M') (ψ : N ⟶ N') (i j n : ℕ)
    (h : i + j = n) :
    ((exteriorPower i).map φ ⊗ₘ (exteriorPower j).map ψ) ≫ wedgeBiprod M' N' i j n h =
      wedgeBiprod M N i j n h ≫ (exteriorPower n).map (biprod.map φ ψ : M ⊞ N ⟶ M' ⊞ N') := by
  subst h
  let p : M ⊞ N ⟶ M' ⊞ N' := biprod.map φ ψ
  have hp : ((exteriorPower i).map φ ⊗ₘ (exteriorPower j).map ψ) ≫
      ((exteriorPower i).map (biprod.inl : M' ⟶ M' ⊞ N') ⊗ₘ
        (exteriorPower j).map (biprod.inr : N' ⟶ M' ⊞ N')) =
      ((exteriorPower i).map (biprod.inl : M ⟶ M ⊞ N) ⊗ₘ
        (exteriorPower j).map (biprod.inr : N ⟶ M ⊞ N)) ≫
          ((exteriorPower i).map p ⊗ₘ (exteriorPower j).map p) := by
    simp only [tensorHom_comp_tensorHom, ← Functor.map_comp, p, biprod.inl_map, biprod.inr_map]
  have hn := SheafOfModules.exteriorPowerMul_naturality (R := X.sheaf) p i j
  refine (congrArg (_ ≫ ·) (wedgeBiprod_rfl M' N' i j)).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ _) (wedgeBiprod_rfl M N i j)).symm
  refine Eq.trans ?_ ((congrArg (_ ≫ ·) hn).trans (Category.assoc _ _ _).symm)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hp).trans (Category.assoc _ _ _))

/-- On sections over `U`, the map `wedgeBiprod` is `TauCeti.exteriorPower.wedgeTensor` for the
`Γ(X, U)`-modules `Γ(M, U)` and `Γ(N, U)`, under `Γ(M ⊞ N, U) ≃ Γ(M, U) × Γ(N, U)`. -/
theorem wedgeBiprod_app_tmulRight (U : X.Opens) (i j n : ℕ) (h : i + j = n)
    (x : ⋀[Γ(X, U)]^i Γ(M, U)) (y : ⋀[Γ(X, U)]^j Γ(N, U)) :
    (wedgeBiprod M N i j n h).app U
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
  refine (congrArg (fun φ ↦ Hom.app (X := X) φ U _) (wedgeBiprod_rfl M N i j)).trans ?_
  refine (congrArg _ (tensorHom_app_tmulRight ..)).trans ?_
  refine (congrArg₂ (fun s t ↦ Hom.app (X := X)
    (SheafOfModules.exteriorPowerMul (R := X.sheaf) (M ⊞ N : X.Modules) i j) U (tmulRight _ s t))
    hy.symm hx.symm).trans ?_
  exact ((M ⊞ N).exteriorPowerMul_app_tmulRight U i j _ _).trans (congrArg _ hw.symm)

end AlgebraicGeometry.Scheme.Modules
