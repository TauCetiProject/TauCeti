/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Mul

/-!
# Wedge products in the exterior powers of a direct sum of module sheaves

Let `M` and `N` be sheaves of modules over a sheaf of commutative rings on a site, and let
`i + j = n`. The inclusions of `M` and `N` into `M ⊞ N`, followed by exterior multiplication, give
the wedge product `⋀ⁱ M ⊗ ⋀ʲ N ⟶ ⋀ⁿ (M ⊞ N)`, `a ⊗ b ↦ a ∧ b`.

## Main declarations

* `SheafOfModules.wedgeBiprod`: the wedge product `⋀ⁱ M ⊗ ⋀ʲ N ⟶ ⋀ⁿ (M ⊞ N)`.
* `SheafOfModules.wedgeBiprod_naturality`: it is natural in `M` and `N`.
-/

public section

open CategoryTheory Limits MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

noncomputable section

namespace SheafOfModules

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {R : Sheaf J CommRingCat.{u}} (M N : SheafOfModules.{u} (ringCatSheaf R))

/-- The wedge product `⋀ⁱ M ⊗ ⋀ʲ N ⟶ ⋀ⁿ (M ⊞ N)`, `a ⊗ b ↦ a ∧ b`, for `i + j = n`. -/
def wedgeBiprod (i j n : ℕ) (h : i + j = n) :
    (exteriorPower R i).obj M ⊗ (exteriorPower R j).obj N ⟶ (exteriorPower R n).obj (M ⊞ N) :=
  ((exteriorPower R i).map biprod.inl ⊗ₘ (exteriorPower R j).map biprod.inr) ≫
    exteriorPowerMul (M ⊞ N) i j ≫
      eqToHom (congrArg (fun k ↦ (exteriorPower R k).obj (M ⊞ N)) h)

/-- For `n = i + j`, the map `wedgeBiprod` is the exterior multiplication of `M ⊞ N` after the maps
induced by the two inclusions. -/
theorem wedgeBiprod_rfl (i j : ℕ) : wedgeBiprod M N i j (i + j) rfl =
    ((exteriorPower R i).map biprod.inl ⊗ₘ (exteriorPower R j).map biprod.inr) ≫
      exteriorPowerMul (M ⊞ N) i j :=
  congrArg (_ ≫ ·) (Category.comp_id _)

variable {M N} in
/-- The wedge product `wedgeBiprod` is natural in both modules. -/
@[reassoc]
theorem wedgeBiprod_naturality {M' N' : SheafOfModules.{u} (ringCatSheaf R)} (φ : M ⟶ M')
    (ψ : N ⟶ N') (i j n : ℕ) (h : i + j = n) :
    ((exteriorPower R i).map φ ⊗ₘ (exteriorPower R j).map ψ) ≫ wedgeBiprod M' N' i j n h =
      wedgeBiprod M N i j n h ≫ (exteriorPower R n).map (biprod.map φ ψ) := by
  subst h
  rw [wedgeBiprod_rfl, wedgeBiprod_rfl, Category.assoc, ← exteriorPowerMul_naturality,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
  simp only [← Functor.map_comp, biprod.inl_map, biprod.inr_map]

end SheafOfModules
