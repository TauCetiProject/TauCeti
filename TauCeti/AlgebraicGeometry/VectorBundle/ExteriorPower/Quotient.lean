/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Sections
public import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Basic
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# Exterior powers of morphisms to finite locally free sheaves

For a morphism `p : E ⟶ Q` from an `𝒪_X`-module to a finite locally free sheaf, the exterior power
`⋀ᵏ p : ⋀ᵏ E ⟶ ⋀ᵏ Q` has as target the `k`-th exterior power of `Q` as a finite locally free sheaf
(`AlgebraicGeometry.Scheme.Modules.Hom.exteriorPowerFiniteLocallyFree`). It is an epimorphism when
`p` is one and `E` is quasi-coherent, and over an affine open its kernel is computed on sections
(`AlgebraicGeometry.Scheme.Modules.Hom.ker_appₗ_exteriorPowerFiniteLocallyFree`).
-/

public section

noncomputable section

universe u

open CategoryTheory TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules.Hom

variable {X : Scheme.{u}} {E : X.Modules} {Q : FiniteLocallyFreeSheaf X} (p : E ⟶ Q.obj)

variable (k : ℕ) in
/-- The exterior power `⋀ᵏ E ⟶ ⋀ᵏ Q` of a morphism `E ⟶ Q` to a finite locally free sheaf, with
target the `k`-th exterior power of `Q` as a finite locally free sheaf. -/
def exteriorPowerFiniteLocallyFree :
    (exteriorPower k).obj E ⟶ ((FiniteLocallyFreeSheaf.exteriorPower X k).obj Q).obj :=
  (exteriorPower k).map p ≫
    eqToHom (FiniteLocallyFreeSheaf.exteriorPower_obj_obj k Q).symm

theorem exteriorPowerFiniteLocallyFree_def (k : ℕ) :
    p.exteriorPowerFiniteLocallyFree k =
      (exteriorPower k).map p ≫
        eqToHom (FiniteLocallyFreeSheaf.exteriorPower_obj_obj k Q).symm :=
  (rfl)

variable [E.IsQuasicoherent]

instance epi_exteriorPowerFiniteLocallyFree [Epi p] (k : ℕ) :
    Epi (p.exteriorPowerFiniteLocallyFree k) := by
  rw [exteriorPowerFiniteLocallyFree_def]
  infer_instance

/-- Over an affine open `U`, the kernel of `⋀ᵏ p` is the kernel of the exterior power of `p` on
sections. -/
theorem ker_appₗ_exteriorPowerFiniteLocallyFree (k : ℕ) (U : X.affineOpens) :
    LinearMap.ker ((p.exteriorPowerFiniteLocallyFree k).appₗ U.val) =
      (LinearMap.ker (exteriorPower.map k (p.appₗ U.val))).map
        (E.exteriorPowerSectionsEquiv U.property k).toLinearMap := by
  have h := E.appₗ_exteriorPower_map_comp p U.property k
  ext x
  obtain ⟨y, rfl⟩ := (E.exteriorPowerSectionsEquiv U.property k).surjective x
  have hy := LinearMap.congr_fun h y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hy
  rw [exteriorPowerFiniteLocallyFree_def, appₗ_comp, Submodule.mem_map_equiv,
    LinearEquiv.symm_apply_apply, LinearMap.mem_ker, LinearMap.comp_apply, hy, appₗ_apply,
    ← eqToIso.hom, ← sectionsLinearEquiv_apply, LinearEquiv.map_eq_zero_iff,
    LinearEquiv.map_eq_zero_iff, LinearMap.mem_ker]

end AlgebraicGeometry.Scheme.Modules.Hom
