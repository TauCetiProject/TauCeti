/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.OpenHom
public import TauCeti.AlgebraicGeometry.VectorBundle.Pole.Bound

/-!
# Bounds on the poles of exterior powers

Let `E` and `F` be finite locally free sheaves on a scheme `X` and `φ : E|_U ⟶ F|_U` a morphism on
an open subscheme `U`. This file compares bounds on the poles of the exterior powers `⋀ʳ φ`, by
differences of divisors: those of `⋀¹ φ` are those of `φ`, and those of `⋀ʳ` of a pullback of `φ`
are those of the pullback of `⋀ʳ φ`.

## Main declarations

In the namespace `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf`:

* `hasPolesBoundedByDiv_exteriorPowerOpenHom_one_iff`: the case `r = 1`;
* `hasPolesBoundedByDiv_exteriorPowerOpenHom_pullbackOpenHom_iff`: compatibility with pullback.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry Scheme.Modules.Hom

variable {X Y : Scheme.{u}} {E F : FiniteLocallyFreeSheaf X} {U : X.Opens}
  {φ : (pullback U.ι).obj E ⟶ (pullback U.ι).obj F}

/-- The first exterior power of a morphism `φ : E|_U ⟶ F|_U` of vector bundles has the same bounds
on its poles as `φ`. -/
@[simp]
theorem hasPolesBoundedByDiv_exteriorPowerOpenHom_one_iff {I J : X.IdealSheafData} :
    (toModuleHom (exteriorPowerOpenHom 1 φ)).HasPolesBoundedByDiv I J ↔
      (toModuleHom φ).HasPolesBoundedByDiv I J :=
  hasPolesBoundedByDiv_toModuleHom_iff_of_iso ((exteriorPowerOneIso X).app E)
    ((exteriorPowerOneIso X).app F) (exteriorPowerOpenHom_one_comp φ)

/-- The bounds on the exterior powers of the pullback of a morphism `φ` on opens are those on the
pullbacks of the exterior powers of `φ`. -/
theorem hasPolesBoundedByDiv_exteriorPowerOpenHom_pullbackOpenHom_iff {W : Y.Opens} (g : Y ⟶ X)
    (h : W ≤ g ⁻¹ᵁ U) (φ : (pullback U.ι).obj E ⟶ (pullback U.ι).obj F) (r : ℕ)
    {I J : Y.IdealSheafData} :
    (toModuleHom (exteriorPowerOpenHom r (g.pullbackOpenHom h φ))).HasPolesBoundedByDiv I J ↔
      (toModuleHom (g.pullbackOpenHom h (exteriorPowerOpenHom r φ))).HasPolesBoundedByDiv I J :=
  (hasPolesBoundedByDiv_toModuleHom_iff_of_iso ((pullbackExteriorPowerIso g r).app E)
    ((pullbackExteriorPowerIso g r).app F) (pullbackOpenHom_exteriorPowerOpenHom g h r φ)).symm

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
