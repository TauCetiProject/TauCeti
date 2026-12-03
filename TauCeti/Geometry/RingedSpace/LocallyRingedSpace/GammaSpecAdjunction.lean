/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-!
# Global sections of the Γ–Spec comparison

`AlgebraicGeometry.LocallyRingedSpace.Γ_map_toΓSpec_comp` recovers the ring map inducing a
morphism from a locally ringed space to an affine spectrum, using Mathlib's
`Spec_Γ_naturality` and `AlgebraicGeometry.LocallyRingedSpace.Γ_Spec_left_triangle`.
`AlgebraicGeometry.LocallyRingedSpace.toΓSpec_comp_locallyRingedSpaceMap_base_apply`
computes the map on points as comap of `toΓSpecFun` along the same ring map.
-/

universe u

public section

open CategoryTheory Opposite

namespace AlgebraicGeometry.LocallyRingedSpace

/-- The point map induced by a ring map to global sections is comap along that ring map. -/
-- Match the comparison composite before the simplifier rewrites its base map.
@[simp↓]
theorem toΓSpec_comp_locallyRingedSpaceMap_base_apply (X : LocallyRingedSpace.{u})
    {R : CommRingCat.{u}} (f : R ⟶ Γ.obj (op X)) (x : X) :
    (X.toΓSpec ≫ Spec.locallyRingedSpaceMap f).base x =
      PrimeSpectrum.comap f.hom (X.toΓSpecFun x) := by
  rw [LocallyRingedSpace.comp_base, TopCat.comp_app, toΓSpec_base,
    Spec.locallyRingedSpaceMap_toHom, Spec.sheafedSpaceMap_hom_base]
  rfl

/-- Pulling back global sections along the morphism to `Spec R` induced by `f` recovers `f`
under the canonical identification of the global sections of `Spec R` with `R`. -/
-- Match before simplifying the counit and the pullback of the composite.
@[simp↓, reassoc (attr := simp↓)]
theorem Γ_map_toΓSpec_comp (X : LocallyRingedSpace.{u}) {R : CommRingCat.{u}}
    (f : R ⟶ Γ.obj (op X)) :
    toSpecΓ R ≫ Γ.map (X.toΓSpec ≫ Spec.locallyRingedSpaceMap f).op = f := by
  have htriangle : toSpecΓ (Γ.obj (op X)) ≫ Γ.map X.toΓSpec.op = 𝟙 _ := by
    exact (congrArg (toSpecΓ (Γ.obj (op X)) ≫ ·) (Γ_map_op X.toΓSpec)).trans
      X.Γ_Spec_left_triangle
  calc
    _ = toSpecΓ R ≫ Γ.map (Spec.toLocallyRingedSpace.map f.op).op ≫ Γ.map X.toΓSpec.op := by
      exact congrArg (toSpecΓ R ≫ ·) ((congrArg Γ.map op_comp).trans (Γ.map_comp _ _))
    _ = _ := by rw [← Spec_Γ_naturality_assoc, htriangle, Category.comp_id]

end AlgebraicGeometry.LocallyRingedSpace
