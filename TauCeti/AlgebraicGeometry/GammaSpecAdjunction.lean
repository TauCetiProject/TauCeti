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
morphism from a locally ringed space to an affine spectrum, by specializing Mathlib's
`ΓSpec.toOpen_comp_locallyRingedSpaceAdjunction_homEquiv_app` to the top open.
`AlgebraicGeometry.LocallyRingedSpace.toΓSpec_comp_locallyRingedSpaceMap_base_apply`
computes the map on points as comap of `toΓSpecFun` along the same ring map.
-/

public section

open CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry.LocallyRingedSpace

/-- The point map induced by a ring map to global sections is comap along that ring map. -/
theorem toΓSpec_comp_locallyRingedSpaceMap_base_apply (X : LocallyRingedSpace.{u})
    {R : CommRingCat.{u}} (f : R ⟶ Γ.obj (op X)) (x : X) :
    (X.toΓSpec ≫ Spec.locallyRingedSpaceMap f).base x =
      PrimeSpectrum.comap f.hom (X.toΓSpecFun x) :=
  (rfl)

/-- Pulling back global sections along the morphism to `Spec R` induced by `f` recovers `f`
under the canonical identification of the global sections of `Spec R` with `R`. -/
-- Match before simplifying the counit and the pullback of the composite.
@[simp↓, reassoc (attr := simp↓)]
theorem Γ_map_toΓSpec_comp (X : LocallyRingedSpace.{u}) {R : CommRingCat.{u}}
    (f : R ⟶ Γ.obj (op X)) :
    toSpecΓ R ≫ Γ.map (X.toΓSpec ≫ Spec.locallyRingedSpaceMap f).op = f := by
  have h := ΓSpec.toOpen_comp_locallyRingedSpaceAdjunction_homEquiv_app (R := R) f.op (op ⊤)
  simp only [ΓSpec.locallyRingedSpaceAdjunction_homEquiv_apply, Quiver.Hom.unop_op] at h
  have hcomp : toSpecΓ R ≫ (X.toΓSpec ≫ Spec.locallyRingedSpaceMap f).c.app (op ⊤) =
      f ≫ X.presheaf.map (homOfLE (le_top : (⊤ : Opens X) ≤ ⊤)).op := h
  have htop : (homOfLE (le_top : (⊤ : Opens X) ≤ ⊤)).op = 𝟙 _ := Subsingleton.elim _ _
  have hmap := (congrArg X.presheaf.map htop).trans (X.presheaf.map_id _)
  exact (congrArg (toSpecΓ R ≫ ·) (Γ_map_op (X.toΓSpec ≫ Spec.locallyRingedSpaceMap f))).trans
    (hcomp.trans ((congrArg (f ≫ ·) hmap).trans (Category.comp_id f)))

end AlgebraicGeometry.LocallyRingedSpace
