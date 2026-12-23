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
`AlgebraicGeometry.LocallyRingedSpace.stalkMap_toStalk_apply` computes the stalk maps of a morphism
to an affine spectrum on the images of ring elements.
Morphisms to `Spec R` are determined by how they pull back the elements of `R`
(`AlgebraicGeometry.LocallyRingedSpace.hom_ext_of_toSpecΓ_comp_Γ_map_eq`), the version for locally
ringed spaces of `AlgebraicGeometry.ext_to_Spec`.
-/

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

/-- On stalks, a morphism to `Spec R` sends the image of `r : R` in a stalk of `Spec R` to the
germ of the pullback of `r`, seen as a global section of `Spec R`. -/
theorem stalkMap_toStalk_apply {X : LocallyRingedSpace.{u}} {R : CommRingCat.{u}}
    (g : X ⟶ Spec.locallyRingedSpaceObj R) (x : X) (r : R) :
    g.stalkMap x (StructureSheaf.toStalk R (g.base x) r) =
      X.presheaf.Γgerm x (Γ.map g.op (toSpecΓ R r)) := by
  -- `toStalk R _ r` is the germ on `⊤` of `algebraMap R Γ(R, ⊤) r`, which is `toSpecΓ R r`.
  have h : StructureSheaf.toStalk R (g.base x) r =
      (Spec.locallyRingedSpaceObj R).presheaf.germ ⊤ (g.base x) trivial (toSpecΓ R r) :=
    (StructureSheaf.algebraMap_germ_apply ⊤ _ trivial r).symm
  rw [h]
  exact stalkMap_germ_apply g ⊤ x (TopologicalSpace.Opens.mem_top _) _

/-- Two morphisms of locally ringed spaces to `Spec R` are equal when they pull the elements of `R`
back to the same global sections. For schemes this is `AlgebraicGeometry.ext_to_Spec`. -/
theorem hom_ext_of_toSpecΓ_comp_Γ_map_eq {X : LocallyRingedSpace.{u}} {R : CommRingCat.{u}}
    {f g : X ⟶ Spec.locallyRingedSpaceObj R}
    (h : toSpecΓ R ≫ Γ.map f.op = toSpecΓ R ≫ Γ.map g.op) : f = g :=
  -- This uses a definitional equality: `homEquiv.symm φ` is `Γ.rightOp.map φ ≫ counit.app (op R)`
  -- (`Adjunction.homEquiv_counit`), that is `(Γ.map φ.op).op ≫ (toSpecΓ R).op`
  -- (`Functor.rightOp_map`, `ΓSpec.locallyRingedSpaceAdjunction_counit_app`), which is
  -- `(toSpecΓ R ≫ Γ.map φ.op).op` by composition in the opposite category. Rewriting with these
  -- lemmas fails: `Spec.locallyRingedSpaceObj R` and `Spec.toLocallyRingedSpace.obj (op R)`, and
  -- the global sections of `Spec R` and the codomain of the counit, agree only up to unfolding.
  (ΓSpec.locallyRingedSpaceAdjunction.homEquiv X (op R)).symm.injective <|
    Opposite.unop_injective h

end AlgebraicGeometry.LocallyRingedSpace
