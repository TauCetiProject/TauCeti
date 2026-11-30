/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.EilenbergMacLane.Basic
public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.Basic
public import TauCeti.Topology.CWComplex.Classical.CWType
public import TauCeti.Topology.Homotopy.Extension.Basic
import TauCeti.AlgebraicTopology.ClassifyingSpace.MapsToAspherical

/-!
# Pointed homotopy uniqueness of well-pointed aspherical spaces

Any two well-pointed aspherical spaces of CW type are isomorphic in `TauCeti.PointedHomotopyCat`
by a unique isomorphism realizing a prescribed isomorphism on `π₁`
(`TauCeti.IsAspherical.pointedHomotopyCatIso`,
`TauCeti.IsAspherical.eq_pointedHomotopyCatIso_of_fundamentalGroupFunctor_map_eq`), proved by
applying `TauCeti.HasHomotopyExtensionProperty.fundamentalGroupFunctor_map_bijective`.

## Main definitions

* `TauCeti.IsAspherical.pointedHomotopyCatIso`: **the unique isomorphism in `PointedHomotopyCat`
  between well-pointed aspherical spaces of CW type realizing a prescribed isomorphism on `π₁`.**

## Main results

* `TauCeti.IsAspherical.eq_pointedHomotopyCatIso_of_fundamentalGroupFunctor_map_eq`: uniqueness of
  the pointed isomorphism realizing a prescribed isomorphism on `π₁`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 0 (Proposition 0.19)
  and Section 1.B, Proposition 1B.9.
-/

public section

noncomputable section

universe u

namespace TauCeti

/-- **Pointed uniqueness of well-pointed aspherical spaces of CW type.** Two well-pointed
aspherical spaces of CW type are isomorphic in `PointedHomotopyCat` by a canonical isomorphism
realizing any prescribed isomorphism `φ` on fundamental groups. This isomorphism is unique
(`TauCeti.IsAspherical.eq_pointedHomotopyCatIso_of_fundamentalGroupFunctor_map_eq`).

The well-pointedness hypotheses (`HasHomotopyExtensionProperty`) cannot be dropped in general:
for example, the comb space based at a non-locally-contractible point is contractible (hence
aspherical and of CW type) without being pointed homotopy equivalent to a point. -/
def IsAspherical.pointedHomotopyCatIso {X Y : BasedTopologicalSpace.{u}} [CWType X.carrier]
    [CWType Y.carrier] (hX : IsAspherical X.carrier X.basepoint)
    (hY : IsAspherical Y.carrier Y.basepoint)
    (hX_hep : HasHomotopyExtensionProperty ({X.basepoint} : Set X.carrier))
    (hY_hep : HasHomotopyExtensionProperty ({Y.basepoint} : Set Y.carrier))
    (φ : FundamentalGroup X.carrier X.basepoint ≃* FundamentalGroup Y.carrier Y.basepoint) :
    PointedHomotopyCat.quotient.obj X ≅ PointedHomotopyCat.quotient.obj Y :=
  letI := hX.pathConnectedSpace
  letI := hY.pathConnectedSpace
  let hXY := hX_hep.fundamentalGroupFunctor_map_bijective hY.subsingleton_homotopyGroup
  let hYX := hY_hep.fundamentalGroupFunctor_map_bijective hX.subsingleton_homotopyGroup
  let hf := hXY.2 (GrpCat.ofHom φ.toMonoidHom)
  let hg := hYX.2 (GrpCat.ofHom φ.symm.toMonoidHom)
  { hom := hf.choose
    inv := hg.choose
    hom_inv_id :=
      (hX_hep.fundamentalGroupFunctor_map_bijective hX.subsingleton_homotopyGroup).1 <| by
        rw [CategoryTheory.Functor.map_comp, hf.choose_spec, hg.choose_spec,
          CategoryTheory.Functor.map_id]
        exact GrpCat.hom_ext <| MonoidHom.ext fun a ↦ φ.symm_apply_apply a
    inv_hom_id :=
      (hY_hep.fundamentalGroupFunctor_map_bijective hY.subsingleton_homotopyGroup).1 <| by
        rw [CategoryTheory.Functor.map_comp, hg.choose_spec, hf.choose_spec,
          CategoryTheory.Functor.map_id]
        exact GrpCat.hom_ext <| MonoidHom.ext fun a ↦ φ.apply_symm_apply a }

/-- The forward morphism of `IsAspherical.pointedHomotopyCatIso` induces `φ` on `π₁`. -/
@[simp]
theorem IsAspherical.fundamentalGroupFunctor_map_pointedHomotopyCatIso_hom
    {X Y : BasedTopologicalSpace.{u}} [CWType X.carrier] [CWType Y.carrier]
    (hX : IsAspherical X.carrier X.basepoint) (hY : IsAspherical Y.carrier Y.basepoint)
    (hX_hep : HasHomotopyExtensionProperty ({X.basepoint} : Set X.carrier))
    (hY_hep : HasHomotopyExtensionProperty ({Y.basepoint} : Set Y.carrier))
    (φ : FundamentalGroup X.carrier X.basepoint ≃* FundamentalGroup Y.carrier Y.basepoint) :
    PointedHomotopyCat.fundamentalGroupFunctor.map
        (hX.pointedHomotopyCatIso hY hX_hep hY_hep φ).hom =
      GrpCat.ofHom φ.toMonoidHom :=
  letI := hX.pathConnectedSpace
  ((hX_hep.fundamentalGroupFunctor_map_bijective hY.subsingleton_homotopyGroup).2
    (GrpCat.ofHom φ.toMonoidHom)).choose_spec

/-- The inverse morphism of `IsAspherical.pointedHomotopyCatIso` induces `φ⁻¹` on `π₁`. -/
@[simp]
theorem IsAspherical.fundamentalGroupFunctor_map_pointedHomotopyCatIso_inv
    {X Y : BasedTopologicalSpace.{u}} [CWType X.carrier] [CWType Y.carrier]
    (hX : IsAspherical X.carrier X.basepoint) (hY : IsAspherical Y.carrier Y.basepoint)
    (hX_hep : HasHomotopyExtensionProperty ({X.basepoint} : Set X.carrier))
    (hY_hep : HasHomotopyExtensionProperty ({Y.basepoint} : Set Y.carrier))
    (φ : FundamentalGroup X.carrier X.basepoint ≃* FundamentalGroup Y.carrier Y.basepoint) :
    PointedHomotopyCat.fundamentalGroupFunctor.map
        (hX.pointedHomotopyCatIso hY hX_hep hY_hep φ).inv =
      GrpCat.ofHom φ.symm.toMonoidHom :=
  letI := hY.pathConnectedSpace
  ((hY_hep.fundamentalGroupFunctor_map_bijective hX.subsingleton_homotopyGroup).2
    (GrpCat.ofHom φ.symm.toMonoidHom)).choose_spec

/-- **Uniqueness of the pointed isomorphism realizing `φ`.** Every isomorphism in
`PointedHomotopyCat` between well-pointed aspherical spaces of CW type that induces `φ` on `π₁`
agrees with `IsAspherical.pointedHomotopyCatIso`. -/
theorem IsAspherical.eq_pointedHomotopyCatIso_of_fundamentalGroupFunctor_map_eq
    {X Y : BasedTopologicalSpace.{u}} [CWType X.carrier] [CWType Y.carrier]
    (hX : IsAspherical X.carrier X.basepoint) (hY : IsAspherical Y.carrier Y.basepoint)
    (hX_hep : HasHomotopyExtensionProperty ({X.basepoint} : Set X.carrier))
    (hY_hep : HasHomotopyExtensionProperty ({Y.basepoint} : Set Y.carrier))
    (φ : FundamentalGroup X.carrier X.basepoint ≃* FundamentalGroup Y.carrier Y.basepoint)
    {e : PointedHomotopyCat.quotient.obj X ≅ PointedHomotopyCat.quotient.obj Y}
    (he : PointedHomotopyCat.fundamentalGroupFunctor.map e.hom = GrpCat.ofHom φ.toMonoidHom) :
    e = hX.pointedHomotopyCatIso hY hX_hep hY_hep φ :=
  letI := hX.pathConnectedSpace
  CategoryTheory.Iso.ext <|
    (hX_hep.fundamentalGroupFunctor_map_bijective hY.subsingleton_homotopyGroup).1
      (he.trans (hX.fundamentalGroupFunctor_map_pointedHomotopyCatIso_hom hY hX_hep hY_hep φ).symm)

end TauCeti
