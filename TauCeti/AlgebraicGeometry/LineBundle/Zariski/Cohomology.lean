/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Zariski.FrameTorsor
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.SheafH.Basic
public import TauCeti.Topology.Sheaves.Cohomology.Instances
import TauCeti.AlgebraicGeometry.LineBundle.FrameTorsor.Tensor
import TauCeti.AlgebraicGeometry.Sites.Big.Sheafify
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Map
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Restrict

/-!
# Line bundles and cohomology of the sheaf of units

Restricting the multiplicative group to the opens of a scheme identifies it with
the units of its structure sheaf. The map from line-bundle classes to small Zariski
cohomology takes the class of the restricted frame torsor. This map is bijective
and sends tensor product to addition. In particular the line-bundle classes on a scheme in
universe `u` form a `u`-small type (`TauCeti.AlgebraicGeometry.LineBundleClass.small`).

## References

* [Stacks Project, Theorem 59.24.1 (03P8)](https://stacks.math.columbia.edu/tag/03P8).
-/

public section

open CategoryTheory TopologicalSpace

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable (X : Scheme.{u})

open Sheaf.NonabelianH1

private abbrev smallZariski := Opens.grothendieckTopology X

/-- The Picard group is isomorphic to small Zariski cohomology of the units, with tensor
product corresponding to addition in cohomology. -/
def LineBundleClass.unitsH1MulEquiv : LineBundleClass X ≃* Multiplicative
    ((X.regularUnitSheaf).H 1) :=
  (frameTorsorClassMulEquiv Scheme.zariskiTopology_le_fpqcTopology le_rfl).trans
    (restrictMulEquiv (J := smallZariski X) X.restrictFunctor _)
    |>.trans (mapMulEquiv X.restrictGmGrpIso)
    |>.trans (mulEquivSheafH (X.regularUnitSheaf))

/-- The image of a line bundle under `unitsH1MulEquiv` is the sheaf cohomology class of its
restricted frame torsor, with coefficients changed along `Scheme.restrictGmGrpIso`. -/
@[simp]
theorem LineBundleClass.unitsH1MulEquiv_mk (L : InvertibleSheaf X) :
    unitsH1MulEquiv X (mk L) = Multiplicative.ofAdd
      (Sheaf.NonabelianH1.equivSheafH (X.regularUnitSheaf)
        (Sheaf.NonabelianH1.mk (L.obj.smallFrameTorsor.map X.restrictGmGrpIso.hom))) := by
  simp only [unitsH1MulEquiv, MulEquiv.trans_apply, frameTorsorClassMulEquiv_apply,
    restrictMulEquiv_apply, mapMulEquiv_apply, mulEquivSheafH_apply,
    frameTorsorClass_mk, Sheaf.NonabelianH1.restrict_mk,
    Sheaf.NonabelianH1.map_mk]

/-- `LineBundleClass X` is `u`-small for every scheme `X : Scheme.{u}`, since `unitsH1MulEquiv`
embeds it into the first cohomology of the units. -/
instance LineBundleClass.small : Small.{u} (LineBundleClass X) :=
  small_of_injective (LineBundleClass.unitsH1MulEquiv X).injective

end

end TauCeti.AlgebraicGeometry
