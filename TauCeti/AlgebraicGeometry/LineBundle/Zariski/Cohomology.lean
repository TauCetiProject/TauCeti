/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Zariski.Frame.Torsor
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

When inverse image on opens is cocontinuous, `LineBundleClass.pushforwardUnitsH1MulEquiv` also
identifies line bundles on the source with first cohomology of the pushed-forward units.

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

section

variable {X Y : Scheme.{u}}

-- Topological pushforward is restriction along the inverse-image functor on opens.
private def pushforwardUnitsCoefficientIso (g : Y ⟶ X) :
    (abelianSheafToGrpSheaf (Opens.grothendieckTopology X)).obj
      ((TopCat.Sheaf.pushforward AddCommGrpCat g.base).obj Y.regularUnitSheaf) ≅
    ((Opens.map g.base).sheafPushforwardContinuous GrpCat (Opens.grothendieckTopology X)
      (Opens.grothendieckTopology Y)).obj
      ((abelianSheafToGrpSheaf (Opens.grothendieckTopology Y)).obj Y.regularUnitSheaf) :=
  (abelianSheafToGrpSheafPushforwardIso (Opens.grothendieckTopology X)
    (Opens.grothendieckTopology Y) (Opens.map g.base)).app Y.regularUnitSheaf

variable (g : Y ⟶ X)
  [(Opens.map g.base).IsCocontinuous (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)]

/-- When inverse image on opens is cocontinuous, the Picard group of the source is first cohomology
of its units pushed forward to the target. -/
def LineBundleClass.pushforwardUnitsH1MulEquiv :
    LineBundleClass Y ≃* Multiplicative
      (((TopCat.Sheaf.pushforward AddCommGrpCat g.base).obj Y.regularUnitSheaf).H 1) :=
  (LineBundleClass.unitsH1MulEquiv Y).trans (mulEquivSheafH Y.regularUnitSheaf).symm
    |>.trans (restrictMulEquiv (Opens.map g.base)
      ((abelianSheafToGrpSheaf (Opens.grothendieckTopology Y)).obj Y.regularUnitSheaf))
    |>.trans (mapMulEquiv (pushforwardUnitsCoefficientIso g).symm)
    |>.trans (mulEquivSheafH
      ((TopCat.Sheaf.pushforward AddCommGrpCat g.base).obj Y.regularUnitSheaf))

/-- The pushforward cohomology class of a line-bundle class is obtained by restricting its
units torsor class and transporting coefficients along the pushforward comparison. -/
theorem LineBundleClass.pushforwardUnitsH1MulEquiv_apply (q : LineBundleClass Y) :
    pushforwardUnitsH1MulEquiv g q =
      mulEquivSheafH ((TopCat.Sheaf.pushforward AddCommGrpCat g.base).obj Y.regularUnitSheaf)
        (map ((abelianSheafToGrpSheafPushforwardIso (Opens.grothendieckTopology X)
          (Opens.grothendieckTopology Y) (Opens.map g.base)).inv.app Y.regularUnitSheaf)
          (restrict (Opens.grothendieckTopology X) (Opens.map g.base)
            (((unitsH1MulEquiv Y).trans (mulEquivSheafH Y.regularUnitSheaf).symm) q))) := by
  simp only [pushforwardUnitsH1MulEquiv, MulEquiv.trans_apply, restrictMulEquiv_apply,
    mapMulEquiv_apply, pushforwardUnitsCoefficientIso]
  -- The inverse of the component is definitionally the component of the inverse.
  rfl

/-- The pushforward cohomology class of a line bundle is represented by the restriction of
its frame torsor, with coefficients changed along the pushforward comparison. -/
@[simp]
theorem LineBundleClass.pushforwardUnitsH1MulEquiv_mk (L : InvertibleSheaf Y) :
    pushforwardUnitsH1MulEquiv g (mk L) =
      Multiplicative.ofAdd
        (equivSheafH ((TopCat.Sheaf.pushforward AddCommGrpCat g.base).obj Y.regularUnitSheaf)
          (map ((abelianSheafToGrpSheafPushforwardIso (Opens.grothendieckTopology X)
            (Opens.grothendieckTopology Y) (Opens.map g.base)).inv.app Y.regularUnitSheaf)
            (restrict (Opens.grothendieckTopology X) (Opens.map g.base)
              (Sheaf.NonabelianH1.mk (L.obj.smallFrameTorsor.map Y.restrictGmGrpIso.hom))))) := by
  rw [pushforwardUnitsH1MulEquiv_apply, MulEquiv.trans_apply, unitsH1MulEquiv_mk,
    mulEquivSheafH_symm_apply, toAdd_ofAdd, Equiv.symm_apply_apply, mulEquivSheafH_apply]

/-- After restriction along the cocontinuous inverse-image functor on opens, a map out of the
pushed-forward unit sheaf acts on the restricted units torsor class. -/
theorem LineBundleClass.map_pushforwardUnitsH1MulEquiv (q : LineBundleClass Y)
    {D : TopCat.Sheaf AddCommGrpCat X}
    (φ : (TopCat.Sheaf.pushforward AddCommGrpCat g.base).obj Y.regularUnitSheaf ⟶ D) :
    Sheaf.H.map φ 1 (pushforwardUnitsH1MulEquiv g q).toAdd =
      equivSheafH D (map (abelianSheafToGrpSheafPushforwardMap (Opens.grothendieckTopology X)
        (Opens.grothendieckTopology Y) (Opens.map g.base) φ)
        (restrict (Opens.grothendieckTopology X) (Opens.map g.base)
          (((unitsH1MulEquiv Y).trans (mulEquivSheafH Y.regularUnitSheaf).symm) q))) := by
  let J := Opens.grothendieckTopology X
  let a := restrict J (Opens.map g.base)
    (((unitsH1MulEquiv Y).trans (mulEquivSheafH Y.regularUnitSheaf).symm) q)
  let e := pushforwardUnitsCoefficientIso g
  calc
    _ = Sheaf.H.map φ 1 (equivSheafH _ (map e.inv a)) := by
      simpa only [mulEquivSheafH_apply, toAdd_ofAdd, e, a, pushforwardUnitsCoefficientIso,
        Iso.app_inv] using
        congrArg (fun b ↦ Sheaf.H.map φ 1 b.toAdd) (pushforwardUnitsH1MulEquiv_apply g q)
    _ = equivSheafH D (map ((abelianSheafToGrpSheaf J).map φ) (map e.inv a)) :=
      (equivSheafH_map φ _).symm
    _ = equivSheafH D (map (e.inv ≫ (abelianSheafToGrpSheaf J).map φ) a) :=
      congrArg (equivSheafH D) (Sheaf.NonabelianH1.map_map e.inv _ a)
    _ = _ := congrArg (fun m ↦ equivSheafH D (map m a))
      (abelianSheafToGrpSheafPushforwardMap_def J (Opens.grothendieckTopology Y)
        (Opens.map g.base) φ).symm

end

/-- `LineBundleClass X` is `u`-small for every scheme `X : Scheme.{u}`, since `unitsH1MulEquiv`
embeds it into the first cohomology of the units. -/
instance LineBundleClass.small : Small.{u} (LineBundleClass X) :=
  small_of_injective (LineBundleClass.unitsH1MulEquiv X).injective

end

end TauCeti.AlgebraicGeometry
