/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.Zariski.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.Fpqc.Basic
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.FiniteHypercovers
import TauCeti.CategoryTheory.Sites.Hypercover.FilteredColimits
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit

/-!
# The LRS points functor is a Zariski and an fpqc sheaf

The points functor `A ↦ (Spec A ⟶ X)` of an LRS-scheme `X` over `Spec R` is a sheaf for the
algebraic Zariski topology and for the algebraic fpqc topology on `(CommAlgCat R)ᵒᵖ`. It is the
restriction along `algSpec` of the functor represented by `X`, which is a sheaf because Mathlib's
Zariski and fpqc topologies on schemes over `Spec R` are subcanonical, and restriction along the
continuous functor `algSpec` preserves sheaves. As filtered colimits of fpqc sheaves of sets are
fpqc sheaves, a filtered colimit of points functors, computed in presheaves, is an fpqc sheaf:
this is the sheaf property of an ind-scheme presented as a filtered colimit of schemes.

## Main declarations

* `CategoryTheory.Over.isSheaf_pointsFunctor_obj_zariskiTopology`: `pointsFunctor X` is a sheaf
  for `zariskiTopology R`.
* `CategoryTheory.Over.isSheaf_pointsFunctor_obj_fpqcTopology`: `pointsFunctor X` is a sheaf
  for `fpqcTopology R`, including at nonreduced test algebras.
* `CategoryTheory.Functor.isSheaf_colimit_pointsFunctor_fpqcTopology`: a filtered colimit of points
  functors is a sheaf for `fpqcTopology R`.
-/

public section

open CategoryTheory AlgebraicGeometry Limits

universe u

variable {R : Type u} [CommRing R]

open TauCeti.CommAlgCat

namespace CategoryTheory.Over

/-- **LRS points functors are Zariski sheaves.** For an LRS-scheme `X` over `Spec R`, the presheaf
`A ↦ (Spec A ⟶ X)` is a sheaf for the algebraic Zariski topology. -/
theorem isSheaf_pointsFunctor_obj_zariskiTopology (X : Over (Spec (CommRingCat.of R))) :
    Presheaf.IsSheaf (zariskiTopology R) ((pointsFunctor R).obj X) :=
  Functor.op_comp_isSheaf (algSpec (CommRingCat.of R)) (zariskiTopology R)
    (Scheme.zariskiTopology.over (Spec (CommRingCat.of R)))
    ((Scheme.zariskiTopology.over (Spec (CommRingCat.of R))).yoneda.obj X)

/-- **LRS points functors are fpqc sheaves.** For an LRS-scheme `X` over `Spec R`, the presheaf
`A ↦ (Spec A ⟶ X)` is a sheaf for the algebraic fpqc topology. -/
theorem isSheaf_pointsFunctor_obj_fpqcTopology (X : Over (Spec (CommRingCat.of R))) :
    Presheaf.IsSheaf (fpqcTopology R) ((pointsFunctor R).obj X) :=
  Functor.op_comp_isSheaf (algSpec (CommRingCat.of R)) (fpqcTopology R)
    (Scheme.fpqcTopology.over (Spec (CommRingCat.of R)))
    ((Scheme.fpqcTopology.over (Spec (CommRingCat.of R))).yoneda.obj X)

end CategoryTheory.Over

namespace CategoryTheory.Functor

/-- **Filtered colimits of points functors are fpqc sheaves.** For a filtered diagram `X` of
LRS-schemes over `Spec R`, the presheaf colimit of the points functors `A ↦ (Spec A ⟶ X i)` is a
sheaf for the algebraic fpqc topology. -/
theorem isSheaf_colimit_pointsFunctor_fpqcTopology {I : Type*} [Category I] [Small.{u} I]
    [IsFiltered I] (X : I ⥤ Over (Spec (CommRingCat.of R))) :
    Presheaf.IsSheaf (fpqcTopology R) (colimit (X ⋙ pointsFunctor R)) :=
  (fpqcTopology R).finiteOneHypercoverFamily.{0}.isSheaf_colimit
    (fun _ E ↦ ((fpqcTopology R).finiteOneHypercoverFamily_iff E).mp) _ fun i ↦
      (X.obj i).isSheaf_pointsFunctor_obj_fpqcTopology

end CategoryTheory.Functor
