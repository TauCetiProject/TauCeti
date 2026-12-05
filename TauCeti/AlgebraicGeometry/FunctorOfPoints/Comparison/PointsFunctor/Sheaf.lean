/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.ZariskiTopology

/-!
# The LRS points functor is a Zariski sheaf

The points functor `A ↦ (Spec A ⟶ X)` of an LRS-scheme `X` over `Spec R` is a sheaf for the
algebraic Zariski topology on `(CommAlgCat R)ᵒᵖ`. It is the restriction along `algSpec` of the
functor represented by `X`, which is a sheaf because Mathlib's Zariski topology on schemes over
`Spec R` is subcanonical, and restriction along the continuous functor `algSpec` preserves
sheaves.

## Main declarations

* `TauCeti.CommAlgCat.isSheaf_pointsFunctor_obj_zariskiTopology`: `pointsFunctor X` is a sheaf
  for `zariskiTopology R`.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.CommAlgCat

variable {R : Type u} [CommRing R]

/-- **LRS points functors are Zariski sheaves.** For an LRS-scheme `X` over `Spec R`, the presheaf
`A ↦ (Spec A ⟶ X)` is a sheaf for the algebraic Zariski topology. -/
theorem isSheaf_pointsFunctor_obj_zariskiTopology (X : Over (Spec (CommRingCat.of R))) :
    Presheaf.IsSheaf (zariskiTopology R) ((pointsFunctor R).obj X) :=
  Functor.op_comp_isSheaf (algSpec (CommRingCat.of R)) (zariskiTopology R)
    (Scheme.zariskiTopology.over (Spec (CommRingCat.of R)))
    ((Scheme.zariskiTopology.over (Spec (CommRingCat.of R))).yoneda.obj X)

end TauCeti.CommAlgCat
