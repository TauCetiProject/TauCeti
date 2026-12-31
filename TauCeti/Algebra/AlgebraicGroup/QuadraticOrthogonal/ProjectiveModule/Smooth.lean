/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.ProjectiveModule.Basic
public import TauCeti.Algebra.AlgebraicGroup.Smooth.CommHopfAlgCat
public import TauCeti.LinearAlgebra.QuadraticForm.HalfDiscriminant
import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.DetKernel.Smooth
import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Smooth
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Smooth

/-!
# Smoothness of the orthogonal group scheme of a form on a finite free module

Let `q` be a nondegenerate quadratic form on a finite free module `V` over a commutative ring `R`
(`QuadraticForm.IsDiscrNondegenerate`), with orthogonal group scheme `O(q) ⊆ GL(V)`
(`TauCeti.QuadraticOrthogonal.ProjectiveModule.groupScheme`). It is faithfully flat over `R`, and it
is smooth over `R` if the rank of `V` is even. Both statements are transported from the matrix group
scheme of `q` in a basis of `V`. Nothing is assumed of `2`.

## Main results

* `TauCeti.QuadraticOrthogonal.ProjectiveModule.algebraSmooth_coordinateHopfAlgebra` and
  `TauCeti.QuadraticOrthogonal.ProjectiveModule.smooth_groupScheme`: `O(q)` is smooth in even rank.
* `TauCeti.QuadraticOrthogonal.ProjectiveModule.faithfullyFlat_coordinateHopfAlgebra`: `O(q)` is
  faithfully flat, in any rank.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, Theorem C.1.5, for the smoothness of `O(q)` in
  even rank.
-/

public section

open CategoryTheory

namespace TauCeti.QuadraticOrthogonal.ProjectiveModule

universe u v

variable {R : Type u} [CommRing R] {V : Type v} [AddCommGroup V] [Module R V] [Module.Free R V]
  [Module.Finite R V] {q : QuadraticForm R V}

/-- **`O(q)` is smooth for a nondegenerate form `q` on a finite free module of even rank** over any
commutative ring, with no assumption on `2`. -/
theorem algebraSmooth_coordinateHopfAlgebra (hV : Even (Module.finrank R V))
    (hq : q.IsDiscrNondegenerate) : Algebra.Smooth R (coordinateHopfAlgebra q) := by
  cases subsingleton_or_nontrivial R
  · have : Subsingleton (coordinateHopfAlgebra q) := Module.subsingleton R _
    exact .of_equiv (default : R ≃ₐ[R] coordinateHopfAlgebra q)
  let b := Module.finBasis R V
  have := QuadraticOrthogonal.algebraSmooth_coordinateHopfAlgebra hV
    (hq.basisRepr b)
  exact .of_equiv (_root_.CommHopfAlgCat.ofIso (isoOfBasis q b)).toAlgEquiv

/-- `O(q)` lies in the class of smooth commutative Hopf algebras, for `q` nondegenerate of even
rank. -/
theorem smoothCommHopfAlgProperty_coordinateHopfAlgebra (hV : Even (Module.finrank R V))
    (hq : q.IsDiscrNondegenerate) : smoothCommHopfAlgProperty R (coordinateHopfAlgebra q) :=
  (smoothCommHopfAlgProperty_iff _).mpr (algebraSmooth_coordinateHopfAlgebra hV hq)

/-- **The structure morphism `O(q) → Spec R` is smooth**, for `q` nondegenerate on a finite free
module of even rank. -/
theorem smooth_groupScheme (hV : Even (Module.finrank R V)) (hq : q.IsDiscrNondegenerate) :
    AlgebraicGeometry.Smooth (groupScheme q).X.hom :=
  (smoothAffineGroupSchemeProperty_iff _ _).mp <|
    (algebraSmooth_iff_smooth_hopfSpec R (coordinateHopfAlgebra q)).mp
      (smoothCommHopfAlgProperty_coordinateHopfAlgebra hV hq)

/-- **`O(q)` is faithfully flat over `R`** for a nondegenerate form `q` on a finite free module, of
any rank. -/
theorem faithfullyFlat_coordinateHopfAlgebra (hq : q.IsDiscrNondegenerate) :
    Module.FaithfullyFlat R (coordinateHopfAlgebra q) := by
  cases subsingleton_or_nontrivial R
  · have : Subsingleton (coordinateHopfAlgebra q) := Module.subsingleton R _
    exact .of_linearEquiv _ _ (LinearEquiv.ofSubsingleton (coordinateHopfAlgebra q) R)
  let b := Module.finBasis R V
  have := QuadraticOrthogonal.faithfullyFlat_coordinateHopfAlgebra
    (hq.basisRepr b)
  exact .of_linearEquiv _ _
    (_root_.CommHopfAlgCat.ofIso (isoOfBasis q b)).symm.toAlgEquiv.toLinearEquiv

end TauCeti.QuadraticOrthogonal.ProjectiveModule
