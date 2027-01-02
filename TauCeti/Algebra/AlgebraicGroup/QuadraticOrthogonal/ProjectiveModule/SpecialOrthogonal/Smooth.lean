/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.ProjectiveModule.SpecialOrthogonal.Basic
public import TauCeti.Algebra.AlgebraicGroup.Smooth.CommHopfAlgCat
import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.DetKernel.Smooth
import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Dickson.Smooth
import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.ProjectiveModule.Smooth
import TauCeti.Algebra.Bialgebra.FaithfullyFlat
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Smooth

/-!
# Smoothness of the special orthogonal group scheme of a form on a finite free module

Let `q` be a nondegenerate quadratic form on a finite free module `V` over a commutative
ring `R`. The special orthogonal group scheme `SO(q)`
(`TauCeti.QuadraticOrthogonal.ProjectiveModule.specialGroupScheme`) is smooth and faithfully flat
over `R`, with no assumption on `2` or on the rank. Both statements are transported
from the matrix group schemes of `q` in a basis of `V`. In even rank the orthogonal group scheme is
smooth too; in odd rank it need not be where `2` is not invertible.

## Main results

* `TauCeti.QuadraticOrthogonal.ProjectiveModule.algebraSmooth_specialCoordinateHopfAlgebra` and
  `TauCeti.QuadraticOrthogonal.ProjectiveModule.smooth_specialGroupScheme`: `SO(q)` is smooth.
* `TauCeti.QuadraticOrthogonal.ProjectiveModule.faithfullyFlat_specialCoordinateHopfAlgebra`:
  `SO(q)` is faithfully flat.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, Theorem C.1.5 (p. 305), for the smoothness of
  `SO(q)`.
-/

public section

open CategoryTheory

namespace TauCeti.QuadraticOrthogonal.ProjectiveModule

universe u v

variable {R : Type u} [CommRing R] {V : Type v} [AddCommGroup V] [Module R V] [Module.Free R V]
  [Module.Finite R V] {q : QuadraticForm R V} (hq : q.IsDiscrNondegenerate)

/-- **`SO(q)` is smooth for a nondegenerate form `q` on a finite free module** over any commutative
ring, with no assumption on `2` or on the parity of the rank. -/
theorem algebraSmooth_specialCoordinateHopfAlgebra :
    Algebra.Smooth R (specialCoordinateHopfAlgebra hq) := by
  cases subsingleton_or_nontrivial R
  · have : Subsingleton (specialCoordinateHopfAlgebra hq) := Module.subsingleton R _
    exact .of_equiv (default : R ≃ₐ[R] specialCoordinateHopfAlgebra hq)
  obtain hV | hV := Nat.even_or_odd (Module.finrank R V)
  · obtain ⟨n, hn⟩ := hV.two_dvd
    obtain rfl | h0 := eq_or_ne n 0
    · -- in rank `0` the group `SO(q)` is `O(q)`
      have h := specialHopfIdeal_eq_bot_of_finrank_eq_zero hq hn
      have := algebraSmooth_coordinateHopfAlgebra hV hq
      exact .of_equiv (_root_.CommHopfAlgCat.ofIso
        (eqToIso (congrArg (CommHopfAlgCat.quotient (coordinateHopfAlgebra q)) h) ≪≫
          CommHopfAlgCat.quotientBotIso _)).symm.toAlgEquiv
    · have : NeZero n := ⟨h0⟩
      let b := Module.finBasisOfFinrankEq R V hn
      have := algebraSmooth_dicksonKernelCoordinateHopfAlgebra (hq.basisRepr b).isFlatLocallySplit
      exact .of_equiv (_root_.CommHopfAlgCat.ofIso (specialIsoOfBasisOfEven hq b)).toAlgEquiv
  · let b := Module.finBasis R V
    have := algebraSmooth_detKernelCoordinateHopfAlgebra hV (hq.basisRepr b)
    exact .of_equiv (_root_.CommHopfAlgCat.ofIso (specialIsoOfBasisOfOdd hq hV b)).toAlgEquiv

/-- `SO(q)` lies in the class of smooth commutative Hopf algebras, for `q` nondegenerate. -/
theorem smoothCommHopfAlgProperty_specialCoordinateHopfAlgebra :
    smoothCommHopfAlgProperty R (specialCoordinateHopfAlgebra hq) :=
  (smoothCommHopfAlgProperty_iff _).mpr (algebraSmooth_specialCoordinateHopfAlgebra hq)

/-- **The structure morphism `SO(q) → Spec R` is smooth**, for `q` nondegenerate on a finite free
module. -/
theorem smooth_specialGroupScheme :
    AlgebraicGeometry.Smooth (specialGroupScheme hq).X.hom :=
  (smoothAffineGroupSchemeProperty_iff _ _).mp <|
    (algebraSmooth_iff_smooth_hopfSpec R (specialCoordinateHopfAlgebra hq)).mp
      (smoothCommHopfAlgProperty_specialCoordinateHopfAlgebra hq)

/-- **`SO(q)` is faithfully flat over `R`** for a nondegenerate form `q` on a finite free module. -/
theorem faithfullyFlat_specialCoordinateHopfAlgebra :
    Module.FaithfullyFlat R (specialCoordinateHopfAlgebra hq) :=
  have := algebraSmooth_specialCoordinateHopfAlgebra hq
  Bialgebra.faithfullyFlat_of_flat

end TauCeti.QuadraticOrthogonal.ProjectiveModule
