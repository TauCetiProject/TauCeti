/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.RingHom.Smooth
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Dickson.SpecialOrthogonal
public import TauCeti.Algebra.AlgebraicGroup.Smooth.CommHopfAlgCat
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Smooth
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Kernel.Open
import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Dickson.Quotient
import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Smooth
import TauCeti.Algebra.Bialgebra.FaithfullyFlat
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Smooth
import TauCeti.LinearAlgebra.QuadraticForm.FppfNormalForm

/-!
# Smoothness of the Dickson invariant and of the special orthogonal group scheme in even rank

Let `q` be a quadratic form on `R^{2n}`, `n ≥ 1`, over a commutative ring `R`, which is split over a
faithfully flat `R`-algebra (`QuadraticForm.IsFlatLocallySplit`). These are the nondegenerate forms
(`QuadraticForm.isFlatLocallySplit_iff_isDiscrNondegenerate`). Nothing is assumed of `2`.

The orthogonal group scheme `O(q)` is smooth over `R`
(`TauCeti.QuadraticOrthogonal.algebraSmooth_coordinateHopfAlgebra`), and the constant group `ℤ/2ℤ`
is étale over `R`. Hence the Dickson invariant `D_q : O(q) → ℤ/2ℤ` is a smooth homomorphism. It is
surjective, so it is faithfully flat. Its kernel `SO(q)` is therefore smooth over `R`, and it is an
open and closed subgroup scheme of `O(q)`.

## Main results

* `TauCeti.QuadraticOrthogonal.smooth_dicksonMap` and
  `TauCeti.QuadraticOrthogonal.faithfullyFlat_dicksonMap`: the Dickson invariant is smooth and
  faithfully flat.
* `TauCeti.QuadraticOrthogonal.algebraSmooth_dicksonKernelCoordinateHopfAlgebra` and
  `TauCeti.QuadraticOrthogonal.smooth_dicksonKernelGroupScheme`: `SO(q)` is smooth over `R`.
* `TauCeti.QuadraticOrthogonal.faithfullyFlat_dicksonKernelCoordinateHopfAlgebra`: `SO(q)` is
  faithfully flat over `R`.
* `TauCeti.QuadraticOrthogonal.isOpenImmersion_dicksonKernelInclusion`: `SO(q)` is open in `O(q)`.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, Theorem C.1.5 for smoothness, and §§C.2 and C.3
  for the Dickson invariant and the special orthogonal group scheme.
-/

public section

open CategoryTheory
open QuadraticForm (IsFlatLocallySplit)

namespace TauCeti.QuadraticOrthogonal

universe u

variable {R : Type u} [CommRing R] {n : ℕ} [NeZero n] {q : QuadraticForm R (Fin (2 * n) → R)}
  (hq : IsFlatLocallySplit q)

/-- **The Dickson invariant `D_q : O(q) → ℤ/2ℤ` is smooth.** -/
theorem smooth_dicksonMap : (dicksonMap hq).hom.toAlgHom.toRingHom.Smooth := by
  have := algebraSmooth_coordinateHopfAlgebra (even_two_mul n)
    (_root_.QuadraticForm.isFlatLocallySplit_iff_isDiscrNondegenerate.mp hq)
  let C := ConstantGroup.coordinateRing R (Multiplicative (ZMod 2))
  let K := coordinateHopfAlgebra R (2 * n) q
  let _ : Algebra C K := (dicksonMap hq).hom.toAlgHom.toAlgebra
  have : IsScalarTower R C K :=
    .of_algebraMap_eq fun r ↦ ((dicksonMap hq).hom.toAlgHom.commutes r).symm
  have h : Algebra.Smooth C K :=
    ⟨.of_restrictScalars R C K, .of_restrict_scalars_finitePresentation R C K⟩
  exact RingHom.smooth_algebraMap.mpr h

/-- **The Dickson invariant `D_q : O(q) → ℤ/2ℤ` is faithfully flat**: it is smooth, hence flat, and
surjective. -/
theorem faithfullyFlat_dicksonMap : (dicksonMap hq).hom.toAlgHom.toRingHom.FaithfullyFlat :=
  RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr
    ⟨(smooth_dicksonMap hq).flat, comap_dicksonMap_surjective hq⟩

/-- **`SO(q)` is smooth for a nondegenerate form `q` of positive even rank** over any commutative
ring, with no assumption on `2`: it is the kernel of the smooth homomorphism `D_q`. -/
theorem algebraSmooth_dicksonKernelCoordinateHopfAlgebra :
    Algebra.Smooth R (dicksonKernelCoordinateHopfAlgebra hq) :=
  _root_.CommHopfAlgCat.algebraSmooth_quotient_kernelHopfIdeal_of_smooth (smooth_dicksonMap hq)

/-- `SO(q)` lies in the class of smooth commutative Hopf algebras, in positive even rank. -/
theorem smoothCommHopfAlgProperty_dicksonKernelCoordinateHopfAlgebra :
    smoothCommHopfAlgProperty R (dicksonKernelCoordinateHopfAlgebra hq) :=
  (smoothCommHopfAlgProperty_iff _).mpr (algebraSmooth_dicksonKernelCoordinateHopfAlgebra hq)

/-- **The structure morphism `SO(q) → Spec R` is smooth**, in positive even rank. -/
theorem smooth_dicksonKernelGroupScheme :
    AlgebraicGeometry.Smooth (dicksonKernelGroupScheme hq).X.hom :=
  (smoothAffineGroupSchemeProperty_iff _ _).mp <|
    (algebraSmooth_iff_smooth_hopfSpec R (dicksonKernelCoordinateHopfAlgebra hq)).mp
      (smoothCommHopfAlgProperty_dicksonKernelCoordinateHopfAlgebra hq)

/-- **`SO(q)` is faithfully flat over `R`**, in positive even rank. -/
theorem faithfullyFlat_dicksonKernelCoordinateHopfAlgebra :
    Module.FaithfullyFlat R (dicksonKernelCoordinateHopfAlgebra hq) :=
  have := algebraSmooth_dicksonKernelCoordinateHopfAlgebra hq
  Bialgebra.faithfullyFlat_of_flat

/-- **`SO(q)` is open in `O(q)`**, in positive even rank. It is also closed, by
`TauCeti.QuadraticOrthogonal.isClosedImmersion_dicksonKernelInclusion`. -/
theorem isOpenImmersion_dicksonKernelInclusion :
    AlgebraicGeometry.IsOpenImmersion (dicksonKernelInclusion hq).hom.hom.left := by
  rw [dicksonKernelInclusion_def]
  exact CommHopfAlgCat.isOpenImmersion_kernelSpecι (dicksonMap hq)

end TauCeti.QuadraticOrthogonal
