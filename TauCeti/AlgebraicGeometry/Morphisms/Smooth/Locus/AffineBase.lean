/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra

/-!
# Smoothness at a point over an affine base

For a scheme locally of finite presentation over an affine base, a point is smooth precisely
when its local ring is formally smooth over the base ring. This compares the stalk-map
definition of the smooth locus with the canonical base algebra on the source stalk, using
localization at the image point. For an integral scheme, the generic-point criterion tests
formal smoothness of the function field; over a field, this lets separable generation detect
generic smoothness.
-/

public section

open CategoryTheory AlgebraicGeometry Scheme

namespace TauCeti.AlgebraicGeometry.Scheme

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  [LocallyOfFinitePresentation (X ↘ Spec (.of R))]

/-- Over an affine base, smoothness at a point is formal smoothness of its local ring with the
canonical base algebra structure. -/
theorem mem_smoothLocus_iff_formallySmooth_stalk (x : X) :
    x ∈ (X ↘ Spec (.of R)).smoothLocus ↔ Algebra.FormallySmooth R (X.presheaf.stalk x) := by
  let p : Spec (.of R) := (X ↘ Spec (.of R)) x
  have : p.asIdeal.IsPrime := p.isPrime
  let f := (Hom.stalkMap (X ↘ Spec (.of R)) x).hom.comp (Spec.stalkIso (.of R) p).inv.hom
  let : Algebra (Localization.AtPrime p.asIdeal) (X.presheaf.stalk x) := f.toAlgebra
  have : IsScalarTower R (Localization.AtPrime p.asIdeal) (X.presheaf.stalk x) := by
    apply IsScalarTower.of_algebraMap_eq'
    exact (algebraMap_stalk_eq_baseRingToStalk R X x).trans
      (baseRingToStalk_eq_stalkMap_comp R x)
  rw [Hom.mem_smoothLocus,
    ← RingHom.FormallySmooth.respectsIso.cancel_left_isIso (Spec.stalkIso (.of R) p).inv
      (Hom.stalkMap (X ↘ Spec (.of R)) x)]
  -- The composite of scheme stalk maps has ring homomorphism `f`; its algebra is `f.toAlgebra`.
  change f.FormallySmooth ↔ Algebra.FormallySmooth R (X.presheaf.stalk x)
  rw [show f = algebraMap (Localization.AtPrime p.asIdeal) (X.presheaf.stalk x) from rfl,
    RingHom.formallySmooth_algebraMap]
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := Localization.AtPrime p.asIdeal)
    p.asIdeal.primeCompl
  exact (Algebra.FormallySmooth.iff_restrictScalars (R := R)
    (A := Localization.AtPrime p.asIdeal) (B := X.presheaf.stalk x)).symm

omit [LocallyOfFinitePresentation (X ↘ Spec (.of R))] in
/-- Stalks of a smooth scheme over an affine base are formally smooth over its base ring. -/
theorem formallySmooth_stalk_of_smooth [Smooth (X ↘ Spec (.of R))] (x : X) :
    Algebra.FormallySmooth R (X.presheaf.stalk x) :=
  (mem_smoothLocus_iff_formallySmooth_stalk (R := R) x).mp
    (by rw [Hom.smoothLocus_eq_top]; trivial)

/-- An integral scheme is generically smooth over its base ring if its function field is
formally smooth over that ring. -/
theorem genericPoint_mem_smoothLocus_of_formallySmooth_functionField [IsIntegral X]
    [Algebra.FormallySmooth R X.functionField] :
    genericPoint X ∈ (X ↘ Spec (.of R)).smoothLocus := by
  rw [mem_smoothLocus_iff_formallySmooth_stalk]
  rw [stalkBaseAlgebra_genericPoint]
  infer_instance

end TauCeti.AlgebraicGeometry.Scheme
