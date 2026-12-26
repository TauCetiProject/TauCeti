/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NashBlowup.Trivial
public import TauCeti.Examples.AlgebraicGeometry.Modules.LocallyFreeQuotient.Cusp.Spec
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Dense
import TauCeti.Examples.AlgebraicGeometry.Scheme.CuspNotSmooth
import TauCeti.AlgebraicGeometry.Geometrically.Reduced

/-!
# Checks: the Nash blowup of the cusp

Let `k` be a field and `X = Spec k[x, y]/(y² − x³)` the cusp, a geometrically reduced curve which is
not smooth over `k`. By `TauCeti.AlgebraicGeometry.isIso_nashBlowupHom_iff`, the projection `ν` of
its Nash blowup is an isomorphism if and only if `Ω_{X/k}` has a locally free quotient of rank `1`.

* Such a quotient exists in characteristic `2` (`dx ↦ 0`, `dy ↦ 1`) and in characteristic `3`
  (`dx ↦ 1`, `dy ↦ 0`). In both cases `ν` is an isomorphism although `X` is not smooth. So the
  characteristic zero hypothesis in Nobile's theorem and the normality in the theorem of Duarte and
  Núñez-Betancourt cannot be dropped.
* In characteristic `0` no such quotient exists, and `ν` is not an isomorphism.

## References

* A. Nobile, *Some properties of the Nash blowing-up*, Pacific J. Math. 60 (1975), 297–305,
  Examples 1 and 2.
-/

public section

open AlgebraicGeometry CategoryTheory Polynomial TauCeti.AlgebraicGeometry
  TauCeti.CuspDifferentialsExample

universe u

namespace TauCeti.NashBlowupExample

variable (k : Type u) [Field k]

/-- The projection of the Nash blowup of the cusp is an isomorphism if and only if the differentials
of the cusp have a locally free quotient of rank `1`. -/
theorem isIso_nashBlowupHom_cusp_iff :
    IsIso (nashBlowupHom k (Spec (.of (CuspRing k))) 1) ↔
      HasLocallyFreeQuotientOfDifferentials k (Spec (.of (CuspRing k))) 1 := by
  have : _root_.IsReduced (CuspRing k) := Algebra.isReduced_of_isGeometricallyReduced k
  have : GeometricallyReduced (Spec (.of (CuspRing k)) ↘ Spec (.of k)) := by
    rw [specOverSpec_over]
    exact geometricallyReduced_specAlgebraMap k (CuspRing k)
  exact isIso_nashBlowupHom_iff_of_isPureDimensional (isPureDimensional_cusp k)
    (Scheme.Hom.dense_smoothLocus_of_geometricallyReduced _)

variable {k}

/-- **Check.** In characteristic `2` the projection of the Nash blowup of the cusp is an
isomorphism. -/
theorem isIso_nashBlowupHom_cusp_of_two_eq_zero (h2 : (2 : k) = 0) :
    IsIso (nashBlowupHom k (Spec (.of (CuspRing k))) 1) :=
  (isIso_nashBlowupHom_cusp_iff k).mpr
    (hasLocallyFreeQuotientOfDifferentials_cusp_of_two_eq_zero h2)

/-- **Check.** In characteristic `3` the projection of the Nash blowup of the cusp is an
isomorphism. -/
theorem isIso_nashBlowupHom_cusp_of_three_eq_zero (h3 : (3 : k) = 0) :
    IsIso (nashBlowupHom k (Spec (.of (CuspRing k))) 1) :=
  (isIso_nashBlowupHom_cusp_iff k).mpr
    (hasLocallyFreeQuotientOfDifferentials_cusp_of_three_eq_zero h3)

variable (k)

/-- **Check.** In characteristic `0` the projection of the Nash blowup of the cusp is not an
isomorphism, by Nobile's theorem. -/
theorem not_isIso_nashBlowupHom_cusp_of_charZero [CharZero k] :
    ¬ IsIso (nashBlowupHom k (Spec (.of (CuspRing k))) 1) := by
  rw [isIso_nashBlowupHom_iff_smooth_of_charZero (isPureDimensional_cusp k)]
  exact CuspNotSmoothExample.not_smooth_cusp k

end TauCeti.NashBlowupExample
