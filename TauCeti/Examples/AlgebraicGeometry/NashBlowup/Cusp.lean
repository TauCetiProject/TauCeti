/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NashBlowup.Normalized.Iterate
public import TauCeti.AlgebraicGeometry.NashBlowup.Trivial
public import TauCeti.Examples.AlgebraicGeometry.Modules.LocallyFreeQuotient.Cusp.Spec
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Dense
import TauCeti.AlgebraicGeometry.NashBlowup.Normalized.Trivial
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
  Núñez-Betancourt cannot be dropped. All Nash iterates are then isomorphic to `X`, and the Nash
  iteration does not resolve `X`. In characteristic `p` this phenomenon is known for the curves
  `x^p = y^q` with `q ≠ p` prime (Castillo, Duarte, Leyton-Álvarez and Liendo).
* In characteristic `0` no such quotient exists, and `ν` is not an isomorphism.
* In every characteristic the map from the normalized Nash blowup to `X` is not an isomorphism,
  because `X` is not normal. If `k` is perfect, the first normalized Nash iterate is smooth, so the
  normalized Nash iteration resolves `X`. In characteristics `2` and `3` the two iterations
  therefore differ from index `1` on.

## References

* A. Nobile, *Some properties of the Nash blowing-up*, Pacific J. Math. 60 (1975), 297–305,
  Examples 1 and 2.
* F. Castillo, D. Duarte, M. Leyton-Álvarez and A. Liendo, *Nash blowup fails to resolve
  singularities in dimensions four and higher*, arXiv:2409.19767, Introduction, for the Nash
  iteration in characteristic `2` and `3`.
-/

public section

open AlgebraicGeometry CategoryTheory Polynomial TauCeti.AlgebraicGeometry
  TauCeti.CuspDifferentialsExample

universe u

namespace TauCeti.NashBlowupExample

variable (k : Type u) [Field k]

/-- The smooth locus of dimension `1` of the cusp is dense. -/
theorem dense_smoothLocusOfDim_cusp :
    Dense (smoothLocusOfDim k (Spec (.of (CuspRing k))) 1 : Set (Spec (.of (CuspRing k)))) := by
  have : GeometricallyReduced (Spec (.of (CuspRing k)) ↘ Spec (.of k)) := by
    rw [specOverSpec_over]
    exact geometricallyReduced_specAlgebraMap k (CuspRing k)
  exact dense_smoothLocusOfDim_iff.mpr
    ⟨isPureDimensional_cusp k, Scheme.Hom.dense_smoothLocus_of_geometricallyReduced _⟩

/-- The projection of the Nash blowup of the cusp is an isomorphism if and only if the differentials
of the cusp have a locally free quotient of rank `1`. -/
theorem isIso_nashBlowupHom_cusp_iff :
    IsIso (nashBlowupHom k (Spec (.of (CuspRing k))) 1) ↔
      HasLocallyFreeQuotientOfDifferentials k (Spec (.of (CuspRing k))) 1 :=
  isIso_nashBlowupHom_iff (dense_smoothLocusOfDim_cusp k)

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

/-- **Check.** The map from the normalized Nash blowup of the cusp to the cusp is not an
isomorphism, in any characteristic, because the cusp is not normal. In characteristic `2` the
projection of the Nash blowup itself is an isomorphism
(`isIso_nashBlowupHom_cusp_of_two_eq_zero`). -/
theorem not_isIso_normalizedNashBlowupHom_cusp :
    ¬ IsIso (normalizedNashBlowupHom k (Spec (.of (CuspRing k))) 1) := fun h ↦
  not_isNormalScheme_cusp k ((isIso_normalizedNashBlowupHom_iff k _ 1).mp h).1

/-- **Check.** Over a perfect field the first normalized Nash iterate of the cusp is smooth. -/
theorem smooth_normalizedNashIterate_cusp_one [PerfectField k] :
    Smooth (normalizedNashIterate k (Spec (.of (CuspRing k))) 1 1 ↘ Spec (.of k)) :=
  have := smoothOfRelativeDimension_one_normalizedNashBlowup k (Spec (.of (CuspRing k)))
  SmoothOfRelativeDimension.smooth 1
    (normalizedNashBlowup k (Spec (.of (CuspRing k))) 1 ↘ Spec (.of k))

-- **Check.** Over a perfect field the normalized Nash iteration resolves the cusp.
example [PerfectField k] : NormalizedNashIterationResolves k (Spec (.of (CuspRing k))) 1 :=
  normalizedNashIterationResolves_one k _

variable {k}

/-- If the differentials of the cusp have a locally free quotient of rank `1`, the Nash iteration
does not resolve the cusp, because all its Nash iterates are isomorphic to the cusp. -/
theorem not_nashIterationResolves_cusp_of_hasLocallyFreeQuotientOfDifferentials
    (h : HasLocallyFreeQuotientOfDifferentials k (Spec (.of (CuspRing k))) 1) :
    ¬ NashIterationResolves k (Spec (.of (CuspRing k))) 1 := fun hres ↦ by
  obtain ⟨i, hi⟩ := (iterationResolves_iff _ _).mp hres
  have := h.isIso_nashIterateHom (dense_smoothLocusOfDim_cusp k) i
  rw [← HomIsOver.comp_over (f := nashIterateHom k (Spec (.of (CuspRing k))) 1 i)
    (S := Spec (.of k)), MorphismProperty.cancel_left_of_respectsIso @Smooth] at hi
  exact CuspNotSmoothExample.not_smooth_cusp k hi

/-- **Check.** In characteristic `2` every Nash iterate of the cusp is isomorphic to the cusp. -/
theorem isIso_nashIterateHom_cusp_of_two_eq_zero (h2 : (2 : k) = 0) (i : ℕ) :
    IsIso (nashIterateHom k (Spec (.of (CuspRing k))) 1 i) :=
  (hasLocallyFreeQuotientOfDifferentials_cusp_of_two_eq_zero h2).isIso_nashIterateHom
    (dense_smoothLocusOfDim_cusp k) i

/-- **Check.** In characteristic `3` every Nash iterate of the cusp is isomorphic to the cusp. -/
theorem isIso_nashIterateHom_cusp_of_three_eq_zero (h3 : (3 : k) = 0) (i : ℕ) :
    IsIso (nashIterateHom k (Spec (.of (CuspRing k))) 1 i) :=
  (hasLocallyFreeQuotientOfDifferentials_cusp_of_three_eq_zero h3).isIso_nashIterateHom
    (dense_smoothLocusOfDim_cusp k) i

/-- **Check.** In characteristic `2` the Nash iteration does not resolve the cusp. -/
theorem not_nashIterationResolves_cusp_of_two_eq_zero (h2 : (2 : k) = 0) :
    ¬ NashIterationResolves k (Spec (.of (CuspRing k))) 1 :=
  not_nashIterationResolves_cusp_of_hasLocallyFreeQuotientOfDifferentials
    (hasLocallyFreeQuotientOfDifferentials_cusp_of_two_eq_zero h2)

/-- **Check.** In characteristic `3` the Nash iteration does not resolve the cusp. -/
theorem not_nashIterationResolves_cusp_of_three_eq_zero (h3 : (3 : k) = 0) :
    ¬ NashIterationResolves k (Spec (.of (CuspRing k))) 1 :=
  not_nashIterationResolves_cusp_of_hasLocallyFreeQuotientOfDifferentials
    (hasLocallyFreeQuotientOfDifferentials_cusp_of_three_eq_zero h3)

end TauCeti.NashBlowupExample
