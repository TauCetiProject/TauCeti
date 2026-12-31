/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.WeakApproximation.Basic
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Topology
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.WeakApproximation.AdditiveGroup
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup.Elementary

/-!
# Weak approximation for `SLₙ`

Let `K` be the fraction field of a Dedekind domain `R`, for instance a number field with its ring of
integers, let `S` be a finite set of places of `K`, given by infinite places and height one primes
of `R`, and let `K_S` be the product of the completions at the places of `S`. Then `SLₙ(K)` is dense
in `SLₙ(K_S)`, that is, `SLₙ` has weak approximation with respect to `S`. Approximating the entries
of a matrix over `K_S` does not keep its determinant equal to `1`; instead, `SLₙ(K_S)` is generated
by transvections, since `K_S` is a finite product of fields, and a transvection over `K_S` is a
limit of transvections over `K` (`DenseRange.specialLinearGroup_map_of_finite_maximalSpectrum`).

## Main results

* `TauCeti.AdelicPoints.denseRange_specialLinearGroup_map_completionsProd`: `SLₙ(K)` is dense in
  `SLₙ(K_S)`, as groups of matrices.
* `TauCeti.AdelicPoints.hasWeakApproximation_specialLinear`: weak approximation for `SLₙ`.

## References

* A. S. Rapinchuk, *On strong approximation for algebraic groups*, MSRI Publications 61 (2014),
  arXiv:1207.4425, Lemma 1.2, p. 3.
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti.AdelicPoints

universe u

variable (R : Type*) [CommRing R] [IsDedekindDomain R] (K : Type u) [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- The matrices of determinant one over `K` are dense in those over the product `K_S` of the
completions at the places of a finite set `S`. -/
theorem denseRange_specialLinearGroup_map_completionsProd (n : Type*) [Fintype n] [DecidableEq n]
    (Sinf : Finset (InfinitePlace K)) (Sf : Finset (HeightOneSpectrum R)) :
    DenseRange (Matrix.SpecialLinearGroup.map (n := n)
      (algebraMap K (CompletionsProd R K Sinf Sf))) :=
  (denseRange_algebraMap_completionsProd R K Sinf
    Sf).specialLinearGroup_map_of_finite_maximalSpectrum

/-- **Weak approximation for `SLₙ`**, with respect to every finite set of places. -/
theorem hasWeakApproximation_specialLinear (n : ℕ) (Sinf : Finset (InfinitePlace K))
    (Sf : Finset (HeightOneSpectrum R)) :
    HasWeakApproximation R K (SpecialLinear.coordinateHopfAlgebra K n) Sinf Sf := by
  refine (hasWeakApproximation_iff_denseRange_of_apply_eq
    (SpecialLinear.pointsContinuousMulEquiv K _ n)
    (SpecialLinear.pointsMulEquiv (R := K) (A := K) n).symm.surjective
    fun g ↦ ?_).2 (denseRange_specialLinearGroup_map_completionsProd R K (Fin n) Sinf Sf)
  rw [completionsProdDiagonal_def, SpecialLinear.mapValue_pointsMulEquiv_symm_apply,
    SpecialLinear.pointsContinuousMulEquiv_apply, MulEquiv.apply_symm_apply,
    AlgHom.toRingHom_eq_coe, Algebra.toRingHom_ofId]

end TauCeti.AdelicPoints
