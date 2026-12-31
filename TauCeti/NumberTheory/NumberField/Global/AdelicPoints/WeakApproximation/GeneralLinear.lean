/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.HopfAlgebra
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.WeakApproximation.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.WeakApproximation.AdditiveGroup
import TauCeti.Topology.Instances.Matrix.DenseRange

/-!
# Weak approximation for `GLₙ`

Let `K` be the fraction field of a Dedekind domain `R`, for instance a number field with its ring of
integers, let `S` be a finite set of places of `K`, given by infinite places and height one primes
of `R`, and let `K_S` be the product of the completions at the places of `S`. Then `GLₙ(K)` is dense
in `GLₙ(K_S)`, that is, `GLₙ` has weak approximation with respect to `S`. Indeed `GLₙ(K_S)` is open
in the space of `n × n` matrices over `K_S`, in which the matrices over `K` are dense, and a matrix
over `K` with invertible image is invertible (`DenseRange.generalLinearGroup_map_of_field`).

## Main results

* `TauCeti.AdelicPoints.denseRange_generalLinearGroup_map_completionsProd`: `GLₙ(K)` is dense in
  `GLₙ(K_S)`, as groups of matrices.
* `TauCeti.AdelicPoints.hasWeakApproximation_generalLinear`: weak approximation for `GLₙ`.

## References

* V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory*, Academic Press (1994),
  §7.1.
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti.AdelicPoints

universe u

variable (R : Type*) [CommRing R] [IsDedekindDomain R] (K : Type u) [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- The invertible matrices over `K` are dense in the invertible matrices over the product `K_S` of
the completions at the places of a finite set `S`. -/
theorem denseRange_generalLinearGroup_map_completionsProd (n : Type*) [Fintype n] [DecidableEq n]
    (Sinf : Finset (InfinitePlace K)) (Sf : Finset (HeightOneSpectrum R)) :
    DenseRange (Matrix.GeneralLinearGroup.map (n := n)
      (algebraMap K (CompletionsProd R K Sinf Sf))) :=
  (denseRange_algebraMap_completionsProd R K Sinf Sf).generalLinearGroup_map_of_field

/-- **Weak approximation for `GLₙ`**, with respect to every finite set of places. -/
theorem hasWeakApproximation_generalLinear (n : ℕ) (Sinf : Finset (InfinitePlace K))
    (Sf : Finset (HeightOneSpectrum R)) :
    HasWeakApproximation R K (GeneralLinear.coordinateHopfAlgebra K n) Sinf Sf := by
  refine (hasWeakApproximation_iff_denseRange_of_apply_eq
    (GeneralLinear.pointsContinuousMulEquiv n) (GeneralLinear.pointsMulEquiv n).symm.surjective
    fun g ↦ ?_).2 (denseRange_generalLinearGroup_map_completionsProd R K (Fin n) Sinf Sf)
  rw [completionsProdDiagonal_def, GeneralLinear.mapValue_pointsMulEquiv_symm_apply,
    GeneralLinear.pointsContinuousMulEquiv_apply, MulEquiv.apply_symm_apply,
    Algebra.toRingHom_ofId]

end TauCeti.AdelicPoints
