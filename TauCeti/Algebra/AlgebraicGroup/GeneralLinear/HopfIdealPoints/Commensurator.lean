/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Commensurable
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Presentation
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.FixedPoints
import TauCeti.GroupTheory.Commensurable
import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing

/-!
# Integral points are commensurated by rational points

Let `𝒢` be a closed subgroup scheme of `GLₙ` over `ℤ`, given by a Hopf ideal, and let `O` be an
integral domain with finite quotients and fraction field `K`. Every element of `𝒢(K)` commensurates
the image of `𝒢(O)`: this image is the intersection of `𝒢(K)` with `GLₙ(O)`, and every element of
`GLₙ(K)` commensurates `GLₙ(O)`.

## Main results

* `TauCeti.GeneralLinear.IntegralPointsPresentation.commensurator_range_map_eq_top`: the
  commensurator of `𝒢(O)` in `𝒢(K)` is the whole group.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.1.
-/

public section

open Subgroup

namespace TauCeti.GeneralLinear.IntegralPointsPresentation

universe v w

variable {n : ℕ} {I : HopfIdeal ℤ (coordinateHopfAlgebra ℤ n)}

/-- **Every rational point commensurates the integral points**: for a closed subgroup scheme `𝒢` of
`GLₙ` and an integral domain `O` with finite quotients and fraction field `K`, the commensurator of
the image of `𝒢(O)` in `𝒢(K)` is the whole group. -/
theorem commensurator_range_map_eq_top {O : Type w} {K : Type v} [CommRing O] [Field K]
    [Algebra O K] [IsFractionRing O K] [Ring.HasFiniteQuotients O]
    (P : IntegralPointsPresentation n I O) (Q : IntegralPointsPresentation n I K) :
    Commensurable.commensurator (P.map Q (algebraMap O K)).range = ⊤ := by
  -- The integral points are the rational points in `GLₙ(O)`.
  have h : (P.map Q (algebraMap O K)).range =
      (HeckeRing.GLn.integralGL O K (Fin n)).comap Q.val.subtype :=
    Subgroup.ext fun _ ↦ by
      rw [mem_comap, Subgroup.subtype_apply, Q.mem_range_map_iff P (IsFractionRing.injective O K)]
  rw [h, eq_top_iff]
  refine le_trans ?_ (Commensurable.comap_commensurator_le _ _)
  rw [HeckeRing.GLn.commensurator_integralGL_eq_top, comap_top]

end TauCeti.GeneralLinear.IntegralPointsPresentation
