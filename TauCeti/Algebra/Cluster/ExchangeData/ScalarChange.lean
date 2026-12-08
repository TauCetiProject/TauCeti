/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeData.Basic

/-!
# Scalar change of polynomial exchange data

Changing the scalars of polynomial exchange data commutes with mutation. The exchange
degrees and matrix stay fixed under scalar change, and the dilation in a mutation is
computed from the images of the original endpoint units.
-/

public section

namespace TauCeti.ExchangeData

variable {R S I K : Type*} [CommSemiring R] [CommSemiring S] {row : K ↪ I}
  [DecidableEq I] [DecidableEq K]

/-- Scalar-system mutation commutes with applying a multiplicative coefficient map. -/
@[simp]
theorem map_mutation_trivial (d : ExchangeData R row) (f : R →*₀ S) (k : K) :
    (d.mutation (CoefficientSystem.trivial R) k).map f =
      (d.map f).mutation (CoefficientSystem.trivial S) k :=
  map_mutation_of_normalize f (fun H ↦ by simp [CoefficientSystem.trivial_normalize]) d k

/-- A coefficient map intertwines every word of scalar-system mutations. -/
@[simp]
theorem map_mutationWord_trivial (d : ExchangeData R row) (f : R →*₀ S) (w : List K) :
    (d.mutationWord (CoefficientSystem.trivial R) w).map f =
      (d.map f).mutationWord (CoefficientSystem.trivial S) w := by
  simp only [mutationWord_eq_foldl]
  exact (List.foldl_hom (fun d : ExchangeData R row ↦ d.map f)
    (fun d k ↦ (d.map_mutation_trivial f k).symm)).symm

end TauCeti.ExchangeData
