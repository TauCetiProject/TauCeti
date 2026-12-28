/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Adjoint functionals

For a continuous linear map `K` into a real inner product space, `adjointFunctional K v` is the
continuous functional `⟪v, K ·⟫`. Its definition needs neither an inner product on the source nor
completeness. On Hilbert spaces it is the inner product with the Hilbert adjoint applied to `v`.

## Main declarations

* `TauCeti.adjointFunctional`: the functional induced by `K` and `v`.
* `TauCeti.adjointFunctional_apply`: its value at a vector.
* `TauCeti.adjointFunctional_eq_innerSL_adjoint`: its relation to the Hilbert adjoint.
* `ContinuousLinearMap.toDual_comp_eq_toDual_adjoint`: the same relation for the Riesz
  isomorphism, `(toDual ℝ V v).comp L = toDual ℝ H (L† v)`.
-/

public section

noncomputable section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace TauCeti

variable {U V : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The functional `K* v = ⟪v, K ·⟫` on `U`, for a continuous linear map `K` from `U` to an inner
product space `V` and `v` in `V`. -/
def adjointFunctional (K : U →L[ℝ] V) (v : V) : StrongDual ℝ U :=
  (innerSL ℝ v).comp K

/-- The adjoint functional is `innerSL ℝ v` composed with `K`. -/
theorem adjointFunctional_def (K : U →L[ℝ] V) (v : V) :
    adjointFunctional K v = (innerSL ℝ v).comp K := (rfl)

/-- The adjoint functional at `u` is `⟪v, K u⟫`. -/
@[simp]
theorem adjointFunctional_apply (K : U →L[ℝ] V) (v : V) (u : U) :
    adjointFunctional K v u = ⟪v, K u⟫_ℝ := by
  rw [adjointFunctional_def, ContinuousLinearMap.comp_apply, innerSL_apply_apply]

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- On Hilbert spaces the adjoint functional `K* v` is the inner product with the Hilbert adjoint
of `K` applied to `v`. -/
theorem adjointFunctional_eq_innerSL_adjoint (L : H →L[ℝ] V) (v : V) :
    adjointFunctional L v = innerSL ℝ (adjoint L v) := by
  ext x
  rw [adjointFunctional_apply, innerSL_apply_apply, adjoint_inner_left]

/-- On Hilbert spaces, precomposing the Riesz functional `⟪v, ·⟫` with `L` gives the Riesz
functional of `L† v`. -/
theorem _root_.ContinuousLinearMap.toDual_comp_eq_toDual_adjoint (L : H →L[ℝ] V) (v : V) :
    (InnerProductSpace.toDual ℝ V v).comp L = InnerProductSpace.toDual ℝ H (adjoint L v) := by
  ext x
  rw [comp_apply, InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
    adjoint_inner_left]

end TauCeti
