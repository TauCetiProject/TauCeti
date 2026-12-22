/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Basic

/-!
# Evaluation at powers of the Laurent parameter

Evaluation of integer Laurent polynomials at `T^d` followed by the structure map to a field `k` is
evaluation at `v^d`, where `v ∈ k` is the image of `T`.

## Main results

* `TauCeti.algebraMap_laurentEval_T`: the compatibility.
-/

public section

open LaurentPolynomial

namespace TauCeti

/-- Evaluation at `T^d ∈ ℤ[T;T⁻¹]`, mapped to a field `k`, is evaluation at `v^d ∈ k`. -/
theorem algebraMap_laurentEval_T (k : Type*) [Field k] [Algebra ℤ[T;T⁻¹] k] (d : ℕ)
    (p : ℤ[T;T⁻¹]) : algebraMap ℤ[T;T⁻¹] k (laurentEval ((isUnit_T (R := ℤ) d).unit) p) =
      laurentEval (laurentParameterUnit k ^ d) p := by
  have hu : Units.map ((algebraMap ℤ[T;T⁻¹] k).toIntAlgHom : ℤ[T;T⁻¹] →* k)
      (isUnit_T (R := ℤ) d).unit = laurentParameterUnit k ^ d := Units.ext (by simp)
  rw [← hu, ← comp_laurentEval]
  -- Both sides are the composite of the two evaluations, applied to `p`.
  rfl

end TauCeti
