/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.SmulSub
import TauCeti.Analysis.Fredholm.ClosedRange

/-!
# Fredholm shifts of a partial linear map, through its resolvent

Let `A` be a partial linear map on a Banach space `X` over `ℝ` or `ℂ` and `z` a point of its
resolvent set, with resolvent `R = R_A(z) = (z I - A)⁻¹`. For every scalar `w`, the shift
`w I - A : dom A → X` composed with `R` is the bounded operator `1 - (z - w) R`, which therefore
has the same range as the shift and a kernel isomorphic to that of the shift
(`TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.SmulSub`). So the shift has
finite-dimensional kernel and cokernel exactly when `1 - (z - w) R` is a Fredholm operator
(`LinearPMap.isFredholm_one_sub_smul_resolvent_iff`). No closedness or self-adjointness of `A` is
needed beyond the existence of the resolvent point `z`.

This turns questions about the essential spectrum of an unbounded operator into questions about
bounded Fredholm operators, to which the stability of Fredholmness under compact perturbations
applies; this is the route to Weyl's theorem on the essential spectrum.

## Main results

* `LinearPMap.isFredholm_one_sub_smul_resolvent_iff`: `1 - (z - w) R_A(z)` is Fredholm exactly
  when `w I - A` has finite-dimensional kernel and cokernel.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99,
  AMS 2009, §6.4, proof of Theorem 6.19.
-/

public section

namespace LinearPMap

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] [CompleteSpace X] {A : X →ₗ.[𝕜] X} {z : 𝕜}

/-- **Fredholm shifts through the resolvent.** Let `A` be a partial linear map on a Banach space
over `ℝ` or `ℂ`, and `z` a point of its resolvent set. For every scalar `w`, the bounded operator
`1 - (z - w) R_A(z)` is Fredholm exactly when the shift `w I - A : dom A → X` has
finite-dimensional kernel and cokernel. -/
theorem isFredholm_one_sub_smul_resolvent_iff (hz : z ∈ A.continuousResolventSet) (w : 𝕜) :
    (1 - (z - w) • A.resolvent z).IsFredholm ↔
      FiniteDimensional 𝕜 (LinearMap.ker (A.smulSub w)) ∧
        FiniteDimensional 𝕜 (X ⧸ LinearMap.range (A.smulSub w)) := by
  rw [TauCeti.isFredholm_iff_finite_ker_coker, finiteDimensional_ker_one_sub_smul_resolvent_iff hz,
    range_one_sub_smul_resolvent hz]

end LinearPMap
