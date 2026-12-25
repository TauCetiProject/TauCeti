/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.LinearAlgebra.LinearPMap.SmulSub
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic
import TauCeti.Analysis.Fredholm.ClosedRange

/-!
# Fredholm shifts of a partial linear map, through its resolvent

Let `A` be a partial linear map on a topological vector space `X` and `z` a point of its resolvent
set, so that the resolvent `R = R_A(z) = (z I - A)⁻¹` is a continuous linear bijection from `X` onto
`dom A`. For
every scalar `w`, the shift `w I - A : dom A → X` composed with `R` is the bounded operator

`(w I - A) R = 1 - (z - w) R`

(`LinearPMap.smulSub_resolvent`). So the shift and this bounded operator have the same range
(`LinearPMap.range_one_sub_smul_resolvent`), and `R` maps the kernel of the bounded operator
isomorphically onto the kernel of the shift. On a Banach space over `ℝ` or `ℂ` the shift therefore
has finite-dimensional kernel and cokernel exactly when `1 - (z - w) R` is a Fredholm operator
(`LinearPMap.isFredholm_one_sub_smul_resolvent_iff`). No closedness or self-adjointness of `A` is
needed beyond the existence of the resolvent point `z`.

This turns questions about the essential spectrum of an unbounded operator into questions about
bounded Fredholm operators, to which the stability of Fredholmness under compact perturbations
applies; this is the route to Weyl's theorem on the essential spectrum.

## Main results

* `LinearPMap.smulSub_resolvent`: `(w I - A) R_A(z) y = y - (z - w) R_A(z) y`.
* `LinearPMap.range_one_sub_smul_resolvent`: the ranges of `1 - (z - w) R_A(z)` and of
  `w I - A` coincide.
* `LinearPMap.finiteDimensional_ker_one_sub_smul_resolvent_iff`: their kernels are
  finite-dimensional together.
* `LinearPMap.isFredholm_one_sub_smul_resolvent_iff`: `1 - (z - w) R_A(z)` is Fredholm exactly
  when `w I - A` has finite-dimensional kernel and cokernel.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99,
  AMS 2009, §6.4, proof of Theorem 6.19.
-/

public section

namespace LinearPMap

section CommRing

variable {𝕜 X : Type*} [CommRing 𝕜] [AddCommGroup X] [TopologicalSpace X] [Module 𝕜 X]
  {A : X →ₗ.[𝕜] X} {z : 𝕜}

/-- **The shift on the range of the resolvent.** For `z` in the resolvent set of `A` and every
scalar `w`, `(w I - A) R_A(z) y = y - (z - w) R_A(z) y`. -/
theorem smulSub_resolvent (hz : z ∈ A.continuousResolventSet) (w : 𝕜) (y : X) :
    A.smulSub w ⟨A.resolvent z y, resolvent_mem_domain hz y⟩ =
      y - (z - w) • A.resolvent z y := by
  rw [smulSub_apply, apply_resolvent hz, sub_smul]
  abel

/-- The resolvent at a point `z` of the resolvent set, as a linear equivalence from `X` onto the
domain of `A`; its inverse is the shift `z I - A`. -/
private noncomputable def resolventEquivDomain (hz : z ∈ A.continuousResolventSet) :
    X ≃ₗ[𝕜] A.domain :=
  .ofLinearMap ((A.resolvent z : X →ₗ[𝕜] X).codRestrict A.domain (resolvent_mem_domain hz))
    (A.smulSub z)
    (LinearMap.ext fun x ↦ Subtype.ext (by simp [resolvent_smul_sub_apply hz x]))
    (LinearMap.ext fun y ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply, smulSub_apply]
      exact smul_sub_apply_resolvent hz y)

private theorem resolventEquivDomain_apply (hz : z ∈ A.continuousResolventSet) (y : X) :
    resolventEquivDomain hz y = ⟨A.resolvent z y, resolvent_mem_domain hz y⟩ :=
  (rfl)

variable [IsTopologicalAddGroup X] [ContinuousConstSMul 𝕜 X]

/-- The shift `w I - A` composed with the resolvent at `z` is `1 - (z - w) R_A(z)`. -/
private theorem smulSub_comp_resolventEquivDomain (hz : z ∈ A.continuousResolventSet) (w : 𝕜) :
    (A.smulSub w).comp (resolventEquivDomain hz : X →ₗ[𝕜] A.domain) =
      ((1 - (z - w) • A.resolvent z : X →L[𝕜] X) : X →ₗ[𝕜] X) :=
  LinearMap.ext fun y ↦ by
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, resolventEquivDomain_apply,
      smulSub_resolvent hz]
    simp

/-- The bounded operator `1 - (z - w) R_A(z)` has the same range as the shift `w I - A`, for `z` in
the resolvent set of `A`. -/
theorem range_one_sub_smul_resolvent (hz : z ∈ A.continuousResolventSet) (w : 𝕜) :
    LinearMap.range ((1 - (z - w) • A.resolvent z : X →L[𝕜] X) : X →ₗ[𝕜] X) =
      LinearMap.range (A.smulSub w) := by
  rw [← smulSub_comp_resolventEquivDomain hz w,
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]

end CommRing

section Field

variable {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [TopologicalSpace X] [Module 𝕜 X]
  [IsTopologicalAddGroup X] [ContinuousConstSMul 𝕜 X] {A : X →ₗ.[𝕜] X} {z : 𝕜}

/-- The bounded operator `1 - (z - w) R_A(z)` has finite-dimensional kernel exactly when the shift
`w I - A` has, for `z` in the resolvent set of `A`: the resolvent maps the first kernel
isomorphically onto the second. -/
theorem finiteDimensional_ker_one_sub_smul_resolvent_iff (hz : z ∈ A.continuousResolventSet)
    (w : 𝕜) :
    FiniteDimensional 𝕜 (LinearMap.ker ((1 - (z - w) • A.resolvent z : X →L[𝕜] X) : X →ₗ[𝕜] X)) ↔
      FiniteDimensional 𝕜 (LinearMap.ker (A.smulSub w)) := by
  rw [← smulSub_comp_resolventEquivDomain hz w, LinearMap.ker_comp]
  exact Module.Finite.equiv_iff ((resolventEquivDomain hz).ofSubmodules _ _
    (Submodule.map_comap_eq_of_surjective (resolventEquivDomain hz).surjective _))

end Field

section Banach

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

end Banach

end LinearPMap
