/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Dense.Basic
public import TauCeti.Topology.Algebra.Module.LinearPMap.Yosida

/-!
# Norm estimates for Yosida approximations of partial linear operators

The Yosida approximation `A_z = z² R(z) - z I` of a partial linear map `A` is defined, on
topological modules, in `TauCeti.Topology.Algebra.Module.LinearPMap.Yosida`. On a seminormed space
over a nontrivially normed field, a contractive normalized resolvent `z R(z)` gives the estimate
`‖A_z‖ ≤ 2 * ‖z‖`.

The convergence criteria for the normalized resolvents concern a scalar family `z i` along a filter
that eventually lies in the resolvent set `A.continuousResolventSet`. If the resolvents tend to zero
in norm, then the normalized resolvents converge to the identity on the domain of `A`. If moreover
the normalized resolvents are eventually uniformly bounded and the domain is dense, they converge
strongly to the identity on the whole space, so the Yosida approximations converge to `A` on its
domain (`LinearPMap.tendsto_yosidaApproximation_apply`). The criteria do not require completeness or
a semigroup structure.

## References

* Engel--Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Section II.3.5.
* Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Chapter 1.
-/

public section

noncomputable section

namespace LinearPMap

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- On the domain, normalized resolvents converge to the identity whenever the scalar family
eventually lies in `A.continuousResolventSet` and the resolvent norm tends to zero along it. -/
theorem tendsto_smul_resolvent_apply_of_mem {ι : Type*} {l : Filter ι} {z : ι → 𝕜}
    {A : X →ₗ.[𝕜] X}
    (hres : ∀ᶠ i in l, z i ∈ A.continuousResolventSet)
    (hzero : Filter.Tendsto (fun i => ‖A.resolvent (z i)‖) l (nhds 0))
    (x : A.domain) :
    Filter.Tendsto (fun i => z i • A.resolvent (z i) (x : X)) l (nhds (x : X)) := by
  have hRzero : Filter.Tendsto (fun i => A.resolvent (z i) (A x)) l (nhds 0) := by
    apply squeeze_zero_norm' (Filter.Eventually.of_forall fun i =>
      ContinuousLinearMap.le_opNorm (A.resolvent (z i)) (A x))
    simpa using hzero.mul_const ‖A x‖
  have heq : (fun i => (x : X) + A.resolvent (z i) (A x)) =ᶠ[l]
      (fun i => z i • A.resolvent (z i) (x : X)) := by
    filter_upwards [hres] with i hi
    rw [(A.resolvent_apply_comm (z i) x).trans
      (LinearPMap.apply_resolvent hi (x : X))]
    abel
  simpa only [add_zero] using (tendsto_const_nhds.add hRzero).congr' heq

/-- Eventually uniformly bounded normalized resolvents converge strongly to the identity if the
scalar family eventually lies in `A.continuousResolventSet`, the resolvents tend to zero in operator
norm and the operator has dense domain. -/
theorem tendsto_smul_resolvent_apply {ι : Type*} {l : Filter ι} {z : ι → 𝕜}
    {A : X →ₗ.[𝕜] X} {M : ℝ}
    (hres : ∀ᶠ i in l, z i ∈ A.continuousResolventSet)
    (hzero : Filter.Tendsto (fun i => ‖A.resolvent (z i)‖) l (nhds 0))
    (hbound : ∀ᶠ i in l, ‖z i • A.resolvent (z i)‖ ≤ M)
    (hdense : Dense (A.domain : Set X)) (x : X) :
    Filter.Tendsto (fun i => z i • A.resolvent (z i) x) l (nhds x) := by
  simpa only [_root_.smul_apply, one_apply_eq_self] using
    ContinuousLinearMap.tendsto_apply_of_dense (g := (1 : X →L[𝕜] X)) hdense hbound
      (fun y hy ↦ by
        simpa only [_root_.smul_apply, one_apply_eq_self] using
          tendsto_smul_resolvent_apply_of_mem hres hzero ⟨y, hy⟩) x

/-- The Yosida approximation has norm at most twice the parameter norm when its normalized
resolvent is contractive. -/
theorem norm_yosidaApproximation_le {A : X →ₗ.[𝕜] X} {lambda : 𝕜}
    (hres : ‖lambda‖ * ‖LinearPMap.resolvent A lambda‖ ≤ 1) :
    ‖yosidaApproximation A lambda‖ ≤ 2 * ‖lambda‖ := by
  have hscaled : ‖lambda • (lambda • LinearPMap.resolvent A lambda)‖ ≤ ‖lambda‖ := by
    simpa only [norm_smul, mul_one] using
      mul_le_mul_of_nonneg_left hres (norm_nonneg lambda)
  have hone : ‖lambda • (1 : X →L[𝕜] X)‖ ≤ ‖lambda‖ := by
    simpa only [norm_smul, ContinuousLinearMap.one_def, mul_one] using
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le (𝕜 := 𝕜) (E := X))
        (norm_nonneg lambda)
  calc
    ‖yosidaApproximation A lambda‖
        = ‖lambda • (lambda • LinearPMap.resolvent A lambda) - lambda • (1 : X →L[𝕜] X)‖ := by
          rw [yosidaApproximation_def, smul_smul, pow_two]
    _ ≤ ‖lambda • (lambda • LinearPMap.resolvent A lambda)‖ + ‖lambda • (1 : X →L[𝕜] X)‖ :=
      norm_sub_le _ _
    _ ≤ ‖lambda‖ + ‖lambda‖ := add_le_add hscaled hone
    _ = 2 * ‖lambda‖ := (two_mul _).symm

end LinearPMap
