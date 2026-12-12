/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.SpecificLimits.Normed
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.SpectralMapping

/-!
# Neumann perturbations of an unbounded operator's resolvent

The continuous-inverse foundation, the resolvent identity, and the bridge to Mathlib's algebraic
resolvent are developed in `TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic`. This file
proves the normed theory over nontrivially normed fields when the continuous endomorphism algebra
has summable geometric series, as it does on complete normed spaces. A sufficiently small bounded
perturbation of an operator preserves a resolvent point, and perturbing the spectral parameter
gives a local Neumann formula and openness of the resolvent set.

For `A : X →ₗ.[𝕜] X`, the chosen inverse `A.resolvent lambda` is a bounded operator whenever
`lambda ∈ A.continuousResolventSet`. No semigroup assumption is needed, so this theory applies to
operators not yet known to generate a semigroup, as in the Hille--Yosida generation theorem.

## Main results

* `ContinuousLinearMap.isResolventAt_vadd_of_norm_mul_resolvent_lt_one`: the inverse after a
  bounded perturbation small against the resolvent.
* `TauCeti.LinearPMap.mem_continuousResolventSet_of_norm_mul_lt_one` and
  `LinearPMap.isOpen_continuousResolventSet`: the Neumann perturbation of a resolvent point and
  openness of the resolvent set.
* `TauCeti.LinearPMap.resolvent_eq_mul_inverse_one_sub`: the local Neumann formula for the
  resolvent itself.

## References

Engel--Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Section IV.1 and
Theorem II.3.5; Pazy, *Semigroups of Linear Operators and Applications to Partial Differential
Equations*, Chapter 1.
-/

public section

noncomputable section

open scoped Topology

namespace TauCeti.LinearPMap

open _root_.LinearPMap (IsResolventAt)

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] [HasSummableGeomSeries (X →L[𝕜] X)]
variable {A : X →ₗ.[𝕜] X} {lambda mu : 𝕜}

/-- If `lambda` lies in the resolvent set of `A` and `‖B R(lambda, A)‖ < 1`, then
`R(lambda, A) (I - B R(lambda, A))⁻¹` inverts `lambda • I - (B + A)`. -/
theorem _root_.ContinuousLinearMap.isResolventAt_vadd_of_norm_mul_resolvent_lt_one
    (B : X →L[𝕜] X)
    (h : lambda ∈ A.continuousResolventSet) (hB : ‖B * A.resolvent lambda‖ < 1) :
    IsResolventAt ((B : X →ₗ[𝕜] X) +ᵥ A) lambda
      (A.resolvent lambda * Ring.inverse (1 - B * A.resolvent lambda)) :=
  ContinuousLinearMap.isResolventAt_vadd_of_isUnit_one_sub_mul_resolvent B h
    (isUnit_one_sub_of_norm_lt_one hB)

/-- **The Neumann perturbation of a resolvent point.** If `lambda` lies in the resolvent set and
`‖mu - lambda‖ * ‖R(lambda)‖ < 1`, then `mu` lies in it too. -/
theorem mem_continuousResolventSet_of_norm_mul_lt_one (h : lambda ∈ A.continuousResolventSet)
    (hmu : ‖mu - lambda‖ * ‖A.resolvent lambda‖ < 1) : mu ∈ A.continuousResolventSet :=
  (mem_continuousResolventSet_iff_isUnit_one_sub_smul_resolvent h).mpr
    (isUnit_one_sub_of_norm_lt_one (by rwa [norm_smul, norm_sub_rev]))

/-- **Local Neumann formula for the resolvent.** Inside the ball
`‖mu - lambda‖ * ‖R(lambda)‖ < 1`, the resolvent at `mu` is obtained by multiplying
`R(lambda)` by the ring inverse of `1 - (lambda - mu) R(lambda)`. -/
theorem resolvent_eq_mul_inverse_one_sub (h : lambda ∈ A.continuousResolventSet)
    (hmu : ‖mu - lambda‖ * ‖A.resolvent lambda‖ < 1) :
    A.resolvent mu = A.resolvent lambda *
      Ring.inverse (1 - (lambda - mu) • A.resolvent lambda) :=
  resolvent_eq_mul_inverse_one_sub_smul_resolvent h
    (isUnit_one_sub_of_norm_lt_one (by rwa [norm_smul, norm_sub_rev]))

/-- **The resolvent set is open.** -/
theorem _root_.LinearPMap.isOpen_continuousResolventSet (A : X →ₗ.[𝕜] X) :
    IsOpen A.continuousResolventSet := by
  rw [isOpen_iff_mem_nhds]
  intro lambda h
  have hsmall : ∀ᶠ mu in 𝓝 lambda, ‖mu - lambda‖ * ‖A.resolvent lambda‖ < 1 :=
    ((continuous_id.sub continuous_const).norm.mul continuous_const).continuousAt.eventually_lt
      continuousAt_const (by simp)
  filter_upwards [hsmall] with mu hmu using mem_continuousResolventSet_of_norm_mul_lt_one h hmu

end TauCeti.LinearPMap

end
