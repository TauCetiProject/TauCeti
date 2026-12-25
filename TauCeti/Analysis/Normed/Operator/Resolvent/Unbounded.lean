/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.SpecificLimits.Normed
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.SpectralMapping
import TauCeti.Analysis.Normed.Operator.Resolvent.LowerBound

/-!
# Neumann perturbations of an unbounded operator's resolvent

The continuous-inverse foundation, the resolvent identity, and the bridge to Mathlib's algebraic
resolvent are developed in `TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic`. This file
proves the normed theory over nontrivially normed fields when the continuous endomorphism algebra
has summable geometric series, as it does on complete normed spaces. A sufficiently small bounded
perturbation of an operator preserves a resolvent point, and perturbing the spectral parameter
gives a local Neumann formula and openness of the resolvent set. Where the shifts `mu • I - A` are
bounded below, the resolvent set is also relatively closed, so it contains every preconnected set of
such scalars that it meets.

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
* `LinearPMap.mem_continuousResolventSet_of_norm_sub_lt`: a lower bound `c` for the shift at a
  resolvent point puts the open ball of radius `c` about it in the resolvent set.
* `LinearPMap.subset_continuousResolventSet_of_isPreconnected`: a preconnected set of scalars whose
  shifts are bounded below lies in the resolvent set as soon as it meets it.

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

/-- If `lambda` lies in the resolvent set of `A` and `lambda • I - A` is bounded below by `c`, then
every `mu` with `‖mu - lambda‖ < c` lies in the resolvent set. -/
theorem _root_.LinearPMap.mem_continuousResolventSet_of_norm_sub_lt {c : ℝ}
    (h : lambda ∈ A.continuousResolventSet)
    (hbound : ∀ x : A.domain, c * ‖(x : X)‖ ≤ ‖lambda • (x : X) - A x‖)
    (hmu : ‖mu - lambda‖ < c) : mu ∈ A.continuousResolventSet := by
  have hc : 0 < c := (norm_nonneg _).trans_lt hmu
  refine mem_continuousResolventSet_of_norm_mul_lt_one h ?_
  calc ‖mu - lambda‖ * ‖A.resolvent lambda‖ ≤ ‖mu - lambda‖ * c⁻¹ := by
        gcongr
        exact (_root_.LinearPMap.isResolventAt_resolvent h).norm_le_inv hc hbound
    _ < 1 := by rwa [← div_eq_mul_inv, div_lt_one hc]

/-- **The resolvent set is relatively closed where the shifts are bounded below.** A point `mu` of
the closure of the resolvent set of `A` lies in the resolvent set if `mu • I - A` is bounded below
by a positive constant. -/
theorem _root_.LinearPMap.mem_continuousResolventSet_of_mem_closure {c : ℝ} (hc : 0 < c)
    (hbound : ∀ x : A.domain, c * ‖(x : X)‖ ≤ ‖mu • (x : X) - A x‖)
    (h : mu ∈ _root_.closure A.continuousResolventSet) : mu ∈ A.continuousResolventSet := by
  obtain ⟨lambda, hlambda, hdist⟩ := Metric.mem_closure_iff.mp h (c / 2) (by positivity)
  rw [dist_eq_norm] at hdist
  refine _root_.LinearPMap.mem_continuousResolventSet_of_norm_sub_lt hlambda (fun x => ?_) hdist
  -- The shift at `lambda` is still bounded below by `c - ‖mu - lambda‖ ≥ c / 2`.
  have hsplit : ‖mu • (x : X) - A x‖ ≤
      ‖lambda • (x : X) - A x‖ + ‖mu - lambda‖ * ‖(x : X)‖ := by
    rw [← norm_smul]
    refine le_of_eq_of_le (congrArg _ ?_) (norm_add_le _ _)
    module
  have hsmall : ‖mu - lambda‖ * ‖(x : X)‖ ≤ c / 2 * ‖(x : X)‖ := by gcongr
  linarith [hbound x]

/-- **Resolvent points propagate along connected sets.** If `s` is a preconnected set of scalars,
`z • I - A` is bounded below by a positive constant for each `z ∈ s`, and `s` contains a resolvent
point of `A`, then all of `s` lies in the resolvent set. -/
theorem _root_.LinearPMap.subset_continuousResolventSet_of_isPreconnected {s : Set 𝕜}
    (hs : IsPreconnected s)
    (hbound : ∀ z ∈ s, ∃ c > 0, ∀ x : A.domain, c * ‖(x : X)‖ ≤ ‖z • (x : X) - A x‖)
    (hne : (s ∩ A.continuousResolventSet).Nonempty) : s ⊆ A.continuousResolventSet :=
  hs.subset_of_closure_inter_subset A.isOpen_continuousResolventSet hne fun z hz =>
    let ⟨_, hc, h⟩ := hbound z hz.2
    _root_.LinearPMap.mem_continuousResolventSet_of_mem_closure hc h hz.1

end TauCeti.LinearPMap

end
