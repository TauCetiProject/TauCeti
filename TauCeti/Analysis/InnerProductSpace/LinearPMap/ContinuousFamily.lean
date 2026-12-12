/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Power
public import TauCeti.LinearAlgebra.LinearPMap.CommonDomain
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import TauCeti.Analysis.Normed.Module.ContinuousInverse

/-!
# Green operators and spectral powers of continuous families on a common domain

Let `H` be a complex Hilbert space, `D` a Banach space and `ι : D →L H` an injective bounded
operator. A bounded operator `T : D →L H` defines the unbounded operator
`A = LinearMap.domainOperator ι T hι` on `H`, with domain the range of `ι`, acting by `ι x ↦ T x`.
This is how elliptic operators of order `m` on a closed manifold are realized in `L²`, with `D` the
Sobolev space `H^m` and `T` the extension of the operator to `H^m → L²`.

If `A` is self-adjoint with compact resolvent and injective, then `T` is invertible
(`ContinuousLinearMap.isInvertible_of_ker_domainOperator_eq_bot`) and the Green operator of `A` is
`ι ∘ T⁻¹` (`ContinuousLinearMap.greenOperator_domainOperator`); both facts are in
`TauCeti.Analysis.InnerProductSpace.LinearPMap.Green`. Inversion is continuous on the
invertible operators (`Continuous.clm_inverse`), so the Green operator depends continuously on
`T`: for a family `y ↦ T y` of such operators, continuous in the operator norm, the Green
operators `G y` of the operators `A y = domainOperator ι (T y) hι` are continuous in the operator
norm (`ContinuousLinearMap.continuous_greenOperator_domainOperator`). If the `A y` are moreover
strictly positive, the continuous functional calculus of the positive operators `G y` is continuous
in `G y`, and so the spectral powers `(A y)^{-s} = (G y)^s` (`LinearPMap.negPow`) are continuous in
the operator norm for every real `s ≥ 0`
(`ContinuousLinearMap.continuous_negPow_domainOperator`).

The domain of `A y` is the same for every `y`, but its graph norm need not be. Nothing is assumed
about the parameter space beyond its topology; for a compact set of parameters, apply these results
to the subtype of that set.

## Main results

* `ContinuousLinearMap.continuous_greenOperator_domainOperator`: the Green operators of a continuous
  family are continuous.
* `ContinuousLinearMap.continuous_negPow_domainOperator`: so are the spectral powers `A^{-s}` of a
  continuous family of strictly positive operators.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Chapter IV, §2 (continuity of the
  resolvent in the operator `T` for a fixed domain).
-/

public section

noncomputable section

open Function
open scoped InnerProductSpace NNReal

namespace ContinuousLinearMap

variable {H D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [CompleteSpace D] {ι : D →L[ℂ] H} {hι : Injective ι}

section Family

variable {Z : Type*} [TopologicalSpace Z] {T : Z → D →L[ℂ] H}
  (hA : ∀ y, IsSelfAdjoint (ι.toLinearMap.domainOperator (T y).toLinearMap hι))
  (h : ∀ y, (ι.toLinearMap.domainOperator (T y).toLinearMap hι).HasCompactResolvent)
  (hker : ∀ y, (ι.toLinearMap.domainOperator (T y).toLinearMap hι).ker = ⊥)

include hker in
/-- **Continuity of the Green operator in a parameter.** Let `y ↦ T y : D →L H` be a family of
bounded operators, continuous in the operator norm, such that each operator `ι x ↦ T y x`, with
domain the range of an injective `ι : D →L H`, is self-adjoint with compact resolvent and
injective. Then its Green operator depends continuously on `y` in the operator norm. -/
theorem continuous_greenOperator_domainOperator (hT : Continuous T) :
    Continuous fun y ↦ (ι.toLinearMap.domainOperator (T y).toLinearMap hι).greenOperator (hA y)
      (h y) := by
  simp_rw [greenOperator_domainOperator (hA _) (h _) (hker _)]
  exact continuous_const.clm_comp
    (hT.clm_inverse fun y ↦ isInvertible_of_ker_domainOperator_eq_bot (hA y) (h y) (hker y))

include hker in
/-- **Continuity of the spectral powers in a parameter.** Let `y ↦ T y : D →L H` be a family of
bounded operators, continuous in the operator norm, such that each operator `A y : ι x ↦ T y x`,
with domain the range of an injective `ι : D →L H`, is self-adjoint with compact resolvent and
strictly positive, `0 ≤ re ⟪A y u, u⟫` with `ker A y = 0`. Then for every real `s ≥ 0` the
negative power `(A y)^{-s}` depends continuously on `y` in the operator norm. -/
theorem continuous_negPow_domainOperator (hT : Continuous T)
    (hpos : ∀ y (u : (ι.toLinearMap.domainOperator (T y).toLinearMap hι).domain),
      0 ≤ RCLike.re ⟪ι.toLinearMap.domainOperator (T y).toLinearMap hι u, (u : H)⟫_ℂ)
    (s : ℝ≥0) :
    Continuous fun y ↦ (ι.toLinearMap.domainOperator (T y).toLinearMap hι).negPow (hA y) (h y)
      s := by
  rcases eq_zero_or_pos s with rfl | hs
  · simp_rw [LinearPMap.negPow_zero (hpos _)]
    exact continuous_const
  simp_rw [LinearPMap.negPow_def, ← CFC.nnrpow_eq_rpow hs]
  exact (CFC.continuousOn_nnrpow s).comp_continuous
    (continuous_greenOperator_domainOperator hA h hker hT)
    fun y ↦ LinearPMap.greenOperator_nonneg (hA y) (h y) (hpos y)

end Family

end ContinuousLinearMap
