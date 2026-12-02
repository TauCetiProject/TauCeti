/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Power
public import TauCeti.LinearAlgebra.LinearPMap.CommonDomain
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import TauCeti.Analysis.Normed.Operator.Banach

/-!
# Green operators and spectral powers of continuous families on a common domain

Let `H` be a complex Hilbert space, `D` a Banach space and `ι : D →L H` an injective bounded
operator. A bounded operator `T : D →L H` defines the unbounded operator
`A = LinearMap.domainOperator ι T hι` on `H`, with domain the range of `ι`, acting by `ι x ↦ T x`.
This is how elliptic operators of order `m` on a closed manifold are realized in `L²`, with `D` the
Sobolev space `H^m` and `T` the extension of the operator to `H^m → L²`.

If `A` is self-adjoint with compact resolvent and injective, then `T` is invertible
(`ContinuousLinearMap.isInvertible_of_ker_domainOperator_eq_bot`) and the Green operator of `A` is
`ι ∘ T⁻¹` (`ContinuousLinearMap.greenOperator_domainOperator`). Inversion is continuous on the
invertible operators, so the Green operator depends continuously on `T`: for a family `y ↦ T y` of
such operators, continuous in the operator norm, the Green operators `G y` of the operators
`A y = domainOperator ι (T y) hι` are continuous in the operator norm
(`ContinuousLinearMap.continuous_greenOperator_domainOperator`). If the `A y` are moreover
strictly positive, the continuous functional calculus of the positive operators `G y` is continuous
in `G y`, and so the spectral powers `(A y)^{-s} = (G y)^s` (`LinearPMap.negPow`) are continuous in
the operator norm for every real `s ≥ 0`
(`ContinuousLinearMap.continuous_negPow_domainOperator`).

The domain of `A y` is the same for every `y`, but its graph norm need not be. Nothing is assumed
about the parameter space beyond its topology; for a compact set of parameters, apply these results
to the subtype of that set.

## Main results

* `ContinuousLinearMap.isInvertible_of_ker_domainOperator_eq_bot`: `T` is invertible when `A` is
  self-adjoint with compact resolvent and injective.
* `ContinuousLinearMap.greenOperator_domainOperator`: the Green operator of `A` is `ι ∘ T⁻¹`.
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

section Single

variable {T : D →L[ℂ] H}

omit [CompleteSpace H] [CompleteSpace D] in
/-- The operator `ι x ↦ T x` sends `ι x` to `T x`; this is `LinearMap.domainOperator_apply_mk`
for bounded `ι` and `T`, stated with their coercions to functions. -/
private theorem domainOperator_apply_mk' (x : D)
    (hx : ι x ∈ (ι.toLinearMap.domainOperator T.toLinearMap hι).domain) :
    ι.toLinearMap.domainOperator T.toLinearMap hι ⟨ι x, hx⟩ = T x :=
  LinearMap.domainOperator_apply _ _ hι rfl

variable
  (hA : IsSelfAdjoint (ι.toLinearMap.domainOperator T.toLinearMap hι))
  (h : (ι.toLinearMap.domainOperator T.toLinearMap hι).HasCompactResolvent)
  (hker : (ι.toLinearMap.domainOperator T.toLinearMap hι).ker = ⊥)

include hA h hker in
/-- **Invertibility on a common domain.** If the operator `ι x ↦ T x` with domain the range of an
injective `ι : D →L H`, for a Banach space `D`, is self-adjoint with compact resolvent and
injective, then `T : D →L H` is invertible. -/
theorem isInvertible_of_ker_domainOperator_eq_bot : T.IsInvertible := by
  set A := ι.toLinearMap.domainOperator T.toLinearMap hι
  refine isInvertible_iff_bijective.2 ⟨fun x y hxy ↦ hι ?_, fun f ↦ ?_⟩
  · -- `ι x = G (T x)`, and likewise for `y`.
    have hx := A.greenOperator_apply_apply_of_ker_eq_bot hA h hker
      ⟨ι x, LinearMap.apply_mem_domain_domainOperator _ _ hι x⟩
    have hy := A.greenOperator_apply_apply_of_ker_eq_bot hA h hker
      ⟨ι y, LinearMap.apply_mem_domain_domainOperator _ _ hι y⟩
    rw [domainOperator_apply_mk'] at hx hy
    exact hx.symm.trans (hxy ▸ hy)
  · -- `G f = ι x` for some `x`, and then `T x = A (G f) = f`.
    obtain ⟨x, hx⟩ := (LinearMap.mem_domain_domainOperator_iff _ _ hι).1
      (A.greenOperator_mem_domain hA h f)
    refine ⟨x, ?_⟩
    rw [← A.apply_greenOperator_of_ker_eq_bot hA h hker f]
    exact (LinearMap.domainOperator_apply _ _ hι (y := ⟨_, A.greenOperator_mem_domain hA h f⟩)
      hx).symm

include hA h hker in
/-- **The Green operator on a common domain.** If the operator `A : ι x ↦ T x` with domain the
range of an injective `ι : D →L H`, for a Banach space `D`, is self-adjoint with compact resolvent
and injective, then its Green operator is `ι ∘ T⁻¹`. -/
theorem greenOperator_domainOperator :
    (ι.toLinearMap.domainOperator T.toLinearMap hι).greenOperator hA h = ι ∘L T.inverse := by
  have hT := isInvertible_of_ker_domainOperator_eq_bot hA h hker
  ext f
  have hf := (ι.toLinearMap.domainOperator T.toLinearMap hι).greenOperator_apply_apply_of_ker_eq_bot
    hA h hker ⟨ι (T.inverse f), LinearMap.apply_mem_domain_domainOperator _ _ hι _⟩
  rwa [domainOperator_apply_mk', hT.self_apply_inverse] at hf

end Single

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
  refine continuous_iff_continuousAt.2 fun y ↦ continuousAt_const.clm_comp ?_
  exact ((isInvertible_of_ker_domainOperator_eq_bot (hA y) (h y)
    (hker y)).contDiffAt_map_inverse (n := 0)).continuousAt.comp hT.continuousAt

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
