/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.LocallyConvex.WeakIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.Analysis.Calculus.Deriv.ContinuousLinearMap

/-!
# The fundamental theorem of calculus for weak integrals

Let `E` be a topological vector space over `𝕜 = ℝ` or `ℂ`, and let `γ : ℝ → E` be a curve with
derivative `γ'` on `[[a, b]]`. If `γ'` is continuous, then `γ b - γ a` is the weak integral of `γ'`
from `a` to `b`. Neither completeness nor local convexity of `E` is needed, and the existence of the
weak integral is part of the conclusion.

The derivative uses a real structure on `E` with continuous scalar multiplication. Its compatibility
with the structure over `𝕜` is not a hypothesis, because continuous additive maps between real
topological vector spaces with Hausdorff target are linear over `ℝ` (`map_real_smul`).

## Main results

* `TauCeti.hasWeakIntervalIntegral_of_hasDerivWithinAt`: the theorem for a curve with a continuous
  derivative within `[[a, b]]`.
* `TauCeti.hasWeakIntervalIntegral_of_hasDeriv_right`: the theorem for a continuous curve with a
  right derivative between `a` and `b` whose composites with the continuous linear functionals are
  integrable.

## References

* H. Glöckner and K.-H. Neeb, *Infinite-dimensional Lie groups*, arXiv:2602.12362, 2026,
  Proposition 1.1.5.
-/

public section

open MeasureTheory Set
open scoped Interval

namespace TauCeti

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [Module ℝ E] [ContinuousSMul ℝ E] {γ γ' : ℝ → E} {a b : ℝ}

/-- **Fundamental theorem of calculus** for weak integrals, with right derivatives. Let `γ` be
continuous on `[[a, b]]` with right derivative `γ' t` at every `t` strictly between `a` and `b`, and
let the composites of `γ'` with the continuous linear functionals be integrable. Then `γ b - γ a` is
the weak integral of `γ'` from `a` to `b`. -/
theorem hasWeakIntervalIntegral_of_hasDeriv_right (hcont : ContinuousOn γ [[a, b]])
    (hderiv : ∀ t ∈ Ioo (min a b) (max a b), HasDerivWithinAt γ (γ' t) (Ioi t) t)
    (hint : ∀ φ : StrongDual 𝕜 E, IntervalIntegrable (fun t ↦ φ (γ' t)) volume a b) :
    HasWeakIntervalIntegral 𝕜 γ' a b (γ b - γ a) := hasWeakIntervalIntegral_iff.2 fun φ ↦ by
  rw [map_sub]
  exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right (φ.continuous.comp_continuousOn hcont)
    (fun t ht ↦ ((φ : E →+ 𝕜).toRealLinearMap φ.continuous).comp_hasDerivWithinAt (hderiv t ht))
    (hint φ)).symm

/-- **Fundamental theorem of calculus** for weak integrals. If the curve `γ` has derivative `γ' t`
within `[[a, b]]` at every `t` in `[[a, b]]` and `γ'` is continuous there, then `γ b - γ a` is the
weak integral of `γ'` from `a` to `b`. -/
theorem hasWeakIntervalIntegral_of_hasDerivWithinAt
    (hγ : ∀ t ∈ [[a, b]], HasDerivWithinAt γ (γ' t) [[a, b]] t) (hγ' : ContinuousOn γ' [[a, b]]) :
    HasWeakIntervalIntegral 𝕜 γ' a b (γ b - γ a) := hasWeakIntervalIntegral_iff.2 fun φ ↦ by
  have hφ : ∀ t ∈ [[a, b]], HasDerivWithinAt (fun s ↦ φ (γ s)) (φ (γ' t)) [[a, b]] t :=
    fun t ht ↦ ((φ : E →+ 𝕜).toRealLinearMap φ.continuous).comp_hasDerivWithinAt (hγ t ht)
  rw [map_sub]
  refine (intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (fun t ht ↦ (hφ t ht).continuousWithinAt) (fun t ht ↦ ?_)
    (hγ'.intervalIntegrable_strongDual_apply φ)).symm
  exact ((hφ t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt

/-- **Fundamental theorem of calculus** for `weakIntervalIntegral`. If the curve `γ` has derivative
`γ' t` within `[[a, b]]` at every `t` in `[[a, b]]` and `γ'` is continuous there, then the weak
integral of `γ'` from `a` to `b` is `γ b - γ a`. -/
theorem weakIntervalIntegral_eq_sub_of_hasDerivWithinAt [SeparatingDual 𝕜 E]
    (hγ : ∀ t ∈ [[a, b]], HasDerivWithinAt γ (γ' t) [[a, b]] t) (hγ' : ContinuousOn γ' [[a, b]]) :
    weakIntervalIntegral 𝕜 γ' a b = γ b - γ a :=
  (hasWeakIntervalIntegral_of_hasDerivWithinAt hγ hγ').weakIntervalIntegral_eq

end TauCeti
