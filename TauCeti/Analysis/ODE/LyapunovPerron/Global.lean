/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.LyapunovPerron.Smooth
public import TauCeti.Dynamics.Flow.OfLipschitz
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Extension
import TauCeti.Analysis.Calculus.FDeriv.Remainder

/-!
# A globally defined model of a vector field near a hyperbolic zero

Let `V` be a `C^n` vector field near a zero `x` of a finite-dimensional real normed space, `n ≥ 1`
finite or infinite, whose derivative `A` at `x` has an exponential dichotomy with stable projection
`P`. The Lyapunov--Perron method describes the solutions of `y' = A y + N y` which tend to `0` when
the nonlinearity `N` has a small global Lipschitz constant. The remainder `z ↦ V (x + z) - A z` has
derivative zero at `0`, so it agrees near `0` with such an `N`
(`ContDiffOn.exists_contDiff_eventuallyEq_norm_fderiv_sub_le`), and the field
`W = A + N` is a globally Lipschitz `C^n` field agreeing with `z ↦ V (x + z)` near `0`.

The cutoff does not depend on the order of differentiability, so the whole stable set of `W` is
parametrized by the range of `P` in a `C^n` way, also for `n = ∞`. The local stable graphs of
`ContinuousLinearMap.exists_localStableGraph_of_contDiffAt` are described by confinement to a ball
whose radius is chosen after `n`, so that statement does not cover `n = ∞`. The parametrization is
moreover `C^n` as a map into the bounded continuous curves with the sup norm, so the derivatives of
the flow of `W` along its stable set are bounded uniformly in forward time.

## Main results

* `ContinuousLinearMap.exists_lipschitzWith_eventuallyEq_stableCurves`: the globally Lipschitz model
  `W` of `V` at `x`, and the `C^n` parametrization of the solutions of `W` tending to `0`.

## References

* C. Chicone, *Ordinary Differential Equations with Applications*, 2nd ed., Springer, 2006,
  Section 4.3 (the cutoff and the Lyapunov--Perron construction of the stable manifold).
-/

public section

open Filter Set Topology
open TauCeti
open scoped NNReal BoundedContinuousFunction ContDiff

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A global model of a vector field at a hyperbolic zero.** Let `V` be a `C^n` vector field,
`1 ≤ n ≤ ∞`, on a neighbourhood of a zero `x`, whose derivative `A` at `x` has an exponential
dichotomy with commuting stable projection `P`. There are a globally Lipschitz `C^n` vector field
`W` agreeing with `z ↦ V (x + z)` near `0`, and a family `S v` of bounded continuous curves on
`[0, ∞)`, depending `C^n` on `v` in the sup norm, such that `S v` is an orbit of the flow of `W`
which tends to `0`, depends only on `P v`, and starts at a point with `P`-component `P v`; and every
point `z` whose orbit under the flow of `W` tends to `0` is the starting point of `S z`. -/
theorem exists_lipschitzWith_eventuallyEq_stableCurves (A P : E →L[ℝ] E) {K α : ℝ≥0}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E,
      ‖NormedSpace.exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E,
      ‖NormedSpace.exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (hα : 0 < α) (hP : IsIdempotentElem P) (hAP : Commute A P) {n : ℕ∞} (hn : 1 ≤ n)
    {V : E → E} {x : E} {s : Set E} (hV : ContDiffOn ℝ n V s) (hsx : s ∈ 𝓝 x) (hx : V x = 0)
    (hA : HasFDerivAt V A x) :
    ∃ (W : E → E) (L : ℝ≥0) (hW : LipschitzWith L W) (S : E → ℝ≥0 →ᵇ E),
      ContDiff ℝ n W ∧ W =ᶠ[𝓝 0] (fun z ↦ V (x + z)) ∧ ContDiff ℝ n S ∧
      (∀ v (t : ℝ≥0), S v t = flowOfLipschitz W hW t (S v 0)) ∧
      (∀ v, Tendsto (S v) atTop (𝓝 0)) ∧ (∀ v, S (P v) = S v) ∧ (∀ v, P (S v 0) = P v) ∧
      ∀ z, Tendsto (fun t ↦ flowOfLipschitz W hW t z) atTop (𝓝 0) → S z 0 = z := by
  obtain ⟨ε, hε, hsmall⟩ : ∃ ε : ℝ≥0, 0 < ε ∧ 2 * K * ε < α := exists_pos_mul_lt hα (2 * K)
  -- Replace the remainder of `V` at `x` by a globally `ε`-Lipschitz map `N`.
  have hcont : Tendsto (fun z : E ↦ x + z) (𝓝 0) (𝓝 x) := by
    simpa using (continuous_const_add x).tendsto (0 : E)
  have hR : ContDiffOn ℝ n (fun z ↦ V (x + z) - A z) ((fun z ↦ x + z) ⁻¹' s) :=
    (hV.comp (contDiff_const.add contDiff_id).contDiffOn fun _ h ↦ h).sub A.contDiff.contDiffOn
  obtain ⟨N, hN, hNV, hN'⟩ :=
    (hR.mono interior_subset).exists_contDiff_eventuallyEq_norm_fderiv_sub_le isOpen_interior hn
      (mem_interior_iff_mem_nhds.2 (hcont hsx)) (NNReal.coe_pos.2 hε)
  have hNε : LipschitzWith ε N := lipschitzWith_of_nnNorm_fderiv_le
    (hN.differentiable (by exact_mod_cast (zero_lt_one.trans_le hn).ne')) fun z ↦
      NNReal.coe_le_coe.1 (by simpa [hA.hasFDerivAt_comp_add_sub_zero.fderiv] using hN' z)
  have hN0 : N 0 = 0 := by simpa [hx] using hNV.self_of_nhds
  have hW : LipschitzWith (‖A‖₊ + ε) (fun z ↦ A z + N z) := A.lipschitzWith.add hNε
  refine ⟨fun z ↦ A z + N z, _, hW, lyapunovPerronSolution A P N hs hu hα hNε hsmall,
    A.contDiff.add hN, ?_, contDiff_lyapunovPerronSolution hs hu hα hNε hsmall hN, fun v t ↦ ?_,
    fun v ↦ ?_, lyapunovPerronSolution_map hs hu hα hNε hsmall hP,
    apply_lyapunovPerronSolution_zero hs hu hα hNε hsmall hP hAP, fun z hz ↦ ?_⟩
  · filter_upwards [hNV] with z hz
    rw [hz, add_sub_cancel]
  · simpa using eq_flowOfLipschitz_of_isIntegralCurveOn hW
      (isIntegralCurveOn_lyapunovPerronSolution hs hu hα hNε hsmall v) (t := t)
      (by rw [uIcc_of_le t.coe_nonneg]; exact Icc_subset_Ici_self)
  · simpa [Function.comp_def] using
      (tendsto_lyapunovPerronSolution hs hu hα hNε hsmall hN0 v).comp
        (NNReal.tendsto_coe_atTop.2 tendsto_id)
  · exact (exists_isIntegralCurveOn_tendsto_iff hs hu hα hNε hsmall hN0 hP hAP z).1
      ⟨_, (isIntegralCurve_flowOfLipschitz hW z).isIntegralCurveOn _, by simp, hz⟩

end ContinuousLinearMap
