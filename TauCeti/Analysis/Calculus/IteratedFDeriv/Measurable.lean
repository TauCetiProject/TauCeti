/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import TauCeti.Analysis.Calculus.FDeriv.Measurable

/-!
# Measurability of iterated derivatives in a parameter

Let `f t` be a family of functions on a finite-dimensional space, indexed by a measurable space,
such that the value `t ↦ f t y` is almost everywhere strongly measurable for every `y` near a fixed
point `x`. Assume that, for every `y` near `x`, almost every `f t` is `C^N` at `y`. Then for
`k ≤ N` the iterated derivative `t ↦ iteratedFDeriv 𝕜 k (f t) x` is almost everywhere strongly
measurable in `t`
(`TauCeti.aestronglyMeasurable_iteratedFDeriv_of_ae_contDiffAt`). No regularity in the parameter is
assumed, so this applies to families that are only separately regular, such as symbols depending
holomorphically on a spectral parameter. It is what differentiation under the integral sign
(`hasFTaylorSeriesUpToOn_integral_of_le_bound`) asks of such a family.

The proof is by induction on `k`, from the case of the first derivative
(`TauCeti.aestronglyMeasurable_fderiv_of_ae_differentiableAt`).
-/

public section

open MeasureTheory

namespace TauCeti

open scoped Topology in
/-- The iterated derivative `t ↦ iteratedFDeriv 𝕜 k (f t) x` at a fixed point `x` of a family of
functions on a finite-dimensional space is almost everywhere strongly measurable in the
parameter, when `k ≤ N` and for every `y` near `x` the function `t ↦ f t y` is and almost every
`f t` is `C^N` at `y`. Nothing is assumed on `f t` away from `x`. -/
theorem aestronglyMeasurable_iteratedFDeriv_of_ae_contDiffAt {𝕜 α E F : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [MeasurableSpace α]
    {μ : Measure α} {f : α → E → F} {N : WithTop ℕ∞}
    {x : E} (hf : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun t ↦ f t y) μ)
    (hd : ∀ᶠ y in 𝓝 x, ∀ᵐ t ∂μ, ContDiffAt 𝕜 N (f t) y) {k : ℕ} (hk : k ≤ N) :
    AEStronglyMeasurable (fun t ↦ iteratedFDeriv 𝕜 k (f t) x) μ := by
  induction k generalizing x with
  | zero =>
    simp_rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 𝕜 E F).symm.continuous.comp_aestronglyMeasurable
      hf.self_of_nhds
  | succ k ih =>
    have hlt : (k : WithTop ℕ∞) < N :=
      lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self k) hk
    simp_rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    refine (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (k + 1) ↦ E)
      F).symm.continuous.comp_aestronglyMeasurable ?_
    refine aestronglyMeasurable_fderiv_of_ae_differentiableAt
      ((hf.eventually_nhds.and hd.eventually_nhds).mono fun _ hy ↦ ih hy.1 hy.2 hlt.le) ?_
    filter_upwards [hd.self_of_nhds] with t ht
    exact ht.differentiableAt_iteratedFDeriv hlt

end TauCeti
