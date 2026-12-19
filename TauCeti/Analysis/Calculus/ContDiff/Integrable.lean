/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Integrability of derivatives of smooth functions

If the iterated derivatives of a smooth function have integrable envelopes, uniformly on unit
translates, each derivative below the available differentiability order is continuously
differentiable and integrable, and its first derivative has an integrable envelope on unit
translates (`ContDiff.iteratedFDeriv_dominated`). These properties supply the analytic data for
repeated differentiation under the integral sign.

The iterated derivatives of a function that is `Cᵐ` on an open set are almost everywhere strongly
measurable there, up to order `m` (`ContDiffOn.aestronglyMeasurable_iteratedFDeriv`).

The squared speed of a `C¹` curve that is constant near its right endpoint is integrable
on closed subintervals away from the left endpoint.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open MeasureTheory

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [SecondCountableTopology E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [MeasurableSpace E] [OpensMeasurableSpace E]
  {μ : Measure E} {N : ℕ∞} {f : E → F}

/-- If a `C^N` function has integrable envelopes for its iterated derivatives on unit translates,
then each derivative of order `n` with `n + 1 ≤ N` is `C¹` and integrable, and its first derivative
has an integrable envelope on unit translates. -/
theorem ContDiff.iteratedFDeriv_dominated (hf : ContDiff 𝕜 N f)
    (hfφ : ∀ n : ℕ, n ≤ N → ∃ φ : E → ℝ, Integrable φ μ ∧
      ∀ z h, ‖h‖ ≤ 1 → ‖iteratedFDeriv 𝕜 n f (z + h)‖ ≤ φ z) {n : ℕ} (hn : (n + 1 : ℕ) ≤ N) :
    ContDiff 𝕜 1 (iteratedFDeriv 𝕜 n f) ∧ Integrable (iteratedFDeriv 𝕜 n f) μ ∧
      ∃ φ : E → ℝ, Integrable φ μ ∧
        ∀ z h, ‖h‖ ≤ 1 → ‖fderiv 𝕜 (iteratedFDeriv 𝕜 n f) (z + h)‖ ≤ φ z := by
  have hn' : (n : ℕ∞) ≤ N := le_trans (by exact_mod_cast n.le_succ) hn
  obtain ⟨φ₀, hφ₀, hfφ₀⟩ := hfφ n hn'
  obtain ⟨φ₁, hφ₁, hfφ₁⟩ := hfφ (n + 1) hn
  have hfn : ContDiff 𝕜 1 (iteratedFDeriv 𝕜 n f) :=
    hf.iteratedFDeriv_right (by rw [add_comm]; exact_mod_cast hn)
  refine ⟨hfn, hφ₀.mono' hfn.continuous.aestronglyMeasurable (ae_of_all _ fun z => ?_),
    φ₁, hφ₁, fun z h hh => ?_⟩
  · simpa using hfφ₀ z 0 (by simp)
  · rw [norm_fderiv_iteratedFDeriv]
    exact hfφ₁ z h hh

/-- The iterated derivatives, up to order `m`, of a function that is `Cᵐ` on an open set `s` are
almost everywhere strongly measurable on `s`. -/
theorem ContDiffOn.aestronglyMeasurable_iteratedFDeriv {s : Set E} {m l : ℕ}
    (hf : ContDiffOn 𝕜 m f s) (hs : IsOpen s) (hl : l ≤ m) :
    AEStronglyMeasurable (iteratedFDeriv 𝕜 l f) (μ.restrict s) :=
  (ContinuousOn.continuousOn_iteratedFDeriv hf hs (by exact_mod_cast hl)).aestronglyMeasurable
    hs.measurableSet

open Set in
/-- If a curve is `C¹` on `(a, b)` and constant on a tail starting before `b`, its squared
speed is interval integrable up to `b` from any point in `(a, b]`. -/
theorem TauCeti.intervalIntegrable_sq_norm_deriv_of_eqOn_Ici {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {k : ℝ → V} {p : V} {a l r b : ℝ} (hal : a < l) (hlb : l ≤ b)
    (hrb : r < b) (hkd : ∀ s ∈ Ioo a b, ContDiffAt ℝ 1 k s) (hright : EqOn k (fun _ ↦ p) (Ici r))
    {ν : Measure ℝ} [IsLocallyFiniteMeasure ν] :
    IntervalIntegrable (fun s ↦ ‖deriv k s‖ ^ 2) ν l b := by
  have hd : ContDiffOn ℝ 1 k (Ioi a ∩ (Iio b ∪ Ioi r)) := by
    intro s hs
    refine ContDiffAt.contDiffWithinAt ?_
    rcases hs.2 with hs' | hs'
    · exact hkd s ⟨hs.1, hs'⟩
    · exact contDiffAt_const.congr_of_eventuallyEq (hright.eventuallyEq_of_mem (Ici_mem_nhds hs'))
  have hc := hd.continuousOn_deriv_of_isOpen (isOpen_Ioi.inter (isOpen_Iio.union isOpen_Ioi)) le_rfl
  have hsub : Icc l b ⊆ Ioi a ∩ (Iio b ∪ Ioi r) :=
    fun s hs ↦ ⟨hal.trans_le hs.1, (lt_or_ge s b).imp_right (fun h ↦ hrb.trans_le h)⟩
  exact ((hc.mono hsub).norm.pow 2).intervalIntegrable_of_Icc hlb
