/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.PDE.Incompressible.BiotSavart.Basic
public import TauCeti.Dynamics.Flow.Interval
import TauCeti.Analysis.PDE.Incompressible.BiotSavart.Planar
import TauCeti.Analysis.PDE.Incompressible.VolumePreservation
import TauCeti.Dynamics.Flow.LogLipschitz

/-!
# The flow of a planar velocity with bounded integrable vorticity

Let `ω s`, for `s ∈ [a, b]`, be scalar vorticities in an oriented Euclidean plane, with
`∫ |ω s| ≤ A` and `|ω s| ≤ M` almost everywhere, and let `u s = ω s ⋆ K` be their Biot–Savart
velocities. Suppose that `u` is continuous in time at every point. This holds in particular if
`ω` is continuous into `L¹` (`Orientation.continuousOn_convolution_biotSavartKernel`). Then `u` has
a unique flow on `[a, b]`, and the flow is jointly continuous. Each time map is a homeomorphism
that preserves area. At small scales, the time map at time `t` and its inverse are Hölder
continuous with exponent `exp (-7 (A + M) (t - a))`
(`Orientation.exists_isFlowOn_convolution_biotSavartKernel`). By uniqueness, every flow of `u` on
`[a, b]` preserves area (`Orientation.measurePreserving_of_isFlowOn_convolution_biotSavartKernel`)
and is jointly continuous
(`Orientation.continuousOn_uncurry_of_isFlowOn_convolution_biotSavartKernel`).

These are the particle trajectories of Yudovich's solutions of the two-dimensional Euler
equations, whose vorticity is bounded but need not be continuous, so that the velocity need not be
Lipschitz. The theorem does not assume that `ω` solves the vorticity equation.

## References

* V. I. Yudovich, *Non-stationary flow of an ideal incompressible liquid*, Zh. Vychisl. Mat. i
  Mat. Fiz. 3 (1963), 1032–1066.
* A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University
  Press (2002), Chapter 8, §8.2.
* G. Crippa and G. Stefani, *An elementary proof of existence and uniqueness for the Euler flow
  in localized Yudovich spaces*, Calc. Var. Partial Differential Equations 63 (2024).
-/

public section

open ContinuousLinearMap Function MeasureTheory Metric Set
open scoped Convolution

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

namespace Orientation

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)] [MeasurableSpace E] [BorelSpace E] (o : Orientation ℝ E (Fin 2))
  {ω : ℝ → E → ℝ} {φ : ℝ → E → E} {A M a b : ℝ}

/-- **The flow of a planar velocity with bounded integrable vorticity.** For `s ∈ [a, b]` let
`∫ |ω s| ≤ A` and `|ω s| ≤ M` almost everywhere, and let the velocity `u s = ω s ⋆ K` be continuous
in `s` at every point. Then `u` has a flow `φ` on `[a, b]`. It is unique on `[a, b]` and jointly
continuous. For every `t ∈ [a, b]` the time map `φ t` is an area-preserving homeomorphism. With
`c = 7 (A + M) (t - a)`, both `φ t` and its inverse are Hölder continuous with exponent
`exp (-c)` and constant `exp (1 - exp (-c))` on every ball of radius `exp (1 - exp c) / 2`. -/
theorem exists_isFlowOn_convolution_biotSavartKernel (hω : ∀ s ∈ Icc a b, Integrable (ω s))
    (hA : ∀ s ∈ Icc a b, ∫ y, ‖ω s y‖ ≤ A) (hM : ∀ s ∈ Icc a b, ∀ᵐ y, ‖ω s y‖ ≤ M)
    (hcont : ∀ x, ContinuousOn (fun s ↦ (ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x) (Icc a b)) :
    ∃ φ : ℝ → E → E, IsFlowOn (fun s ↦ ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) φ a b ∧
      (∀ ψ, IsFlowOn (fun s ↦ ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) ψ a b →
        EqOn φ ψ (Icc a b)) ∧
      ContinuousOn (uncurry φ) (Icc a b ×ˢ univ) ∧
      ∀ t ∈ Icc a b, ∃ e : E ≃ₜ E, (e : E → E) = φ t ∧ MeasurePreserving e ∧
        ∀ x,
          HolderOnWith (Real.exp (1 - Real.exp (-(7 * (A + M) * (t - a))))).toNNReal
            (Real.exp (-(7 * (A + M) * (t - a)))).toNNReal e
            (ball x (Real.exp (1 - Real.exp (7 * (A + M) * (t - a))) / 2)) ∧
          HolderOnWith (Real.exp (1 - Real.exp (-(7 * (A + M) * (t - a))))).toNNReal
            (Real.exp (-(7 * (A + M) * (t - a)))).toNNReal e.symm
            (ball x (Real.exp (1 - Real.exp (7 * (A + M) * (t - a))) / 2)) := by
  have hLL (s : ℝ) (hs : s ∈ Icc a b) : LogLipschitzWith (7 * (A + M)).toNNReal
      (ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) :=
    (o.logLipschitzWith_convolution_biotSavartKernel (hω s hs) (hM s hs)).weaken
      (Real.toNNReal_le_toNNReal (by gcongr; exact hA s hs))
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨φ, hφ⟩ := exists_isFlowOn_of_logLipschitzWith hcont hLL
  refine ⟨φ, hφ, fun ψ hψ ↦ hφ.eqOn_of_logLipschitzWith hLL hψ,
    hφ.continuousOn_of_logLipschitzWith hLL, fun t ht ↦ ?_⟩
  have hC : ((7 * (A + M)).toNNReal : ℝ) = 7 * (A + M) := by
    obtain ⟨y, hy⟩ := (hM t ht).exists
    have hA₀ : 0 ≤ A := (integral_nonneg fun _ ↦ norm_nonneg _).trans (hA t ht)
    have hM₀ : 0 ≤ M := (norm_nonneg _).trans hy
    exact Real.coe_toNNReal _ (by positivity)
  obtain ⟨e, he, hsymm⟩ := hφ.exists_homeomorph_of_logLipschitzWith hcont hLL ht
  refine ⟨e, he, he ▸ hφ.measurePreserving_of_isSolenoidalOn hcont hLL
    (fun s hs ↦ o.isSolenoidalOn_convolution_biotSavartKernel (hω s hs)) ht, fun x ↦ ?_⟩
  have h := hφ.holderOnWith_ball hLL ht x
  rw [hC, ← he] at h
  exact ⟨h, by simpa only [hC] using hsymm x⟩

/-- **Every flow of a planar velocity with bounded integrable vorticity preserves area.** Under the
hypotheses of `Orientation.exists_isFlowOn_convolution_biotSavartKernel`, the time map `φ t` of
any flow `φ` of `u s = ω s ⋆ K` on `[a, b]` preserves area for every `t ∈ [a, b]`. -/
theorem measurePreserving_of_isFlowOn_convolution_biotSavartKernel
    (hω : ∀ s ∈ Icc a b, Integrable (ω s)) (hA : ∀ s ∈ Icc a b, ∫ y, ‖ω s y‖ ≤ A)
    (hM : ∀ s ∈ Icc a b, ∀ᵐ y, ‖ω s y‖ ≤ M)
    (hcont : ∀ x, ContinuousOn (fun s ↦ (ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x) (Icc a b))
    (hφ : IsFlowOn (fun s ↦ ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) φ a b) {t : ℝ}
    (ht : t ∈ Icc a b) : MeasurePreserving (φ t) := by
  obtain ⟨φ', -, huniq, -, hmp⟩ := o.exists_isFlowOn_convolution_biotSavartKernel hω hA hM hcont
  obtain ⟨e, he, hmpe, -⟩ := hmp t ht
  rw [← huniq φ hφ ht, ← he]
  exact hmpe

/-- **Every flow of a planar velocity with bounded integrable vorticity is jointly continuous.**
Under the hypotheses of `Orientation.exists_isFlowOn_convolution_biotSavartKernel`, any flow `φ`
of `u s = ω s ⋆ K` on `[a, b]` is jointly continuous on `[a, b] × E`. -/
theorem continuousOn_uncurry_of_isFlowOn_convolution_biotSavartKernel
    (hω : ∀ s ∈ Icc a b, Integrable (ω s)) (hA : ∀ s ∈ Icc a b, ∫ y, ‖ω s y‖ ≤ A)
    (hM : ∀ s ∈ Icc a b, ∀ᵐ y, ‖ω s y‖ ≤ M)
    (hcont : ∀ x, ContinuousOn (fun s ↦ (ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x) (Icc a b))
    (hφ : IsFlowOn (fun s ↦ ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) φ a b) :
    ContinuousOn (uncurry φ) (Icc a b ×ˢ univ) := by
  obtain ⟨φ', -, huniq, hφ'c, -⟩ := o.exists_isFlowOn_convolution_biotSavartKernel hω hA hM hcont
  exact hφ'c.congr fun q hq ↦ (congrFun (huniq φ hφ hq.1) q.2).symm

end Orientation
