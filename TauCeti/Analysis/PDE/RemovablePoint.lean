/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Giada Franz, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
public import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.RemovablePoint

/-!
# A point is removable for bounded weakly divergence-free fields

Let `Ω` be an open subset of a real inner product space `E` of dimension `n ≥ 2`, let `p` be a
point and let `V` be an a.e. strongly measurable vector field on `Ω` with `|V| ≤ C` almost
everywhere. If `∫_Ω ⟨V, ∇ψ⟩ = 0` for every test function `ψ` whose support avoids `p`, then the
same holds for every test function on `Ω`.

The proof cuts off near `p`. For a smooth `η_ε` equal to `1` on `B_ε(p)`, supported in
`B_{2ε}(p)`, with `|∇η_ε| ≤ K/ε`, the test function `φ (1 - η_ε)` avoids `p`, so
`∫_Ω ⟨V, ∇φ⟩ = ∫_Ω ⟨V, ∇(η_ε φ)⟩`, whose absolute value is at most
`C (sup |∇φ| + sup |φ| · K/ε) |B_{2ε}| = O(ε^(n-1))`, which tends to `0` as `ε → 0`.

## Main results

* `TauCeti.setIntegral_inner_gradient_eq_zero_of_forall_notMem_tsupport`: the removability.

## References

Adapted from Giada Franz's formalization in the `ForTauCeti` module.

* O. Chodosh, *Introduction to minimal surfaces*, proof of Theorem 32.5.
-/

public section

open InnerProductSpace MeasureTheory Metric Set TopologicalSpace Filter Topology
open scoped ContDiff Distributions Gradient InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Opens E} {V : E → E} {C : ℝ}

/-- **A point is removable for bounded weakly divergence-free fields** in dimension at least
`2`: if `V` is bounded almost everywhere on `Ω` and `∫_Ω ⟨V, ∇ψ⟩ = 0` for every test function `ψ`
whose support avoids `p`, then `∫_Ω ⟨V, ∇φ⟩ = 0` for every test function `φ` on `Ω`. -/
theorem setIntegral_inner_gradient_eq_zero_of_forall_notMem_tsupport
    (hE : 2 ≤ Module.finrank ℝ E) (p : E) (hV : AEStronglyMeasurable V (μ.restrict Ω))
    (hC : ∀ᵐ x ∂μ.restrict Ω, ‖V x‖ ≤ C)
    (h : ∀ ψ : 𝓓(Ω, ℝ), p ∉ tsupport (ψ : E → ℝ) →
      ∫ x in Ω, ⟪V x, ∇ (ψ : E → ℝ) x⟫_ℝ ∂μ = 0)
    (φ : 𝓓(Ω, ℝ)) : ∫ x in Ω, ⟪V x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ = 0 := by
  have hVi : LocallyIntegrable V (μ.restrict Ω) :=
    (locallyIntegrable_const C).mono hV (hC.mono fun _ hx ↦ by
      simpa only [Real.norm_eq_abs] using hx.trans (le_abs_self C))
  have hVΩ : LocallyIntegrableOn V Ω μ :=
    locallyIntegrableOn_of_locallyIntegrable_restrict hVi
  let Ω' : Opens E := ⟨(Ω : Set E) \ {p}, Ω.isOpen.sdiff isClosed_singleton⟩
  have hpunct : HasWeakDivergenceOn μ Ω' V 0 := by
    refine hasWeakDivergenceOn_iff.2
      ⟨hVΩ.mono_set sdiff_subset, locallyIntegrableOn_zero, fun ψ ↦ ?_⟩
    let ψΩ : 𝓓(Ω, ℝ) :=
      ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans sdiff_subset⟩
    have hz := h ψΩ (fun hp ↦ (ψ.tsupport_subset hp).2 (mem_singleton p))
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
      rw [gradient_of_notMem_tsupport (fun hmem ↦ hx (ψΩ.tsupport_subset hmem)),
        inner_zero_right])] at hz
    simpa only [ψΩ, TestFunction.coe_mk, Pi.zero_apply, mul_zero, integral_zero, neg_zero] using hz
  have hfull := hpunct.of_diff_singleton_of_bounded hE (Subset.refl _) hVΩ
    locallyIntegrableOn_zero ⟨1, one_pos, C,
      ae_restrict_of_ae_restrict_of_subset inter_subset_left hC⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
    rw [gradient_of_notMem_tsupport (fun hmem ↦ hx (φ.tsupport_subset hmem)), inner_zero_right])]
  simpa only [Pi.zero_apply, mul_zero, integral_zero, neg_zero] using
    hfull.integral_inner_gradient_eq_neg_integral_mul φ

end TauCeti
