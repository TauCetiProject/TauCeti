/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Basic
public import TauCeti.MeasureTheory.Integral.Kernel.Composition
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Weighted
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Composition of smooth integral kernels

Let `M` be a compact manifold with a finite measure `μ`. This file shows that the composition
`(a ⋆ b)(x, y) = ∫ a(x, z) b(z, y) dμ(z)` (`TauCeti.kernelComp`) of two smooth kernels on
`M × M` is smooth (`TauCeti.contMDiff_kernelComp`), and more generally that `k ⋆ s ⋆ k` is smooth
for a smooth kernel `k` and a merely continuous kernel `s`, since all the derivatives fall on the
outer factors (`TauCeti.contMDiff_kernelComp_kernelComp`).

**Smooth Neumann series.** If `k` is a smooth kernel with `‖k‖ μ(M) < 1`, the continuous solution
`s` of the integral equation `s = k + k ⋆ s` (`TauCeti.exists_eq_add_kernelComp`) also solves
`s = k + s ⋆ k`, hence `s = k + k ⋆ k + k ⋆ s ⋆ k`, and is therefore smooth
(`TauCeti.exists_contMDiff_eq_add_kernelComp`).

## References

* F. Riesz and B. Sz.-Nagy, *Functional Analysis*, Ungar, 1955, §§66–67 (Neumann series of
  integral equations with small kernels).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [T2Space M] [MeasurableSpace M] [OpensMeasurableSpace M] (μ : Measure M) [IsFiniteMeasure μ]
  {𝕜 : Type*} [RCLike 𝕜]

/-- The composition of two smooth kernels is smooth. -/
theorem contMDiff_kernelComp {a b : C(M × M, 𝕜)} (ha : ContMDiff (I.prod I) 𝓘(ℝ, 𝕜) ∞ a)
    (hb : ContMDiff (I.prod I) 𝓘(ℝ, 𝕜) ∞ b) :
    ContMDiff (I.prod I) 𝓘(ℝ, 𝕜) ∞ (kernelComp μ a b) := by
  rw [show ⇑(kernelComp μ a b) = _ from funext (kernelComp_apply μ a b)]
  exact ContMDiff.parametric_integral (f := fun (p : M × M) (z : M) ↦ a (p.1, z) * b (z, p.2))
    (contDiff_mul.comp_contMDiff ((ha.comp (contMDiff_fst.fst.prodMk contMDiff_snd)).prodMk_space
      (hb.comp (contMDiff_snd.prodMk contMDiff_fst.snd))))

/-- A continuous kernel `s` between two smooth kernels gives a smooth kernel `k ⋆ s ⋆ k`: all the
derivatives fall on the outer factors. -/
theorem contMDiff_kernelComp_kernelComp [SecondCountableTopology M] {k : C(M × M, 𝕜)}
    (hk : ContMDiff (I.prod I) 𝓘(ℝ, 𝕜) ∞ k) (s : C(M × M, 𝕜)) :
    ContMDiff (I.prod I) 𝓘(ℝ, 𝕜) ∞ (kernelComp μ k (kernelComp μ s k)) := by
  -- The kernel is an integral over `M × M` of a smooth function of `(x, y)` weighted by `s`.
  have h : ⇑(kernelComp μ k (kernelComp μ s k)) =
      fun p ↦ ∫ q in univ, ContinuousLinearMap.mul ℝ 𝕜 (k (p.1, q.1) * k (q.2, p.2)) (s q)
        ∂(μ.prod μ) := by
    ext ⟨x, y⟩
    rw [Measure.restrict_univ, integral_prod _ (Continuous.integrable_of_compactSpace
      (by fun_prop : Continuous fun q : M × M ↦
        ContinuousLinearMap.mul ℝ 𝕜 (k (x, q.1) * k (q.2, y)) (s q)))]
    simp only [kernelComp_apply, ← integral_const_mul, ContinuousLinearMap.mul_apply']
    refine integral_congr_ae (.of_forall fun z ↦ integral_congr_ae (.of_forall fun w ↦ ?_))
    dsimp only
    ring
  rw [h]
  intro p
  refine isCompact_univ.contMDiffAt_parametric_setIntegral_clm (J := I.prod I) _
    (measure_ne_top _ _) (fun q _ ↦ ?_) s.continuous.continuousOn
  exact (contDiff_mul.comp_contMDiff
    ((hk.comp (contMDiff_fst.fst.prodMk contMDiff_snd.fst)).prodMk_space
      (hk.comp (contMDiff_snd.snd.prodMk contMDiff_fst.snd)))).contMDiffAt

/-- **Smooth Neumann series.** If `k` is a smooth kernel with `‖k‖ μ(M) < 1`, the integral
equation `s = k + k ⋆ s` has a smooth solution `s`. -/
theorem exists_contMDiff_eq_add_kernelComp [SecondCountableTopology M] {k : C(M × M, 𝕜)}
    (hk : ContMDiff (I.prod I) 𝓘(ℝ, 𝕜) ∞ k) (hk1 : ‖k‖ * μ.real univ < 1) :
    ∃ s : C(M × M, 𝕜), ContMDiff (I.prod I) 𝓘(ℝ, 𝕜) ∞ s ∧ s = k + kernelComp μ k s := by
  obtain ⟨s, hs₁, hs₂⟩ := exists_eq_add_kernelComp μ k hk1
  -- Substituting the second equation into the first: `s = k + k ⋆ k + k ⋆ s ⋆ k`.
  have hs : s = k + kernelComp μ k k + kernelComp μ k (kernelComp μ s k) :=
    calc s = k + kernelComp μ k s := hs₁
      _ = k + kernelComp μ k (k + kernelComp μ s k) := by rw [← hs₂]
      _ = _ := by rw [kernelComp_add_right, add_assoc]
  refine ⟨s, ?_, hs₁⟩
  rw [hs, ContinuousMap.coe_add, ContinuousMap.coe_add]
  exact (hk.add (contMDiff_kernelComp μ hk hk)).add (contMDiff_kernelComp_kernelComp μ hk s)

end TauCeti
