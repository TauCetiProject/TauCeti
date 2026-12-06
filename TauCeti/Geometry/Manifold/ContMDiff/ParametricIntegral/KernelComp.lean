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
`M × M` is smooth (`TauCeti.contMDiff_kernelComp`), and more generally that `a ⋆ s ⋆ b` is smooth
for smooth kernels `a`, `b` and a merely continuous kernel `s`, since all the derivatives fall on
the outer factors (`TauCeti.contMDiff_kernelComp_kernelComp`).

**Smooth Neumann series.** Let `a` be a `κ × κ` matrix of smooth kernels, `κ` finite, with entries
bounded by `c`, where `c · #κ · μ(M) < 1`. The continuous solution `s` of the matrix integral
equation `s = a + a ⋆ s` (`TauCeti.exists_eq_add_sum_kernelComp`) also solves `s = a + s ⋆ a`,
hence `s = a + a ⋆ a + a ⋆ s ⋆ a`, and its entries are therefore smooth
(`TauCeti.exists_contMDiff_eq_add_sum_kernelComp`). For a single kernel `k` with `‖k‖ μ(M) < 1`
this is `TauCeti.exists_contMDiff_eq_add_kernelComp`.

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

/-- A continuous kernel `s` between two smooth kernels gives a smooth kernel `a ⋆ s ⋆ b`: all the
derivatives fall on the outer factors. -/
theorem contMDiff_kernelComp_kernelComp [SecondCountableTopology M] {a b : C(M × M, 𝕜)}
    (ha : ContMDiff (I.prod I) 𝓘(ℝ, 𝕜) ∞ a) (hb : ContMDiff (I.prod I) 𝓘(ℝ, 𝕜) ∞ b)
    (s : C(M × M, 𝕜)) :
    ContMDiff (I.prod I) 𝓘(ℝ, 𝕜) ∞ (kernelComp μ a (kernelComp μ s b)) := by
  -- The kernel is an integral over `M × M` of a smooth function of `(x, y)` weighted by `s`.
  have h : ⇑(kernelComp μ a (kernelComp μ s b)) =
      fun p ↦ ∫ q in univ, ContinuousLinearMap.mul ℝ 𝕜 (a (p.1, q.1) * b (q.2, p.2)) (s q)
        ∂(μ.prod μ) := by
    ext ⟨x, y⟩
    rw [Measure.restrict_univ, integral_prod _ (Continuous.integrable_of_compactSpace
      (by fun_prop : Continuous fun q : M × M ↦
        ContinuousLinearMap.mul ℝ 𝕜 (a (x, q.1) * b (q.2, y)) (s q)))]
    simp only [kernelComp_apply, ← integral_const_mul, ContinuousLinearMap.mul_apply']
    refine integral_congr_ae (.of_forall fun z ↦ integral_congr_ae (.of_forall fun w ↦ ?_))
    dsimp only
    ring
  rw [h]
  intro p
  refine isCompact_univ.contMDiffAt_parametric_setIntegral_clm (J := I.prod I) _
    (measure_ne_top _ _) (fun q _ ↦ ?_) s.continuous.continuousOn
  exact (contDiff_mul.comp_contMDiff
    ((ha.comp (contMDiff_fst.fst.prodMk contMDiff_snd.fst)).prodMk_space
      (hb.comp (contMDiff_snd.snd.prodMk contMDiff_fst.snd)))).contMDiffAt

/-- **Smooth Neumann series of a small matrix of kernels.** Let `a` be a `κ × κ` matrix of smooth
kernels, `κ` finite, with `‖a k l‖ ≤ c` and `c · #κ · μ(M) < 1`. The matrix integral equation
`s = a + a ⋆ s`, with entries `s k l = a k l + ∑ⱼ a k j ⋆ s j l`, has a solution with smooth
entries. -/
theorem exists_contMDiff_eq_add_sum_kernelComp [SecondCountableTopology M] {κ : Type*}
    [Fintype κ] {a : κ → κ → C(M × M, 𝕜)} (ha : ∀ k l, ContMDiff (I.prod I) 𝓘(ℝ, 𝕜) ∞ (a k l))
    {c : ℝ} (hac : ∀ k l, ‖a k l‖ ≤ c) (hc : c * Fintype.card κ * μ.real univ < 1) :
    ∃ s : κ → κ → C(M × M, 𝕜), (∀ k l, ContMDiff (I.prod I) 𝓘(ℝ, 𝕜) ∞ (s k l)) ∧
      ∀ k l, s k l = a k l + ∑ j, kernelComp μ (a k j) (s j l) := by
  obtain ⟨s, hs₁, hs₂⟩ := exists_eq_add_sum_kernelComp μ a hac hc
  refine ⟨s, fun k l ↦ ?_, hs₁⟩
  -- Substituting the second equation into the first:
  -- `s k l = a k l + ∑ⱼ a k j ⋆ a j l + ∑ⱼ ∑ᵢ a k j ⋆ s j i ⋆ a i l`.
  have hs : s k l = a k l + ∑ j, kernelComp μ (a k j) (a j l) +
      ∑ j, ∑ i, kernelComp μ (a k j) (kernelComp μ (s j i) (a i l)) := by
    conv_lhs => rw [hs₁]
    simp_rw [add_assoc, ← Finset.sum_add_distrib, ← kernelComp_sum_right, ← kernelComp_add_right,
      ← hs₂]
  rw [hs, ContinuousMap.coe_add, ContinuousMap.coe_add, ContinuousMap.coe_sum,
    ContinuousMap.coe_sum]
  refine ((ha k l).add (contMDiff_finsetSum' fun j _ ↦
    contMDiff_kernelComp μ (ha k j) (ha j l))).add (contMDiff_finsetSum' fun j _ ↦ ?_)
  rw [ContinuousMap.coe_sum]
  exact contMDiff_finsetSum' fun i _ ↦ contMDiff_kernelComp_kernelComp μ (ha k j) (ha i l) _

/-- **Smooth Neumann series.** If `k` is a smooth kernel with `‖k‖ μ(M) < 1`, the integral
equation `s = k + k ⋆ s` has a smooth solution `s`. This is the case of `1 × 1` matrices of
`TauCeti.exists_contMDiff_eq_add_sum_kernelComp`. -/
theorem exists_contMDiff_eq_add_kernelComp [SecondCountableTopology M] {k : C(M × M, 𝕜)}
    (hk : ContMDiff (I.prod I) 𝓘(ℝ, 𝕜) ∞ k) (hk1 : ‖k‖ * μ.real univ < 1) :
    ∃ s : C(M × M, 𝕜), ContMDiff (I.prod I) 𝓘(ℝ, 𝕜) ∞ s ∧ s = k + kernelComp μ k s := by
  obtain ⟨s, hs, hsk⟩ := exists_contMDiff_eq_add_sum_kernelComp μ (κ := Unit) (a := fun _ _ ↦ k)
    (fun _ _ ↦ hk) (fun _ _ ↦ le_rfl) (by simpa using hk1)
  exact ⟨s () (), hs () (), by simpa using hsk () ()⟩

end TauCeti
