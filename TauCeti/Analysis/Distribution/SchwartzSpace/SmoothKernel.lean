/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Gluing smooth kernels

Let `T` send Schwartz functions `u : E → V` to functions `X → W`. If, for every `k`, the values
`T u x` on the functions `u` supported in the open ball of radius `k` are the integrals
`∫ K_k(x, y) u(y) dμ(y)` against a `C^r` kernel `K_k`, then one `C^r` kernel represents `T` on all
compactly supported Schwartz functions
(`TauCeti.exists_contDiff_forall_eq_integral_of_forall_ball`).
Indeed two kernels `K_j` and `K_k` agree at the inputs `y` in the smaller ball, so they glue.

No bound on the kernels `K_k` as `k` grows is assumed, and the glued kernel may grow arbitrarily
fast in `y`. This is the form in which operators with smooth kernels arise when their input is
localized by cutoffs.
-/

public section

open MeasureTheory Metric Set
open scoped ContDiff SchwartzMap Topology

namespace TauCeti

variable {X E V W 𝕜 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace 𝕜 W] [SMulCommClass 𝕜 ℝ W]
  [CompleteSpace W] [LinearMap.CompatibleSMul V W ℝ 𝕜]

/-- **Gluing smooth kernels.** If for every `k : ℕ` a `C^r` kernel represents `T` on the Schwartz
functions supported in the open ball of radius `k` about `0`, then a single `C^r` kernel represents
`T` on all compactly supported Schwartz functions. -/
theorem exists_contDiff_forall_eq_integral_of_forall_ball {r : ℕ∞ω} {T : 𝓢(E, V) → X → W}
    (h : ∀ k : ℕ, ∃ K : X × E → V →L[𝕜] W, ContDiff ℝ r K ∧
      ∀ u : 𝓢(E, V), tsupport u ⊆ ball 0 k → ∀ x, T u x = ∫ y, K (x, y) (u y) ∂μ) :
    ∃ K : X × E → V →L[𝕜] W, ContDiff ℝ r K ∧
      ∀ u : 𝓢(E, V), HasCompactSupport u → ∀ x, T u x = ∫ y, K (x, y) (u y) ∂μ := by
  choose K hK hT using h
  -- The kernels `K j` and `K k` agree at the inputs in both balls.
  have hKK (j k : ℕ) (x : X) {y : E} (hj : ‖y‖ < j) (hk : ‖y‖ < k) : K j (x, y) = K k (x, y) := by
    refine (isOpen_ball (x := (0 : E)) (ε := min j k)).eqOn_of_integral_clm_apply_eq (μ := μ)
      (K₁ := fun y ↦ K j (x, y)) (K₂ := fun y ↦ K k (x, y))
      ((hK j).continuous.comp (by fun_prop)).continuousOn
      ((hK k).continuous.comp (by fun_prop)).continuousOn (fun u _ hu ↦ ?_) (by simp [hj, hk])
    rw [← hT j u (hu.trans (ball_subset_ball (min_le_left _ _))),
      ← hT k u (hu.trans (ball_subset_ball (min_le_right _ _)))]
  -- At the input `y` use the kernel of any ball containing `y`.
  have hG (k : ℕ) (x : X) {y : E} (hk : ‖y‖ < k) :
      K (⌊‖y‖⌋₊ + 1) (x, y) = K k (x, y) :=
    hKK _ k x (by exact_mod_cast Nat.lt_floor_add_one ‖y‖) hk
  refine ⟨fun p ↦ K (⌊‖p.2‖⌋₊ + 1) p, contDiff_iff_contDiffAt.2 fun p ↦ ?_, fun u hu x ↦ ?_⟩
  · obtain ⟨k, hk⟩ := exists_nat_gt ‖p.2‖
    refine (hK k).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (by fun_prop) continuous_const :
      IsOpen {q : X × E | ‖q.2‖ < k}).mem_nhds hk] with q hq
    exact hG k q.1 hq
  · obtain ⟨C, hC⟩ := hu.isCompact.isBounded.subset_ball 0
    obtain ⟨k, hk⟩ := exists_nat_ge C
    have huk := hC.trans (ball_subset_ball hk)
    rw [hT k u huk]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ tsupport u
    · simp only [hG k x (mem_ball_zero_iff.1 (huk hy))]
    · simp [image_eq_zero_of_notMem_tsupport hy]

end TauCeti
