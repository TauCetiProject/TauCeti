/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Topology.Homotopy.Basic

/-!
# Collaring the time parameter of a homotopy

`ContinuousMap.Homotopy.exists_timeCollar` reparametrizes the time of a continuous homotopy between
`C^n` maps by a continuous function `c : ℝ → [0, 1]`, with `c 0 = 0` and `c 1 = 1`, so that the
resulting map on `N × ℝ` is `C^n` near `N × {0, 1}`. This supplies endpoint collars for relative
smooth approximation without requiring finite-dimensional models or `IsManifold` instances.

The proof takes for `c` the clamp of `3 * t - 1` to the unit interval, so that the map is constant
in time for `t < 1 / 3` and `t > 2 / 3`, where it is `C^n` because `f₀` and `f₁` are.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., GTM 218, Springer, 2013,
  proof of Theorem 6.29.
-/

public section

open Function Set Topology
open scoped ContDiff Manifold

namespace ContinuousMap.Homotopy

variable {E F H G M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace H N] [TopologicalSpace M] [ChartedSpace G M]

/-- The time of a homotopy `H` between `C^n` maps can be reparametrized by a continuous function
`c : ℝ → [0, 1]` with `c 0 = 0` and `c 1 = 1` so that the map `N × ℝ → M`, `(x, t) ↦ H (c t, x)`,
is `C^n` on a neighbourhood of `N × {0, 1}`. Not every such `c` works: the clamp of the identity
gives back `H`, which need not be `C^n`. Smoothing the reparametrized map relative to `N × {0, 1}`
gives a `C^n` homotopy from `f₀` to `f₁`. -/
theorem exists_timeCollar {f₀ f₁ : C(N, M)} (H : f₀.Homotopy f₁) (n : ℕ∞)
    (hf₀ : ContMDiff I J n f₀) (hf₁ : ContMDiff I J n f₁) :
    ∃ c : C(ℝ, unitInterval), c 0 = 0 ∧ c 1 = 1 ∧
      ∃ U ∈ 𝓝ˢ (univ ×ˢ {0, 1} : Set (N × ℝ)),
        ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) J n (fun p : N × ℝ ↦ H (c p.2, p.1)) U := by
  let c : C(ℝ, unitInterval) := ⟨fun t ↦ projIcc 0 1 zero_le_one (3 * t - 1), by fun_prop⟩
  have hc₀ {t : ℝ} (ht : t < 1 / 3) : c t = 0 := by
    simp only [c, ContinuousMap.coe_mk]
    rw [projIcc_of_le_left _ (by linarith), Set.Icc.mk_zero]
  have hc₁ {t : ℝ} (ht : 2 / 3 < t) : c t = 1 := by
    simp only [c, ContinuousMap.coe_mk]
    rw [projIcc_of_right_le _ (by linarith), Set.Icc.mk_one]
  let U : Set (N × ℝ) := univ ×ˢ (Iio (1 / 3) ∪ Ioi (2 / 3))
  have hU : IsOpen U := isOpen_univ.prod (isOpen_Iio.union isOpen_Ioi)
  have hSU : (univ ×ˢ {0, 1} : Set (N × ℝ)) ⊆ U := prod_mono subset_rfl (by
    rintro t (rfl | rfl)
    · exact Or.inl (by norm_num)
    · exact Or.inr (by norm_num))
  refine ⟨c, hc₀ (by norm_num), hc₁ (by norm_num), U, hU.mem_nhdsSet.2 hSU, ?_⟩
  rintro ⟨x, t⟩ ⟨-, ht | ht⟩
  · have hev : (fun p : N × ℝ ↦ H (c p.2, p.1)) =ᶠ[𝓝 (x, t)] f₀ ∘ Prod.fst := by
      filter_upwards [(isOpen_univ.prod isOpen_Iio).mem_nhds (mem_prod.2 ⟨mem_univ x, ht⟩)]
        with p hp
      simp [hc₀ hp.2]
    exact ((hf₀.comp contMDiff_fst).contMDiffAt.congr_of_eventuallyEq hev).contMDiffWithinAt
  · have hev : (fun p : N × ℝ ↦ H (c p.2, p.1)) =ᶠ[𝓝 (x, t)] f₁ ∘ Prod.fst := by
      filter_upwards [(isOpen_univ.prod isOpen_Ioi).mem_nhds (mem_prod.2 ⟨mem_univ x, ht⟩)]
        with p hp
      simp [hc₁ hp.2]
    exact ((hf₁.comp contMDiff_fst).contMDiffAt.congr_of_eventuallyEq hev).contMDiffWithinAt

end ContinuousMap.Homotopy
