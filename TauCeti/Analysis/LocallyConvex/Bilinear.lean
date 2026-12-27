/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-!
# Continuity of bilinear maps from seminorm bounds

Let `E₁`, `E₂` and `F` be spaces whose topologies are given by families of seminorms `p₁`, `p₂` and
`q`. A bilinear map `B : E₁ × E₂ → F` is jointly continuous as soon as every seminorm `q k (B x y)`
is at most a constant times finitely many seminorms of `x` times finitely many seminorms of `y`. No
completeness or barrelledness is assumed. The converse, that a jointly continuous bilinear map
satisfies such bounds, is `TauCeti.exists_bilinearMap_seminorm_bound`.

A jointly continuous bilinear map is in particular a continuous linear map from `E₁` to the space
`E₂ →L[𝕜] F` with the topology of uniform convergence on bounded sets.

## Main definitions and results

* `LinearMap.continuous_uncurry_of_seminorm_le`: joint continuity from bilinear seminorm bounds.
* `LinearMap.mkContinuousOfUncurry`: a jointly continuous bilinear map, as an element of
  `E₁ →L[𝕜] E₂ →L[𝕜] F`.
-/

public section

open Filter Topology

namespace LinearMap

section Seminorm

variable {𝕜 E₁ E₂ F ι₁ ι₂ κ : Type*} [NormedField 𝕜] [AddCommGroup E₁] [Module 𝕜 E₁]
  [TopologicalSpace E₁] [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂] [AddCommGroup F]
  [Module 𝕜 F] [TopologicalSpace F] {p₁ : SeminormFamily 𝕜 E₁ ι₁} {p₂ : SeminormFamily 𝕜 E₂ ι₂}
  {q : SeminormFamily 𝕜 F κ}

/-- **Joint continuity from bilinear seminorm bounds.** Let the topologies of `E₁`, `E₂` and `F` be
given by the families of seminorms `p₁`, `p₂` and `q`. If each seminorm of `B x y` is at most a
constant times finitely many seminorms of `x` times finitely many seminorms of `y`, then the
bilinear map `B` is jointly continuous. -/
theorem continuous_uncurry_of_seminorm_le (hp₁ : WithSeminorms p₁) (hp₂ : WithSeminorms p₂)
    (hq : WithSeminorms q) (B : E₁ →ₗ[𝕜] E₂ →ₗ[𝕜] F)
    (hB : ∀ k, ∃ (s : Finset ι₁) (t : Finset ι₂) (C : ℝ),
      ∀ x y, q k (B x y) ≤ C * s.sup p₁ x * t.sup p₂ y) :
    Continuous fun z : E₁ × E₂ ↦ B z.1 z.2 := by
  have := hp₁.isTopologicalAddGroup
  have := hp₂.isTopologicalAddGroup
  have := hq.isTopologicalAddGroup
  -- The bounds make `B` tend to `0` at every point with a vanishing coordinate.
  have key (z₀ : E₁ × E₂) (hz₀ : z₀.1 = 0 ∨ z₀.2 = 0) :
      Tendsto (fun z : E₁ × E₂ ↦ B z.1 z.2) (𝓝 z₀) (𝓝 0) := by
    refine (hq.tendsto_nhds _ _).2 fun k ε hε ↦ ?_
    obtain ⟨s, t, C, h⟩ := hB k
    have hcont : Continuous fun z : E₁ × E₂ ↦ C * s.sup p₁ z.1 * t.sup p₂ z.2 :=
      (continuous_const.mul ((hp₁.continuous_finsetSup_seminorm s).comp continuous_fst)).mul
        ((hp₂.continuous_finsetSup_seminorm t).comp continuous_snd)
    have hzero : C * s.sup p₁ z₀.1 * t.sup p₂ z₀.2 = 0 := by
      rcases hz₀ with h₀ | h₀ <;> simp [h₀]
    filter_upwards [(hcont.tendsto' z₀ 0 hzero).eventually_lt_const hε] with z hz
    simpa using (h z.1 z.2).trans_lt hz
  refine continuous_of_continuousAt_zero₂ (toAddMonoidHom'.comp B.toAddMonoidHom) ?_
    (fun x ↦ ?_) fun y ↦ ?_
  · simpa [ContinuousAt] using key (0, 0) (.inl rfl)
  · simpa [ContinuousAt, Function.comp_def] using
      (key (x, 0) (.inr rfl)).comp ((Continuous.prodMk_right x).tendsto 0)
  · simpa [ContinuousAt, Function.comp_def] using
      (key (0, y) (.inl rfl)).comp ((Continuous.prodMk_left y).tendsto 0)

end Seminorm

section Bundled

variable {𝕜 E₁ E₂ F : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E₁] [Module 𝕜 E₁]
  [TopologicalSpace E₁] [IsTopologicalAddGroup E₁] [ContinuousConstSMul 𝕜 E₁] [AddCommGroup E₂]
  [Module 𝕜 E₂] [TopologicalSpace E₂] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousConstSMul 𝕜 F]

/-- A jointly continuous bilinear map, as a continuous linear map into the continuous linear maps
with the topology of uniform convergence on bounded sets. -/
def mkContinuousOfUncurry (B : E₁ →ₗ[𝕜] E₂ →ₗ[𝕜] F)
    (hB : Continuous fun z : E₁ × E₂ ↦ B z.1 z.2) : E₁ →L[𝕜] E₂ →L[𝕜] F :=
  let L : E₁ →ₗ[𝕜] E₂ →L[𝕜] F :=
    { toFun x := ⟨B x, hB.comp (Continuous.prodMk_right x)⟩
      map_add' x y := ContinuousLinearMap.ext fun z ↦ by simp
      map_smul' c x := ContinuousLinearMap.ext fun z ↦ by simp }
  ⟨L, ContinuousLinearMap.continuous_of_continuous_uncurry L hB⟩

@[simp]
theorem mkContinuousOfUncurry_apply (B : E₁ →ₗ[𝕜] E₂ →ₗ[𝕜] F)
    (hB : Continuous fun z : E₁ × E₂ ↦ B z.1 z.2) (x : E₁) (y : E₂) :
    B.mkContinuousOfUncurry hB x y = B x y := (rfl)

end Bundled

end LinearMap
