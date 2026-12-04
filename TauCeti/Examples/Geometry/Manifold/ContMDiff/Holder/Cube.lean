/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Holder
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import TauCeti.Analysis.SpecialFunctions.Pow.CubeRoot
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Holder.Jet.Bounds

/-!
# The cube map and the invertibility hypothesis of the Hölder inverse function theorem

The cube map `x ↦ x³` on `ℝ` is a smooth bijection (`Examples.HolderCube.contMDiff_cube`,
`Examples.HolderCube.bijective_cube`) whose derivative vanishes at the interior point `0`
(`Examples.HolderCube.mfderiv_cube_zero`). Its inverse, the real cube root `TauCeti.cubeRoot`, is
`C^{0,1/3}` (`Examples.HolderCube.contMDiffHolder_cubeRoot`) and is not differentiable at `0`
(`Examples.HolderCube.not_mdifferentiableAt_cubeRoot_zero`), so it is not `C^{k,α}` at `0` for any
`k ≥ 1` (`Examples.HolderCube.not_contMDiffHolderAt_cubeRoot_zero`). A smooth bijection whose
differential is not invertible at one point therefore need not have a differentiable inverse: the
invertibility hypotheses of the inverse function theorems for `C^{k,α}` maps cannot be dropped.

The Hölder bound for the cube root is `TauCeti.holderWith_cubeRoot`.
-/
public section

open Set
open scoped Manifold NNReal Topology ContDiff

namespace TauCeti.Examples.HolderCube

/-- The cube map is a bijection of `ℝ`. -/
theorem bijective_cube : Function.Bijective fun x : ℝ ↦ x ^ 3 :=
  ⟨(Odd.strictMono_pow (R := ℝ) (by decide)).injective,
    fun y ↦ ⟨cubeRoot y, pow_three_cubeRoot y⟩⟩

/-- The cube map is smooth. -/
theorem contMDiff_cube : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun x : ℝ ↦ x ^ 3 :=
  contMDiff_iff_contDiff.2 (contDiff_id.pow 3)

/-- The differential of the cube map vanishes at `0`. -/
theorem mfderiv_cube_zero : mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ ↦ x ^ 3) 0 = 0 := by
  rw [mfderiv_eq_fderiv]
  ext
  simp [(hasDerivAt_pow 3 (0 : ℝ)).hasFDerivAt.fderiv]

/-- The differential of the cube map at `0` is not invertible. -/
theorem not_isInvertible_mfderiv_cube_zero :
    ¬ (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ ↦ x ^ 3) 0).IsInvertible := by
  rw [mfderiv_cube_zero, ContinuousLinearMap.isInvertible_zero_iff]
  exact fun h ↦ not_subsingleton ℝ h.1

/-- **The cube root is `C^{0,1/3}`.** -/
theorem contMDiffHolder_cubeRoot : ContMDiffHolder 𝓘(ℝ) 𝓘(ℝ) 0 (1 / 3) cubeRoot := by
  refine contMDiffHolder_iff.2 fun x ↦ contMDiffHolderAt_iff.2 ?_
  refine ⟨continuous_cubeRoot.continuousAt, 1, one_pos, 2, by simp, ?_, ?_⟩
  · rw [Nat.cast_zero, contDiffOn_zero, writtenInExtChartAt_model_space]
    exact continuous_cubeRoot.continuousOn
  · rw [holderOnWith_iteratedFDerivWithin_zero_iff]
    simpa [writtenInExtChartAt_model_space] using holderWith_cubeRoot.holderOnWith _

/-- **The cube root is not differentiable at `0`.** -/
theorem not_mdifferentiableAt_cubeRoot_zero : ¬ MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) cubeRoot 0 := by
  -- Otherwise the chain rule applied to `(∛y)³ = y` would give `1 = 3 (∛0)² · ∛'(0) = 0`.
  intro h
  rw [mdifferentiableAt_iff_differentiableAt] at h
  have hcomp : HasDerivAt (fun y ↦ cubeRoot y ^ 3)
      ((3 : ℕ) * cubeRoot 0 ^ (3 - 1) * deriv cubeRoot 0) 0 :=
    h.hasDerivAt.pow 3
  have hid : HasDerivAt (fun y ↦ cubeRoot y ^ 3) 1 0 := by
    simpa only [pow_three_cubeRoot] using hasDerivAt_id' (0 : ℝ)
  have := hcomp.unique hid
  simp at this

/-- The cube root is not `C^{k,α}` at `0` for any `k ≥ 1` and any `α`. -/
theorem not_contMDiffHolderAt_cubeRoot_zero {k : ℕ} (hk : 1 ≤ k) (α : ℝ≥0) :
    ¬ ContMDiffHolderAt 𝓘(ℝ) 𝓘(ℝ) k α cubeRoot 0 :=
  fun h ↦ not_mdifferentiableAt_cubeRoot_zero
    (h.contMDiffAt.mdifferentiableAt (by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hk)))

end TauCeti.Examples.HolderCube
