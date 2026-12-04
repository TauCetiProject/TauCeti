/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic

/-!
# Weak and strong limits of `Lᵖ` functions agree

Let `u n` converge weakly in `Lᵖ(ν; X)` to `v`, and let `A : X →L[𝕜] Y` be a bounded linear map.
If the functions `t ↦ A (u n t)` converge in `Lᵖ(ν; Y)` to some `g`, then `g = A ∘ v` almost
everywhere: composition with `A` is a bounded linear map of `Lᵖ` spaces, so it is weakly continuous,
strong convergence implies weak convergence, and weak limits are unique because bounded linear
functionals separate the points of a normed space
(`ContinuousLinearMap.tendsto_eLpNorm_comp_sub_of_tendsto_toWeakSpace`).

This identifies the limits produced by two different compactness arguments. In the existence theory
of evolution equations, a bounded sequence has a subsequence converging weakly in `L²(0, T; V)` by
reflexivity, and a subsequence whose images converge strongly in `L²(0, T; H)` for a weaker norm, by
the Aubin–Lions theorem; along a common subsequence the strong limit is the image of the weak one.
-/

public section

open Filter Topology
open scoped ENNReal

namespace ContinuousLinearMap

open MeasureTheory

variable {α 𝕜 X Y : Type*} {_ : MeasurableSpace α} {ν : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- **Weak and strong limits agree.** If `u n → v` weakly in `Lᵖ(ν; X)` and the functions
`t ↦ A (u n t)` converge in `Lᵖ(ν; Y)` to some `g`, then they converge to `t ↦ A (v t)`. -/
theorem tendsto_eLpNorm_comp_sub_of_tendsto_toWeakSpace (A : X →L[𝕜] Y) {u : ℕ → α → X}
    (hu : ∀ n, MemLp (u n) p ν) {v : α → X} (hv : MemLp v p ν)
    (hweak : Tendsto (fun n ↦ toWeakSpace 𝕜 (Lp X p ν) ((hu n).toLp (u n))) atTop
      (𝓝 (toWeakSpace 𝕜 (Lp X p ν) (hv.toLp v))))
    {g : α → Y} (hg : Tendsto (fun n ↦ eLpNorm (fun t ↦ A (u n t) - g t) p ν) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (fun t ↦ A (u n t) - A (v t)) p ν) atTop (𝓝 0) := by
  -- `g` lies in `Lᵖ`, since it differs from some `A ∘ u n` by a function of finite norm.
  obtain ⟨n₀, hn₀⟩ := (hg.eventually (gt_mem_nhds zero_lt_one)).exists
  have hdiff : MemLp (fun t ↦ A (u n₀ t) - g t) p ν := memLp_iff.2 (hn₀.trans ENNReal.one_lt_top)
  have hgm : MemLp g p ν := by
    convert (A.comp_memLp' (hu n₀)).sub hdiff using 1
    ext t
    simp
  set L := A.compLpL p ν
  have hL (f : Lp X p ν) : ⇑(L f) =ᵐ[ν] fun t ↦ A (f t) := A.coeFn_compLpL f
  -- Along the sequence, `L (u n)` converges strongly to `g`, hence weakly.
  have hstrong : Tendsto (fun n ↦ L ((hu n).toLp (u n))) atTop (𝓝 (hgm.toLp g)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm _ g hgm]
    refine hg.congr fun n ↦ eLpNorm_congr_ae ?_
    filter_upwards [hL ((hu n).toLp (u n)), (hu n).coeFn_toLp] with t h₁ h₂
    rw [Pi.sub_apply, h₁, h₂]
  -- It also converges weakly to `L v`, since `L` is weakly continuous.
  have hweak' : Tendsto (fun n ↦ toWeakSpace 𝕜 (Lp Y p ν) (L ((hu n).toLp (u n)))) atTop
      (𝓝 (toWeakSpace 𝕜 (Lp Y p ν) (L (hv.toLp v)))) := by
    refine TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun ℓ ↦ ?_
    exact TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak (ℓ.comp L)
  have heq : L (hv.toLp v) = hgm.toLp g :=
    (toWeakSpace 𝕜 (Lp Y p ν)).injective <| tendsto_nhds_unique hweak'
      (((toWeakSpaceCLM 𝕜 (Lp Y p ν)).continuous.tendsto _).comp hstrong)
  refine hg.congr fun n ↦ eLpNorm_congr_ae ?_
  filter_upwards [hL (hv.toLp v), hv.coeFn_toLp, hgm.coeFn_toLp] with t h₁ h₂ h₃
  rw [← h₃, ← heq, h₁, h₂]

end ContinuousLinearMap
