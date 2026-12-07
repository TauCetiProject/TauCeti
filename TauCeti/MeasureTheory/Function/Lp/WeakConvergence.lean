/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Bochner.Set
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

Weak convergence in `L²` also passes through bounded bilinear pairings over arbitrary sets: if
`gₙ → g` weakly in `L²(ν; X)`, then `∫_S B (gₙ t) (h t) → ∫_S B (g t) (h t)` for every bounded
bilinear form `B`, every `h ∈ L²(ν; Y)` and every set `S`
(`ContinuousLinearMap.tendsto_setIntegral_apply_apply_of_tendsto_toWeakSpace`).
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
theorem tendsto_eLpNorm_comp_sub_of_tendsto_toWeakSpace (A : X →L[𝕜] Y) {ι : Type*}
    {l : Filter ι} [l.NeBot] {u : ι → α → X} (hu : ∀ n, MemLp (u n) p ν) {v : α → X}
    (hv : MemLp v p ν)
    (hweak : Tendsto (fun n ↦ toWeakSpace 𝕜 (Lp X p ν) ((hu n).toLp (u n))) l
      (𝓝 (toWeakSpace 𝕜 (Lp X p ν) (hv.toLp v))))
    {g : α → Y} (hg : Tendsto (fun n ↦ eLpNorm (fun t ↦ A (u n t) - g t) p ν) l (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (fun t ↦ A (u n t) - A (v t)) p ν) l (𝓝 0) := by
  -- `g` lies in `Lᵖ`, since it differs from some `A ∘ u n` by a function of finite norm.
  obtain ⟨n₀, hn₀⟩ := (hg.eventually (gt_mem_nhds zero_lt_one)).exists
  have hdiff : MemLp (fun t ↦ A (u n₀ t) - g t) p ν :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne').2
      (hn₀.trans ENNReal.one_lt_top)
  have hgm : MemLp g p ν := by
    convert (A.comp_memLp' (hu n₀)).sub hdiff using 1
    ext t
    simp
  set L := A.compLpL p ν
  have hL (f : Lp X p ν) : ⇑(L f) =ᵐ[ν] fun t ↦ A (f t) := A.coeFn_compLpL f
  -- Along the sequence, `L (u n)` converges strongly to `g`, hence weakly.
  have hstrong : Tendsto (fun n ↦ L ((hu n).toLp (u n))) l (𝓝 (hgm.toLp g)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm _ g hgm]
    refine hg.congr fun n ↦ eLpNorm_congr_ae ?_
    filter_upwards [hL ((hu n).toLp (u n)), (hu n).coeFn_toLp] with t h₁ h₂
    rw [Pi.sub_apply, h₁, h₂]
  -- It also converges weakly to `L v`, since `L` is weakly continuous.
  have hweak' : Tendsto (fun n ↦ toWeakSpace 𝕜 (Lp Y p ν) (L ((hu n).toLp (u n)))) l
      (𝓝 (toWeakSpace 𝕜 (Lp Y p ν) (L (hv.toLp v)))) :=
    L.tendsto_toWeakSpace_comp hweak
  have heq : L (hv.toLp v) = hgm.toLp g :=
    (toWeakSpace 𝕜 (Lp Y p ν)).injective <| tendsto_nhds_unique hweak'
      (((toWeakSpaceCLM 𝕜 (Lp Y p ν)).continuous.tendsto _).comp hstrong)
  refine hg.congr fun n ↦ eLpNorm_congr_ae ?_
  filter_upwards [hL (hv.toLp v), hv.coeFn_toLp, hgm.coeFn_toLp] with t h₁ h₂ h₃
  rw [← h₃, ← heq, h₁, h₂]

/-- **Weak convergence passes through bounded bilinear pairings.** If `gₙ → g` weakly in
`L²(ν; X)`, then `∫_S B (gₙ t) (h t) → ∫_S B (g t) (h t)` for every bounded bilinear form `B`,
every `h ∈ L²(ν; Y)` and every set `S`. -/
theorem tendsto_setIntegral_apply_apply_of_tendsto_toWeakSpace (B : X →L[𝕜] Y →L[𝕜] 𝕜)
    {ι : Type*} {l : Filter ι} {g : ι → α → X} (hg : ∀ n, MemLp (g n) 2 ν) {g₀ : α → X}
    (hg₀ : MemLp g₀ 2 ν)
    (hlim : Tendsto (fun n ↦ toWeakSpace 𝕜 (Lp X 2 ν) ((hg n).toLp (g n))) l
      (𝓝 (toWeakSpace 𝕜 (Lp X 2 ν) (hg₀.toLp g₀))))
    {h : α → Y} (hh : MemLp h 2 ν) (S : Set α) :
    Tendsto (fun n ↦ ∫ t in S, B (g n t) (h t) ∂ν) l (𝓝 (∫ t in S, B (g₀ t) (h t) ∂ν)) := by
  -- Pair the restriction to `S` with the restriction of `h` to `S`.
  have key {k : α → X} (hk : MemLp k 2 ν) :
      ((B.lpPairing (ν.restrict S) 2 2).flip (LpToLpRestrictCLM α Y 𝕜 ν 2 S (hh.toLp h))).comp
        (LpToLpRestrictCLM α X 𝕜 ν 2 S) (hk.toLp k) = ∫ t in S, B (k t) (h t) ∂ν := by
    rw [comp_apply, flip_apply, lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [LpToLpRestrictCLM_coeFn 𝕜 S (hk.toLp k),
      LpToLpRestrictCLM_coeFn 𝕜 S (hh.toLp h), ae_restrict_of_ae hk.coeFn_toLp,
      ae_restrict_of_ae hh.coeFn_toLp] with t h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄]
  simpa only [key] using TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hlim
    (((B.lpPairing (ν.restrict S) 2 2).flip (LpToLpRestrictCLM α Y 𝕜 ν 2 S (hh.toLp h))).comp
      (LpToLpRestrictCLM α X 𝕜 ν 2 S))

end ContinuousLinearMap
