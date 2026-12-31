/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.FunctionTopology
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Order.Field
import TauCeti.Analysis.Convex.Function.Basic

/-!
# Limits and continuous extensions of convex functions

A pointwise limit, on a set `s`, of functions that are frequently convex on `s` is convex on `s`
(`TauCeti.convexOn_of_tendsto`). More generally, on a convex set `s`, the functions may be convex on
sets that vary, provided each point of `s` eventually belongs to them
(`Convex.convexOn_of_tendsto_of_forall_eventually_mem`). In particular, a pointwise summable series
of convex functions is convex (`TauCeti.convexOn_tsum`).

The pointwise maximum of a compact, upper semicontinuous family of convex functions is convex
(`IsCompact.convexOn_iSup`).

The contact set of an affine function with a continuous function, restricted to a compact
subset of their domain, is compact (`IsCompact.inter_affineContact`).

A function convex on `s` and continuous on `closure s` remains convex on that closure
(`ConvexOn.closure_of_continuousOn`).

A convex function that attains its maximum over a set at an interior point of the set is constant
on it (`ConvexOn.eq_of_isMaxOn_of_mem_interior`).

A convex function on `(0, ∞)` bounded above by `L` stays convex when extended by the value `L` at
`0` (`ConvexOn.apply_mul_le_of_forall_le`), as the limit of convex combinations approaching `0`.

On a set with compact closure, a convex function `v` continuous on the closure can be rescaled and
shifted to `(1 + ε) v + b` so that it passes from above to below an arbitrary function `u`
(`TauCeti.exists_convexOn_lt_frontier_of_lt`).
-/

public section

open Set Filter

open scoped Topology

/-- **Strong maximum principle for convex functions.** A function convex on `s` whose maximum over
`s` is attained at an interior point of `s` is constant on `s`. -/
theorem ConvexOn.eq_of_isMaxOn_of_mem_interior {𝕜 E β : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [OrderTopology 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul 𝕜 E] [AddCommGroup β] [LinearOrder β]
    [IsOrderedAddMonoid β] [Module 𝕜 β] [PosSMulStrictMono 𝕜 β] {s : Set E} {f : E → β} {x y : E}
    (hf : ConvexOn 𝕜 s f) (hx : x ∈ interior s) (hmax : IsMaxOn f s x) (hy : y ∈ s) :
    f y = f x := by
  -- Extend the segment from `y` to `x` a little beyond `x`, to a point `x + t • (x - y)` of `s`.
  have hcont : Tendsto (fun t : 𝕜 => x + t • (x - y)) (𝓝[>] 0) (𝓝 x) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨t, hz, ht : 0 < t⟩ :=
    ((hcont.eventually_mem (mem_interior_iff_mem_nhds.1 hx)).and self_mem_nhdsWithin).exists
  refine (hmax hy).antisymm (hf.le_left_of_right_le hy hz
    ⟨t / (1 + t), 1 / (1 + t), by positivity, by positivity, by field_simp; ring, ?_⟩ (hmax hz))
  match_scalars <;> field_simp
  ring

/-- The part of an affine contact set in a compact subset of the domain is compact. -/
theorem IsCompact.inter_affineContact {E : Type*} [TopologicalSpace E] [T2Space E]
    [AddCommGroup E] [Module ℝ E] {Ω s : Set E} {u : E → ℝ} (hs : IsCompact s) (hsΩ : s ⊆ Ω)
    (huc : ContinuousOn u Ω) (ℓ : E →L[ℝ] ℝ) (c : ℝ) :
    IsCompact (s ∩ {y ∈ Ω | u y = ℓ y + c}) := by
  have heq : s ∩ {y ∈ Ω | u y = ℓ y + c} = {y ∈ s | u y = ℓ y + c} := by
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq, and_congr_right_iff]
    exact fun hy => and_iff_right (hsΩ hy)
  rw [heq]
  exact hs.of_isClosed_subset
    (hs.isClosed.isClosed_eq (huc.mono hsΩ) (ℓ.continuous.add continuous_const).continuousOn)
    (fun _ hy => hy.1)

/-- **A pointwise maximum of convex functions is convex.** Let `K` be a nonempty compact set, let
`φ (·) t` be convex on `s` for every `t ∈ K`, and let `φ y (·)` be upper semicontinuous on `K` for
every `y ∈ s`. Then `f y = ⨆ t : K, φ y t` is convex on `s`. -/
theorem IsCompact.convexOn_iSup {𝕜 E β T : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [SMul 𝕜 E] [AddCommMonoid β] [ConditionallyCompleteLinearOrder β]
    [IsOrderedAddMonoid β] [Module 𝕜 β] [PosSMulMono 𝕜 β] [TopologicalSpace T] {K : Set T}
    {φ : E → T → β} {s : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    (hconv : ∀ t ∈ K, ConvexOn 𝕜 s (φ · t)) (hφ : ∀ y ∈ s, UpperSemicontinuousOn (φ y) K) :
    ConvexOn 𝕜 s fun y ↦ ⨆ t : K, φ y t := by
  have : Nonempty K := hne.to_subtype
  refine TauCeti.convexOn_ciSup (fun t : K ↦ hconv t t.property) fun y hy ↦ ?_
  have : Nonempty β := ⟨φ y hne.some⟩
  simpa only [image_eq_range] using (hφ y hy).bddAbove_of_isCompact hK

namespace TauCeti

variable {𝕜 α β ι : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [PartialOrder β]
  [TopologicalSpace β] [OrderClosedTopology β] [AddCommMonoid α] [AddCommMonoid β]
  [SMul 𝕜 α] [SMul 𝕜 β] [ContinuousConstSMul 𝕜 β] [ContinuousAdd β]

/-- **A pointwise limit of convex functions on varying domains is convex.** Let each point of a
convex set `s` eventually belong to `S i`. If the functions `F i` are frequently convex on `S i` and
converge to `f` at every point of `s`, then `f` is convex on `s`. -/
theorem _root_.Convex.convexOn_of_tendsto_of_forall_eventually_mem {l : Filter ι}
    {F : ι → α → β} {f : α → β} {S : ι → Set α} {s : Set α} (hs : Convex 𝕜 s)
    (hS : ∀ x ∈ s, ∀ᶠ i in l, x ∈ S i) (hF : ∃ᶠ i in l, ConvexOn 𝕜 (S i) (F i))
    (hf : ∀ x ∈ s, Tendsto (fun i => F i x) l (𝓝 (f x))) : ConvexOn 𝕜 s f := by
  refine ⟨hs, fun x hx y hy a b ha hb hab =>
    le_of_tendsto_of_tendsto_of_frequently (hf _ (hs hx hy ha hb hab))
      (((hf x hx).const_smul a).add ((hf y hy).const_smul b)) ?_⟩
  exact (hF.and_eventually ((hS x hx).and (hS y hy))).mono fun i ⟨hi, hxi, hyi⟩ =>
    hi.2 hxi hyi ha hb hab

/-- **A pointwise limit of convex functions is convex.** If the functions `F i` are frequently
convex on `s` and converge to `f` at every point of `s`, then `f` is convex on `s`. -/
theorem convexOn_of_tendsto {l : Filter ι} {F : ι → α → β} {f : α → β} {s : Set α}
    (hF : ∃ᶠ i in l, ConvexOn 𝕜 s (F i))
    (hf : ∀ x ∈ s, Tendsto (fun i => F i x) l (𝓝 (f x))) : ConvexOn 𝕜 s f :=
  hF.exists.choose_spec.1.convexOn_of_tendsto_of_forall_eventually_mem
    (fun _ hx => .of_forall fun _ => hx) hF hf

section Tsum

variable {𝕜 E β ι : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E]
  [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β] [Module 𝕜 β] [TopologicalSpace β]
  [OrderClosedTopology β] [ContinuousConstSMul 𝕜 β] [ContinuousAdd β]

/-- **A pointwise summable series of convex functions is convex.** If the functions `F i` are
convex on a convex set `s` and the series `∑' i, F i x` is summable at every point of `s`, then its
sum is convex on `s`. -/
theorem convexOn_tsum {F : ι → E → β} {s : Set E} (hs : Convex 𝕜 s)
    (hF : ∀ i, ConvexOn 𝕜 s (F i)) (hsum : ∀ x ∈ s, Summable fun i => F i x) :
    ConvexOn 𝕜 s fun x => ∑' i, F i x :=
  convexOn_of_tendsto (l := atTop) (.of_forall fun _ => convexOn_sum hs fun i _ => hF i)
    fun x hx => (hsum x hx).hasSum

end Tsum

section FrontierShift

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {Ω : Set E}
  {u v : E → ℝ}

/-- If `v ≤ u` on the frontier of a set `Ω` with compact closure and `u x₀ < v x₀` at some
`x₀ ∈ Ω`, with `v` convex on `Ω` and continuous on its closure (nothing is assumed of `u`), then
for a small `ε > 0` and a constant `b` the function `(1 + ε) v + b` is convex on `Ω` and continuous
on its closure, lies below `u` on the frontier, and lies above `u` at `x₀`. -/
theorem exists_convexOn_lt_frontier_of_lt (hΩ : IsCompact (closure Ω))
    (hv : ConvexOn ℝ Ω v) (hvc : ContinuousOn v (closure Ω))
    (hfr : ∀ x ∈ frontier Ω, v x ≤ u x) {x₀ : E} (hx₀ : x₀ ∈ Ω)
    (hlt : u x₀ < v x₀) :
    ∃ ε > 0, ∃ b : ℝ, ContinuousOn (fun y => (1 + ε) * v y + b) (closure Ω) ∧
      ConvexOn ℝ Ω (fun y => (1 + ε) * v y + b) ∧
      (∀ y ∈ frontier Ω, (1 + ε) * v y + b < u y) ∧ u x₀ < (1 + ε) * v x₀ + b := by
  -- Choose `ε > 0` with `ε |v| ≤ a / 4` on the closure of `Ω`, where `a = v x₀ - u x₀ > 0`, and
  -- take `b = -a / 2`.
  set a := v x₀ - u x₀
  have ha : 0 < a := sub_pos.2 hlt
  obtain ⟨M, hM⟩ := hΩ.exists_bound_of_continuousOn hvc
  set ε := a / (4 * (|M| + 1))
  have hε : 0 < ε := by positivity
  have hεv : ∀ y ∈ closure Ω, |ε * v y| ≤ a / 4 := fun y hy => by
    rw [abs_mul, abs_of_pos hε]
    calc ε * |v y| ≤ ε * (|M| + 1) := by
          gcongr
          exact (hM y hy).trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))
      _ = a / 4 := by
          simp only [ε]
          field_simp
  refine ⟨ε, hε, -(a / 2), (continuousOn_const.mul hvc).add continuousOn_const,
    ?_, fun y hy => ?_, ?_⟩
  · have hscaled : ConvexOn ℝ Ω (fun y => (1 + ε) * v y) := by
      simpa only [Pi.smul_apply, smul_eq_mul] using hv.smul (by positivity : 0 ≤ 1 + ε)
    exact hscaled.add_const (-(a / 2))
  · have := (abs_le.1 (hεv y (frontier_subset_closure hy))).2
    linarith [hfr y hy]
  · have := (abs_le.1 (hεv x₀ (subset_closure hx₀))).1
    linarith

end FrontierShift

end TauCeti

/-- A convex function `φ` on `(0, ∞)` bounded above by `L` satisfies `φ (b x) ≤ b φ x + (1 - b) L`
for `x > 0` and `0 < b ≤ 1`: extending `φ` by the value `L` at `0` keeps it convex on `[0, ∞)`.
For `φ(s) = sⁿ U(s⁻ⁿ)` nonincreasing, the best such bound is the recession constant of `U`, since
`U(r) / r = φ(r^{-1/n})`. -/
theorem ConvexOn.apply_mul_le_of_forall_le {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Ioi 0) φ)
    {L : ℝ} (hL : ∀ s ∈ Ioi (0 : ℝ), φ s ≤ L) {x b : ℝ} (hx : 0 < x) (hb₀ : 0 < b)
    (hb₁ : b ≤ 1) : φ (b * x) ≤ b * φ x + (1 - b) * L := by
  -- Write `b x` as a convex combination of `x` and `ε x` and let `ε → 0⁺`.
  set F : ℝ → ℝ := fun ε => (b - ε) / (1 - ε) * φ x + (1 - (b - ε) / (1 - ε)) * L
  have hF : Tendsto F (𝓝[>] 0) (𝓝 (b * φ x + (1 - b) * L)) := by
    have : ContinuousAt F 0 := by fun_prop (disch := norm_num)
    simpa [F] using this.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hF ?_
  filter_upwards [Ioo_mem_nhdsGT hb₀] with ε hε
  have hε1 : ε < 1 := hε.2.trans_le hb₁
  have hl₀ : 0 ≤ (b - ε) / (1 - ε) := div_nonneg (by linarith [hε.2]) (by linarith)
  have hl₁ : 0 ≤ 1 - (b - ε) / (1 - ε) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have hne : 1 - ε ≠ 0 := by linarith
  have := hφ.2 (mem_Ioi.2 hx) (mem_Ioi.2 (mul_pos hε.1 hx)) hl₀ hl₁ (by ring)
  simp only [smul_eq_mul] at this
  rw [show (b - ε) / (1 - ε) * x + (1 - (b - ε) / (1 - ε)) * (ε * x) = b * x by
    field_simp; ring] at this
  have hεL := mul_le_mul_of_nonneg_left (hL _ (mul_pos hε.1 hx)) hl₁
  simp only [F]
  linarith

/-- A convex function that is continuous on the closure remains convex on that closure. -/
theorem ConvexOn.closure_of_continuousOn {𝕜 E F : Type*} [Field 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousConstSMul 𝕜 E] [AddCommMonoid F] [PartialOrder F] [SMul 𝕜 F]
    [TopologicalSpace F] [ContinuousAdd F] [ContinuousConstSMul 𝕜 F] [OrderClosedTopology F]
    {s : Set E} {f : E → F} (hf : ConvexOn 𝕜 s f) (hc : ContinuousOn f (closure s)) :
    ConvexOn 𝕜 (closure s) f := by
  refine ⟨hf.1.closure, ?_⟩
  intro x hx y hy a b ha hb hab
  have hl : ContinuousOn (fun p : E × E => f (a • p.1 + b • p.2)) (closure (s ×ˢ s)) := by
    rw [closure_prod_eq]
    exact hc.comp ((continuous_fst.const_smul a).add
      (continuous_snd.const_smul b)).continuousOn
      (fun _ hp => hf.1.closure hp.1 hp.2 ha hb hab)
  have hr : ContinuousOn (fun p : E × E => a • f p.1 + b • f p.2) (closure (s ×ˢ s)) := by
    rw [closure_prod_eq]
    exact ((hc.comp continuousOn_fst
      fun _ (hp : _ ∈ closure s ×ˢ closure s) => hp.1).const_smul a).add
      ((hc.comp continuousOn_snd
        fun _ (hp : _ ∈ closure s ×ˢ closure s) => hp.2).const_smul b)
  exact le_on_closure (s := s ×ˢ s) (x := (x, y))
    (fun _ (hp : _ ∈ s ×ˢ s) => hf.2 hp.1 hp.2 ha hb hab) hl hr
    (by rw [closure_prod_eq]; exact ⟨hx, hy⟩)
