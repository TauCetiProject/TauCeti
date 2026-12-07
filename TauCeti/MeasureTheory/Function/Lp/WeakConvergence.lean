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
import Mathlib.MeasureTheory.Function.UniformIntegrable
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.MeasureTheory.Function.UniformIntegrable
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

For `1 < p ≤ ∞`, weak convergence also survives multiplication by coefficients that converge
almost everywhere and are uniformly bounded: if `gₙ → g` weakly in `Lᵖ(ν; Y)`, `‖aₙ‖ ≤ C` and
`aₙ → a` almost everywhere, then `∫_S B (aₙ t) (gₙ t) → ∫_S B (a t) (g t)` for every bounded
bilinear form `B` and every set `S` of finite measure
(`ContinuousLinearMap.tendsto_setIntegral_apply_apply_of_tendsto_ae_of_tendsto_toWeakSpace`).
By dominated convergence the coefficients converge strongly in the dual exponent `L^q(S)`, and a
pairing of a strongly convergent sequence with a bounded weakly convergent one converges. This is
how products such as `tr (Aₙ ∘ D²uₙ)` pass to the limit when the Hessians converge only weakly in
`Lᵖ` and the coefficient fields `Aₙ` converge almost everywhere.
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
  have hdiff : MemLp (fun t ↦ A (u n₀ t) - g t) p ν := memLp_iff.2 (hn₀.trans ENNReal.one_lt_top)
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

/-- **Weak convergence passes through almost everywhere convergent bounded coefficients.** For
`1 < p ≤ ∞`, let `gₙ → g` weakly in `Lᵖ(ν; Y)` and let `aₙ → a` almost everywhere with `‖aₙ‖ ≤ C`
almost everywhere. Then `∫_S B (aₙ t) (gₙ t) → ∫_S B (a t) (g t)` for every bounded bilinear form
`B` and every set `S` of finite measure. -/
theorem tendsto_setIntegral_apply_apply_of_tendsto_ae_of_tendsto_toWeakSpace
    {q : ℝ≥0∞} [Fact (1 ≤ q)] [q.HolderConjugate p] (hq : q ≠ ∞) (B : X →L[𝕜] Y →L[𝕜] 𝕜)
    {a : ℕ → α → X} {a₀ : α → X} (ha : ∀ n, AEStronglyMeasurable (a n) ν) {C : ℝ}
    (hC : ∀ n, ∀ᵐ t ∂ν, ‖a n t‖ ≤ C) (hlim : ∀ᵐ t ∂ν, Tendsto (fun n ↦ a n t) atTop (𝓝 (a₀ t)))
    {g : ℕ → Lp Y p ν} {g₀ : Lp Y p ν}
    (hg : Tendsto (fun n ↦ toWeakSpace 𝕜 (Lp Y p ν) (g n)) atTop (𝓝 (toWeakSpace 𝕜 _ g₀)))
    {S : Set α} (hS : ν S ≠ ∞) :
    Tendsto (fun n ↦ ∫ t in S, B (a n t) (g n t) ∂ν) atTop
      (𝓝 (∫ t in S, B (a₀ t) (g₀ t) ∂ν)) := by
  have : IsFiniteMeasure (ν.restrict S) := isFiniteMeasure_restrict.2 hS
  set μ := ν.restrict S
  set R := LpToLpRestrictCLM α Y 𝕜 ν p S
  have ha₀ : AEStronglyMeasurable a₀ ν := aestronglyMeasurable_of_tendsto_ae _ ha hlim
  have hC₀ : ∀ᵐ t ∂ν, ‖a₀ t‖ ≤ C := by
    filter_upwards [hlim, ae_all_iff.2 hC] with t ht hCt
    exact le_of_tendsto' ht.norm hCt
  have hmem (n : ℕ) : MemLp (a n) q μ := .of_bound (ha n).restrict C (ae_restrict_of_ae (hC n))
  have hmem₀ : MemLp a₀ q μ := .of_bound ha₀.restrict C (ae_restrict_of_ae hC₀)
  -- By dominated convergence, the coefficients converge strongly in `L^q(ν|_S)`.
  have hA : Tendsto (fun n ↦ (hmem n).toLp (a n)) atTop (𝓝 (hmem₀.toLp a₀)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm _ a₀ hmem₀]
    have hUI : UnifIntegrable a q μ :=
      ((memLp_const C).uniformIntegrable_of_eNorm_le Fact.out hq (fun n ↦ (ha n).restrict)
        fun n ↦ by
          filter_upwards [ae_restrict_of_ae (hC n)] with t ht
          rw [← ofReal_norm, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (ht.trans (Real.le_norm_self C))).unifIntegrable
    refine (tendsto_Lp_finite_of_tendsto_ae Fact.out hq (fun n ↦ (ha n).restrict) hmem₀ hUI
      (ae_restrict_of_ae hlim)).congr fun n ↦ eLpNorm_congr_ae ?_
    filter_upwards [(hmem n).coeFn_toLp] with t ht
    simp only [Pi.sub_apply, ht]
  -- Restriction to `S` is weakly continuous, and weakly convergent sequences are bounded.
  have hRg := R.tendsto_toWeakSpace_comp hg
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hRg.isBounded_range_of_toWeakSpace
  set P := B.lpPairing μ q p
  have hP (h : α → X) (hh : MemLp h q μ) (f : Lp Y p ν) :
      P (hh.toLp h) (R f) = ∫ t in S, B (h t) (f t) ∂ν := by
    rw [lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hh.coeFn_toLp, LpToLpRestrictCLM_coeFn 𝕜 S f] with t h₁ h₂
    rw [h₁, h₂]
  rw [← hP a₀ hmem₀ g₀]
  refine Tendsto.congr (fun n ↦ hP (a n) (hmem n) (g n)) ?_
  -- `P (Aₙ) (R gₙ) = P (Aₙ - A) (R gₙ) + P A (R gₙ)`; the first term tends to zero.
  have h₁ : Tendsto (fun n ↦ P ((hmem n).toLp (a n) - hmem₀.toLp a₀) (R (g n))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ (P.le_opNorm₂ _ _).trans ?_)
      ((((tendsto_iff_norm_sub_tendsto_zero.1 hA).const_mul ‖P‖).mul_const M).trans_eq ?_)
    · exact mul_le_mul_of_nonneg_left (hM _ ⟨n, rfl⟩) (by positivity)
    · simp
  have h₂ := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hRg (P (hmem₀.toLp a₀))
  simpa only [map_sub, sub_apply, sub_add_cancel, zero_add] using h₁.add h₂

end ContinuousLinearMap
