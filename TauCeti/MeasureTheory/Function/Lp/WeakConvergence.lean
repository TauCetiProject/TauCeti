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
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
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

A weakly converging sequence can also be paired with a strongly converging one. For `1 < p`, if
`vₙ → v₀` weakly in `Lᵖ(ν; Y)` and bounded coefficients `Mₙ` converge almost everywhere to `M₀`,
then `∫_S B (Mₙ t) (vₙ t) → ∫_S B (M₀ t) (v₀ t)` for every set `S` of finite measure
(`ContinuousLinearMap.tendsto_setIntegral_apply_apply_of_ae_tendsto_of_tendsto_toWeakSpace`). This
is how equations with variable coefficients, such as `tr (Aₙ ∘ D²uₙ) = fₙ`, pass to weak limits.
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

/-- A bounded multiplier against an `Lᵖ` function is integrable on a set of finite measure. -/
private theorem integrableOn_apply_apply_of_norm_le (B : X →L[𝕜] Y →L[𝕜] 𝕜) {N : α → X}
    (hN : AEStronglyMeasurable N ν) {D : ℝ} (hND : ∀ᵐ t ∂ν, ‖N t‖ ≤ D) (w : Lp Y p ν)
    {S : Set α} (hS : ν S ≠ ∞) : IntegrableOn (fun t ↦ B (N t) (w t)) S ν := by
  have : IsFiniteMeasure (ν.restrict S) := isFiniteMeasure_restrict.2 hS
  refine Integrable.mono' ((((Lp.memLp w).restrict S).integrable
    (Fact.out : (1 : ℝ≥0∞) ≤ p)).norm.const_mul (‖B‖ * |D|))
    (B.aestronglyMeasurable_comp₂ hN.restrict (Lp.aestronglyMeasurable w).restrict) ?_
  filter_upwards [ae_restrict_of_ae hND] with t ht
  refine (B.le_opNorm₂ _ _).trans ?_
  rw [mul_assoc, mul_assoc]
  gcongr
  exact ht.trans (le_abs_self D)

/-- The error term: for `Mₙ → M₀` almost everywhere with `‖Mₙ‖ ≤ C`, and `vₙ` bounded in `Lᵖ`,
`∫_S B (Mₙ t - M₀ t) (vₙ t) → 0`. -/
private theorem tendsto_setIntegral_apply_sub_apply_of_ae_tendsto (B : X →L[𝕜] Y →L[𝕜] 𝕜)
    (hp : 1 < p) {M : ℕ → α → X} {M₀ : α → X} {C : ℝ}
    (hM : ∀ n, AEStronglyMeasurable (M n) ν) (hMC : ∀ n, ∀ᵐ t ∂ν, ‖M n t‖ ≤ C)
    (hlim : ∀ᵐ t ∂ν, Tendsto (fun n ↦ M n t) atTop (𝓝 (M₀ t))) {v : ℕ → Lp Y p ν} {R : ℝ}
    (hR : ∀ n, ‖v n‖ ≤ R) {S : Set α} (hS : ν S ≠ ∞) :
    Tendsto (fun n ↦ ∫ t in S, B (M n t - M₀ t) (v n t) ∂ν) atTop (𝓝 0) := by
  have : IsFiniteMeasure (ν.restrict S) := isFiniteMeasure_restrict.2 hS
  have hM₀ : AEStronglyMeasurable M₀ ν := aestronglyMeasurable_of_tendsto_ae atTop hM hlim
  have hvR (n : ℕ) : eLpNorm (v n) p (ν.restrict S) ≤ ENNReal.ofReal R :=
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans <| by
      rw [← Lp.eNorm_def, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hR n)
  -- The error tends to `0` in `L¹(S)`, which bounds its integral.
  have hq : p.conjExponent ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt _ p).2 hp).ne
  have h := TauCeti.tendsto_eLpNorm_apply_sub_apply_of_ae_tendsto (r := 1) B hq
    (fun n ↦ (hM n).restrict) (fun n ↦ ae_restrict_of_ae (hMC n)) (ae_restrict_of_ae hlim)
    (fun n ↦ (Lp.aestronglyMeasurable (v n)).restrict) ENNReal.ofReal_ne_top hvR
  refine squeeze_zero_norm (fun n ↦ ?_) ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h)
  rw [Function.comp_apply, eLpNorm_one_eq_lintegral_eNorm (B.aestronglyMeasurable_comp₂
    (f := fun t ↦ M n t - M₀ t) ((hM n).sub hM₀).restrict
    (Lp.aestronglyMeasurable (v n)).restrict)]
  exact norm_integral_le_lintegral_norm _ |>.trans_eq (by simp only [ofReal_norm])

/-- **Weak convergence against coefficients converging almost everywhere.** Let `1 < p`, let `B`
be a bounded bilinear form, and let `S` have finite measure. If `Mₙ → M₀` almost everywhere with
`‖Mₙ‖ ≤ C`, and `vₙ → v₀` weakly in `Lᵖ(ν; Y)`, then `∫_S B (Mₙ t) (vₙ t) → ∫_S B (M₀ t) (v₀ t)`.

Neither convergence alone would do: this is a product of a strongly and a weakly converging
sequence. The error `B (Mₙ - M₀) vₙ` tends to `0` in `L¹(S)`
(`TauCeti.tendsto_eLpNorm_apply_sub_apply_of_ae_tendsto`), since the `vₙ` are bounded in `Lᵖ`, and
`∫_S B (M₀ t) (vₙ t)` is a bounded linear functional of `vₙ`. -/
theorem tendsto_setIntegral_apply_apply_of_ae_tendsto_of_tendsto_toWeakSpace
    (B : X →L[𝕜] Y →L[𝕜] 𝕜) (hp : 1 < p) {M : ℕ → α → X} {M₀ : α → X} {C : ℝ}
    (hM : ∀ n, AEStronglyMeasurable (M n) ν) (hMC : ∀ n, ∀ᵐ t ∂ν, ‖M n t‖ ≤ C)
    (hlim : ∀ᵐ t ∂ν, Tendsto (fun n ↦ M n t) atTop (𝓝 (M₀ t))) {v : ℕ → Lp Y p ν}
    {v₀ : Lp Y p ν}
    (hv : Tendsto (fun n ↦ toWeakSpace 𝕜 (Lp Y p ν) (v n)) atTop
      (𝓝 (toWeakSpace 𝕜 (Lp Y p ν) v₀)))
    {S : Set α} (hS : ν S ≠ ∞) :
    Tendsto (fun n ↦ ∫ t in S, B (M n t) (v n t) ∂ν) atTop
      (𝓝 (∫ t in S, B (M₀ t) (v₀ t) ∂ν)) := by
  have : IsFiniteMeasure (ν.restrict S) := isFiniteMeasure_restrict.2 hS
  have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  have hM₀ : AEStronglyMeasurable M₀ ν := aestronglyMeasurable_of_tendsto_ae atTop hM hlim
  have hM₀C := TauCeti.ae_norm_le_of_ae_tendsto hMC hlim
  -- The `vₙ` are bounded in `Lᵖ`, as a weakly convergent sequence, so the error term vanishes.
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hv.isBounded_range_of_toWeakSpace
  have herr := tendsto_setIntegral_apply_sub_apply_of_ae_tendsto B hp hM hMC hlim
    (fun n ↦ hR _ (Set.mem_range_self n)) hS
  -- The main term is a bounded linear functional of `vₙ`.
  have hM₀q : MemLp M₀ p.conjExponent (ν.restrict S) :=
    MemLp.of_bound hM₀.restrict C (ae_restrict_of_ae hM₀C)
  set Φ : StrongDual 𝕜 (Lp Y p ν) :=
    ((B.flip.lpPairing (ν.restrict S) p p.conjExponent).flip (hM₀q.toLp M₀)).comp
      (LpToLpRestrictCLM α Y 𝕜 ν p S)
  have hΦ (w : Lp Y p ν) : Φ w = ∫ t in S, B (M₀ t) (w t) ∂ν := by
    rw [comp_apply, flip_apply, lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [LpToLpRestrictCLM_coeFn 𝕜 S w, hM₀q.coeFn_toLp] with t h₁ h₂
    rw [h₁, h₂, flip_apply]
  have hmain := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hv Φ
  simp only [hΦ] at hmain
  -- Split `B Mₙ vₙ = B (Mₙ - M₀) vₙ + B M₀ vₙ`; both terms are integrable on `S`.
  have hsplit (n : ℕ) : ∫ t in S, B (M n t) (v n t) ∂ν =
      ∫ t in S, B (M n t - M₀ t) (v n t) ∂ν + ∫ t in S, B (M₀ t) (v n t) ∂ν := by
    have hsub : ∀ᵐ t ∂ν, ‖M n t - M₀ t‖ ≤ C + C := by
      filter_upwards [hMC n, hM₀C] with t h₁ h₂
      exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)
    rw [← integral_add (integrableOn_apply_apply_of_norm_le B (N := fun t ↦ M n t - M₀ t)
      ((hM n).sub hM₀) hsub (v n) hS) (integrableOn_apply_apply_of_norm_le B hM₀ hM₀C (v n) hS)]
    simp only [map_sub, sub_apply, sub_add_cancel]
  simpa only [hsplit, zero_add] using herr.add hmain

end ContinuousLinearMap
