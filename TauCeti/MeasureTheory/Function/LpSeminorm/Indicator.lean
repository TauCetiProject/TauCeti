/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.SMul
import TauCeti.MeasureTheory.Integral.Lebesgue.Support
import TauCeti.MeasureTheory.Measure.WithDensity.Trim

/-!
# `Lʳ` seminorms of the pieces of a function

Let `J₁, …, J_N` be pairwise disjoint measurable sets and `1 ≤ r ≤ ∞`. The restrictions `1_{Jᵢ} g`
of a function `g` have `Lʳ` seminorms whose `ℓʳ` sum is at most `‖g‖_r`, so by Hölder's inequality
in `ℝᴺ` their plain sum satisfies

`∑ᵢ ‖1_{Jᵢ} g‖_r ≤ N^{1 - 1/r} ‖g‖_r`

(`TauCeti.sum_eLpNorm_indicator_le`). For `r = 1` this is additivity of the integral over disjoint
sets, and for `r = ∞` it is the bound of each piece by `‖g‖_∞`. Such sums arise when a function is
cut into many pieces of comparable size, as in the dyadic decompositions behind the Christ–Kiselev
lemma. For an exponent `0 < p < ∞`, every `r ≥ p` and any family, countable or not, of pairwise
almost disjoint null-measurable sets, the sum of the `r`-th powers of the `Lᵖ` seminorms of the
restrictions of `g` to these sets is at most `‖g‖_p ^ r` (`TauCeti.tsum_eLpNorm_indicator_rpow_le`).

A function `f` in `Lᵖ(t ∩ s)` extends by zero off a measurable set `s` to a function in `Lᵖ(t)`
(`TauCeti.memLp_indicator_of_memLp_restrict_inter`), and its `Lᵖ(t)` seminorm is the `Lᵖ(s ∩ t)`
seminorm of `f` (`TauCeti.eLpNorm_indicator_restrict_eq_eLpNorm_restrict_inter`). A function
vanishing off `s` has the same `Lᵖ` seminorm as its indicator of `s`
(`TauCeti.eLpNorm_eq_eLpNorm_indicator_of_forall_notMem`). For `1 ≤ p` and a measure concentrated
on `U`, `‖f‖_p ≤ ‖1_s f‖_p + ‖1_{sᶜ ∩ U} f‖_p`
(`TauCeti.eLpNorm_le_indicator_add_indicator_compl_inter`). If `w` vanishes off a measurable set
`C` and is `ε`-close to `g` on `C`, then `‖w - g‖_p ≤ ε μ(C)^{1/p} + ‖1_{Cᶜ} g‖_p`
(`TauCeti.eLpNorm_sub_le_of_forall_mem`): the error splits into a uniform error on `C` and the
part of `g` that `w` does not see. In the other direction, a function with `K ≤ ‖f‖` almost
everywhere on a measurable set `s` of positive measure has `K μ(s)^{1/p} ≤ ‖f‖_p`, also for
`p = ∞` (`TauCeti.mul_rpow_le_eLpNorm_of_ae_le`).

Conversely, a bound `M` on the `Lᵖ` seminorms of the restrictions `1_{A k} f` to an exhausting
sequence of measurable sets bounds `‖f‖_p` (`TauCeti.eLpNorm_le_of_forall_eLpNorm_indicator_le`).

For `1 ≤ p`, if almost every point lies in one of finitely many null-measurable sets `t i`, then
`‖f‖_p ≤ ∑ᵢ ‖1_{t i} f‖_p` (`MeasureTheory.eLpNorm_le_sum_eLpNorm_indicator_of_ae_mem_iUnion`). This
is the indicator form of `MeasureTheory.eLpNorm_restrict_le_sum_of_subset_iUnion`: estimates proved
separately on the pieces of a cover of the whole space, such as the compact core and the ends of a
punctured surface, add up to an estimate of `f`.

If `μ` is σ-finite on a sub-σ-algebra `m`, a function in `Lᵖ`, `p < ∞`, has arbitrarily small
`Lᵖ` seminorm off some `m`-measurable set of finite measure
(`MeasureTheory.MemLp.exists_eLpNorm_indicator_compl_lt_of_sigmaFinite_trim`). This is the
`m`-measurable form of Mathlib's `MeasureTheory.MemLp.exists_eLpNorm_indicator_compl_lt`. One
such set serves finitely many functions at once
(`MeasureTheory.exists_forall_eLpNorm_indicator_compl_lt_of_sigmaFinite_trim`).

For `1 ≤ p`, a product `v • a` approximated by `1_s ψ • b` has error at most the part of `v • a`
on `sᶜ`, the multiplier error `ψ • a - v • a`, and `‖1_s ψ‖_∞` times the error `a - b` on `s`
(`TauCeti.eLpNorm_smul_sub_indicator_smul_le`).

For a null-measurable set `s` and an exponent `p < ∞`, the constant indicator
`s.indicator (fun _ ↦ c)` lies in `Lᵖ` if and only if `c = 0` or `μ s ≠ ∞`
(`TauCeti.memLp_indicator_const_iff`).

For the normalised indicator `(μ.real W)⁻¹ • W.indicator 1`, its pointwise norm is at most
`(μ.real W)⁻¹` (`MeasureTheory.norm_measureReal_inv_smul_indicator_one_le`). Sets that agree
almost everywhere have normalised indicators that agree almost everywhere
(`MeasureTheory.measureReal_inv_smul_indicator_one_ae_eq`). For a null-measurable set `W` with
`μ W ≠ 0` and `q ≠ 0`, its `L^q` seminorm is `(μ W)⁻¹ * μ W ^ (1 / q.toReal)`
(`MeasureTheory.eLpNorm_measureReal_inv_smul_indicator_one`; when `μ W = ∞`, both sides are `0`).

For an almost everywhere measurable index `Y` with finitely many values and functions `h y` in
`Lᵖ`, the function `ω ↦ h (Y ω) ω` is the sum of the restrictions of the `h y` to the sets
`{Y = y}`, so it lies in `Lᵖ` (`MeasureTheory.memLp_eval_of_finite`).
For conjugate exponents, Hölder's inequality bounds `∫_S u f` by `‖u 1_T‖_{p'} ‖f 1_S‖_p` for all
sets `S ⊆ T`, measurable or not (`TauCeti.setLIntegral_mul_le_eLpNorm_indicator_mul`).
-/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace TauCeti

/-- **Hölder's inequality for disjoint pieces.** For `1 ≤ r`, the `Lʳ` seminorms of the restrictions
of `g` to the members of a finite family of `N` pairwise disjoint measurable sets add up to at most
`N^{1 - 1/r} ‖g‖_r`. -/
theorem sum_eLpNorm_indicator_le {α ι F : Type*} [MeasurableSpace α] [TopologicalSpace F]
    [ESeminormedAddMonoid F]
    {μ : Measure α} {r : ℝ≥0∞} (hr : 1 ≤ r) (s : Finset ι) {J : ι → Set α}
    (hJ : ∀ i ∈ s, MeasurableSet (J i)) (hd : (s : Set ι).PairwiseDisjoint J) (g : α → F) :
    ∑ i ∈ s, eLpNorm ((J i).indicator g) r μ ≤
      (s.card : ℝ≥0∞) ^ (1 - r.toReal⁻¹) * eLpNorm g r μ := by
  rcases eq_or_ne r ∞ with rfl | hr_top
  · simp only [ENNReal.toReal_top, inv_zero, sub_zero, ENNReal.rpow_one]
    calc ∑ i ∈ s, eLpNorm ((J i).indicator g) ∞ μ ≤ ∑ _i ∈ s, eLpNorm g ∞ μ :=
          Finset.sum_le_sum fun i hi => eLpNorm_indicator_le g (hJ i hi).nullMeasurableSet
      _ = _ := by simp
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  by_cases hg : eLpNorm g r μ = ∞
  · rw [hg, ENNReal.mul_top (by simp [hs.ne_empty])]
    exact le_top
  have hgm := aestronglyMeasurable_of_eLpNorm_ne_top hg
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  set r₀ := r.toReal
  have hr₀ : 1 ≤ r₀ := by
    simpa using ENNReal.toReal_mono hr_top hr
  have hr₀0 : 0 < r₀ := zero_lt_one.trans_le hr₀
  have hnorm (K : Set α) (hK : MeasurableSet K) :
      eLpNorm (K.indicator g) r μ = (∫⁻ x in K, ‖g x‖ₑ ^ r₀ ∂μ) ^ (1 / r₀) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hK.nullMeasurableSet,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr_top hgm.restrict]
  have hg_eq : eLpNorm g r μ = (∫⁻ x, ‖g x‖ₑ ^ r₀ ∂μ) ^ (1 / r₀) :=
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr_top hgm
  rw [Finset.sum_congr rfl fun i hi => hnorm _ (hJ i hi), hg_eq]
  set x : ι → ℝ≥0∞ := fun i => (∫⁻ y in J i, ‖g y‖ₑ ^ r₀ ∂μ) ^ (1 / r₀)
  -- The `r₀`-th power of the sum is controlled by the sum of the `r₀`-th powers.
  have hpow : (∑ i ∈ s, x i) ^ r₀ ≤ (s.card : ℝ≥0∞) ^ (r₀ - 1) * ∫⁻ y, ‖g y‖ₑ ^ r₀ ∂μ := by
    refine (ENNReal.rpow_sum_le_const_mul_sum_rpow s x hr₀).trans ?_
    gcongr
    calc ∑ i ∈ s, x i ^ r₀ = ∑ i ∈ s, ∫⁻ y in J i, ‖g y‖ₑ ^ r₀ ∂μ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hr₀0.ne', ENNReal.rpow_one]
      _ = ∫⁻ y in ⋃ i ∈ s, J i, ‖g y‖ₑ ^ r₀ ∂μ :=
          (lintegral_biUnion_finset hd hJ _).symm
      _ ≤ _ := setLIntegral_le_lintegral _ _
  calc ∑ i ∈ s, x i = ((∑ i ∈ s, x i) ^ r₀) ^ (1 / r₀) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hr₀0.ne', ENNReal.rpow_one]
    _ ≤ ((s.card : ℝ≥0∞) ^ (r₀ - 1) * ∫⁻ y, ‖g y‖ₑ ^ r₀ ∂μ) ^ (1 / r₀) := by gcongr
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul]
        congr 2
        field_simp

/-- **Superadditivity of powers of the `Lᵖ` seminorm over disjoint pieces.** For `p ≠ 0, ∞` and
`p ≤ r`, the `r`-th powers of the `Lᵖ` seminorms of the restrictions of `g` to the members of a
family of pairwise almost disjoint null-measurable sets add up to at most `‖g‖_p ^ r`. -/
theorem tsum_eLpNorm_indicator_rpow_le {α ι F : Type*} [MeasurableSpace α] [TopologicalSpace F]
    [ESeminormedAddMonoid F] {μ : Measure α} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) {r : ℝ}
    (hpr : p.toReal ≤ r) {J : ι → Set α} (hJ : ∀ i, NullMeasurableSet (J i) μ)
    (hd : Pairwise (Function.onFun (AEDisjoint μ) J)) (g : α → F) :
    ∑' i, eLpNorm ((J i).indicator g) p μ ^ r ≤ eLpNorm g p μ ^ r := by
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  by_cases hg : AEStronglyMeasurable g μ
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hg, ENNReal.top_rpow_of_pos (hp'.trans_le hpr)]
    exact le_top
  have hrp : 1 ≤ r / p.toReal := (one_le_div hp').2 hpr
  -- The `r`-th power of an `Lᵖ` seminorm is the power `r / p` of an integral.
  have hpow {f : α → F} (hf : AEStronglyMeasurable f μ) :
      eLpNorm f p μ ^ r = (∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ) ^ (r / p.toReal) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hf, ← ENNReal.rpow_mul, one_div_mul_eq_div]
  have hpiece (i : ι) : eLpNorm ((J i).indicator g) p μ ^ r =
      (∫⁻ x in J i, ‖g x‖ₑ ^ p.toReal ∂μ) ^ (r / p.toReal) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (hJ i),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hg.restrict, ← ENNReal.rpow_mul,
      one_div_mul_eq_div]
  simp only [hpiece, hpow hg]
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  refine (ENNReal.sum_rpow_le_rpow_sum _ _ hrp).trans (ENNReal.rpow_le_rpow ?_ (by positivity))
  rw [← lintegral_biUnion_finset₀ (fun i _ j _ hij ↦ hd hij) fun i _ ↦ hJ i]
  exact setLIntegral_le_lintegral _ _

/-- A function in `Lᵖ(t ∩ s)`, extended by zero off the measurable set `s`, lies in `Lᵖ(t)`. -/
theorem memLp_indicator_of_memLp_restrict_inter {α ε : Type*} [MeasurableSpace α]
    [TopologicalSpace ε] [ESeminormedAddMonoid ε] {μ : Measure α} {p : ℝ≥0∞} {s t : Set α}
    {f : α → ε} (hs : MeasurableSet s) (hf : MemLp f p (μ.restrict (t ∩ s))) :
    MemLp (s.indicator f) p (μ.restrict t) := by
  rwa [memLp_indicator_iff_restrict hs.nullMeasurableSet, Measure.restrict_restrict hs,
    Set.inter_comm]

/-- The `Lᵖ(t)` seminorm of `f` extended by zero off the measurable set `s` is the `Lᵖ(s ∩ t)`
seminorm of `f`. -/
theorem eLpNorm_indicator_restrict_eq_eLpNorm_restrict_inter {α ε : Type*} [MeasurableSpace α]
    [TopologicalSpace ε] [ESeminormedAddMonoid ε] {μ : Measure α} {s : Set α}
    (hs : MeasurableSet s) (t : Set α) (f : α → ε) (p : ℝ≥0∞) :
    eLpNorm (s.indicator f) p (μ.restrict t) = eLpNorm f p (μ.restrict (s ∩ t)) := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet, Measure.restrict_restrict hs]

/-- A function vanishing off `s` has the same `Lᵖ` seminorm as its indicator of `s`. -/
theorem eLpNorm_eq_eLpNorm_indicator_of_forall_notMem {α ε : Type*} [MeasurableSpace α]
    [TopologicalSpace ε] [Zero ε] [ENorm ε] {μ : Measure α} {f : α → ε} {s : Set α}
    (h : ∀ x ∉ s, f x = 0) (p : ℝ≥0∞) : eLpNorm f p μ = eLpNorm (s.indicator f) p μ := by
  rw [Set.indicator_eq_self.2 (Function.support_subset_iff'.2 h)]

/-- For `1 ≤ p` and a measure concentrated on `U`, the `Lᵖ` seminorm of `f` is at most the sum of
those of its parts on `s` and on the rest `sᶜ ∩ U` of `U`. -/
theorem eLpNorm_le_indicator_add_indicator_compl_inter {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {p : ℝ≥0∞} (hp : 1 ≤ p) (f : α → E) (s : Set α)
    {U : Set α} (hU : ∀ᵐ x ∂μ, x ∈ U) :
    eLpNorm f p μ ≤ eLpNorm (s.indicator f) p μ + eLpNorm ((sᶜ ∩ U).indicator f) p μ := by
  have hae : f =ᵐ[μ] s.indicator f + (sᶜ ∩ U).indicator f := by
    filter_upwards [hU] with x hx
    by_cases hxs : x ∈ s
    · rw [Pi.add_apply, Set.indicator_of_mem hxs,
        Set.indicator_of_notMem fun h : x ∈ sᶜ ∩ U ↦ h.1 hxs, add_zero]
    · rw [Pi.add_apply, Set.indicator_of_notMem hxs,
        Set.indicator_of_mem (⟨hxs, hx⟩ : x ∈ sᶜ ∩ U), zero_add]
  rw [eLpNorm_congr_ae hae]
  exact eLpNorm_add_le hp

/-- **A lower bound on a set bounds the `Lᵖ` seminorm from below.** If `K ≤ ‖f x‖ₑ` for almost
every `x` in a measurable set `s` with `μ s ≠ 0`, then `K μ(s)^{1/p} ≤ ‖f‖_p` for every `p ≠ 0`,
including `p = ∞`, where the factor `μ(s)^{1/p}` is `1`. -/
theorem mul_rpow_le_eLpNorm_of_ae_le {α ε : Type*} [MeasurableSpace α] [TopologicalSpace ε]
    [ENorm ε] {μ : Measure α} {p : ℝ≥0∞} (hp : p ≠ 0) {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ 0) {K : ℝ≥0∞} {f : α → ε} (hf : ∀ᵐ x ∂μ, x ∈ s → K ≤ ‖f x‖ₑ) :
    K * μ s ^ (1 / p.toReal) ≤ eLpNorm f p μ := by
  calc K * μ s ^ (1 / p.toReal) = eLpNorm (s.indicator fun _ ↦ K) p μ := by
        rw [eLpNorm_indicator_const' hs.nullMeasurableSet hμs hp, eNorm_eq_self]
    _ ≤ eLpNorm f p μ := by
        refine eLpNorm_mono_eNorm_ae (aestronglyMeasurable_const.indicator hs) ?_
        filter_upwards [hf] with x hx
        by_cases hxs : x ∈ s
        · simpa [Set.indicator_of_mem hxs] using hx hxs
        · simp [Set.indicator_of_notMem hxs]

/-- If `w` vanishes outside a measurable set `C` and is `ε`-close to `g` on `C`, then the `Lᵖ`
error `‖w - g‖_p` is at most the norm `ε μ(C)^{1/p}` of the uniform error on `C` plus the `Lᵖ`
seminorm of `g` outside `C`. -/
theorem eLpNorm_sub_le_of_forall_mem {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ℝ≥0∞} {w g : α → E} {C : Set α} (hC : MeasurableSet C)
    (hw : AEStronglyMeasurable w μ) (hg : AEStronglyMeasurable g μ) (hp : 1 ≤ p) {ε : NNReal}
    (hclose : ∀ x ∈ C, ‖w x - g x‖ ≤ ε) (hoff : ∀ x ∉ C, w x = 0) :
    eLpNorm (w - g) p μ ≤ ε * μ C ^ (1 / p.toReal) + eLpNorm (Cᶜ.indicator g) p μ := by
  have hdec : w - g = C.indicator (w - g) - Cᶜ.indicator g := by
    ext x
    by_cases hx : x ∈ C
    · simp [hx]
    · simp [hx, hoff x hx]
  have hunif :
      eLpNorm (C.indicator (w - g)) p μ ≤ eLpNorm (C.indicator fun _ ↦ (ε : ℝ)) p μ := by
    refine eLpNorm_mono_eNorm ((hw.sub hg).indicator hC) fun x ↦ ?_
    by_cases hx : x ∈ C
    · simpa [hx, ← NNReal.coe_le_coe] using hclose x hx
    · simp [hx]
  rw [hdec]
  refine (eLpNorm_sub_le hp).trans (add_le_add_left (hunif.trans ?_) _)
  simpa using eLpNorm_indicator_const_le (ε : ℝ) p hC.nullMeasurableSet

/-- **Exhaustion.** If the restrictions of `f` to measurable sets `A k` have `Lᵖ` seminorm at
most `M`, and almost every point where `f` does not vanish lies in `A k` for all large `k`, then
`‖f‖_p ≤ M`. -/
theorem eLpNorm_le_of_forall_eLpNorm_indicator_le {α E : Type*} [MeasurableSpace α]
    [SeminormedAddGroup E] {μ : Measure α} {p : ℝ≥0∞} {f : α → E}
    (hf : AEStronglyMeasurable f μ) {A : ℕ → Set α} (hA : ∀ k, MeasurableSet (A k)) {M : ℝ≥0∞}
    (hM : ∀ k, eLpNorm ((A k).indicator f) p μ ≤ M)
    (hmem : ∀ᵐ x ∂μ, f x ≠ 0 → ∀ᶠ k in atTop, x ∈ A k) : eLpNorm f p μ ≤ M := by
  refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (f := fun k ↦ (A k).indicator f)
    (Eventually.of_forall hM) (fun k ↦ hf.indicator (hA k)) hf ?_
  filter_upwards [hmem] with x hx
  refine tendsto_const_nhds.congr' ?_
  by_cases h0 : f x = 0
  · exact Eventually.of_forall fun k ↦
      ((Set.indicator_apply_eq_self (s := A k) (f := f)).2 fun _ ↦ h0).symm
  · filter_upwards [hx h0] with k hk
    rw [Set.indicator_of_mem hk]

/-- **Hölder's inequality on a subset.** For conjugate exponents `p` and `p'` and sets `S ⊆ T`,
`∫_S u f ≤ ‖u 1_T‖_{p'} ‖f 1_S‖_p`. Neither `u`, `f` nor `S` needs to be measurable. -/
theorem setLIntegral_mul_le_eLpNorm_indicator_mul {α : Type*}
    [MeasurableSpace α] {μ : Measure α} (u f : α → ℝ≥0∞) {p p' : ℝ≥0∞} [p.HolderConjugate p']
    {S T : Set α} (hST : S ⊆ T) :
    ∫⁻ t in S, u t * f t ∂μ ≤ eLpNorm (T.indicator u) p' μ * eLpNorm (S.indicator f) p μ := by
  have : p'.HolderTriple p 1 := ENNReal.HolderTriple.symm
  -- A set `M` containing the points of `S` where `u f ≠ 0`, with the bound for the integral
  -- over `M`.
  obtain ⟨M, hSM, hle⟩ : ∃ M, S ∩ Function.support (fun t ↦ u t * f t) ⊆ M ∧
      ∫⁻ t in M, u t * f t ∂μ ≤ eLpNorm (T.indicator u) p' μ * eLpNorm (S.indicator f) p μ := by
    by_cases hm : AEStronglyMeasurable (S.indicator f) μ
    · -- `M` is where a measurable version `g` of `1_S f` is nonzero, together with the null set
      -- `N` where they differ.
      set g := hm.aemeasurable.mk _
      have hg : MeasurableSet (Function.support g) :=
        measurableSet_support hm.aemeasurable.measurable_mk
      set N := {x | S.indicator f x ≠ g x}
      have hN : μ N = 0 := hm.aemeasurable.ae_eq_mk
      refine ⟨Function.support g ∪ N, fun x ⟨hxS, hx⟩ ↦ ?_, ?_⟩
      · refine or_iff_not_imp_right.2 fun hxN h0 ↦ right_ne_zero_of_mul hx ?_
        rw [← Set.indicator_of_mem hxS f, not_not.1 hxN, h0]
      calc ∫⁻ t in Function.support g ∪ N, u t * f t ∂μ
          ≤ ∫⁻ t in Function.support g, u t * f t ∂μ + ∫⁻ t in N, u t * f t ∂μ :=
            lintegral_union_le _ _ _
        _ = ∫⁻ t, (Function.support g).indicator (fun t ↦ u t * f t) t ∂μ := by
            rw [setLIntegral_measure_zero _ _ hN, add_zero, lintegral_indicator hg]
        _ ≤ ∫⁻ t, (T.indicator u * S.indicator f) t ∂μ := by
            refine lintegral_mono_ae ((measure_eq_zero_iff_ae_notMem.1 hN).mono fun x hxN ↦ ?_)
            by_cases hx : x ∈ Function.support g
            · have hxS : x ∈ S := by
                by_contra hxS
                exact hx (by rw [← not_not.1 hxN, Set.indicator_of_notMem hxS])
              simp [Set.indicator_of_mem hx, Set.indicator_of_mem hxS,
                Set.indicator_of_mem (hST hxS)]
            · simp [Set.indicator_of_notMem hx]
        _ ≤ eLpNorm (T.indicator u * S.indicator f) 1 μ := by
            simpa only [eNorm_eq_self] using
              lintegral_eNorm_le_eLpNorm_one (μ := μ) (f := T.indicator u * S.indicator f)
        _ ≤ eLpNorm (T.indicator u) p' μ * eLpNorm (S.indicator f) p μ :=
            eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal_of_pos one_pos
    -- Otherwise `‖f 1_S‖_p = ∞`, and the bound is trivial unless `u 1_T = 0` almost everywhere.
    rw [eLpNorm_of_not_aestronglyMeasurable hm]
    by_cases hu : eLpNorm (T.indicator u) p' μ = 0
    · refine ⟨{x | T.indicator u x ≠ 0}, fun x ⟨hxS, hx⟩ ↦ ?_, ?_⟩
      · exact (Set.indicator_of_mem (hST hxS) u).trans_ne (left_ne_zero_of_mul hx)
      have hu0 : μ {x | T.indicator u x ≠ 0} = 0 :=
        ae_iff.1 ((eLpNorm_eq_zero_iff (ENNReal.HolderConjugate.ne_zero p' p)).1 hu)
      rw [setLIntegral_measure_zero _ _ hu0]
      exact zero_le
    · exact ⟨Set.univ, Set.subset_univ _, by rw [ENNReal.mul_top hu]; exact le_top⟩
  exact (setLIntegral_le_of_inter_support_subset hSM).trans hle

end TauCeti

/-- **Subadditivity of `eLpNorm` over the indicators of a finite cover.** For `1 ≤ p`, if almost
every point lies in one of finitely many null-measurable sets `t i`, the `Lᵖ` seminorm of `f` is at
most the sum of the `Lᵖ` seminorms of the indicators `(t i).indicator f`. -/
theorem MeasureTheory.eLpNorm_le_sum_eLpNorm_indicator_of_ae_mem_iUnion {α ε ι : Type*}
    {m : MeasurableSpace α} [TopologicalSpace ε] [ESeminormedAddMonoid ε]
    [TopologicalSpace.PseudoMetrizableSpace ε] {p : ℝ≥0∞} {μ : Measure α} [Fintype ι] (f : α → ε)
    (hp : 1 ≤ p) {t : ι → Set α} (ht : ∀ i, NullMeasurableSet (t i) μ)
    (h : ∀ᵐ x ∂μ, x ∈ ⋃ i, t i) :
    eLpNorm f p μ ≤ ∑ i, eLpNorm ((t i).indicator f) p μ := by
  calc eLpNorm f p μ = eLpNorm f p (μ.restrict (⋃ i, t i)) := by
        rw [Measure.restrict_eq_self_of_ae_mem h]
    _ ≤ ∑ i, eLpNorm f p (μ.restrict (t i)) :=
        eLpNorm_restrict_le_sum_of_subset_iUnion f hp subset_rfl
    _ = ∑ i, eLpNorm ((t i).indicator f) p μ := by
        simp only [eLpNorm_indicator_eq_eLpNorm_restrict (ht _)]

/-- If `μ` is σ-finite on a sub-σ-algebra `m`, a function in `Lᵖ`, `p < ∞`, has arbitrarily small
`Lᵖ` seminorm off some `m`-measurable set of finite measure.

This is the `m`-measurable form of Mathlib's
`MeasureTheory.MemLp.exists_eLpNorm_indicator_compl_lt`, and its proof is adapted from that one. -/
theorem MeasureTheory.MemLp.exists_eLpNorm_indicator_compl_lt_of_sigmaFinite_trim {α E : Type*}
    {m m0 : MeasurableSpace α} [TopologicalSpace E] [ESeminormedAddMonoid E] {μ : Measure α}
    (hm : m ≤ m0) [SigmaFinite (μ.trim hm)] {p : ℝ≥0∞} (hp_top : p ≠ ∞) {f : α → E}
    (hf : MemLp f p μ)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ s, MeasurableSet[m] s ∧ μ s < ∞ ∧ eLpNorm (sᶜ.indicator f) p μ < ε := by
  rcases eq_or_ne p 0 with rfl | hp₀
  · exact ⟨∅, @MeasurableSet.empty _ m, by simp,
      by simpa [hf.aestronglyMeasurable] using pos_iff_ne_zero.2 hε⟩
  obtain ⟨s, hsm, hs, hsε⟩ := exists_setLIntegral_compl_lt_of_sigmaFinite_trim hm
    ((eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp₀ hp_top hf.aestronglyMeasurable).1
      hf.eLpNorm_lt_top).ne
    (ε := ε ^ p.toReal) (by simp [hε])
  refine ⟨s, hsm, hs, ?_⟩
  rwa [eLpNorm_indicator_eq_eLpNorm_restrict (hm _ hsm).compl.nullMeasurableSet,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp_top hf.aestronglyMeasurable.restrict, one_div,
    ENNReal.rpow_inv_lt_iff (ENNReal.toReal_pos hp₀ hp_top)]

/-- If `μ` is σ-finite on a sub-σ-algebra `m`, finitely many functions in `Lᵖ`, `p < ∞`, have
arbitrarily small `Lᵖ` seminorms off one common `m`-measurable set of finite measure. -/
theorem MeasureTheory.exists_forall_eLpNorm_indicator_compl_lt_of_sigmaFinite_trim
    {α ι E : Type*} {m m0 : MeasurableSpace α} [TopologicalSpace E] [ESeminormedAddMonoid E]
    {μ : Measure α}
    (hm : m ≤ m0) [SigmaFinite (μ.trim hm)] {p : ℝ≥0∞} (hp_top : p ≠ ∞) (I : Finset ι)
    {f : ι → α → E} (hf : ∀ i ∈ I, MemLp (f i) p μ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ s, MeasurableSet[m] s ∧ μ s < ∞ ∧ ∀ i ∈ I, eLpNorm (sᶜ.indicator (f i)) p μ < ε := by
  choose! t ht hμt htε using fun i hi ↦
    (hf i hi).exists_eLpNorm_indicator_compl_lt_of_sigmaFinite_trim hm hp_top hε
  have hS : MeasurableSet[m] (⋃ i ∈ I, t i) := Finset.measurableSet_biUnion I ht
  refine ⟨⋃ i ∈ I, t i, hS, (measure_biUnion_finset_le I t).trans_lt (ENNReal.sum_lt_top.2 hμt),
    fun i hi ↦ ?_⟩
  -- The part of `f i` on the complement of the union is a piece of its part on `(t i)ᶜ`.
  have hsub : (⋃ i ∈ I, t i)ᶜ ⊆ (t i)ᶜ := Set.compl_subset_compl.2 (Set.subset_biUnion_of_mem hi)
  rw [← Set.inter_eq_left.2 hsub, ← Set.indicator_indicator]
  exact (eLpNorm_indicator_le _ (hm _ hS).compl.nullMeasurableSet).trans_lt (htε i hi)

/-- **Error of a multiplied function.** For `1 ≤ p`, the error of approximating `v • a` by
`1_s ψ • b` is at most the `Lᵖ` seminorm of `v • a` on `sᶜ`, extended by zero on `s`, plus the
multiplier error `ψ • a - v • a`, plus `‖1_s ψ‖_∞` times the `Lᵖ` seminorm of `a - b` on `s`. -/
theorem TauCeti.eLpNorm_smul_sub_indicator_smul_le {α 𝕜 E : Type*} [MeasurableSpace α]
    [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] {μ : Measure α}
    {s : Set α} (hs : NullMeasurableSet s μ) {p : ℝ≥0∞} (hp : 1 ≤ p) {v ψ : α → 𝕜} {a b : α → E}
    (hψ : AEStronglyMeasurable ψ μ) :
    eLpNorm (v • a - s.indicator ψ • b) p μ ≤ eLpNorm (sᶜ.indicator (v • a)) p μ +
      eLpNorm (ψ • a - v • a) p μ +
        eLpNorm (s.indicator ψ) ∞ μ * eLpNorm (a - b) p (μ.restrict s) := by
  have hψb : s.indicator ψ • b = s.indicator (ψ • b) := (s.indicator_smul_left ψ b).symm
  have hsplit : v • a - s.indicator ψ • b =
      sᶜ.indicator (v • a) - s.indicator (ψ • a - v • a) + s.indicator (ψ • (a - b)) := by
    rw [hψb, smul_sub]
    conv_lhs => rw [← s.indicator_compl_add_self (v • a)]
    rw [Set.indicator_sub', Set.indicator_sub']
    abel
  rw [hsplit]
  refine (eLpNorm_add_le hp).trans (add_le_add ((eLpNorm_sub_le hp).trans
    (add_le_add le_rfl (eLpNorm_indicator_le _ hs))) ?_)
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hs, eLpNorm_indicator_eq_eLpNorm_restrict hs]
  exact eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm p hψ.restrict

/-- For a null-measurable set and an exponent `p < ∞`, the indicator of the set with a constant
value is in `Lᵖ` if and only if the constant is zero or the set has finite measure. -/
theorem TauCeti.memLp_indicator_const_iff {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ℝ≥0∞} {s : Set α} (hs : NullMeasurableSet s μ) (hp : p ≠ ∞) {c : E} :
    MemLp (s.indicator fun _ ↦ c) p μ ↔ c = 0 ∨ μ s ≠ ∞ := by
  rw [memLp_indicator_iff_restrict hs, memLp_const_iff hp, Measure.restrict_apply_univ,
    lt_top_iff_ne_top]

/-- Pointwise bound on a normalised indicator: `‖(μ.real W)⁻¹ • W.indicator 1 x‖ ≤ (μ.real W)⁻¹`. -/
theorem MeasureTheory.norm_measureReal_inv_smul_indicator_one_le {α 𝕜 : Type*} [MeasurableSpace α]
    [SeminormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜] [One 𝕜] [NormOneClass 𝕜]
    {μ : Measure α} (W : Set α) (x : α) :
    ‖(μ.real W)⁻¹ • W.indicator (1 : α → 𝕜) x‖ ≤ (μ.real W)⁻¹ := by
  have hnn : 0 ≤ (μ.real W)⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
  rw [norm_smul, Real.norm_of_nonneg hnn]
  simpa only [Pi.one_apply, norm_one, mul_one] using
    mul_le_mul_of_nonneg_left (norm_indicator_le_norm_self (s := W) (1 : α → 𝕜) x) hnn

/-- Sets that agree almost everywhere have normalised indicators that agree almost everywhere:
`(μ.real s)⁻¹ • s.indicator 1 =ᵐ[μ] (μ.real t)⁻¹ • t.indicator 1` whenever `s =ᵐ[μ] t`. -/
theorem MeasureTheory.measureReal_inv_smul_indicator_one_ae_eq {α 𝕜 : Type*} [MeasurableSpace α]
    [Zero 𝕜] [One 𝕜] [SMul ℝ 𝕜] {μ : Measure α} {s t : Set α} (h : s =ᵐ[μ] t) :
    (μ.real s)⁻¹ • s.indicator (1 : α → 𝕜) =ᵐ[μ]
      (μ.real t)⁻¹ • t.indicator (1 : α → 𝕜) := by
  rw [show μ.real s = μ.real t by simp [measureReal_def, measure_congr h]]
  exact (indicator_ae_eq_of_ae_eq_set h).const_smul _

/-- The `L^q` seminorm of the normalised indicator `(μ.real W)⁻¹ • W.indicator 1` of a
null-measurable set `W` of positive measure is `(μ W)⁻¹ * μ W ^ (1 / q.toReal)` for every
`q ≠ 0` (including `q = ∞`, where the second factor is `1`, and `μ W = ∞`, where both sides are
`0`). -/
theorem MeasureTheory.eLpNorm_measureReal_inv_smul_indicator_one {α 𝕜 : Type*} [MeasurableSpace α]
    [SeminormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜] [One 𝕜] [NormOneClass 𝕜]
    {μ : Measure α} {W : Set α} (hW : NullMeasurableSet W μ) (hW₀ : μ W ≠ 0)
    {q : ℝ≥0∞} (hq : q ≠ 0) :
    eLpNorm ((μ.real W)⁻¹ • W.indicator (1 : α → 𝕜)) q μ = (μ W)⁻¹ * μ W ^ (1 / q.toReal) := by
  by_cases hW₁ : μ W = ∞
  · simp [measureReal_def, hW₁]
  rw [measureReal_def, eLpNorm_inv_smul_of_pos (ENNReal.toReal_pos hW₀ hW₁),
    ENNReal.ofReal_toReal hW₁, ENNReal.div_eq_inv_mul, Pi.one_def,
    eLpNorm_indicator_const' hW hW₀ hq, eNorm_one, one_mul]

/-- Following the branch `h y` selected by an almost everywhere measurable finite index `Y`
preserves membership in `Lᵖ`. -/
theorem MeasureTheory.memLp_eval_of_finite {Ω β E : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [Finite β] [MeasurableSingletonClass β] [TopologicalSpace E] [ESeminormedAddCommMonoid E]
    [ContinuousAdd E] {μ : Measure Ω} {p : ℝ≥0∞} {Y : Ω → β} (hY : AEMeasurable Y μ)
    {h : β → Ω → E}
    (hh : ∀ y, MemLp (h y) p μ) : MemLp (fun ω ↦ h (Y ω) ω) p μ := by
  classical
  have := Fintype.ofFinite β
  have hsum := memLp_finsetSum Finset.univ fun y _ ↦
    (hh y).indicator (hY.nullMeasurableSet_preimage (measurableSet_singleton y))
  refine hsum.ae_eq (.of_forall fun ω ↦ ?_)
  simp [Set.indicator_apply]
