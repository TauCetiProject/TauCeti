/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.ContinuousOn.JointLimit

/-!
# Interval integrals of jointly converging families

Let `G i : ℝ → E` be functions continuous on `[a, b]`, and suppose that `G i t` tends to `g t₀`
jointly as `i` tends along a filter `l` and `t` tends to `t₀` within `[a, b]`, for every
`t₀ ∈ [a, b]`. Then the limit `g` is continuous on `[a, b]`
(`TauCeti.continuousOn_of_tendsto_prod`), `G i` converges to `g` uniformly on the compact
interval, and the integrals of `G i` over `a..b` tend to that of `g`
(`TauCeti.tendsto_intervalIntegral_of_tendsto_prod`). In particular, for curves `γ i` converging
jointly to `x` in a topological space and a jointly continuous `H`, the integrals of
`H t (γ i t)` tend to that of `H t (x t)`
(`TauCeti.tendsto_intervalIntegral_comp_of_tendsto_prod`). Likewise, for continuous functions
`G i` of two variables converging jointly on the rectangle `[a, b] × [c, d]`, the iterated integrals
`∫ s in a..b, ∫ t in c..d, G i (s, t)` converge
(`TauCeti.tendsto_intervalIntegral_intervalIntegral_of_tendsto_prod`), as used for the rectangle
integrals of cylinders.

The interval may also vary, for a measure without atoms. Let `f` be continuous on a compact set
`K ⊆ ℝ × X`, and let `γ i` be continuous curves on `[a i, b i]` with graphs in `K`, where `a i → α`
and `b i → β`. If `γ i` converges pointwise on `(α, β)` to a curve `x` whose graph over `(α, β)`
lies in `K`, then the integrals of `f (t, γ i t)` over `a i..b i` tend to that of `f (t, x t)` over
`α..β` (`TauCeti.tendsto_intervalIntegral_comp_of_tendsto_endpoints`). For functions `G i`
measurable between `a i` and `b i`, with a common bound there, almost everywhere convergence on the
limit interval is enough (`TauCeti.tendsto_intervalIntegral_of_norm_le_const`).

Over a compact space `X`, the integral of `F t (γ t)` for a jointly continuous `F` depends
uniformly continuously on the curve `γ`: the integrals along two continuous curves that are close
after an injective continuous map `e : X → Y` into a metric space are close
(`TauCeti.exists_pos_forall_norm_intervalIntegral_comp_sub_le`).

Joint convergence along `l ×ˢ 𝓝[[[a, b]]] t₀` is how the loops `t ↦ u (s, t)` of a cylinder
converge to a loop as `s → ±∞` when the target carries no uniform structure, such as a manifold or
its tangent bundle. Composing with a continuous function gives joint convergence of the values,
to which this applies.
-/

public section

open Filter Set MeasureTheory
open scoped Topology Interval

namespace TauCeti

/-- **Integrals of a jointly converging family.** Let the functions `G i` be eventually continuous
on `[a, b]`. If `G i t` tends to `g t₀` as `i` tends along `l` and `t` tends to `t₀` within
`[a, b]`, for every `t₀ ∈ [a, b]`, then `∫ t in a..b, G i t ∂μ` tends to `∫ t in a..b, g t ∂μ`. -/
theorem tendsto_intervalIntegral_of_tendsto_prod {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] {l : Filter ι}
    [l.IsCountablyGenerated] {G : ι → ℝ → E} {g : ℝ → E} {a b : ℝ}
    (hG : ∀ᶠ i in l, ContinuousOn (G i) [[a, b]])
    (hlim : ∀ t ∈ [[a, b]],
      Tendsto (fun p : ι × ℝ ↦ G p.1 p.2) (l ×ˢ 𝓝[[[a, b]]] t) (𝓝 (g t))) :
    Tendsto (fun i ↦ ∫ t in a..b, G i t ∂μ) l (𝓝 (∫ t in a..b, g t ∂μ)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hg : ContinuousOn g [[a, b]] := continuousOn_of_tendsto_prod hlim
  refine TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn hG ?_
  -- Joint convergence at every point of the compact interval is uniform convergence on it.
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_uIcc,
    tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro t ht
  have hsnd : Tendsto (fun p : ι × ℝ ↦ p.2) (l ×ˢ 𝓝[[[a, b]]] t) (𝓝[[[a, b]]] t) := tendsto_snd
  exact (((hg t ht).tendsto.comp hsnd).prodMk_nhds (hlim t ht)).mono_right
    (nhds_le_uniformity _)

/-- **Integrals along jointly converging curves.** Let `H : ℝ → X → E` be jointly continuous and
let the curves `γ i` be eventually continuous on `[a, b]`. If `γ i t` tends to `x t₀` as `i` tends
along `l` and `t` tends to `t₀` within `[a, b]`, for every `t₀ ∈ [a, b]`, then
`∫ t in a..b, H t (γ i t) ∂μ` tends to `∫ t in a..b, H t (x t) ∂μ`. -/
theorem tendsto_intervalIntegral_comp_of_tendsto_prod {ι X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    {l : Filter ι} [l.IsCountablyGenerated] {H : ℝ → X → E} (hH : Continuous (Function.uncurry H))
    {γ : ι → ℝ → X} {x : ℝ → X} {a b : ℝ} (hγ : ∀ᶠ i in l, ContinuousOn (γ i) [[a, b]])
    (hlim : ∀ t ∈ [[a, b]],
      Tendsto (fun p : ι × ℝ ↦ γ p.1 p.2) (l ×ˢ 𝓝[[[a, b]]] t) (𝓝 (x t))) :
    Tendsto (fun i ↦ ∫ t in a..b, H t (γ i t) ∂μ) l (𝓝 (∫ t in a..b, H t (x t) ∂μ)) :=
  tendsto_intervalIntegral_of_tendsto_prod
    (hγ.mono fun _ hi ↦ hH.comp_continuousOn (continuousOn_id.prodMk hi)) fun t ht ↦
      (hH.tendsto (t, x t)).comp ((tendsto_snd.mono_right nhdsWithin_le_nhds).prodMk_nhds
        (hlim t ht))

/-- **Iterated integrals of a jointly converging family.** Let the functions `G i` of two
variables be eventually continuous. If `G i z` tends to `g z₀` as `i` tends along `l` and `z`
tends to `z₀` within the rectangle `[a, b] × [c, d]`, for every `z₀` in the rectangle, then the
iterated integrals `∫ s in a..b, ∫ t in c..d, G i (s, t)` tend to that of `g`. -/
theorem tendsto_intervalIntegral_intervalIntegral_of_tendsto_prod {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} [l.IsCountablyGenerated]
    {G : ι → ℝ × ℝ → E} {g : ℝ × ℝ → E} {a b c d : ℝ} (hG : ∀ᶠ i in l, Continuous (G i))
    (hlim : ∀ z ∈ [[a, b]] ×ˢ [[c, d]], Tendsto (fun p : ι × (ℝ × ℝ) ↦ G p.1 p.2)
      (l ×ˢ 𝓝[[[a, b]] ×ˢ [[c, d]]] z) (𝓝 (g z))) :
    Tendsto (fun i ↦ ∫ s in a..b, ∫ t in c..d, G i (s, t)) l
      (𝓝 (∫ s in a..b, ∫ t in c..d, g (s, t))) := by
  refine tendsto_intervalIntegral_of_tendsto_prod (hG.mono fun i hi ↦
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun s t ↦ G i (s, t)) hi c d).continuousOn) fun s hs ↦ ?_
  -- The inner integrals converge jointly in the index and the outer variable.
  refine tendsto_intervalIntegral_of_tendsto_prod (l := l ×ˢ 𝓝[[[a, b]]] s)
    (G := fun q t ↦ G q.1 (q.2, t)) (g := fun t ↦ g (s, t))
    (mem_of_superset (prod_mem_prod hG univ_mem) fun q hq ↦
      (hq.1.comp (continuous_const.prodMk continuous_id)).continuousOn) fun t ht ↦ ?_
  have hmap : Tendsto (fun q : (ι × ℝ) × ℝ ↦ (q.1.1, (q.1.2, q.2)))
      ((l ×ˢ 𝓝[[[a, b]]] s) ×ˢ 𝓝[[[c, d]]] t) (l ×ˢ 𝓝[[[a, b]] ×ˢ [[c, d]]] (s, t)) := by
    rw [nhdsWithin_prod_eq, ← Filter.prod_assoc]
    exact tendsto_map
  exact (hlim (s, t) ⟨hs, ht⟩).comp hmap

/-- **Integrals along convergent curves over intervals with convergent ends.** Let `μ` be a locally
finite measure without atoms, and `f` continuous on the compact set `K ⊆ ℝ × X`. Let `a i → α` and
`b i → β`, and suppose that eventually `a i ≤ b i`, the curve `γ i` is continuous on `[a i, b i]`,
and its graph over `[a i, b i]` lies in `K`. If `γ i t` tends to `x t` for every `t ∈ (α, β)`, and
the graph of `x` over `(α, β)` lies in `K`, then `∫ t in a i..b i, f (t, γ i t) ∂μ` tends to
`∫ t in α..β, f (t, x t) ∂μ`. -/
theorem tendsto_intervalIntegral_comp_of_tendsto_endpoints {ι X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    [NullSingletonClass μ] {l : Filter ι} [l.IsCountablyGenerated] {K : Set (ℝ × X)}
    (hK : IsCompact K) {f : ℝ × X → E} (hf : ContinuousOn f K) {a b : ι → ℝ} {α β : ℝ}
    (ha : Tendsto a l (𝓝 α)) (hb : Tendsto b l (𝓝 β)) (hab : ∀ᶠ i in l, a i ≤ b i)
    {γ : ι → ℝ → X} {x : ℝ → X} (hγ : ∀ᶠ i in l, ContinuousOn (γ i) (Icc (a i) (b i)))
    (hγK : ∀ᶠ i in l, ∀ t ∈ Icc (a i) (b i), (t, γ i t) ∈ K)
    (hxK : ∀ t ∈ Ioo α β, (t, x t) ∈ K)
    (hγx : ∀ t ∈ Ioo α β, Tendsto (fun i ↦ γ i t) l (𝓝 (x t))) :
    Tendsto (fun i ↦ ∫ t in a i..b i, f (t, γ i t) ∂μ) l (𝓝 (∫ t in α..β, f (t, x t) ∂μ)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hαβ : α ≤ β := le_of_tendsto_of_tendsto ha hb hab
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  -- Write the integrals as integrals of indicator functions over the line.
  rw [intervalIntegral.integral_of_le hαβ, ← integral_indicator measurableSet_Ioc]
  have hind : ∀ᶠ i in l, ∫ t, (Ioc (a i) (b i)).indicator (fun t ↦ f (t, γ i t)) t ∂μ =
      ∫ t in a i..b i, f (t, γ i t) ∂μ := hab.mono fun i hi ↦ by
    rw [intervalIntegral.integral_of_le hi, integral_indicator measurableSet_Ioc]
  refine Tendsto.congr' hind ?_
  refine tendsto_integral_filter_of_dominated_convergence
    ((Icc (α - 1) (β + 1)).indicator fun _ ↦ |C|) ?_ ?_
    ((integrable_indicator_iff measurableSet_Icc).2
      (integrableOn_const isCompact_Icc.measure_lt_top.ne)) ?_
  · filter_upwards [hγ, hγK] with i hi hiK
    refine (aestronglyMeasurable_indicator_iff measurableSet_Ioc).2 ?_
    exact ((hf.comp (continuousOn_id.prodMk hi) hiK).mono
      Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [hγK, ha.eventually_const_lt (sub_one_lt α),
      hb.eventually_lt_const (lt_add_one β)] with i hiK hai hbi
    refine ae_of_all _ fun t ↦ ?_
    by_cases ht : t ∈ Ioc (a i) (b i)
    · have ht' : t ∈ Icc (α - 1) (β + 1) := ⟨(hai.trans ht.1).le, ht.2.trans hbi.le⟩
      rw [indicator_of_mem ht, indicator_of_mem ht']
      exact (hC _ (hiK t (Ioc_subset_Icc_self ht))).trans (le_abs_self C)
    · rw [indicator_of_notMem ht, norm_zero]
      exact indicator_nonneg (fun _ _ ↦ abs_nonneg C) t
  · filter_upwards [Measure.ae_ne μ α, Measure.ae_ne μ β] with t htα htβ
    by_cases ht : t ∈ Ioo α β
    · have hev : ∀ᶠ i in l, t ∈ Ioc (a i) (b i) :=
        ((ha.eventually_lt_const ht.1).and (hb.eventually_const_lt ht.2)).mono
          fun i hi ↦ ⟨hi.1, hi.2.le⟩
      rw [indicator_of_mem (Ioo_subset_Ioc_self ht)]
      have hlim : Tendsto (fun i ↦ (t, γ i t)) l (𝓝[K] (t, x t)) :=
        tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.prodMk_nhds (hγx t ht),
          (hev.and hγK).mono fun i hi ↦ hi.2 t (Ioc_subset_Icc_self hi.1)⟩
      exact ((hf _ (hxK t ht)).tendsto.comp hlim).congr'
        (hev.mono fun i hi ↦ (indicator_of_mem hi _).symm)
    · have ht' : t ∉ Ioc α β := fun h ↦ ht ⟨h.1, lt_of_le_of_ne h.2 htβ⟩
      rw [indicator_of_notMem ht']
      have hev : ∀ᶠ i in l, t ∉ Ioc (a i) (b i) := by
        rcases lt_or_gt_of_ne htα with h | h
        · exact (ha.eventually_const_lt h).mono fun i hi hi' ↦ hi.not_gt hi'.1
        · have hβt : β < t := lt_of_not_ge fun h' ↦ ht' ⟨h, h'⟩
          exact (hb.eventually_lt_const hβt).mono fun i hi hi' ↦ hi.not_ge hi'.2
      exact tendsto_const_nhds.congr' (hev.mono fun i hi ↦ (indicator_of_notMem hi _).symm)

/-- The case of `TauCeti.tendsto_intervalIntegral_of_norm_le_const` in which the functions `G i` are
measurable and bounded on the whole line. -/
private theorem tendsto_intervalIntegral_of_forall_norm_le_const {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    [NullSingletonClass μ] {l : Filter ι} [l.IsCountablyGenerated] {G : ι → ℝ → E} {g : ℝ → E}
    {a b : ι → ℝ} {α β C : ℝ} (hG : ∀ᶠ i in l, AEStronglyMeasurable (G i) μ)
    (hC : ∀ᶠ i in l, ∀ᵐ t ∂μ, ‖G i t‖ ≤ C) (ha : Tendsto a l (𝓝 α)) (hb : Tendsto b l (𝓝 β))
    (hlim : ∀ᵐ t ∂μ, t ∈ Ι α β → Tendsto (fun i ↦ G i t) l (𝓝 (g t))) :
    Tendsto (fun i ↦ ∫ t in a i..b i, G i t ∂μ) l (𝓝 (∫ t in α..β, g t ∂μ)) := by
  have hmain : Tendsto (fun i ↦ ∫ t in α..β, G i t ∂μ) l (𝓝 (∫ t in α..β, g t ∂μ)) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
      (hG.mono fun _ hi ↦ hi.restrict) (hC.mono fun _ hi ↦ hi.mono fun _ ht _ ↦ ht)
      intervalIntegrable_const hlim
  -- The integrals between an end and its limit tend to `0`.
  have hend {c : ι → ℝ} {γ : ℝ} (hc : Tendsto c l (𝓝 γ)) :
      Tendsto (fun i ↦ ∫ t in γ..c i, G i t ∂μ) l (𝓝 0) := by
    have hcont := (intervalIntegral.continuous_primitive (μ := μ)
      (fun _ _ ↦ intervalIntegrable_const (c := C)) γ).abs.tendsto γ
    rw [intervalIntegral.integral_same, abs_zero] at hcont
    refine squeeze_zero_norm' ?_ (hcont.comp hc)
    filter_upwards [hC] with i hi
    exact intervalIntegral.norm_integral_le_abs_of_norm_le (ae_restrict_of_ae hi)
      intervalIntegrable_const
  have hsum := (hmain.add (hend hb)).sub (hend ha)
  rw [add_zero, sub_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hG, hC] with i hi hiC
  have hint (u v : ℝ) : IntervalIntegrable (G i) μ u v :=
    (intervalIntegrable_const (c := C)).mono_fun hi.restrict
      (ae_restrict_of_ae (hiC.mono fun t ht ↦ ht.trans (le_abs_self C)))
  rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
    intervalIntegral.integral_interval_sub_left (hint _ _) (hint _ _)]

/-- **Bounded convergence over intervals with convergent ends.** Let `μ` be a locally finite measure
without atoms, and let `a i → α` and `b i → β`. Let the functions `G i` be measurable between `a i`
and `b i` and bounded in norm there by a common constant. If `G i t → g t` for almost every `t`
between `α` and `β`, then `∫ t in a i..b i, G i t ∂μ` tends to `∫ t in α..β, g t ∂μ`. -/
theorem tendsto_intervalIntegral_of_norm_le_const {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] [NullSingletonClass μ]
    {l : Filter ι} [l.IsCountablyGenerated] {G : ι → ℝ → E} {g : ℝ → E} {a b : ι → ℝ} {α β C : ℝ}
    (hG : ∀ᶠ i in l, AEStronglyMeasurable (G i) (μ.restrict (Ι (a i) (b i))))
    (hC : ∀ᶠ i in l, ∀ᵐ t ∂μ, t ∈ Ι (a i) (b i) → ‖G i t‖ ≤ C)
    (ha : Tendsto a l (𝓝 α)) (hb : Tendsto b l (𝓝 β))
    (hlim : ∀ᵐ t ∂μ, t ∈ Ι α β → Tendsto (fun i ↦ G i t) l (𝓝 (g t))) :
    Tendsto (fun i ↦ ∫ t in a i..b i, G i t ∂μ) l (𝓝 (∫ t in α..β, g t ∂μ)) := by
  -- Replace `G i` by its indicator between `a i` and `b i`, which does not change the integral.
  have hind (i : ι) : ∫ t in a i..b i, (Ι (a i) (b i)).indicator (G i) t ∂μ =
      ∫ t in a i..b i, G i t ∂μ :=
    intervalIntegral.integral_congr_ae (.of_forall fun t ht ↦ indicator_of_mem ht _)
  refine (tendsto_intervalIntegral_of_forall_norm_le_const (C := |C|)
    (hG.mono fun i hi ↦ (aestronglyMeasurable_indicator_iff measurableSet_uIoc).2 hi) ?_ ha hb
      ?_).congr hind
  · filter_upwards [hC] with i hi
    filter_upwards [hi] with t ht
    by_cases hti : t ∈ Ι (a i) (b i)
    · rw [indicator_of_mem hti]
      exact (ht hti).trans (le_abs_self C)
    · rw [indicator_of_notMem hti, norm_zero]
      exact abs_nonneg C
  · -- Almost every `t` between `α` and `β` is eventually between `a i` and `b i`.
    filter_upwards [hlim, Measure.ae_ne μ α, Measure.ae_ne μ β] with t ht htα htβ htmem
    have hev : ∀ᶠ i in l, t ∈ Ι (a i) (b i) := by
      rcases mem_uIoc.1 htmem with h | h
      · filter_upwards [ha.eventually_lt_const h.1,
          hb.eventually_const_lt (lt_of_le_of_ne h.2 htβ)] with i h1 h2
        exact mem_uIoc.2 (.inl ⟨h1, h2.le⟩)
      · filter_upwards [hb.eventually_lt_const h.1,
          ha.eventually_const_lt (lt_of_le_of_ne h.2 htα)] with i h1 h2
        exact mem_uIoc.2 (.inr ⟨h1, h2.le⟩)
    exact (ht htmem).congr' (hev.mono fun i hi ↦ (indicator_of_mem hi _).symm)

/-- **Integrals along nearby curves are uniformly close.** Let `F` be jointly continuous on
`ℝ × X` for a compact space `X`, with values in a normed space, and let `e : X → Y` be an injective
continuous map into a metric space. For every `ε > 0` there is `η > 0` such that the integrals of
`F t (γ t)` and `F t (γ' t)` over `a..b` differ by at most `ε |b - a|` in norm for any two curves
`γ`, `γ'` in `X` which are continuous on `[a, b]` and `η`-close there after `e`. -/
theorem exists_pos_forall_norm_intervalIntegral_comp_sub_le {X Y E : Type*} [TopologicalSpace X]
    [CompactSpace X] [MetricSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → X → E}
    (hF : Continuous (Function.uncurry F)) {e : X → Y} (he : Continuous e)
    (he_inj : Function.Injective e) (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ ⦃γ γ' : ℝ → X⦄, ContinuousOn γ [[a, b]] → ContinuousOn γ' [[a, b]] →
      (∀ t ∈ [[a, b]], dist (e (γ t)) (e (γ' t)) < η) →
        ‖(∫ t in a..b, F t (γ t)) - ∫ t in a..b, F t (γ' t)‖ ≤ ε * |b - a| := by
  -- Where the values of `F` at two points differ by `ε`, the points are uniformly apart.
  obtain ⟨η, hη, hK⟩ := ((isCompact_uIcc (a := a) (b := b)).prod
    (isCompact_univ (X := X × X))).inter_right (isClosed_le continuous_const
      (((hF.comp (continuous_fst.prodMk continuous_snd.fst)).sub
        (hF.comp (continuous_fst.prodMk continuous_snd.snd))).norm)) |>.exists_forall_le'
    (f := fun p : ℝ × X × X ↦ dist (e p.2.1) (e p.2.2)) (a := 0)
    ((he.comp continuous_snd.fst).dist (he.comp continuous_snd.snd)).continuousOn
    fun p hp ↦ dist_pos.2 fun h ↦ hε.not_ge (by simpa [he_inj h] using hp.2)
  refine ⟨η, hη, fun γ γ' hγ hγ' hclose ↦ ?_⟩
  have hint {γ : ℝ → X} (hγ : ContinuousOn γ [[a, b]]) :
      IntervalIntegrable (fun t ↦ F t (γ t)) volume a b :=
    (hF.comp_continuousOn (continuousOn_id.prodMk hγ)).intervalIntegrable
  rw [← intervalIntegral.integral_sub (hint hγ) (hint hγ')]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
  by_contra! h
  have ht' := uIoc_subset_uIcc ht
  exact (hclose t ht').not_ge (hK (t, γ t, γ' t) ⟨⟨ht', mem_univ _⟩, h.le⟩)

end TauCeti
