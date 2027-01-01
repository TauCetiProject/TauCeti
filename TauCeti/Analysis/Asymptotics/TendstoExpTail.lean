/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.SuperexponentialDecay
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Topology.ContinuousOn.JointLimit
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence.CountablyGenerated
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence.Joint

/-!
# Convergence of functions with a common exponential tail

Scaling limits at the edge of a spectrum produce functions `F n` on the line which converge to a
limit `f` locally uniformly, and which are bounded on every half-line `[s, ∞)` by one exponential
`C e^{-at}` for all large `n`. This file names this mode of convergence,
`TauCeti.TendstoExpTail a F f l`, for superexponentially decaying functions `F n`. The rate `a` is
an arbitrary real number in the definition. For a positive rate, `0 < a`, the majorant `C e^{-at}`
is integrable on `[s, ∞)`, and this file proves that the convergence then passes, with the same rate
`a`, to the tail integrals `t ↦ ∫ₜ^∞ F n`. That for `0 < a` it also passes to the translates in
`L²(0, ∞)` is in `TauCeti.MeasureTheory.Function.L2Space.TailConvergence`.

Convergence is stated jointly in the index and the point: `F n t'` tends to `f t` as `n → l` and
`t' → t`. This implies that the convergence is locally uniform
(`TauCeti.tendstoLocallyUniformly_of_forall_tendsto_prod_nhds`) and, if the filter `l` is not
trivial, that `f` is continuous (`TauCeti.continuousOn_of_tendsto_prod`).

## Main definitions

* `TauCeti.TendstoExpTail`: joint convergence with a common exponential tail.

## Main results

* `TauCeti.TendstoExpTail.tendsto_fst`, `TauCeti.TendstoExpTail.tendsto_snd`: the values at one of
  two points converge jointly in the index and both points.
* `TauCeti.TendstoExpTail.exists_isCountablyGenerated`: the convergence, for any rate, holds along
  a countably generated filter, as dominated convergence requires.
* `TauCeti.TendstoExpTail.exists_eventually_norm_comp_add_sub_le`,
  `TauCeti.TendstoExpTail.tendsto_comp_add_sub`: the majorant and the pointwise limit of small
  translates, for any rate.
* `TauCeti.TendstoExpTail.exists_eventually_ae_norm_le`,
  `TauCeti.TendstoExpTail.exists_isCountablyGenerated_dominated_comp_add_sub`: the majorant
  almost everywhere on a half-line, for the functions and for their small translates, the latter
  with measurability and the pointwise limit. For a positive rate the majorant is integrable, and
  these are the hypotheses of dominated convergence.
* `TauCeti.TendstoExpTail.integral_Ioi`: for a positive rate, the tail integrals converge in the
  same sense.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

variable {ι E : Type*} [NormedAddCommGroup E] {l : Filter ι} {a : ℝ}

/-- The superexponentially decaying functions `F n` *converge to `f` with a common exponential
tail* of rate `a`: jointly in the index and the point, `F n t'` tends to `f t`, and on every
half-line `[s, ∞)` all `F n` with `n` large are bounded by one function `C e^{-at}`. The rate is an
arbitrary real number; the majorant is integrable on `[s, ∞)` if `0 < a`. -/
structure TendstoExpTail (a : ℝ) (F : ι → ℝ → E) (f : ℝ → E) (l : Filter ι) : Prop where
  /-- Every function of the family decays superexponentially. -/
  superexponentialDecay (n : ι) : SuperexponentialDecay (F n)
  /-- The functions converge jointly in the index and the point. -/
  tendsto (t : ℝ) : Tendsto (fun p : ι × ℝ ↦ F p.1 p.2) (l ×ˢ 𝓝 t) (𝓝 (f t))
  /-- On every half-line the functions of large index have a common exponential majorant. -/
  exists_norm_le (s : ℝ) : ∃ C, ∀ᶠ n in l, ∀ t, s ≤ t → ‖F n t‖ ≤ C * Real.exp (-(a * t))

namespace TendstoExpTail

variable {F : ι → ℝ → E} {f : ℝ → E}

/-- Convergence with an exponential tail along a reindexing `φ` that tends to `l`. -/
theorem comp_tendsto {κ : Type*} {l' : Filter κ} (h : TendstoExpTail a F f l) {φ : κ → ι}
    (hφ : Tendsto φ l' l) : TendstoExpTail a (fun k ↦ F (φ k)) f l' where
  superexponentialDecay k := h.superexponentialDecay (φ k)
  tendsto t := (h.tendsto t).comp (hφ.prodMap tendsto_id)
  exists_norm_le s := (h.exists_norm_le s).imp fun _ hC ↦ hφ.eventually hC

/-- The negatives converge with the same exponential tail. -/
theorem neg (h : TendstoExpTail a F f l) :
    TendstoExpTail a (fun n t ↦ -F n t) (fun t ↦ -f t) l where
  superexponentialDecay n := (h.superexponentialDecay n).neg
  tendsto t := (h.tendsto t).neg
  exists_norm_le s := by simpa only [norm_neg] using h.exists_norm_le s

/-- Convergence at the first of two points, jointly in the index and both points. -/
theorem tendsto_fst (h : TendstoExpTail a F f l) (x y : ℝ) :
    Tendsto (fun p : ι × (ℝ × ℝ) ↦ F p.1 p.2.1) (l ×ˢ 𝓝 (x, y)) (𝓝 (f x)) :=
  (h.tendsto x).comp (tendsto_id.prodMap (continuous_fst.tendsto (x, y)))

/-- Convergence at the second of two points, jointly in the index and both points. -/
theorem tendsto_snd (h : TendstoExpTail a F f l) (x y : ℝ) :
    Tendsto (fun p : ι × (ℝ × ℝ) ↦ F p.1 p.2.2) (l ×ˢ 𝓝 (x, y)) (𝓝 (f y)) :=
  (h.tendsto y).comp (tendsto_id.prodMap (continuous_snd.tendsto (x, y)))

/-- Convergence with an exponential tail already holds along a countably generated filter coarser
than the given one. -/
theorem exists_isCountablyGenerated (h : TendstoExpTail a F f l) :
    ∃ l' : Filter ι, l'.IsCountablyGenerated ∧ l ≤ l' ∧ TendstoExpTail a F f l' := by
  rcases l.eq_or_neBot with rfl | _
  · exact ⟨⊥, inferInstance, le_rfl, h⟩
  have hf : ContinuousOn f univ := continuousOn_of_tendsto_prod fun t _ ↦ by
    simpa only [nhdsWithin_univ] using h.tendsto t
  obtain ⟨l₁, _, hle, h₁⟩ := (tendstoLocallyUniformly_of_forall_tendsto_prod_nhds
    h.tendsto).exists_isCountablyGenerated_tendstoLocallyUniformly
  rw [← tendstoLocallyUniformlyOn_univ,
    isOpen_univ.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn hf] at h₁
  choose C hC using fun k : ℕ ↦ h.exists_norm_le (-k)
  refine ⟨l₁ ⊓ ⨅ k : ℕ, 𝓟 {n | ∀ t, -(k : ℝ) ≤ t → ‖F n t‖ ≤ C k * Real.exp (-(a * t))},
    inferInstance, le_inf hle (le_iInf fun k ↦ le_principal_iff.2 (hC k)),
    h.superexponentialDecay, fun t ↦ (h₁ t (mem_univ t)).mono_left (prod_mono_left _ inf_le_left),
    fun s ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_ge (-s)
  exact ⟨C k, mem_of_superset (mem_inf_of_right (mem_iInf_of_mem k (mem_principal_self _)))
    fun n hn t ht ↦ hn t ((neg_le.1 hk).trans ht)⟩

/-- The translates `x ↦ F n (x + (t' - t))` have, for large `n` and `t'` near `t`, a common
exponential majorant on `[t, ∞)`, of the same rate. -/
theorem exists_eventually_norm_comp_add_sub_le (h : TendstoExpTail a F f l) (t : ℝ) :
    ∃ C, ∀ᶠ p in l ×ˢ 𝓝 t, ∀ x, t ≤ x →
      ‖F p.1 (x + (p.2 - t))‖ ≤ C * Real.exp (-(a * x)) := by
  obtain ⟨C, hC⟩ := h.exists_norm_le (t - 1)
  refine ⟨|C| * Real.exp |a|, ?_⟩
  filter_upwards [hC.prod_mk (Metric.closedBall_mem_nhds t one_pos)] with p ⟨hp, hp₂⟩ x hx
  have hpt : |p.2 - t| ≤ 1 := by rwa [Real.dist_eq] at hp₂
  have ha : -(a * (p.2 - t)) ≤ |a| := (neg_le_abs _).trans <| by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg a) hpt
  calc ‖F p.1 (x + (p.2 - t))‖ ≤ C * Real.exp (-(a * (x + (p.2 - t)))) :=
        hp _ (by linarith [(abs_le.1 hpt).1])
    _ ≤ |C| * Real.exp (|a| + -(a * x)) := by
        gcongr
        · exact le_abs_self C
        · linarith [mul_add a x (p.2 - t)]
    _ = _ := by rw [Real.exp_add, mul_assoc]

/-- The translates `x ↦ F n (x + (t' - t))` tend to `f` pointwise as `n → l` and `t' → t`. -/
theorem tendsto_comp_add_sub (h : TendstoExpTail a F f l) (t x : ℝ) :
    Tendsto (fun p : ι × ℝ ↦ F p.1 (x + (p.2 - t))) (l ×ˢ 𝓝 t) (𝓝 (f x)) := by
  have hs : Tendsto (fun p : ι × ℝ ↦ x + (p.2 - t)) (l ×ˢ 𝓝 t) (𝓝 x) := by
    simpa using ((Filter.tendsto_snd (f := l) (g := 𝓝 t)).sub_const t).const_add x
  exact (h.tendsto x).comp (Filter.tendsto_fst.prodMk hs)

/-- The common exponential majorant on `[s, ∞)`, almost everywhere on every half-line `(t, ∞)` with
`s ≤ t`. -/
theorem exists_eventually_ae_norm_le (h : TendstoExpTail a F f l) (s : ℝ) :
    ∃ C, ∀ᶠ n in l, ∀ t, s ≤ t →
      ∀ᵐ x ∂volume.restrict (Ioi t), ‖F n x‖ ≤ C * Real.exp (-(a * x)) :=
  (h.exists_norm_le s).imp fun _ hC ↦ hC.mono fun _ hn _ ht ↦
    ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ hn x (ht.trans (le_of_lt hx))

/-- **The setup of dominated convergence for small translates.** Along a countably generated filter
coarser than `l ×ˢ 𝓝 t`, the translates `x ↦ F n (x + (t' - t))` are a.e. strongly measurable on
`(t, ∞)`, have there a common exponential majorant `C e^{-ax}`, and tend to `f`. This holds for
every real rate `a`. For `0 < a` the majorant is integrable on `(t, ∞)`, and dominated convergence
applies. -/
theorem exists_isCountablyGenerated_dominated_comp_add_sub (h : TendstoExpTail a F f l) (t : ℝ) :
    ∃ k : Filter (ι × ℝ), k.IsCountablyGenerated ∧ l ×ˢ 𝓝 t ≤ k ∧
      (∀ᶠ p in k, AEStronglyMeasurable (fun x ↦ F p.1 (x + (p.2 - t))) (volume.restrict (Ioi t))) ∧
      (∃ C, ∀ᶠ p in k, ∀ᵐ x ∂volume.restrict (Ioi t),
        ‖F p.1 (x + (p.2 - t))‖ ≤ C * Real.exp (-(a * x))) ∧
      ∀ᵐ x ∂volume.restrict (Ioi t), Tendsto (fun p ↦ F p.1 (x + (p.2 - t))) k (𝓝 (f x)) := by
  obtain ⟨l', _, hle, h'⟩ := h.exists_isCountablyGenerated
  obtain ⟨C, hC⟩ := h'.exists_eventually_norm_comp_add_sub_le t
  exact ⟨l' ×ˢ 𝓝 t, inferInstance, prod_mono_left _ hle,
    .of_forall fun p ↦
      ((h.superexponentialDecay p.1).comp_add_const _).continuous.aestronglyMeasurable,
    ⟨C, hC.mono fun p hp ↦
      ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ hp x (le_of_lt hx)⟩,
    .of_forall (h'.tendsto_comp_add_sub t)⟩

/-- **Convergence with an exponential tail passes to the tail integrals**: if `F n → f` with common
tails `C e^{-at}`, `0 < a`, then the functions `t ↦ ∫ₜ^∞ F n` converge to `t ↦ ∫ₜ^∞ f` with common
tails of the same rate. -/
theorem integral_Ioi [NormedSpace ℝ E] (ha : 0 < a) (h : TendstoExpTail a F f l) :
    TendstoExpTail a (fun n t ↦ ∫ x in Ioi t, F n x) (fun t ↦ ∫ x in Ioi t, f x) l where
  superexponentialDecay n := (h.superexponentialDecay n).integral_Ioi
  tendsto t := by
    obtain ⟨k, _, hle, hm, ⟨C, hC⟩, hlim⟩ :=
      h.exists_isCountablyGenerated_dominated_comp_add_sub t
    refine ((tendsto_integral_Ioi_of_norm_le_mul_exp ha hm hC hlim).mono_left hle).congr fun p ↦ ?_
    rw [integral_comp_add_right_Ioi, add_sub_cancel]
  exists_norm_le s := by
    obtain ⟨C, hC⟩ := h.exists_eventually_ae_norm_le s
    exact ⟨C / a, hC.mono fun n hn t ht ↦ norm_integral_Ioi_le_of_norm_le_mul_exp ha (hn t ht)⟩

end TendstoExpTail

end TauCeti
