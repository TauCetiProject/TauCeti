/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.L2Space.HalfLineTranslate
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
`TauCeti.TendstoExpTail a F f l`, for superexponentially decaying functions `F n`, and proves that
it passes, with the same rate `a`, to the two operations by which kernels on half-lines are built
from the `F n`:

* the tail integrals `t ↦ ∫ₜ^∞ F n`;
* the translates `x ↦ F n (x + t)`, as curves `t ↦ TauCeti.tailTranslate (F n) t` in `L²(0, ∞)`.

Convergence is stated jointly in the index and the point: `F n t'` tends to `f t` as `n → l` and
`t' → t`. This implies that `f` is continuous and that the convergence is locally uniform
(`TauCeti.tendstoLocallyUniformly_of_forall_tendsto_prod_nhds`).

## Main definitions

* `TauCeti.TendstoExpTail`: joint convergence with a common exponential tail.

## Main results

* `TauCeti.TendstoExpTail.exists_isCountablyGenerated`: the convergence holds along a countably
  generated filter, so that dominated convergence applies to it.
* `TauCeti.TendstoExpTail.integral_Ioi`: the tail integrals converge in the same sense.
* `TauCeti.TendstoExpTail.tailTranslate`: the curves of translates in `L²(0, ∞)` converge in the
  same sense.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

variable {ι E : Type*} [NormedAddCommGroup E] {l : Filter ι} {a : ℝ}

/-- The superexponentially decaying functions `F n` *converge to `f` with a common exponential
tail* of rate `a`: jointly in the index and the point, `F n t'` tends to `f t`, and on every
half-line `[s, ∞)` all `F n` with `n` large are bounded by one function `C e^{-at}`. -/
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

/-- Translating by `t' - t`, `t' → t`, keeps a common exponential majorant on `(t, ∞)`. -/
private theorem exists_eventually_norm_comp_add_sub_le (ha : 0 < a) (h : TendstoExpTail a F f l)
    (t : ℝ) : ∃ C, ∀ᶠ p in l ×ˢ 𝓝 t, ∀ᵐ x ∂volume.restrict (Ioi t),
      ‖F p.1 (x + (p.2 - t))‖ ≤ C * Real.exp (-(a * x)) := by
  obtain ⟨C, hC⟩ := h.exists_norm_le (t - 1)
  refine ⟨|C| * Real.exp a, ?_⟩
  filter_upwards [hC.prod_mk (Ici_mem_nhds (sub_one_lt t))] with p ⟨hp, hp₂⟩
  have hpt : t - 1 ≤ p.2 := mem_Ici.1 hp₂
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx₀
  have hx : t < x := mem_Ioi.1 hx₀
  calc ‖F p.1 (x + (p.2 - t))‖ ≤ C * Real.exp (-(a * (x + (p.2 - t)))) := hp _ (by linarith [hpt])
    _ ≤ |C| * Real.exp (a + -(a * x)) := by
        gcongr
        · exact le_abs_self C
        · nlinarith [hpt]
    _ = _ := by rw [Real.exp_add, mul_assoc]

/-- Translating by `t' - t`, `t' → t`, does not change the pointwise limit. -/
private theorem tendsto_comp_add_sub (h : TendstoExpTail a F f l) (t x : ℝ) :
    Tendsto (fun p : ι × ℝ ↦ F p.1 (x + (p.2 - t))) (l ×ˢ 𝓝 t) (𝓝 (f x)) := by
  have hs : Tendsto (fun p : ι × ℝ ↦ x + (p.2 - t)) (l ×ˢ 𝓝 t) (𝓝 x) := by
    simpa using ((tendsto_snd (f := l) (g := 𝓝 t)).sub_const t).const_add x
  exact (h.tendsto x).comp (tendsto_fst.prodMk hs)

/-- **Convergence with an exponential tail passes to the tail integrals**: if `F n → f` with common
tails `C e^{-at}`, `0 < a`, then the functions `t ↦ ∫ₜ^∞ F n` converge to `t ↦ ∫ₜ^∞ f` with common
tails of the same rate. -/
theorem integral_Ioi [NormedSpace ℝ E] (ha : 0 < a) (h : TendstoExpTail a F f l) :
    TendstoExpTail a (fun n t ↦ ∫ x in Ioi t, F n x) (fun t ↦ ∫ x in Ioi t, f x) l where
  superexponentialDecay n := (h.superexponentialDecay n).integral_Ioi
  tendsto t := by
    obtain ⟨l', _, hle, h'⟩ := h.exists_isCountablyGenerated
    obtain ⟨C, hC⟩ := h'.exists_eventually_norm_comp_add_sub_le ha t
    have hlim := tendsto_integral_Ioi_of_norm_le_mul_exp ha (.of_forall fun p : ι × ℝ ↦
      ((h.superexponentialDecay p.1).comp_add_const _).continuous.aestronglyMeasurable) hC
      (.of_forall (h'.tendsto_comp_add_sub t))
    refine (hlim.mono_left (prod_mono_left _ hle)).congr fun p ↦ ?_
    rw [integral_comp_add_right_Ioi, add_sub_cancel]
  exists_norm_le s := by
    obtain ⟨C, hC⟩ := h.exists_norm_le s
    exact ⟨C / a, hC.mono fun n hn t ht ↦ norm_integral_Ioi_le_of_norm_le_mul_exp ha
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ hn x (ht.trans (le_of_lt hx)))⟩

/-- **Convergence with an exponential tail passes to the translates in `L²(0, ∞)`**: if real
functions `F n → f` converge with common tails `C e^{-at}`, `0 < a`, then the curves
`t ↦ F n (· + t)` in `L²(0, ∞)` converge to `t ↦ f(· + t)` with common tails of the same rate. -/
protected theorem tailTranslate {F : ι → ℝ → ℝ} {f : ℝ → ℝ} (ha : 0 < a)
    (h : TendstoExpTail a F f l) :
    TendstoExpTail a (fun n ↦ tailTranslate (F n)) (tailTranslate f) l where
  superexponentialDecay n := (h.superexponentialDecay n).tailTranslate
  tendsto t := by
    obtain ⟨l', _, hle, h'⟩ := h.exists_isCountablyGenerated
    obtain ⟨C, hC⟩ := h'.exists_eventually_norm_comp_add_sub_le ha t
    have hlim := tendsto_tailTranslate_of_norm_le_mul_exp ha (.of_forall fun p : ι × ℝ ↦
      ((h.superexponentialDecay p.1).comp_add_const _).continuous.aestronglyMeasurable) hC
      (.of_forall (h'.tendsto_comp_add_sub t))
    refine (hlim.mono_left (prod_mono_left _ hle)).congr fun p ↦ ?_
    rw [tailTranslate_comp_add_const, add_sub_cancel]
  exists_norm_le s := by
    obtain ⟨C, hC⟩ := h.exists_norm_le s
    exact ⟨C / √(2 * a), hC.mono fun n hn t ht ↦ norm_tailTranslate_le_of_norm_le_mul_exp ha
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ hn x (ht.trans (le_of_lt hx)))⟩

end TendstoExpTail

end TauCeti
