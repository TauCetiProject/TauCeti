/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Topology.Order.IntermediateValue

/-!
# Persistence of transverse level crossings

A real function `g` that crosses the level `c` at `x₀` with nonzero derivative takes values on both
sides of `c` arbitrarily close to `x₀` (`HasDerivAt.exists_mem_ball_lt_and_lt`). So continuous
functions `f i` converging to `g` pointwise near `x₀` also cross the level, at points `s i` with
`s i → x₀`
(`TauCeti.exists_tendsto_eventually_eq_of_tendsto_of_hasDerivAt`). No convergence of derivatives is
needed, and the crossings of `f i` need not be transverse or unique.

For maps `f i → g` into a normed space the same holds for the crossings of a hyperplane `m = c`
along a line `s ↦ z₀ + s • e` on which the derivative of `m ∘ g` is nonzero
(`TauCeti.exists_tendsto_eventually_apply_add_smul_eq_of_hasLineDerivAt`).
-/

public section

open Filter Set Topology

/-- A function with nonzero derivative at `x₀` takes values on both sides of its value `g x₀`, at
two points arbitrarily close to `x₀`. -/
theorem HasDerivAt.exists_mem_ball_lt_and_lt {g : ℝ → ℝ} {g' x₀ : ℝ} (hg : HasDerivAt g g' x₀)
    (hg' : g' ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ Metric.ball x₀ ε, ∃ b ∈ Metric.ball x₀ ε, g a < g x₀ ∧ g x₀ < g b := by
  wlog hpos : 0 < g' generalizing g g'
  · obtain ⟨a, ha, b, hb, h₁, h₂⟩ := this hg.neg (neg_ne_zero.2 hg')
      (neg_pos.2 (lt_of_le_of_ne (not_lt.1 hpos) hg'))
    exact ⟨b, hb, a, ha, neg_lt_neg_iff.1 h₂, neg_lt_neg_iff.1 h₁⟩
  have hs := eventually_nhdsWithin_sign_eq_of_deriv_pos (f := fun x ↦ g x - g x₀) (x₀ := x₀)
    (by rwa [(hg.sub_const _).deriv]) (sub_self _)
  obtain ⟨δ, hδ, hs⟩ := Metric.eventually_nhds_iff_ball.1 hs
  obtain ⟨η, hη, hηδε⟩ := exists_between (lt_min hδ hε)
  obtain ⟨hηδ, hηε⟩ := lt_min_iff.1 hηδε
  have hl (r : ℝ) (hr : η < r) : x₀ - η ∈ Metric.ball x₀ r := by simpa [abs_of_pos hη]
  have hu (r : ℝ) (hr : η < r) : x₀ + η ∈ Metric.ball x₀ r := by simpa [abs_of_pos hη]
  refine ⟨x₀ - η, hl ε hηε, x₀ + η, hu ε hηε, ?_, ?_⟩
  · have h := hs _ (hl δ hηδ)
    rw [sub_sub_cancel_left, sign_neg (neg_lt_zero.2 hη), sign_eq_neg_one_iff] at h
    exact sub_neg.1 h
  · have h := hs _ (hu δ hηδ)
    rw [add_sub_cancel_left, sign_pos hη, sign_eq_one_iff] at h
    exact sub_pos.1 h

namespace TauCeti

/-- **Transverse level crossings persist.** Let `g` have a nonzero derivative at `x₀`, and let
continuous functions `f i` converge to `g` at every point near `x₀`. Then there are points `s i`,
tending to `x₀`, with `f i (s i) = g x₀` for all large `i`. -/
theorem exists_tendsto_eventually_eq_of_tendsto_of_hasDerivAt {ι : Type*} {l : Filter ι}
    {f : ι → ℝ → ℝ} {g : ℝ → ℝ} {g' x₀ : ℝ} (hf : ∀ᶠ i in l, Continuous (f i))
    (hfg : ∀ᶠ x in 𝓝 x₀, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) (hg : HasDerivAt g g' x₀)
    (hg' : g' ≠ 0) :
    ∃ s : ι → ℝ, Tendsto s l (𝓝 x₀) ∧ ∀ᶠ i in l, f i (s i) = g x₀ := by
  -- For every `ε`, the functions `f i` eventually cross the level in the `ε`-ball.
  have hcross (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in l, ∃ x ∈ Metric.ball x₀ ε, f i x = g x₀ := by
    obtain ⟨δ, hδ, hfg⟩ := Metric.eventually_nhds_iff_ball.1 hfg
    obtain ⟨a, ha, b, hb, hga, hgb⟩ := hg.exists_mem_ball_lt_and_lt hg' (lt_min hδ hε)
    have hsub := Metric.ball_subset_ball (x := x₀) (min_le_left δ ε)
    filter_upwards [hf, (hfg a (hsub ha)).eventually_lt_const hga,
      (hfg b (hsub hb)).eventually_const_lt hgb] with i hi hia hib
    obtain ⟨x, hx, hxc⟩ := intermediate_value_uIcc (hi.continuousOn (s := uIcc a b))
      (mem_uIcc.2 (Or.inl ⟨hia.le, hib.le⟩))
    refine ⟨x, Metric.ball_subset_ball (min_le_right δ ε) ?_, hxc⟩
    rw [Real.ball_eq_Ioo] at ha hb ⊢
    exact ordConnected_Ioo.uIcc_subset ha hb hx
  -- Take the crossing closest to `x₀`.
  classical
  let s (i : ι) : ℝ := if h : ∃ x, f i x = g x₀ ∧ ∀ y, f i y = g x₀ → dist x x₀ ≤ dist y x₀ then
    h.choose else x₀
  have hs : ∀ᶠ i in l, f i (s i) = g x₀ ∧ ∀ y, f i y = g x₀ → dist (s i) x₀ ≤ dist y x₀ := by
    filter_upwards [hf, hcross 1 one_pos] with i hi hx
    obtain ⟨x, -, hx⟩ := hx
    obtain ⟨y, hy, hyd⟩ := (isClosed_singleton.preimage hi).exists_infDist_eq_dist
      (s := f i ⁻¹' {g x₀}) ⟨x, hx⟩ x₀
    have h : ∃ x, f i x = g x₀ ∧ ∀ y, f i y = g x₀ → dist x x₀ ≤ dist y x₀ :=
      ⟨y, hy, fun z hz ↦ by
        rw [dist_comm y, dist_comm z, ← hyd]
        exact Metric.infDist_le_dist_of_mem hz⟩
    simp only [s, dite_eq_left h]
    exact h.choose_spec
  refine ⟨s, Metric.tendsto_nhds.2 fun ε hε ↦ ?_, hs.mono fun _ h ↦ h.1⟩
  filter_upwards [hs, hcross ε hε] with i hi ⟨x, hx, hxc⟩
  exact (hi.2 x hxc).trans_lt hx

/-- **Transverse crossings of a hyperplane persist.** Let `g` be a map into a normed space with
derivative `g'` at `z₀` in the direction `e`, let `m` be a functional with `m g' ≠ 0`, and let
continuous maps `f i` converge to `g` at every point near `z₀`. Then there are `s i → 0` for which
`f i` meets the hyperplane `m = m (g z₀)` at `z₀ + s i • e`, for all large `i`. -/
theorem exists_tendsto_eventually_apply_add_smul_eq_of_hasLineDerivAt {ι E V : Type*}
    {l : Filter ι} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ι → E → V} {g : E → V}
    {g' : V} {z₀ e : E} (hf : ∀ᶠ i in l, Continuous (f i))
    (hfg : ∀ᶠ z in 𝓝 z₀, Tendsto (fun i ↦ f i z) l (𝓝 (g z))) (hg : HasLineDerivAt ℝ g g' z₀ e)
    {m : V →L[ℝ] ℝ} (hm : m g' ≠ 0) :
    ∃ s : ι → ℝ, Tendsto s l (𝓝 0) ∧ ∀ᶠ i in l, m (f i (z₀ + s i • e)) = m (g z₀) := by
  have hline : Continuous fun s : ℝ ↦ z₀ + s • e := by fun_prop
  have hz₀ : Tendsto (fun s : ℝ ↦ z₀ + s • e) (𝓝 0) (𝓝 z₀) := by simpa using hline.tendsto 0
  simpa using exists_tendsto_eventually_eq_of_tendsto_of_hasDerivAt (l := l)
    (f := fun i s ↦ m (f i (z₀ + s • e))) (g := fun s ↦ m (g (z₀ + s • e)))
    (hf.mono fun i hi ↦ m.continuous.comp (hi.comp hline))
    ((hz₀.eventually hfg).mono fun s hs ↦ (m.continuous.tendsto _).comp hs)
    (m.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hg) hm

end TauCeti
