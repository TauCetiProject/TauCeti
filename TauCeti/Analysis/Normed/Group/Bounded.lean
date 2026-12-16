/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Bounded sets and functions at infinity in a seminormed group

A function into a seminormed additive group with bounded image on a set has a uniform norm bound
there, recorded with a constant in `ℝ≥0`, the form in which Lipschitz and Hölder estimates take
their bounds (`Bornology.IsBounded.exists_nnreal_forall_norm_le`).

For local domination on an open ray, `ContinuousOn.exists_bound_Icc_of_Ioi` bounds the norm of
a continuous function on a compact interval starting strictly below a given interior point.

Along the filter `cobounded E` of complements of bounded sets, an eventual property is one that
holds beyond some radius, `R ≤ ‖x‖` (`Filter.hasBasis_cobounded_norm`). This file records two
consequences for a real-valued function `g` on a seminormed additive group `E`.

* If `g` tends to `a < δ` along `cobounded E`, then `g x ≤ δ` once `‖x‖` exceeds some radius.
* A power bound `g x ≤ K ‖x‖ ^ b` beyond some radius makes the weighted function
  `‖x‖ ^ c g x` tend to zero along `cobounded E` when `g ≥ 0` and `c + b < 0`.

In a proper space, such as a finite-dimensional real vector space, `cobounded E` is the
cocompact filter (`Metric.cobounded_eq_cocompact`), so both apply to limits at infinity there.
-/

public section

/-- A function whose image of `s` is bounded has a uniform norm bound on `s`, with a constant in
`ℝ≥0`. Compare Mathlib's `Bornology.IsBounded.exists_norm_le`, with a real constant. -/
theorem Bornology.IsBounded.exists_nnreal_forall_norm_le {X E : Type*} [SeminormedAddGroup E]
    {f : X → E} {s : Set X} (h : Bornology.IsBounded (f '' s)) :
    ∃ M : NNReal, ∀ x ∈ s, ‖f x‖ ≤ M := by
  obtain ⟨M, hM⟩ := h.exists_norm_le
  exact ⟨M.toNNReal, fun x hx =>
    (hM _ (Set.mem_image_of_mem f hx)).trans (Real.le_coe_toNNReal M)⟩

/-- If `f` is continuous on `Ioi a`, then for each `x > a` and any upper endpoint `y` there
are `a < c < x` and a constant `M` such that `‖f z‖ ≤ M` for all `z ∈ Icc c y`. -/
theorem ContinuousOn.exists_bound_Icc_of_Ioi {α E : Type*} [LinearOrder α] [DenselyOrdered α]
    [TopologicalSpace α] [CompactIccSpace α] [SeminormedAddGroup E]
    {a x : α} {f : α → E} (hf : ContinuousOn f (Set.Ioi a)) (hx : a < x) (y : α) :
    ∃ c, a < c ∧ c < x ∧ ∃ M, ∀ z ∈ Set.Icc c y, ‖f z‖ ≤ M := by
  obtain ⟨c, hac, hcx⟩ := exists_between hx
  exact ⟨c, hac, hcx, isCompact_Icc.exists_bound_of_continuousOn
    (hf.mono fun _ hz ↦ hac.trans_le hz.1)⟩

namespace TauCeti

open Bornology Filter Topology

variable {E : Type*} [SeminormedAddGroup E] {g : E → ℝ}

/-- If `g` tends to `a < δ` along `cobounded E`, then `g x ≤ δ` for all `x` beyond some radius. -/
theorem exists_forall_le_of_tendsto_cobounded {a δ : ℝ} (hg : Tendsto g (cobounded E) (𝓝 a))
    (hδ : a < δ) : ∃ R, ∀ x : E, R ≤ ‖x‖ → g x ≤ δ := by
  obtain ⟨R, -, hR⟩ :=
    hasBasis_cobounded_norm.eventually_iff.1 (hg.eventually (ge_mem_nhds hδ))
  exact ⟨R, fun x hx => hR hx⟩

/-- A power bound `g x ≤ K ‖x‖ ^ b` beyond some radius makes `‖x‖ ^ c g x` tend to zero along
`cobounded E`, for nonnegative `g` and `c + b < 0`. -/
theorem tendsto_norm_rpow_mul_cobounded_of_le {R K b c : ℝ} (hbc : c + b < 0)
    (hg0 : ∀ x, 0 ≤ g x) (hg : ∀ x : E, R ≤ ‖x‖ → g x ≤ K * ‖x‖ ^ b) :
    Tendsto (fun x => ‖x‖ ^ c * g x) (cobounded E) (𝓝 0) := by
  have hlim : Tendsto (fun x : E => K * ‖x‖ ^ (c + b)) (cobounded E) (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (y := -(c + b)) (by linarith)).comp
      (tendsto_norm_cobounded_atTop (E := E))).const_mul K
    rw [mul_zero] at h
    exact h.congr fun x => by simp only [Function.comp_apply, neg_neg]
  refine squeeze_zero' (Eventually.of_forall fun x => mul_nonneg (by positivity) (hg0 x)) ?_ hlim
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (max R 1)] with x hx
  have hx0 : 0 < ‖x‖ := zero_lt_one.trans_le ((le_max_right _ _).trans hx)
  calc ‖x‖ ^ c * g x ≤ ‖x‖ ^ c * (K * ‖x‖ ^ b) :=
        mul_le_mul_of_nonneg_left (hg x ((le_max_left _ _).trans hx)) (by positivity)
    _ = K * ‖x‖ ^ (c + b) := by rw [Real.rpow_add hx0]; ring

end TauCeti
