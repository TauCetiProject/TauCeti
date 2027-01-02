/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Group.Pointwise
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Topology.Order.Cadlag

/-!
# Bounded sets and functions at infinity in a seminormed group

A function into a seminormed additive group with bounded image on a set has a uniform norm bound
there, recorded with a constant in `ℝ≥0`, the form in which Lipschitz and Hölder estimates take
their bounds (`Bornology.IsBounded.exists_nnreal_forall_norm_le`). A function has bounded range
exactly when its norms are bounded above (`TauCeti.isBounded_range_iff_bddAbove_norm`), and the
norm of a bounded group has a positive bound (`TauCeti.exists_pos_forall_norm_le`). A bounded
family in normed groups vanishes if each of its norms is at most `c < 1` times another one
(`TauCeti.eq_zero_of_forall_exists_norm_le_mul`). An unbounded set stays unbounded after removing
`{w | ‖w - c‖ ≤ ρ}` (`TauCeti.not_isBounded_inter_lt_norm_sub`).
The left value at `s` of a function on a linear order, its limit along `atTop` on `Iio s`,
satisfies every norm bound that the function satisfies on some `[a, s)` with `a < s`
(`TauCeti.norm_le_of_tendsto_coe_Iio_atTop`).

On a linear order with compact closed intervals, a function continuous on `[a, ∞)` with a limit at
`+∞` is bounded on `[a, ∞)` (`ContinuousOn.exists_forall_ge_norm_le_of_tendsto`), and a continuous
function with limits (or eventually constant) at `±∞` is globally bounded
(`Continuous.exists_forall_norm_le_of_tendsto`,
`Continuous.exists_forall_norm_le_of_eventually_eq`). Eventual boundedness at `+∞`
is enough on `[a, ∞)` (`ContinuousOn.exists_forall_ge_norm_le_of_eventually_le`), and on an order
with a least element (`Continuous.exists_forall_norm_le_of_eventually_le`).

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

namespace TauCeti

open Bornology Filter Topology

/-- A function into a seminormed group has bounded range exactly when its norms are bounded above.
This is Mathlib's `bddAbove_image_norm_iff'` for the range of a function. -/
@[to_additive isBounded_range_iff_bddAbove_norm
  /-- A function into a seminormed additive group has bounded range exactly when its norms are
  bounded above. This is Mathlib's `bddAbove_image_norm_iff` for the range of a function. -/]
theorem isBounded_range_iff_bddAbove_norm' {X E : Type*} [SeminormedGroup E] {f : X → E} :
    IsBounded (Set.range f) ↔ BddAbove (Set.range fun x ↦ ‖f x‖) := by
  rw [← bddAbove_image_norm_iff', ← Set.range_comp]
  rfl

/-- In a bounded seminormed group the norm has a positive upper bound. -/
theorem exists_pos_forall_norm_le (E : Type*) [SeminormedAddGroup E] [BoundedSpace E] :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E, ‖x‖ ≤ C := by
  simpa using (isBounded_univ.2 ‹BoundedSpace E›).exists_pos_norm_le

/-- Let `d` be a bounded family of elements of normed groups, which may depend on the index, and let
`c < 1`. If the norm of each member of the family is at most `c` times the norm of another one, then
`d` vanishes. -/
theorem eq_zero_of_forall_exists_norm_le_mul {X : Type*} {E : X → Type*}
    [∀ x, NormedAddGroup (E x)] {d : ∀ x, E x} {c C : ℝ} (hc : c < 1) (hd : ∀ x, ‖d x‖ ≤ C)
    (h : ∀ x, ∃ y, ‖d x‖ ≤ c * ‖d y‖) (x : X) : d x = 0 := by
  -- The supremum `s` of the norms satisfies `s ≤ max c 0 * s`, so it is zero.
  have : Nonempty X := ⟨x⟩
  have hbdd : BddAbove (Set.range fun x ↦ ‖d x‖) := ⟨C, Set.forall_mem_range.2 hd⟩
  have hs : ⨆ x, ‖d x‖ ≤ max c 0 * ⨆ x, ‖d x‖ := ciSup_le fun z ↦ by
    obtain ⟨y, hy⟩ := h z
    exact hy.trans <| mul_le_mul (le_max_left c 0) (le_ciSup hbdd y) (norm_nonneg _)
      (le_max_right c 0)
  exact norm_le_zero_iff.1 <| (le_ciSup hbdd x).trans <| not_lt.1 fun hpos ↦
    hs.not_gt (mul_lt_of_lt_one_left hpos (max_lt hc one_pos))

/-- An unbounded set stays unbounded after removing `{w | ‖w - c‖ ≤ ρ}`: its far part
`s ∩ {w | ρ < ‖w - c‖}` is unbounded. -/
theorem not_isBounded_inter_lt_norm_sub {E : Type*} [SeminormedAddGroup E] {s : Set E}
    (hs : ¬IsBounded s) (c : E) (ρ : ℝ) : ¬IsBounded (s ∩ {w : E | ρ < ‖w - c‖}) := by
  have hball : IsBounded {w : E | ‖w - c‖ ≤ ρ} :=
    isBounded_iff_forall_norm_le.mpr
      ⟨ρ + ‖c‖, fun w hw ↦ (norm_le_norm_sub_add w c).trans (add_le_add_left hw _)⟩
  intro h
  refine hs <| (h.union hball).subset fun w hw ↦ ?_
  by_cases hw' : ρ < ‖w - c‖
  · exact Or.inl ⟨hw, hw'⟩
  · exact Or.inr (not_lt.mp hw')

/-- The left value of a function at `s` satisfies every norm bound that the function satisfies on
some `[a, s)` with `a < s`. -/
@[to_additive norm_le_of_tendsto_coe_Iio_atTop
  /-- The left value of a function at `s` satisfies every norm bound that the function satisfies on
  some `[a, s)` with `a < s`. -/]
theorem norm_le_of_tendsto_coe_Iio_atTop' {X E : Type*} [LinearOrder X] [SeminormedGroup E]
    {f : X → E} {a s : X} {y : E} {C : ℝ} (has : a < s)
    (hf : Tendsto (fun x : Set.Iio s ↦ f x) atTop (𝓝 y)) (hC : ∀ x ∈ Set.Ico a s, ‖f x‖ ≤ C) :
    ‖y‖ ≤ C :=
  mem_closedBall_one_iff.1 <| Metric.isClosed_closedBall.mem_of_tendsto_coe_Iio_atTop has hf
    fun x hx ↦ mem_closedBall_one_iff.2 (hC x hx)

/-- A function on a linear order with compact closed intervals into a seminormed group, continuous
on `[a, ∞)` and eventually bounded at `+∞`, is bounded on `[a, ∞)`. -/
theorem _root_.ContinuousOn.exists_forall_ge_norm_le_of_eventually_le {α F : Type*}
    [TopologicalSpace α] [LinearOrder α] [CompactIccSpace α] [SeminormedAddGroup F] {A : α → F}
    {a : α} {M : ℝ} (hA : ContinuousOn A (Set.Ici a)) (h : ∀ᶠ s in atTop, ‖A s‖ ≤ M) :
    ∃ C, ∀ s, a ≤ s → ‖A s‖ ≤ C := by
  have : Nonempty α := ⟨a⟩
  obtain ⟨T, hT⟩ := eventually_atTop.1 h
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hA.mono Set.Icc_subset_Ici_self)
  refine ⟨max C M, fun s hs ↦ ?_⟩
  rcases le_total s T with hsT | hsT
  · exact (hC s ⟨hs, hsT⟩).trans (le_max_left _ _)
  · exact (hT s hsT).trans (le_max_right _ _)

/-- A function on a linear order with compact closed intervals into a seminormed group, continuous
on `[a, ∞)` and with a limit at `+∞`, is bounded on `[a, ∞)`. -/
theorem _root_.ContinuousOn.exists_forall_ge_norm_le_of_tendsto {α F : Type*} [TopologicalSpace α]
    [LinearOrder α] [CompactIccSpace α] [SeminormedAddGroup F] {A : α → F} {a : α} {L : F}
    (hA : ContinuousOn A (Set.Ici a)) (htop : Tendsto A atTop (𝓝 L)) :
    ∃ M, ∀ s, a ≤ s → ‖A s‖ ≤ M :=
  hA.exists_forall_ge_norm_le_of_eventually_le
    ((htop.norm.eventually (gt_mem_nhds (lt_add_one ‖L‖))).mono fun _ h ↦ h.le)

/-- A continuous function on a linear order with a least element and compact closed intervals into
a seminormed group, which is eventually bounded at `+∞`, is bounded. -/
theorem _root_.Continuous.exists_forall_norm_le_of_eventually_le {α F : Type*} [TopologicalSpace α]
    [LinearOrder α] [OrderBot α] [CompactIccSpace α] [SeminormedAddGroup F] {f : α → F}
    (hf : Continuous f) {M : ℝ} (h : ∀ᶠ t in atTop, ‖f t‖ ≤ M) : ∃ C, ∀ t, ‖f t‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hf.continuousOn (s := Set.Ici ⊥)).exists_forall_ge_norm_le_of_eventually_le h
  exact ⟨C, fun t ↦ hC t bot_le⟩

/-- A continuous function on a linear order with compact closed intervals into a seminormed group
that has limits at `±∞` is bounded. -/
theorem _root_.Continuous.exists_forall_norm_le_of_tendsto {α F : Type*} [TopologicalSpace α]
    [LinearOrder α] [CompactIccSpace α] [SeminormedAddGroup F] {A : α → F} {Aminus Aplus : F}
    (hA : Continuous A) (hbot : Tendsto A atBot (𝓝 Aminus)) (htop : Tendsto A atTop (𝓝 Aplus)) :
    ∃ M, ∀ s, ‖A s‖ ≤ M := by
  rcases isEmpty_or_nonempty α with hα | hα
  · exact ⟨0, isEmptyElim⟩
  obtain ⟨T₁, hT₁⟩ := eventually_atBot.1 (hbot.norm.eventually (gt_mem_nhds (lt_add_one ‖Aminus‖)))
  obtain ⟨M, hM⟩ := hA.continuousOn.exists_forall_ge_norm_le_of_tendsto (a := T₁) htop
  refine ⟨max (‖Aminus‖ + 1) M, fun s ↦ ?_⟩
  rcases le_total s T₁ with hs₁ | hs₁
  · exact (hT₁ s hs₁).le.trans (le_max_left _ _)
  · exact (hM s hs₁).trans (le_max_right _ _)

/-- A continuous function on a linear order with compact closed intervals into a seminormed group
that is eventually constant at `-∞` and at `+∞` is bounded. -/
theorem _root_.Continuous.exists_forall_norm_le_of_eventually_eq {α F : Type*} [TopologicalSpace α]
    [LinearOrder α] [CompactIccSpace α] [SeminormedAddGroup F] {A : α → F} {Aminus Aplus : F}
    (hA : Continuous A) (hbot : ∀ᶠ s in atBot, A s = Aminus) (htop : ∀ᶠ s in atTop, A s = Aplus) :
    ∃ M, ∀ s, ‖A s‖ ≤ M :=
  hA.exists_forall_norm_le_of_tendsto (tendsto_const_nhds.congr' (hbot.mono fun _ h ↦ h.symm))
    (tendsto_const_nhds.congr' (htop.mono fun _ h ↦ h.symm))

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
