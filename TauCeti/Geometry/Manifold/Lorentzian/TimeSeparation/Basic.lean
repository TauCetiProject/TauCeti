/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Causal.Basic
public import TauCeti.Geometry.Manifold.Lorentzian.Curve.Length.Basic

/-!
# The time separation

Let `τ` be a time orientation of a Lorentzian metric `g` of any class `C^k`, continuous metrics
included. The *time separation* (or *Lorentzian distance*) `τ(p, q) ∈ [0, ∞]` of two points is the
supremum of the Lorentzian lengths `L(γ)` of the future-directed causal curves `γ` from `p` to `q`,
and `0` when there is no such curve. It measures the longest proper time an observer can experience
between `p` and `q`.

We prove that `τ(p, q)` vanishes unless `q ∈ J⁺(p)` and is positive for `q ∈ I⁺(p)`, that the
time separation of the opposite orientation is `(p, q) ↦ τ(q, p)`, and the **reverse triangle
inequality** `τ(p, q) + τ(q, r) ≤ τ(p, r)` for `q ∈ J⁺(p)` and `r ∈ J⁺(q)`: concatenating causal
curves adds their lengths. Applied to `p = q = r` it shows that `τ(p, p)` is `0` or `∞`. If `p` lies
on a closed timelike curve, that is `p ∈ I⁺(p)`, then `τ(p, q) = ∞` for every `q ∈ J⁺(p)`: running
around the loop increases the length without bound.

The converse of the positivity statement, that `τ(p, q) > 0` forces `q ∈ I⁺(p)`, and the lower
semicontinuity of `τ` need the local causal theory of `C^{1,1}` metrics and are not proved here.

## Main definitions

* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.timeSeparation`: the time separation
  `τ(p, q)`.

## Main results

The following are in the namespace `TauCeti.Manifold.LorentzianMetric.TimeOrientation`.

* `IsFutureCausalCurve.ofReal_lorentzianLength_le_timeSeparation`: the length of a causal curve is
  at most the time separation of its endpoints.
* `timeSeparation_le_iff` and `lt_timeSeparation_iff`: comparisons with the time separation in
  terms of the lengths of causal curves.
* `timeSeparation_eq_zero_of_notMem_causalFuture` and
  `timeSeparation_pos_of_mem_chronologicalFuture`: vanishing outside `J⁺(p)` and positivity on
  `I⁺(p)`.
* `timeSeparation_neg`: reversing the time orientation swaps the arguments.
* `timeSeparation_add_timeSeparation_le`: the reverse triangle inequality.
* `timeSeparation_self_eq_zero_or_eq_top` and
  `timeSeparation_eq_top_of_mem_chronologicalFuture_self`: `τ(p, p) ∈ {0, ∞}`, and `τ(p, q) = ∞`
  when `p` lies on a closed timelike curve.

## References

* E. Minguzzi, *Lorentzian causality theory*, Living Rev. Relativ. **22** (2019), §2.9,
  Theorem 2.32.
-/

public section

open Set
open scoped ContDiff

namespace TauCeti.Manifold.LorentzianMetric.TimeOrientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ∞ω}
  {g : LorentzianMetric I M k} {τ : g.TimeOrientation} {γ : ℝ → M} {a b : ℝ} {p q r : M}

/-- The *time separation* `τ(p, q) ∈ [0, ∞]`: the supremum of the Lorentzian lengths of the
future-directed causal curves from `p` to `q`, and `0` when there is none. -/
noncomputable def timeSeparation (τ : g.TimeOrientation) (p q : M) : ENNReal :=
  ⨆ (γ : ℝ → M) (a : ℝ) (b : ℝ) (_ : γ a = p ∧ γ b = q ∧ τ.IsFutureCausalCurve γ a b),
    ENNReal.ofReal (lorentzianLength g γ a b)

/-- **The length of a causal curve is at most the time separation of its endpoints.** -/
theorem IsFutureCausalCurve.ofReal_lorentzianLength_le_timeSeparation
    (h : τ.IsFutureCausalCurve γ a b) :
    ENNReal.ofReal (lorentzianLength g γ a b) ≤ τ.timeSeparation (γ a) (γ b) :=
  le_iSup_of_le γ <| le_iSup_of_le a <| le_iSup_of_le b <| le_iSup_of_le ⟨rfl, rfl, h⟩ le_rfl

/-- The time separation `τ(p, q)` is at most `c` iff every future-directed causal curve from `p` to
`q` has length at most `c`. -/
theorem timeSeparation_le_iff {c : ENNReal} :
    τ.timeSeparation p q ≤ c ↔ ∀ γ a b, γ a = p → γ b = q → τ.IsFutureCausalCurve γ a b →
      ENNReal.ofReal (lorentzianLength g γ a b) ≤ c := by
  simp only [timeSeparation, iSup_le_iff, and_imp]

/-- **Characterization of the time separation from below**: `c < τ(p, q)` iff some
future-directed causal curve from `p` to `q` has length greater than `c`. -/
theorem lt_timeSeparation_iff {c : ENNReal} :
    c < τ.timeSeparation p q ↔ ∃ γ a b, γ a = p ∧ γ b = q ∧ τ.IsFutureCausalCurve γ a b ∧
      c < ENNReal.ofReal (lorentzianLength g γ a b) := by
  simp only [timeSeparation, lt_iSup_iff, exists_prop, and_assoc]

/-- The future-directed causal curves from `p` to `q`, each given with its parameter interval. -/
private abbrev CausalCurveBetween (τ : g.TimeOrientation) (p q : M) : Type _ :=
  {c : (ℝ → M) × ℝ × ℝ // c.1 c.2.1 = p ∧ c.1 c.2.2 = q ∧ τ.IsFutureCausalCurve c.1 c.2.1 c.2.2}

/-- The time separation as a supremum over the type of future-directed causal curves from `p` to
`q`, each given with its parameter interval. -/
private theorem timeSeparation_eq_iSup_subtype :
    τ.timeSeparation p q = ⨆ c : CausalCurveBetween τ p q,
      ENNReal.ofReal (lorentzianLength g c.val.1 c.val.2.1 c.val.2.2) := by
  refine le_antisymm (timeSeparation_le_iff.2 fun γ a b ha hb h ↦
    le_iSup_of_le ⟨(γ, a, b), ha, hb, h⟩ le_rfl) (iSup_le fun c ↦ ?_)
  obtain ⟨⟨γ, a, b⟩, rfl, rfl, h⟩ := c
  exact h.ofReal_lorentzianLength_le_timeSeparation

/-- **The time separation vanishes outside the causal future**: `τ(p, q) = 0` unless
`q ∈ J⁺(p)`. -/
theorem timeSeparation_eq_zero_of_notMem_causalFuture (hq : q ∉ τ.causalFuture p) :
    τ.timeSeparation p q = 0 :=
  nonpos_iff_eq_zero.1 <| timeSeparation_le_iff.2 fun _ _ _ ha hb h ↦
    (hq (ha ▸ hb ▸ h.mem_causalFuture)).elim

/-- If `τ(p, q) ≠ 0`, then `q ∈ J⁺(p)`. -/
theorem mem_causalFuture_of_timeSeparation_ne_zero (h : τ.timeSeparation p q ≠ 0) :
    q ∈ τ.causalFuture p :=
  not_not.1 fun hq ↦ h (timeSeparation_eq_zero_of_notMem_causalFuture hq)

/-- The time separation vanishes when there is no future-directed causal curve from `p` to `q`. -/
private theorem timeSeparation_eq_zero_of_not_exists
    (h : ¬∃ γ a b, γ a = p ∧ γ b = q ∧ τ.IsFutureCausalCurve γ a b) :
    τ.timeSeparation p q = 0 :=
  nonpos_iff_eq_zero.1 <| timeSeparation_le_iff.2 fun γ a b ha hb hγ ↦
    (h ⟨γ, a, b, ha, hb, hγ⟩).elim

/-- **Reversing the time orientation swaps the arguments of the time separation**: the
future-directed causal curves of `-τ` from `p` to `q` are the reversals of the future-directed
causal curves of `τ` from `q` to `p`, which have the same lengths. -/
@[simp]
theorem timeSeparation_neg : (-τ).timeSeparation p q = τ.timeSeparation q p := by
  -- It suffices to prove one inequality for every time orientation.
  suffices key : ∀ (τ : g.TimeOrientation) p q, (-τ).timeSeparation p q ≤ τ.timeSeparation q p by
    exact le_antisymm (key τ p q) (by simpa using key (-τ) q p)
  intro τ p q
  refine timeSeparation_le_iff.2 fun γ a b ha hb h ↦ ?_
  have h' : τ.IsFutureCausalCurve (fun t ↦ γ (-t)) (-b) (-a) := by
    simpa using isFutureCausalCurve_neg_comp_neg_iff.2 h
  simpa [ha, hb] using h'.ofReal_lorentzianLength_le_timeSeparation

section CompleteSpace

variable [CompleteSpace E]

/-- **The time separation is positive on the chronological future**: `τ(p, q) > 0` for
`q ∈ I⁺(p)`, since timelike curves have positive length. -/
theorem timeSeparation_pos_of_mem_chronologicalFuture (hq : q ∈ τ.chronologicalFuture p) :
    0 < τ.timeSeparation p q := by
  obtain ⟨γ, a, b, rfl, rfl, h⟩ := mem_chronologicalFuture_iff.1 hq
  exact (ENNReal.ofReal_pos.2 h.lorentzianLength_pos).trans_le
    h.isFutureTimelikeLipschitzCurve.isFutureCausalCurve.ofReal_lorentzianLength_le_timeSeparation

/-- **The reverse triangle inequality**: `τ(p, q) + τ(q, r) ≤ τ(p, r)` for `q ∈ J⁺(p)` and
`r ∈ J⁺(q)`. Concatenating a causal curve from `p` to `q` with one from `q` to `r` gives a causal
curve from `p` to `r` whose length is the sum of their lengths. -/
theorem timeSeparation_add_timeSeparation_le (hq : q ∈ τ.causalFuture p)
    (hr : r ∈ τ.causalFuture q) :
    τ.timeSeparation p q + τ.timeSeparation q r ≤ τ.timeSeparation p r := by
  by_cases hpq : ∃ γ a b, γ a = p ∧ γ b = q ∧ τ.IsFutureCausalCurve γ a b
  swap
  · -- Without a causal curve from `p` to `q`, the points agree.
    obtain rfl : q = p := (mem_causalFuture_iff.1 hq).resolve_right hpq
    simp [timeSeparation_eq_zero_of_not_exists hpq]
  by_cases hqr : ∃ γ a b, γ a = q ∧ γ b = r ∧ τ.IsFutureCausalCurve γ a b
  swap
  · obtain rfl : r = q := (mem_causalFuture_iff.1 hr).resolve_right hqr
    simp [timeSeparation_eq_zero_of_not_exists hqr]
  obtain ⟨γ₀, a₀, b₀, hγ₀⟩ := hpq
  obtain ⟨δ₀, c₀, d₀, hδ₀⟩ := hqr
  rw [timeSeparation_eq_iSup_subtype, timeSeparation_eq_iSup_subtype]
  have := Nonempty.intro (⟨(γ₀, a₀, b₀), hγ₀⟩ : CausalCurveBetween τ p q)
  have := Nonempty.intro (⟨(δ₀, c₀, d₀), hδ₀⟩ : CausalCurveBetween τ q r)
  refine ENNReal.iSup_add_iSup_le fun ⟨⟨γ, a, b⟩, ha, hb, hγ⟩ ⟨⟨δ, c, d⟩, hc, hd, hδ⟩ ↦ ?_
  obtain ⟨η, a', b', hηa, hηb, hη, hL⟩ :=
    hγ.exists_lorentzianLength_eq_add hδ (hb.trans hc.symm)
  rw [← ENNReal.ofReal_add (lorentzianLength_nonneg g γ hγ.lt.le)
    (lorentzianLength_nonneg g δ hδ.lt.le), ← hL, ← ha, ← hd, ← hηa, ← hηb]
  exact hη.ofReal_lorentzianLength_le_timeSeparation

/-- **The time separation of a point from itself is `0` or `∞`**: by the reverse triangle
inequality `τ(p, p) + τ(p, p) ≤ τ(p, p)`. -/
theorem timeSeparation_self_eq_zero_or_eq_top :
    τ.timeSeparation p p = 0 ∨ τ.timeSeparation p p = ⊤ := by
  by_contra! h
  have hle := timeSeparation_add_timeSeparation_le (τ := τ) (mem_causalFuture_self (p := p))
    mem_causalFuture_self
  exact (ENNReal.lt_add_right h.2 h.1).not_ge hle

/-- **Closed timelike curves make the time separation infinite**: if `p ∈ I⁺(p)`, that is `p` lies
on a closed timelike curve, then `τ(p, q) = ∞` for every `q ∈ J⁺(p)`. -/
theorem timeSeparation_eq_top_of_mem_chronologicalFuture_self (hp : p ∈ τ.chronologicalFuture p)
    (hq : q ∈ τ.causalFuture p) : τ.timeSeparation p q = ⊤ := by
  have hpp : τ.timeSeparation p p = ⊤ :=
    timeSeparation_self_eq_zero_or_eq_top.resolve_left
      (timeSeparation_pos_of_mem_chronologicalFuture hp).ne'
  simpa [hpp] using timeSeparation_add_timeSeparation_le mem_causalFuture_self hq

end CompleteSpace

end TauCeti.Manifold.LorentzianMetric.TimeOrientation
