/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Functions on the line that are affine off a finite set

A function `g : ℝ → ℝ` is *affine off* a finite set `s` when it agrees with an affine function
`x ↦ c * x + e` on every open interval containing no point of `s`. The values of `g` at the
points of `s` are unconstrained, and continuity is not assumed. The `s.card + 1` open intervals
cut out by `s` carry the affine pieces of `g`, so `s.card + 1` bounds their number.

This is the univariate notion of affine pieces used to count the pieces of ReLU networks on `ℝ`
(Arora, Basu, Mianjy and Mukherjee, *Understanding Deep Neural Networks with Rectified Linear
Units*, Lemma D.5; Telgarsky, *Deep learning theory lecture notes*, Lemma 5.1). Linear
combinations do not create breakpoints, and the rectifier `t ↦ max 0 t` creates at most one in
each of the `s.card + 1` intervals cut out by `s`.

## Main definitions

* `TauCeti.AffineOffFinset g s`: `g` is affine on every open interval avoiding `s`.

## Main statements

* `TauCeti.AffineOffFinset.mono`: a larger set of breakpoints may always be used.
* `TauCeti.affineOffFinset_empty_iff`: `g` is affine off `∅` exactly when it is affine on `ℝ`.
* `TauCeti.AffineOffFinset.add`, `TauCeti.AffineOffFinset.const_mul`,
  `TauCeti.AffineOffFinset.sum`: linear combinations keep the union of the breakpoints.
* `TauCeti.AffineOffFinset.exists_card_le_nonneg_or_nonpos`: adding at most `s.card + 1` zeros
  of `g` to `s` cuts the line into intervals on each of which `g` has a constant sign.
* `TauCeti.AffineOffFinset.exists_card_le_max_zero`: `x ↦ max 0 (g x)` is affine off `s`
  together with at most `s.card + 1` zeros of `g`.
-/

public section

open Set

namespace TauCeti

/-- A function `g : ℝ → ℝ` is affine off the finite set `s` when on every open interval containing
no point of `s` it agrees with some affine function `x ↦ c * x + e`. -/
def AffineOffFinset (g : ℝ → ℝ) (s : Finset ℝ) : Prop :=
  ∀ a b : ℝ, (∀ z ∈ s, z ∉ Ioo a b) → ∃ c e : ℝ, ∀ x ∈ Ioo a b, g x = c * x + e

variable {g h : ℝ → ℝ} {s t : Finset ℝ}

/-- Unfolding `AffineOffFinset`. -/
theorem affineOffFinset_iff :
    AffineOffFinset g s ↔
      ∀ a b : ℝ, (∀ z ∈ s, z ∉ Ioo a b) → ∃ c e : ℝ, ∀ x ∈ Ioo a b, g x = c * x + e :=
  Iff.rfl

/-- On an open interval avoiding the breakpoints, a function affine off them is affine. -/
theorem AffineOffFinset.exists_eq_mul_add (hg : AffineOffFinset g s) {a b : ℝ}
    (hab : ∀ z ∈ s, z ∉ Ioo a b) : ∃ c e : ℝ, ∀ x ∈ Ioo a b, g x = c * x + e :=
  hg a b hab

/-- A function affine off `s` is affine off every finite superset of `s`. -/
theorem AffineOffFinset.mono (hg : AffineOffFinset g s) (hst : s ⊆ t) : AffineOffFinset g t :=
  fun a b hab => hg a b fun z hz => hab z (hst hz)

/-- An affine function is affine off every finite set. -/
@[simp] theorem affineOffFinset_mul_add (c e : ℝ) (s : Finset ℝ) :
    AffineOffFinset (fun x => c * x + e) s :=
  fun _ _ _ => ⟨c, e, fun _ _ => rfl⟩

/-- A constant function is affine off every finite set. -/
@[simp] theorem affineOffFinset_const (e : ℝ) (s : Finset ℝ) : AffineOffFinset (fun _ => e) s :=
  fun _ _ _ => ⟨0, e, fun x _ => by simp⟩

/-- The sum of a function affine off `s` and one affine off `t` is affine off `s ∪ t`. -/
theorem AffineOffFinset.add (hg : AffineOffFinset g s) (hh : AffineOffFinset h t) :
    AffineOffFinset (fun x => g x + h x) (s ∪ t) := by
  intro a b hab
  obtain ⟨c, e, hce⟩ := hg a b fun z hz => hab z (Finset.mem_union_left t hz)
  obtain ⟨c', e', hce'⟩ := hh a b fun z hz => hab z (Finset.mem_union_right s hz)
  exact ⟨c + c', e + e', fun x hx => by simp only [hce x hx, hce' x hx]; ring⟩

/-- A constant multiple of a function affine off `s` is affine off `s`. -/
theorem AffineOffFinset.const_mul (hg : AffineOffFinset g s) (r : ℝ) :
    AffineOffFinset (fun x => r * g x) s := by
  intro a b hab
  obtain ⟨c, e, hce⟩ := hg a b hab
  exact ⟨r * c, r * e, fun x hx => by simp only [hce x hx]; ring⟩

/-- Adding a constant to a function affine off `s` keeps it affine off `s`. -/
theorem AffineOffFinset.add_const (hg : AffineOffFinset g s) (r : ℝ) :
    AffineOffFinset (fun x => g x + r) s := by
  simpa using hg.add (affineOffFinset_const r s)

/-- The negative of a function affine off `s` is affine off `s`. -/
theorem AffineOffFinset.neg (hg : AffineOffFinset g s) : AffineOffFinset (fun x => -g x) s := by
  simpa using hg.const_mul (-1)

/-- The difference of a function affine off `s` and one affine off `t` is affine off `s ∪ t`. -/
theorem AffineOffFinset.sub (hg : AffineOffFinset g s) (hh : AffineOffFinset h t) :
    AffineOffFinset (fun x => g x - h x) (s ∪ t) := by
  simpa [sub_eq_add_neg] using hg.add hh.neg

/-- A finite sum of functions affine off a common set `s` is affine off `s`. -/
theorem AffineOffFinset.sum {ι : Type*} (u : Finset ι) {g : ι → ℝ → ℝ}
    (hg : ∀ i ∈ u, AffineOffFinset (g i) s) : AffineOffFinset (fun x => ∑ i ∈ u, g i x) s := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert i u hi ih =>
    simp only [Finset.sum_insert hi]
    simpa using (hg i (Finset.mem_insert_self i u)).add
      (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))

/-- A function is affine off the empty set exactly when it is affine on the whole line. -/
theorem affineOffFinset_empty_iff :
    AffineOffFinset g ∅ ↔ ∃ c e : ℝ, ∀ x, g x = c * x + e := by
  refine ⟨fun hg => ⟨g 1 - g 0, g 0, fun x => ?_⟩, fun ⟨c, e, hce⟩ => ?_⟩
  · -- On an interval containing `0`, `1` and `x`, the affine function is pinned by `g 0`, `g 1`.
    obtain ⟨c, e, hce⟩ := hg (-(|x| + 2)) (|x| + 2) (by simp)
    have hmem : ∀ y : ℝ, |y| ≤ |x| + 1 → y ∈ Ioo (-(|x| + 2)) (|x| + 2) := fun y hy =>
      ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
    rw [hce x (hmem x (by linarith)), hce 0 (hmem 0 (by rw [abs_zero]; positivity)),
      hce 1 (hmem 1 (by simp [abs_nonneg]))]
    ring
  · simpa [← funext hce] using affineOffFinset_mul_add c e ∅

/-- The zeros of `g` off `s` at which `g` does not vanish identically nearby. On an interval
avoiding `s` where `g` is affine, such a zero is a zero of a nonconstant affine function. -/
private def signChanges (g : ℝ → ℝ) (s : Finset ℝ) : Set ℝ :=
  {z | z ∉ s ∧ g z = 0 ∧ ∀ a b, z ∈ Ioo a b → ∃ x ∈ Ioo a b, g x ≠ 0}

/-- Two sign changes of a function affine off `s` are separated by a point of `s`: the number of
points of `s` below a sign change determines it. -/
private theorem injOn_card_filter_lt_signChanges (hg : AffineOffFinset g s) :
    InjOn (fun z => (s.filter (· < z)).card) (signChanges g s) := by
  -- Two distinct sign changes `z₁ < z₂` with no point of `s` between them lie in an interval
  -- avoiding `s`, where `g` is affine with two zeros, hence zero, contradicting `z₁`.
  suffices key : ∀ z₁ ∈ signChanges g s, ∀ z₂ ∈ signChanges g s, z₁ < z₂ →
      (s.filter (· < z₁)).card ≠ (s.filter (· < z₂)).card by
    intro z₁ hz₁ z₂ hz₂ h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key z₁ hz₁ z₂ hz₂ hlt h
    · exact key z₂ hz₂ z₁ hz₁ hlt h.symm
  rintro z₁ ⟨hz₁s, hgz₁, hz₁⟩ z₂ ⟨hz₂s, hgz₂, -⟩ hlt hcard
  have hsub : s.filter (· < z₁) ⊆ s.filter (· < z₂) :=
    fun w hw => by
      simp only [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, hw.2.trans hlt⟩
  have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
  have hIcc : ∀ w ∈ s, w ∉ Icc z₁ z₂ := by
    intro w hw ⟨h₁, h₂⟩
    have hw₂ : w < z₂ := lt_of_le_of_ne h₂ fun h => hz₂s (h ▸ hw)
    have : w ∈ s.filter (· < z₁) := heq ▸ Finset.mem_filter.2 ⟨hw, hw₂⟩
    exact (Finset.mem_filter.1 this).2.not_ge h₁
  -- Enlarge `[z₁, z₂]` to an open interval `(a, b)` avoiding `s`.
  have hopen : IsOpen (↑s : Set ℝ)ᶜ := s.finite_toSet.isClosed.isOpen_compl
  obtain ⟨a, b₁, hz₁ab, hsub₁⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hopen.mem_nhds hz₁s)
  obtain ⟨a₂, b, hz₂ab, hsub₂⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hopen.mem_nhds hz₂s)
  have hab : ∀ w ∈ s, w ∉ Ioo a b := by
    intro w hw hwab
    rcases le_or_gt w z₁ with h₁ | h₁
    · exact hsub₁ ⟨hwab.1, h₁.trans_lt hz₁ab.2⟩ (Finset.mem_coe.2 hw)
    rcases le_or_gt z₂ w with h₂ | h₂
    · exact hsub₂ ⟨hz₂ab.1.trans_le h₂, hwab.2⟩ (Finset.mem_coe.2 hw)
    · exact hIcc w hw ⟨h₁.le, h₂.le⟩
  obtain ⟨c, e, hce⟩ := hg a b hab
  have hm₁ : z₁ ∈ Ioo a b := ⟨hz₁ab.1, hlt.trans hz₂ab.2⟩
  have hm₂ : z₂ ∈ Ioo a b := ⟨hz₁ab.1.trans hlt, hz₂ab.2⟩
  have h₁ : c * z₁ + e = 0 := (hce z₁ hm₁).symm.trans hgz₁
  have h₂ : c * z₂ + e = 0 := (hce z₂ hm₂).symm.trans hgz₂
  have hc : c = 0 := by
    have : c * (z₂ - z₁) = 0 := by linear_combination h₂ - h₁
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hlt.ne')
  obtain ⟨x, hx, hgx⟩ := hz₁ a b hm₁
  apply hgx
  rw [hce x hx]
  simp only [hc, zero_mul, zero_add] at h₁ ⊢
  exact h₁

/-- A function affine off `s` has at most `s.card + 1` sign changes. -/
private theorem finite_signChanges (hg : AffineOffFinset g s) : (signChanges g s).Finite :=
  Finite.of_injOn (fun _ _ => Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le
    (Finset.card_filter_le s _)))) (injOn_card_filter_lt_signChanges hg)
    (Finset.range (s.card + 1)).finite_toSet

/-- On an open interval avoiding `s` and the sign changes, `g` has a constant sign. -/
private theorem nonneg_or_nonpos_of_forall_notMem (hg : AffineOffFinset g s) {a b : ℝ}
    (hs : ∀ z ∈ s, z ∉ Ioo a b) (hZ : ∀ z ∈ signChanges g s, z ∉ Ioo a b) :
    (∀ x ∈ Ioo a b, 0 ≤ g x) ∨ ∀ x ∈ Ioo a b, g x ≤ 0 := by
  obtain ⟨c, e, hce⟩ := hg a b hs
  by_contra! ⟨⟨x, hx, hgx⟩, ⟨y, hy, hgy⟩⟩
  rw [hce x hx] at hgx
  rw [hce y hy] at hgy
  have hc : c ≠ 0 := by rintro rfl; linarith
  -- The zero `z₀` of the affine function lies strictly between `x` and `y`, so it is a sign
  -- change inside the interval.
  set z₀ := -e / c with hz₀_def
  have hz₀ : c * z₀ + e = 0 := by rw [hz₀_def]; field_simp; ring
  have hmem : z₀ ∈ Ioo a b := by
    rcases lt_or_gt_of_ne hc with hc | hc
    · have h₁ : 0 < -c * (x - z₀) := by linarith
      have h₂ : 0 < -c * (z₀ - y) := by linarith
      have := pos_of_mul_pos_right h₁ (by linarith)
      have := pos_of_mul_pos_right h₂ (by linarith)
      exact ⟨by linarith [hy.1], by linarith [hx.2]⟩
    · have h₁ : 0 < c * (y - z₀) := by linarith
      have h₂ : 0 < c * (z₀ - x) := by linarith
      have := pos_of_mul_pos_right h₁ hc.le
      have := pos_of_mul_pos_right h₂ hc.le
      exact ⟨by linarith [hx.1], by linarith [hy.2]⟩
  refine hZ z₀ ⟨fun h => hs z₀ h hmem, (hce z₀ hmem).trans hz₀, fun a' b' h' => ?_⟩ hmem
  refine ⟨(max a a' + z₀) / 2, ⟨by linarith [le_max_right a a', max_lt hmem.1 h'.1],
    by linarith [h'.2, max_lt hmem.1 h'.1]⟩, ?_⟩
  have hw : (max a a' + z₀) / 2 ∈ Ioo a b :=
    ⟨by linarith [le_max_left a a', max_lt hmem.1 h'.1], by linarith [hmem.2, max_lt hmem.1 h'.1]⟩
  rw [hce _ hw]
  intro h0
  have : c * ((max a a' + z₀) / 2 - z₀) = 0 := by linear_combination h0 - hz₀
  rcases mul_eq_zero.1 this with h | h
  · exact hc h
  · linarith [max_lt hmem.1 h'.1]

/-- If `g` is affine off `s`, then adding at most `s.card + 1` zeros of `g` to `s` cuts the line
into open intervals on each of which `g` is nonnegative or nonpositive. -/
theorem AffineOffFinset.exists_card_le_nonneg_or_nonpos (hg : AffineOffFinset g s) :
    ∃ u : Finset ℝ, u.card ≤ s.card + 1 ∧ (∀ z ∈ u, g z = 0) ∧
      ∀ a b : ℝ, (∀ z ∈ s ∪ u, z ∉ Ioo a b) →
        (∀ x ∈ Ioo a b, 0 ≤ g x) ∨ ∀ x ∈ Ioo a b, g x ≤ 0 := by
  have hfin := finite_signChanges hg
  refine ⟨hfin.toFinset, ?_, fun z hz => ((hfin.mem_toFinset).1 hz).2.1, fun a b hab => ?_⟩
  · simpa using Finset.card_le_card_of_injOn _
      (fun _ _ => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_filter_le s _)))
      (by simpa using injOn_card_filter_lt_signChanges hg)
  · exact nonneg_or_nonpos_of_forall_notMem hg
      (fun z hz => hab z (Finset.mem_union_left _ hz))
      (fun z hz => hab z (Finset.mem_union_right _ ((hfin.mem_toFinset).2 hz)))

/-- If `g` is affine off `s`, then `x ↦ max 0 (g x)` is affine off `s` together with at most
`s.card + 1` zeros of `g`. -/
theorem AffineOffFinset.exists_card_le_max_zero (hg : AffineOffFinset g s) :
    ∃ u : Finset ℝ, u.card ≤ s.card + 1 ∧ (∀ z ∈ u, g z = 0) ∧
      AffineOffFinset (fun x => max 0 (g x)) (s ∪ u) := by
  obtain ⟨u, hcard, hzero, hsign⟩ := hg.exists_card_le_nonneg_or_nonpos
  refine ⟨u, hcard, hzero, fun a b hab => ?_⟩
  obtain ⟨c, e, hce⟩ := (hg.mono Finset.subset_union_left).exists_eq_mul_add hab
  rcases hsign a b hab with h | h
  · exact ⟨c, e, fun x hx => by dsimp only; rw [max_eq_right (h x hx), hce x hx]⟩
  · exact ⟨0, 0, fun x hx => by dsimp only; rw [max_eq_left (h x hx)]; ring⟩

/-- The absolute value is affine off `{0}`. -/
theorem affineOffFinset_abs : AffineOffFinset (fun x => |x|) {0} := by
  intro a b hab
  simp only [Finset.mem_singleton, forall_eq, mem_Ioo, not_and, not_lt] at hab
  by_cases ha : 0 ≤ a
  · exact ⟨1, 0, fun x hx => by dsimp only; rw [abs_of_pos (ha.trans_lt hx.1)]; ring⟩
  · exact ⟨-1, 0, fun x hx => by
      dsimp only; rw [abs_of_neg (hx.2.trans_le (hab (not_le.1 ha)))]; ring⟩

/-- The absolute value is not affine off `∅`. -/
theorem not_affineOffFinset_abs_empty : ¬ AffineOffFinset (fun x => |x|) ∅ := by
  rw [affineOffFinset_empty_iff]
  rintro ⟨c, e, h⟩
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h (-1)
  norm_num at h₀ h₁ h₂
  linarith

end TauCeti
