/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Function
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Interval.Set.OrdConnectedComponent
import Mathlib.Data.Set.Card
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Order.Interval.Finset.Basic

/-!
# Finite breakpoint sets for real functions

`AffineOffFinset` records affine agreement on open intervals avoiding a finite set.
It is preserved by enlarging this set or taking linear combinations. The empty set
characterizes globally affine functions by `affineOffFinset_empty_iff`.
`AffineOffFinset.exists_superset_max_zero` shows that if `g` is affine off `s`, then
`fun x => max 0 (g x)` is affine off a finite superset of `s` with at most `2 * s.card + 1` points.
-/

public section

open Set
open scoped Interval

namespace TauCeti

/-- `AffineOffFinset g s` means that on each open interval disjoint from `s`,
the function `g` agrees with a map of the form `fun x => c * x + e`. -/
def AffineOffFinset (g : ℝ → ℝ) (s : Finset ℝ) : Prop :=
  ∀ ⦃a b : ℝ⦄, Disjoint (Ioo a b) (s : Set ℝ) →
    ∃ c e : ℝ, EqOn g (fun x => c * x + e) (Ioo a b)

-- Not `@[simp]`: leave the predicate intact for the closure lemmas.
/-- `AffineOffFinset` is equivalent to affine agreement on each disjoint open interval. -/
theorem affineOffFinset_iff {g : ℝ → ℝ} {s : Finset ℝ} :
    AffineOffFinset g s ↔
      ∀ ⦃a b : ℝ⦄, Disjoint (Ioo a b) (s : Set ℝ) →
        ∃ c e : ℝ, EqOn g (fun x => c * x + e) (Ioo a b) :=
  Iff.rfl

/-- An affine function is `AffineOffFinset` for any allowed breakpoint set. -/
@[simp]
theorem AffineOffFinset.affine (c e : ℝ) (s : Finset ℝ) :
    AffineOffFinset (fun x => c * x + e) s := by
  apply affineOffFinset_iff.mpr
  intro _ _ _
  exact ⟨c, e, eqOn_refl _ _⟩

/-- A function is `AffineOffFinset` for the empty set exactly when it is globally affine. -/
@[simp]
theorem affineOffFinset_empty_iff {g : ℝ → ℝ} :
    AffineOffFinset g ∅ ↔ ∃ c e : ℝ, g = (fun x => c * x + e) := by
  constructor
  · intro hg
    refine ⟨g 1 - g 0, g 0, ?_⟩
    funext x
    -- Use one interval containing `0`, `1`, and `x` to compute both coefficients.
    let r : ℝ := |x| + 2
    have hr : 1 < r := by dsimp [r]; linarith [abs_nonneg x]
    have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, by linarith⟩
    have h1 : (1 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
    have hx : x ∈ Ioo (-r) r := by
      dsimp [r]
      exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
    obtain ⟨c, e, heq⟩ :=
      (affineOffFinset_iff.mp hg) (a := -r) (b := r) (by simp)
    have he : g 0 = e := by simpa only [mul_zero, zero_add] using heq h0
    have hc : g 1 = c + e := by simpa only [mul_one] using heq h1
    have hs : c = g 1 - g 0 := by linarith
    calc
      g x = c * x + e := heq hx
      _ = (g 1 - g 0) * x + g 0 := by rw [hs, ← he]
  · rintro ⟨c, e, rfl⟩
    exact AffineOffFinset.affine c e ∅

/-- Enlarging the allowed breakpoint set from `s` to `t` preserves `AffineOffFinset`. -/
theorem AffineOffFinset.mono {g : ℝ → ℝ} {s t : Finset ℝ}
    (hg : AffineOffFinset g s) (hst : s ⊆ t) : AffineOffFinset g t := by
  apply affineOffFinset_iff.mpr
  intro a b hab
  have hsub : (s : Set ℝ) ⊆ (t : Set ℝ) := Finset.coe_subset.mpr hst
  exact (affineOffFinset_iff.mp hg) (hab.mono_right hsub)

/-- A linear combination of `g` and `h` is affine off the union of their allowed
breakpoint sets `s` and `t`. -/
theorem AffineOffFinset.mul_add_mul {g h : ℝ → ℝ} {s t : Finset ℝ}
    (hg : AffineOffFinset g s) (hh : AffineOffFinset h t) (u v : ℝ) :
    AffineOffFinset (fun x => u * g x + v * h x) (s ∪ t) := by
  have hg_union : AffineOffFinset g (s ∪ t) := hg.mono Finset.subset_union_left
  have hh_union : AffineOffFinset h (s ∪ t) := hh.mono Finset.subset_union_right
  intro a b hab
  obtain ⟨c, e, hg_eq⟩ := hg_union hab
  obtain ⟨d, f, hh_eq⟩ := hh_union hab
  refine ⟨u * c + v * d, u * e + v * f, ?_⟩
  intro x hx
  calc
    u * g x + v * h x = u * (c * x + e) + v * (d * x + f) := by
      rw [hg_eq hx, hh_eq hx]
    _ = (u * c + v * d) * x + (u * e + v * f) := by ring

/-- Absolute value is affine on intervals avoiding its breakpoint at zero. -/
example : AffineOffFinset (fun x => |x|) {0} := by
  intro a b hab
  by_cases ha : 0 ≤ a
  · refine ⟨1, 0, ?_⟩
    intro x hx
    simpa only [one_mul, add_zero] using abs_of_nonneg (ha.trans hx.1.le)
  · have hb : b ≤ 0 := by
      by_contra! hb
      exact Set.disjoint_left.mp hab ⟨lt_of_not_ge ha, hb⟩ (by simp)
    refine ⟨-1, 0, ?_⟩
    intro x hx
    simpa only [neg_mul, one_mul, add_zero] using abs_of_nonpos (hx.2.le.trans hb)

/-- Absolute value is not `AffineOffFinset` for the empty set. -/
example : ¬ AffineOffFinset (fun x => |x|) ∅ := by
  intro h
  obtain ⟨c, e, heq⟩ := affineOffFinset_empty_iff.mp h
  have hneg := congrFun heq (-1)
  have hzero := congrFun heq 0
  have hpos := congrFun heq 1
  norm_num at hneg hzero hpos
  linarith

/-- An `AffineOffFinset` function agrees with an affine map on a closed interval
disjoint from its breakpoint set. -/
theorem AffineOffFinset.exists_eqOn_Icc {g : ℝ → ℝ} {s : Finset ℝ} (hg : AffineOffFinset g s)
    {a b : ℝ} (hab : Disjoint (Icc a b) (s : Set ℝ)) :
    ∃ c e : ℝ, EqOn g (fun x => c * x + e) (Icc a b) := by
  by_cases hab_le : a ≤ b
  · have hopen : IsOpen ((s : Set ℝ)ᶜ) := s.finite_toSet.isClosed.isOpen_compl
    have ha : a ∈ (s : Set ℝ)ᶜ := fun h => disjoint_left.mp hab ⟨le_rfl, hab_le⟩ h
    have hb : b ∈ (s : Set ℝ)ᶜ := fun h => disjoint_left.mp hab ⟨hab_le, le_rfl⟩ h
    obtain ⟨l, u, ⟨hal, hau⟩, hleft⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hopen.mem_nhds ha)
    obtain ⟨v, r, ⟨hbv, hbr⟩, hright⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hopen.mem_nhds hb)
    have hd : Disjoint (Ioo l r) (s : Set ℝ) := by
      refine disjoint_left.mpr fun x hx hxs => ?_
      by_cases hxa : x < a
      · exact hleft ⟨hx.1, hxa.trans hau⟩ hxs
      by_cases hbx : b < x
      · exact hright ⟨hbv.trans hbx, hx.2⟩ hxs
      exact disjoint_left.mp hab ⟨le_of_not_gt hxa, le_of_not_gt hbx⟩ hxs
    obtain ⟨c, e, heq⟩ := affineOffFinset_iff.mp hg hd
    exact ⟨c, e, fun x hx => heq ⟨hal.trans_le hx.1, hx.2.trans_lt hbr⟩⟩
  · exact ⟨0, 0, fun x hx => (hab_le (hx.1.trans hx.2)).elim⟩

/-- An `AffineOffFinset` function agrees with one affine map on each order-connected
set disjoint from the breakpoints, including unbounded intervals. -/
theorem AffineOffFinset.exists_eqOn_of_ordConnected {g : ℝ → ℝ} {s : Finset ℝ}
    (hg : AffineOffFinset g s) {U : Set ℝ} (hU : OrdConnected U)
    (hs : Disjoint U (s : Set ℝ)) : ∃ c e : ℝ, EqOn g (fun x => c * x + e) U := by
  by_cases h : ∃ x ∈ U, ∃ y ∈ U, x ≠ y
  · obtain ⟨x, hx, y, hy, hxy⟩ := h
    obtain ⟨c, e, heq⟩ := hg.exists_eqOn_Icc (hs.mono_left (hU.uIcc_subset hx hy))
    refine ⟨c, e, fun z hz => ?_⟩
    have hl : min (min x y) z ∈ U := min_rec' (· ∈ U) (min_rec' (· ∈ U) hx hy) hz
    have hr : max (max x y) z ∈ U := max_rec' (· ∈ U) (max_rec' (· ∈ U) hx hy) hz
    obtain ⟨d, f, heq'⟩ := hg.exists_eqOn_Icc (hs.mono_left (hU.out hl hr))
    have hx' : c * x + e = d * x + f := (heq left_mem_uIcc).symm.trans
      (heq' ⟨le_trans (min_le_left _ _) (min_le_left x y),
        le_trans (le_max_left x y) (le_max_left _ _)⟩)
    have hy' : c * y + e = d * y + f := (heq right_mem_uIcc).symm.trans
      (heq' ⟨le_trans (min_le_left _ _) (min_le_right x y),
        le_trans (le_max_right x y) (le_max_left _ _)⟩)
    have hmul : (c - d) * (x - y) = 0 := by linarith only [hx', hy']
    have hcd : c = d := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hxy))
    have hef : e = f := add_left_cancel (hcd ▸ hx')
    rw [hcd, hef]
    exact heq' ⟨min_le_right _ _, le_max_right _ _⟩
  · push Not at h
    rcases U.eq_empty_or_nonempty with hUe | ⟨x, hx⟩
    · subst U
      exact ⟨0, 0, fun _ hz => hz.elim⟩
    · exact ⟨0, g x, fun z hz => by simp only [zero_mul, zero_add, h z hz x hx]⟩

/-- An `AffineOffFinset` function is injective on any order-connected set disjoint
from its breakpoints on which it is nonconstant. -/
theorem AffineOffFinset.injOn_of_nonconstant {g : ℝ → ℝ} {s : Finset ℝ}
    (hg : AffineOffFinset g s) {U : Set ℝ} (hU : OrdConnected U)
    (hs : Disjoint U (s : Set ℝ)) (hne : ∃ x ∈ U, ∃ y ∈ U, g x ≠ g y) : InjOn g U := by
  obtain ⟨c, e, heq⟩ := hg.exists_eqOn_of_ordConnected hU hs
  have hc : c ≠ 0 := by
    intro hc
    obtain ⟨x, hx, y, hy, hxy⟩ := hne
    exact hxy (by simp only [heq hx, heq hy, hc, zero_mul])
  intro x hx y hy hxy
  rw [heq hx, heq hy] at hxy
  exact mul_left_cancel₀ hc (add_right_cancel hxy)

/-- The zeros of an `AffineOffFinset` function on nonconstant complementary
intervals form a finite set with at most `s.card + 1` elements. -/
theorem AffineOffFinset.exists_finset_nonconstant_zeros {g : ℝ → ℝ} {s : Finset ℝ}
    (hg : AffineOffFinset g s) :
    ∃ r : Finset ℝ, r.card ≤ s.card + 1 ∧ ∀ x, x ∈ r ↔
      g x = 0 ∧ ∃ y ∈ ordConnectedComponent (s : Set ℝ)ᶜ x, g y ≠ 0 := by
  classical
  let R : Set ℝ := {x | g x = 0 ∧ ∃ y ∈ ordConnectedComponent (s : Set ℝ)ᶜ x, g y ≠ 0}
  let rank : ℝ → ℕ := fun x => (s.filter (· < x)).card
  have hrank : MapsTo rank R (Finset.range (s.card + 1) : Set ℕ) := by
    intro x _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le _ _))
  have hdisj : Disjoint R (s : Set ℝ) := disjoint_left.mpr fun x hx => by
    obtain ⟨_, y, hy, _⟩ := hx
    exact (mem_ordConnectedComponent.mp hy) left_mem_uIcc
  have hinj : InjOn rank R := s.injOn_card_filter_lt_of_uIcc_subset_compl_imp_eq hdisj (by
    intro x y hx hy hseg
    obtain ⟨hx0, w, hw, hw0⟩ := hx
    have hxc : x ∈ ordConnectedComponent (s : Set ℝ)ᶜ x :=
      self_mem_ordConnectedComponent.mpr (hseg left_mem_uIcc)
    have hcomp : Disjoint (ordConnectedComponent (s : Set ℝ)ᶜ x) (s : Set ℝ) :=
      disjoint_compl_left.mono_left ordConnectedComponent_subset
    have hne : g x ≠ g w := fun h => hw0 (h.symm.trans hx0)
    exact hg.injOn_of_nonconstant inferInstance hcomp ⟨x, hxc, w, hw, hne⟩
      hxc (mem_ordConnectedComponent.mpr hseg) (hx0.trans hy.1.symm))
  have hfin : R.Finite := Finite.of_injOn hrank hinj (Finset.finite_toSet _)
  have hcard := ncard_le_ncard_of_injOn rank hrank hinj (Finset.finite_toSet _)
  refine ⟨hfin.toFinset, ?_, fun x => hfin.mem_toFinset⟩
  simpa only [ncard_eq_toFinset_card R hfin, ncard_coe_finset, Finset.card_range] using hcard

/-- If `g` is affine off `s`, then `fun x => max 0 (g x)` is affine off some finite
superset of `s` with at most `2 * s.card + 1` points. -/
theorem AffineOffFinset.exists_superset_max_zero {g : ℝ → ℝ} {s : Finset ℝ}
    (hg : AffineOffFinset g s) :
    ∃ t : Finset ℝ, s ⊆ t ∧ t.card ≤ 2 * s.card + 1 ∧
      AffineOffFinset (fun x => max 0 (g x)) t := by
  classical
  obtain ⟨r, hr, hroot⟩ := hg.exists_finset_nonconstant_zeros
  have hcard : (s ∪ r).card ≤ 2 * s.card + 1 := by
    have h := Finset.card_union_le s r
    lia
  refine ⟨s ∪ r, Finset.subset_union_left, hcard, affineOffFinset_iff.mpr ?_⟩
  intro a b hab
  obtain ⟨c, e, heq⟩ := affineOffFinset_iff.mp (hg.mono Finset.subset_union_left) hab
  by_cases hn : ∀ x ∈ Ioo a b, 0 ≤ g x
  · exact ⟨c, e, fun x hx => (max_eq_right (hn x hx)).trans (heq hx)⟩
  push Not at hn
  obtain ⟨x, hx, hgx⟩ := hn
  refine ⟨0, 0, fun y hy => ?_⟩
  have hgy : g y ≤ 0 := by
    by_contra! hpos
    have hseg : [[x, y]] ⊆ Ioo a b := ordConnected_Ioo.uIcc_subset hx hy
    have hc : ContinuousOn (fun z : ℝ => c * z + e) [[x, y]] := by fun_prop
    obtain ⟨z, hz, hz0⟩ := intermediate_value_uIcc (hc.congr (heq.mono hseg))
      (mem_uIcc_of_le hgx.le hpos.le)
    have havoid : Ioo a b ⊆ (s : Set ℝ)ᶜ := fun _ h hws =>
      disjoint_left.mp hab h (Finset.mem_union_left r hws)
    have hzr : z ∈ r := (hroot z).mpr
      ⟨hz0, x, subset_ordConnectedComponent (hseg hz) havoid hx, ne_of_lt hgx⟩
    exact disjoint_left.mp hab (hseg hz) (Finset.mem_union_right s hzr)
  simp only [max_eq_left hgy, zero_mul, add_zero]

end TauCeti
