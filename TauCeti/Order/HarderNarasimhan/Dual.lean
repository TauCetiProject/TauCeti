/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.HarderNarasimhan.Basic
public import TauCeti.Order.LTSeries
import Mathlib.Tactic.Abel

/-!
# Duality of Harder–Narasimhan series

Let `D` be a rank and a degree on a lattice `L` with a greatest element `⊤`. The order dual `Lᵒᵈ`
carries the rank `rank ⊤ - rank x` and the degree `degree x - degree ⊤`. For the lattice of
subbundles `V` of a vector bundle `E` this is the lattice of the subbundles `V^⊥` of the dual
bundle. Duality negates slopes, preserves semistable intervals and reverses Harder–Narasimhan
series. The reversed series is `LTSeries.dual`.

## Main definitions

* `TauCeti.RankDegree.dual`: the rank and degree on the order dual.

## Main results

* `TauCeti.RankDegree.slope_dual`: the slope of `[x, y]` in the order dual is the negative of the
  slope of `[y, x]` in `L`.
* `TauCeti.RankDegree.semistable_dual_iff`: `[x, y]` is semistable in the order dual exactly when
  `[y, x]` is semistable in `L`.
* `TauCeti.RankDegree.slope_dual_step`: the slope of the step `i` of the dual series is the
  negative of the slope of the step `i.rev` of the series.
* `TauCeti.RankDegree.semistable_dual_step_iff`: these two steps are semistable at the same time.
* `TauCeti.RankDegree.isHNSeries_dual_iff`: the dual series is a Harder–Narasimhan series in the
  order dual exactly when the series is one.
* `TauCeti.RankDegree.hnSeries_dual`: the Harder–Narasimhan series of the order dual is the dual
  of the Harder–Narasimhan series.

## References

* Y. André, *Slope filtrations*, Confluentes Math. 1 (2009), §1.
-/

public section

open OrderDual

namespace TauCeti

namespace RankDegree

section Dual

variable {L 𝕜 : Type*} [Lattice L] [OrderTop L] [AddCommGroup 𝕜] [PartialOrder 𝕜]
  [IsOrderedAddMonoid 𝕜]

/-- The rank and degree on the order dual: the rank is `rank ⊤ - rank x` and the degree is
`degree x - degree ⊤`. -/
def dual (D : RankDegree L 𝕜) : RankDegree Lᵒᵈ 𝕜 where
  rank x := D.rank ⊤ - D.rank (ofDual x)
  degree x := D.degree (ofDual x) - D.degree ⊤
  rank_strictMono x y h := Nat.sub_lt_sub_left
    ((D.rank_strictMono (ofDual_lt_ofDual.2 h)).trans_le (D.rank_strictMono.monotone le_top))
    (D.rank_strictMono (ofDual_lt_ofDual.2 h))
  rank_sup_add_rank_inf a b := by
    have h := D.rank_sup_add_rank_inf (ofDual a) (ofDual b)
    have hsup := D.rank_strictMono.monotone (le_top : ofDual a ⊔ ofDual b ≤ ⊤)
    have ha := D.rank_strictMono.monotone (le_top : ofDual a ≤ ⊤)
    have hb := D.rank_strictMono.monotone (le_top : ofDual b ≤ ⊤)
    have hinf := D.rank_strictMono.monotone (inf_le_left.trans le_top :
      ofDual a ⊓ ofDual b ≤ ⊤)
    simp only [ofDual_sup, ofDual_inf]
    omega
  isSubmodular_neg_degree := (isSubmodular_def _).2 fun a b ↦ by
    have h := (D.isSubmodular_neg_degree.add (isSubmodular_const (D.degree ⊤))).apply
      (ofDual a) (ofDual b)
    simp only [ofDual_sup, ofDual_inf] at h ⊢
    convert h using 1 <;> abel

/-- The dual rank of `x` is `rank ⊤ - rank x`. -/
@[simp]
theorem rank_dual (D : RankDegree L 𝕜) (x : Lᵒᵈ) :
    D.dual.rank x = D.rank ⊤ - D.rank (ofDual x) :=
  (rfl)

/-- The dual degree of `x` is `degree x - degree ⊤`. -/
@[simp]
theorem degree_dual (D : RankDegree L 𝕜) (x : Lᵒᵈ) :
    D.dual.degree x = D.degree (ofDual x) - D.degree ⊤ :=
  (rfl)

end Dual

variable {L 𝕜 : Type*} [Lattice L] [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable (D : RankDegree L 𝕜) {p : LTSeries L}

/-! ### Duality -/

section OrderTop

variable [OrderTop L]

/-- Duality negates the slope. -/
@[simp]
theorem slope_dual (x y : Lᵒᵈ) : D.dual.slope x y = -D.slope (ofDual y) (ofDual x) := by
  have h (z : L) : ((D.rank ⊤ - D.rank z : ℕ) : 𝕜) = D.rank ⊤ - D.rank z :=
    Nat.cast_sub (D.rank_strictMono.monotone le_top)
  simp only [slope_def, rank_dual, degree_dual, h, sub_sub_sub_cancel_right,
    sub_sub_sub_cancel_left]
  rw [← neg_div, neg_sub]

/-- Duality preserves semistability. -/
@[simp]
theorem semistable_dual_iff {x y : Lᵒᵈ} :
    D.dual.Semistable x y ↔ D.Semistable (ofDual y) (ofDual x) := by
  rw [semistable_iff, semistable_iff_forall_slope_le]
  simp only [slope_dual, neg_le_neg_iff]
  exact ⟨fun h c h₁ h₂ ↦ h (toDual c) (lt_toDual.2 h₂) (ofDual_le_ofDual.1 h₁),
    fun h c h₁ h₂ ↦ h (ofDual c) (ofDual_le_ofDual.2 h₂) (ofDual_lt_ofDual.2 h₁)⟩

/-- The slope of the step `i` of the dual series is the negative of the slope of the step `i.rev`
of the series. -/
theorem slope_dual_step (p : LTSeries L) (i : Fin p.length) :
    D.dual.slope (p.dual i.castSucc) (p.dual i.succ) =
      -D.slope (p i.rev.castSucc) (p i.rev.succ) := by
  simp only [LTSeries.dual_apply, Fin.rev_castSucc, Fin.rev_succ, slope_dual,
    ofDual_toDual]

/-- The step `i` of the dual series is semistable exactly when the step `i.rev` of the series
is. -/
theorem semistable_dual_step_iff (p : LTSeries L) (i : Fin p.length) :
    D.dual.Semistable (p.dual i.castSucc) (p.dual i.succ) ↔
      D.Semistable (p i.rev.castSucc) (p i.rev.succ) := by
  simp only [LTSeries.dual_apply, Fin.rev_castSucc, Fin.rev_succ, semistable_dual_iff,
    ofDual_toDual]

/-- A series is a Harder–Narasimhan series exactly when its dual series is one. -/
@[simp]
theorem isHNSeries_dual_iff : D.dual.IsHNSeries p.dual ↔ D.IsHNSeries p := by
  -- `p.dual.length` is `p.length` by definition, so the steps of `p.dual` are indexed by
  -- `Fin p.length` below. The two `have` state the slopes with these indices.
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have := (D.semistable_dual_step_iff p i.rev).1 (h.semistable i.rev)
      rwa [Fin.rev_rev] at this
    · have h' : D.dual.slope (p.dual i.rev.castSucc) (p.dual i.rev.succ) <
          D.dual.slope (p.dual j.rev.castSucc) (p.dual j.rev.succ) :=
        h.strictAnti_slope (Fin.rev_lt_rev.2 hij)
      rwa [slope_dual_step, slope_dual_step, Fin.rev_rev, Fin.rev_rev, neg_lt_neg_iff] at h'
  · intro h
    refine ⟨fun (i : Fin p.length) ↦ (D.semistable_dual_step_iff p i).2 (h.semistable i.rev),
      fun (i j : Fin p.length) hij ↦ ?_⟩
    have h' : D.dual.slope (p.dual j.castSucc) (p.dual j.succ) <
        D.dual.slope (p.dual i.castSucc) (p.dual i.succ) := by
      rw [slope_dual_step, slope_dual_step, neg_lt_neg_iff]
      exact h.strictAnti_slope (Fin.rev_lt_rev.2 hij)
    exact h'

/-- The Harder–Narasimhan series of an interval in the order dual is the dual of the
Harder–Narasimhan series of the interval in `L`. -/
@[simp]
theorem hnSeries_dual {x y : Lᵒᵈ} (h : x ≤ y) :
    D.dual.hnSeries h = (D.hnSeries (ofDual_le_ofDual.2 h)).dual :=
  (D.dual.isHNSeries_hnSeries h).eq (D.isHNSeries_dual_iff.2 (D.isHNSeries_hnSeries _))
    (by simp) (by simp)

end OrderTop

end RankDegree

end TauCeti
