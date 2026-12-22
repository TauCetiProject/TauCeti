/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.HarderNarasimhan.Basic
public import TauCeti.Order.LTSeries.Dual
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Duality of Harder–Narasimhan series

Let `D` be a rank and a degree on a lattice `L` with a greatest element `⊤`. The order dual `Lᵒᵈ`
carries the rank `rank ⊤ - rank x` and the degree `degree x - degree ⊤`. For the lattice of
subbundles `V` of a vector bundle `E` this is the lattice of the subbundles `V^⊥` of the dual
bundle. Duality negates slopes, preserves semistable intervals and reverses Harder–Narasimhan
series.

The file also compares the last step of a Harder–Narasimhan series with the other quotients. This
is dual to the maximality of the first step. It is proved directly, because the lattice need not
have a greatest element.

## Main definitions

* `TauCeti.RankDegree.dual`: the rank and degree on the order dual.

## Main results

* `TauCeti.RankDegree.semistable_iff_forall_slope_le`: `[a, b]` is semistable exactly when
  `[c, b]` has at least the slope of `[a, b]` for every `c` in `[a, b)`.
* `TauCeti.RankDegree.slope_dual`: the slope of `[b, a]` in the order dual is the negative of the
  slope of `[a, b]`.
* `TauCeti.RankDegree.semistable_dual_iff`: `[b, a]` is semistable in the order dual exactly when
  `[a, b]` is semistable.
* `TauCeti.RankDegree.isHNSeries_dual_iff`: the reversed series is a Harder–Narasimhan series in
  the order dual exactly when the series is one.
* `TauCeti.RankDegree.IsHNSeries.slope_eraseLast_last_le`: the last step of a Harder–Narasimhan
  series `p` has at most the slope of `[c, p.last]`, for every `c` in `[p.head, p.last)`.
* `TauCeti.RankDegree.IsHNSeries.eraseLast_last_le_of_slope_eq`: if these slopes are equal, the
  next-to-last term of `p` is at most `c`.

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
    have h := D.isSubmodular_neg_degree.apply (ofDual a) (ofDual b)
    have key (s t : 𝕜) : -(s - D.degree ⊤) + -(t - D.degree ⊤) =
        -s + -t + (D.degree ⊤ + D.degree ⊤) := by abel
    simp only [ofDual_sup, ofDual_inf, key]
    rw [add_comm (-D.degree (ofDual a ⊓ ofDual b))]
    exact add_le_add_left h _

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
variable (D : RankDegree L 𝕜) {a b c : L} {p : LTSeries L}

/-! ### Semistability and quotients -/

/-- The interval `[a, b]` is semistable exactly when every `c ∈ [a, b)` has slope up to `b` at
least the slope of `[a, b]`. -/
theorem semistable_iff_forall_slope_le :
    D.Semistable a b ↔ ∀ c, a ≤ c → c < b → D.slope a b ≤ D.slope c b := by
  rw [semistable_iff]
  constructor
  · intro h c hac hcb
    rcases hac.lt_or_eq with hac | rfl
    · have h1 := D.degree_sub_degree_eq_slope_mul (hac.le.trans hcb.le)
      have h2 := (D.slope_le_iff hac).1 (h c hac hcb.le)
      exact (D.le_slope_iff hcb).2 (by linarith)
    · exact le_rfl
  · intro h c hac hcb
    rcases hcb.lt_or_eq with hcb | rfl
    · have h1 := D.degree_sub_degree_eq_slope_mul (hac.le.trans hcb.le)
      have h2 := (D.le_slope_iff hcb).1 (h c hac.le hcb)
      exact (D.slope_le_iff hac).2 (by linarith)
    · exact le_rfl

/-- If `[a, b]` is semistable, then for every `c` the degree difference between `c ⊔ a` and
`c ⊔ b` is at least the slope of `[a, b]` times the rank difference. -/
theorem Semistable.slope_mul_rank_sup_sub_le {D : RankDegree L 𝕜} (h : D.Semistable a b)
    (hab : a ≤ b) (c : L) :
    D.slope a b * (D.rank (c ⊔ b) - D.rank (c ⊔ a)) ≤ D.degree (c ⊔ b) - D.degree (c ⊔ a) := by
  set x := (c ⊔ a) ⊓ b with hx
  have hsup : (c ⊔ a) ⊔ b = c ⊔ b := by rw [sup_assoc, sup_eq_right.2 hab]
  have hr := D.cast_rank_sup_add_cast_rank_inf (c ⊔ a) b
  have hd := D.degree_add_degree_le (c ⊔ a) b
  rw [hsup, ← hx] at hr hd
  have hq : D.slope a b * (D.rank b - D.rank x) ≤ D.degree b - D.degree x := by
    rcases (inf_le_right : x ≤ b).lt_or_eq with hlt | heq
    · exact (D.le_slope_iff hlt).1
        ((D.semistable_iff_forall_slope_le.1 h) x (le_inf le_sup_right hab) hlt)
    · have hxb : x = b := heq
      rw [hxb, sub_self, sub_self, mul_zero]
  have hrk : (D.rank (c ⊔ b) : 𝕜) - D.rank (c ⊔ a) = D.rank b - D.rank x := by linarith
  rw [hrk]
  linarith

/-! ### Duality -/

section OrderTop

variable [OrderTop L]

/-- Duality negates the slope. -/
@[simp]
theorem slope_dual (a b : L) : D.dual.slope (toDual b) (toDual a) = -D.slope a b := by
  have h (x : L) : ((D.rank ⊤ - D.rank x : ℕ) : 𝕜) = D.rank ⊤ - D.rank x :=
    Nat.cast_sub (D.rank_strictMono.monotone le_top)
  simp only [slope_def, rank_dual, degree_dual, ofDual_toDual, h, sub_sub_sub_cancel_right,
    sub_sub_sub_cancel_left]
  rw [← neg_div, neg_sub]

/-- Duality preserves semistability. -/
@[simp]
theorem semistable_dual_iff : D.dual.Semistable (toDual b) (toDual a) ↔ D.Semistable a b := by
  rw [semistable_iff, semistable_iff_forall_slope_le, OrderDual.forall]
  simp only [toDual_lt_toDual, toDual_le_toDual, slope_dual, neg_le_neg_iff]
  exact ⟨fun h c h₁ h₂ ↦ h c h₂ h₁, fun h c h₁ h₂ ↦ h c h₂ h₁⟩

/-- The slope of the step `i` of the dual series is the negative of the slope of the step `i.rev`
of the series. -/
theorem slope_dual_step (p : LTSeries L) (i : Fin p.length) :
    D.dual.slope (p.dual i.castSucc) (p.dual i.succ) =
      -D.slope (p i.rev.castSucc) (p i.rev.succ) := by
  simp only [LTSeries.dual_apply, Fin.rev_castSucc, Fin.rev_succ, slope_dual]

/-- The step `i` of the dual series is semistable exactly when the step `i.rev` of the series
is. -/
theorem semistable_dual_step_iff (p : LTSeries L) (i : Fin p.length) :
    D.dual.Semistable (p.dual i.castSucc) (p.dual i.succ) ↔
      D.Semistable (p i.rev.castSucc) (p i.rev.succ) := by
  simp only [LTSeries.dual_apply, Fin.rev_castSucc, Fin.rev_succ, semistable_dual_iff]

/-- A series is a Harder–Narasimhan series exactly when its dual series is one. -/
@[simp]
theorem isHNSeries_dual_iff : D.dual.IsHNSeries p.dual ↔ D.IsHNSeries p := by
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

end OrderTop

/-! ### The last step of a Harder–Narasimhan series -/

namespace IsHNSeries

variable {D}

/-- Adding the terms of the series to `c` one step at a time, the degree grows by at least the
slope of the step `j` times the rank, up to the step `j`. Before the last term, equality holds only
if nothing was added. -/
private theorem slope_mul_rank_sup_le (hp : D.IsHNSeries p) (hac : p.head ≤ c)
    (j : Fin p.length) (k : Fin (p.length + 1)) (hk : k ≤ j.castSucc) :
    D.slope (p j.castSucc) (p j.succ) * (D.rank (c ⊔ p k) - D.rank c) ≤
        D.degree (c ⊔ p k) - D.degree c ∧
      (D.degree (c ⊔ p k) - D.degree c =
        D.slope (p j.castSucc) (p j.succ) * (D.rank (c ⊔ p k) - D.rank c) → c ⊔ p k = c) := by
  induction k using Fin.induction with
  | zero =>
    have h0 : c ⊔ p 0 = c := sup_eq_left.2 hac
    simp [h0]
  | succ i ih =>
    have hij : i < j := Fin.castSucc_lt_castSucc_iff.1 (i.castSucc_lt_succ.trans_le hk)
    obtain ⟨ih1, ih2⟩ := ih (i.castSucc_lt_succ.le.trans hk)
    have hle : c ⊔ p i.castSucc ≤ c ⊔ p i.succ := sup_le_sup_left (p.step i).le c
    have hμ : D.slope (p j.castSucc) (p j.succ) < D.slope (p i.castSucc) (p i.succ) :=
      hp.strictAnti_slope hij
    have hstep := (hp.semistable i).slope_mul_rank_sup_sub_le (p.step i).le c
    have hr := D.cast_rank_sub_cast_rank_nonneg hle
    have hmul := mul_le_mul_of_nonneg_right hμ.le hr
    refine ⟨by linarith, fun heq ↦ ?_⟩
    have h0 : (D.rank (c ⊔ p i.succ) : 𝕜) - D.rank (c ⊔ p i.castSucc) ≤ 0 :=
      le_of_mul_le_mul_left (a := D.slope (p i.castSucc) (p i.succ) -
        D.slope (p j.castSucc) (p j.succ)) (by linarith) (sub_pos.2 hμ)
    rw [← D.eq_of_le_of_rank_le hle (Nat.cast_le.1 (sub_nonpos.1 h0))] at heq ⊢
    exact ih2 heq

/-- The two parts of the estimate for the step `j` ending at the end of the series. -/
private theorem slope_mul_rank_last_sub_le (hp : D.IsHNSeries p) (hac : p.head ≤ c)
    (hcb : c ≤ p.last) (j : Fin p.length) (hj : p j.succ = p.last) :
    D.slope (p j.castSucc) p.last * (D.rank p.last - D.rank c) ≤ D.degree p.last - D.degree c ∧
      (D.degree p.last - D.degree c =
        D.slope (p j.castSucc) p.last * (D.rank p.last - D.rank c) → p j.castSucc ≤ c) := by
  obtain ⟨h1, h2⟩ := hp.slope_mul_rank_sup_le hac j j.castSucc le_rfl
  have hstep := (hp.semistable j).slope_mul_rank_sup_sub_le (p.step j).le c
  rw [hj] at h1 h2 hstep
  rw [sup_eq_right.2 hcb] at hstep
  refine ⟨by linarith, fun heq ↦ sup_eq_left.1 (h2 (by linarith))⟩

/-- A chain from `p.head` to a larger last term has a last step, from `p.eraseLast.last`. -/
private theorem exists_last_step (h : p.head < p.last) :
    ∃ j : Fin p.length, p j.succ = p.last ∧ p j.castSucc = p.eraseLast.last := by
  have hlen : p.length ≠ 0 := fun h0 ↦ h.ne (congrArg p (Fin.ext (by simp [h0])))
  refine ⟨⟨p.length - 1, by omega⟩, congrArg p (Fin.ext ?_), ?_⟩
  · simp only [Fin.val_succ, Fin.val_last]
    omega
  · exact (p.last_eraseLast).symm

/-- The last step of a Harder–Narasimhan series has the least slope among the quotients: for `c`
in `[p.head, p.last)`, its slope is at most the slope of `[c, p.last]`. -/
theorem slope_eraseLast_last_le (hp : D.IsHNSeries p) (hac : p.head ≤ c) (hc : c < p.last) :
    D.slope p.eraseLast.last p.last ≤ D.slope c p.last := by
  obtain ⟨j, hj, hj'⟩ := exists_last_step (hac.trans_lt hc)
  rw [← hj', D.le_slope_iff hc]
  exact (hp.slope_mul_rank_last_sub_le hac hc.le j hj).1

/-- If `[c, p.last]` has the slope of the last step of a Harder–Narasimhan series, then the
next-to-last term of the series is at most `c`. For subbundles this says that the quotient of least
slope and largest rank is the last one. -/
theorem eraseLast_last_le_of_slope_eq (hp : D.IsHNSeries p) (hac : p.head ≤ c) (hc : c ≤ p.last)
    (h : D.slope c p.last = D.slope p.eraseLast.last p.last) : p.eraseLast.last ≤ c := by
  rcases hc.lt_or_eq with hc | rfl
  swap
  · exact p.last_eraseLast.trans_le (p.monotone (Fin.le_last _))
  obtain ⟨j, hj, hj'⟩ := exists_last_step (hac.trans_lt hc)
  rw [← hj'] at h ⊢
  exact (hp.slope_mul_rank_last_sub_le hac hc.le j hj).2
    (h ▸ D.degree_sub_degree_eq_slope_mul hc.le)

end IsHNSeries

end RankDegree

end TauCeti
