/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.HarderNarasimhan.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The maximal slope of an interval

Let `D` be a rank and a degree on a lattice `L` (`TauCeti.RankDegree`). The maximal slope of an
interval `[a, b]` with `a < b` is the largest slope `μ(a, c)` of an element `c ∈ (a, b]`. It is
attained, by the maximal destabilizing element of the interval, and it is the first slope of the
Harder–Narasimhan series. For the lattice of saturated subbundles of a vector bundle `E` this is
the number usually written `μ_max(E)`.

The main result bounds the maximal slope of an extension: for `c ∈ [a, b]` the maximal slope of
`[a, b]` is at most the larger of the maximal slopes of `[a, c]` and `[c, b]`. If `[a, b]` is a
direct sum, that is, `c ⊔ d = b`, `c ⊓ d = a` and the degrees add up, then its maximal slope is
the larger of the maximal slopes of `[a, c]` and `[a, d]`.

## Main definitions

* `TauCeti.RankDegree.maxSlope`: the maximal slope of an interval.

## Main results

* `TauCeti.RankDegree.isGreatest_maxSlope`: it is the greatest slope over `a` on `(a, b]`.
* `TauCeti.RankDegree.maxSlope_le_iff_degree_sub_le`: a bound for the maximal slope is a linear
  bound for the degree in terms of the rank.
* `TauCeti.RankDegree.semistable_iff_maxSlope_eq`: an interval is semistable exactly when its
  maximal slope is its slope.
* `TauCeti.RankDegree.maxSlope_le_max`: the maximal slope of an extension.
* `TauCeti.RankDegree.maxSlope_sup_eq_max`: the maximal slope of a direct sum.
* `TauCeti.RankDegree.IsHNSeries.maxSlope_eq`: the maximal slope is the first slope of a
  Harder–Narasimhan series.

## References

* J.-B. Bost, *Algebraic leaves of algebraic foliations over number fields*, Publ. Math. IHÉS 93
  (2001), §4.1.
* Y. André, *Slope filtrations*, Confluentes Math. 1 (2009), §1.
-/

public section

namespace TauCeti

namespace RankDegree

variable {L 𝕜 : Type*} [Lattice L] [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable (D : RankDegree L 𝕜) {a b c d : L} {μ : 𝕜}

open scoped Classical in
/-- The maximal slope of the interval `[a, b]`: the largest slope over `a` of an element of
`(a, b]`. It is meaningful for `a < b`; otherwise it is `0`. -/
noncomputable def maxSlope (a b : L) : 𝕜 :=
  if h : a < b then D.slope a (D.maxDestabilizing h) else 0

/-- The defining equation of the maximal slope: for `a < b` it is the slope over `a` of the maximal
destabilizing element of `[a, b]`. -/
theorem maxSlope_of_lt (hab : a < b) : D.maxSlope a b = D.slope a (D.maxDestabilizing hab) :=
  dite_eq_left hab

/-- The maximal slope of an interval without elements above its start is `0`. -/
theorem maxSlope_of_not_lt (h : ¬ a < b) : D.maxSlope a b = 0 :=
  dite_eq_right h

/-- The maximal slope of the interval `[a, a]` is `0`. -/
@[simp]
theorem maxSlope_self (a : L) : D.maxSlope a a = 0 :=
  D.maxSlope_of_not_lt (lt_irrefl a)

/-- The maximal slope is the slope of the maximal destabilizing element. -/
theorem IsMaxDestabilizing.maxSlope_eq {D : RankDegree L 𝕜} (h : D.IsMaxDestabilizing a b c) :
    D.maxSlope a b = D.slope a c := by
  rw [D.maxSlope_of_lt (h.left_lt.trans_le h.le_right), ← h.eq_maxDestabilizing]

/-- The maximal slope of `[a, b]` is the greatest slope over `a` of an element of `(a, b]`. -/
theorem isGreatest_maxSlope (hab : a < b) :
    IsGreatest (D.slope a '' Set.Ioc a b) (D.maxSlope a b) := by
  have h := D.isMaxDestabilizing_maxDestabilizing hab
  rw [D.maxSlope_of_lt hab]
  refine ⟨⟨_, ⟨h.left_lt, h.le_right⟩, rfl⟩, ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  exact h.slope_le c hc.1 hc.2

/-- Every element of `(a, b]` has slope over `a` at most the maximal slope of `[a, b]`. -/
theorem slope_le_maxSlope (hac : a < c) (hcb : c ≤ b) : D.slope a c ≤ D.maxSlope a b :=
  (D.isGreatest_maxSlope (hac.trans_le hcb)).2 ⟨c, ⟨hac, hcb⟩, rfl⟩

/-- The maximal slope of `[a, b]` is at most `μ` exactly when all slopes over `a` on `(a, b]`
are at most `μ`. -/
theorem maxSlope_le_iff (hab : a < b) :
    D.maxSlope a b ≤ μ ↔ ∀ c, a < c → c ≤ b → D.slope a c ≤ μ := by
  simp [isLUB_le_iff (D.isGreatest_maxSlope hab).isLUB, mem_upperBounds]

/-- The maximal slope of `[a, b]` is at most `μ` exactly when every `c ∈ [a, b]` has degree over
`a` at most `μ` times its rank over `a`. -/
theorem maxSlope_le_iff_degree_sub_le (hab : a < b) :
    D.maxSlope a b ≤ μ ↔
      ∀ c, a ≤ c → c ≤ b → D.degree c - D.degree a ≤ μ * (D.rank c - D.rank a) := by
  rw [D.maxSlope_le_iff hab]
  exact ⟨fun h _ hac hcb ↦ D.degree_sub_le_of_forall_slope_le h hac hcb,
    fun h c hac hcb ↦ (D.slope_le_iff hac).2 (h c hac.le hcb)⟩

/-- Every `c ∈ [a, b]` has degree over `a` at most the maximal slope of `[a, b]` times its rank
over `a`. -/
theorem degree_sub_le_maxSlope_mul (hac : a ≤ c) (hcb : c ≤ b) :
    D.degree c - D.degree a ≤ D.maxSlope a b * (D.rank c - D.rank a) :=
  D.degree_sub_le_of_forall_slope_le (fun _ hax hxb ↦ D.slope_le_maxSlope hax hxb) hac hcb

/-- The interval `[a, b]` is semistable exactly when its maximal slope is its slope. -/
theorem semistable_iff_maxSlope_eq (hab : a ≤ b) :
    D.Semistable a b ↔ D.maxSlope a b = D.slope a b := by
  rcases hab.lt_or_eq with hab | rfl
  · rw [semistable_iff, ← D.maxSlope_le_iff hab]
    exact ⟨fun h ↦ h.antisymm (D.slope_le_maxSlope hab le_rfl), fun h ↦ h.le⟩
  · simpa [semistable_iff] using fun c hac hca ↦ absurd hca hac.not_ge

/-- The maximal slope of `[a, b]` is monotone in `b`, as long as the smaller interval has an
element above `a`. -/
theorem maxSlope_le_maxSlope (hac : a < c) (hcb : c ≤ b) : D.maxSlope a c ≤ D.maxSlope a b :=
  (D.maxSlope_le_iff hac).2 fun _ hax hxc ↦ D.slope_le_maxSlope hax (hxc.trans hcb)

/-- **Maximal slope of an extension.** For `c ∈ [a, b]`, the maximal slope of `[a, b]` is at most
the larger of the maximal slopes of `[a, c]` and `[c, b]`. -/
theorem maxSlope_le_max (hac : a ≤ c) (hcb : c ≤ b) :
    D.maxSlope a b ≤ max (D.maxSlope a c) (D.maxSlope c b) := by
  rcases (hac.trans hcb).lt_or_eq with hab | rfl
  · refine (D.maxSlope_le_iff_degree_sub_le hab).2 fun x hax hxb ↦ ?_
    -- Split `[a, x]` at `x ⊓ c`. The upper part has the rank of `[c, x ⊔ c]`, and at most its
    -- degree.
    set μ := max (D.maxSlope a c) (D.maxSlope c b)
    have hinf := (D.degree_sub_le_maxSlope_mul (le_inf hax hac) (inf_le_right : x ⊓ c ≤ c)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ (D.maxSlope c b))
        (D.cast_rank_sub_cast_rank_nonneg (le_inf hax hac)))
    have hsup := (D.degree_sub_le_maxSlope_mul (le_sup_right : c ≤ x ⊔ c) (sup_le hxb hcb)).trans
      (mul_le_mul_of_nonneg_right (le_max_right (D.maxSlope a c) _)
        (D.cast_rank_sub_cast_rank_nonneg le_sup_right))
    have hdeg := D.degree_add_degree_le x c
    have hrk : μ * D.rank (x ⊔ c) + μ * D.rank (x ⊓ c) = μ * D.rank x + μ * D.rank c := by
      rw [← mul_add, ← mul_add, D.cast_rank_sup_add_cast_rank_inf]
    linarith
  · obtain rfl := hac.antisymm hcb
    simp

/-- **Maximal slope of a direct sum.** If the degree is additive on `c` and `d`, both strictly
above `c ⊓ d`, then the maximal slope of `[c ⊓ d, c ⊔ d]` is the larger of the maximal slopes of
`[c ⊓ d, c]` and `[c ⊓ d, d]`. -/
theorem maxSlope_sup_eq_max (hc : c ⊓ d < c) (hd : c ⊓ d < d)
    (hdeg : D.degree (c ⊔ d) + D.degree (c ⊓ d) = D.degree c + D.degree d) :
    D.maxSlope (c ⊓ d) (c ⊔ d) = max (D.maxSlope (c ⊓ d) c) (D.maxSlope (c ⊓ d) d) := by
  refine le_antisymm ((D.maxSlope_le_max hc.le le_sup_left).trans (max_le_max_left _ ?_))
    (max_le (D.maxSlope_le_maxSlope hc le_sup_left) (D.maxSlope_le_maxSlope hd le_sup_right))
  have hcs : c < c ⊔ d := left_lt_sup.2 fun h ↦ hd.ne (inf_eq_right.2 h)
  -- The map `x ↦ x ⊓ d` from `[c, c ⊔ d]` to `[c ⊓ d, d]` keeps the rank and does not lower the
  -- degree.
  refine (D.maxSlope_le_iff_degree_sub_le hcs).2 fun x hcx hxs ↦ ?_
  have hsup : x ⊔ d = c ⊔ d := le_antisymm (sup_le hxs le_sup_right) (sup_le_sup_right hcx d)
  have h := D.degree_sub_le_maxSlope_mul (inf_le_inf_right d hcx) (inf_le_right : x ⊓ d ≤ d)
  have hx := D.degree_add_degree_le x d
  have hrx := D.cast_rank_sup_add_cast_rank_inf x d
  have hrc := D.cast_rank_sup_add_cast_rank_inf c d
  rw [hsup] at hx hrx
  have hrk : (D.rank (x ⊓ d) : 𝕜) - D.rank (c ⊓ d) = D.rank x - D.rank c := by linarith
  rw [hrk] at h
  linarith

/-- The maximal slope is the first slope of a Harder–Narasimhan series. For a series with one term
both sides are `0`. -/
theorem IsHNSeries.maxSlope_eq {D : RankDegree L 𝕜} {p : LTSeries L} (hp : D.IsHNSeries p) :
    D.maxSlope p.head p.last = D.slope p.head (p 1) := by
  by_cases h : p.length = 0
  · have : Subsingleton (Fin (p.length + 1)) :=
      Fin.subsingleton_iff_le_one.2 (by omega)
    have hlast : p.last = p.head := congrArg p (Subsingleton.elim _ _)
    have hone : p 1 = p.head := congrArg p (Subsingleton.elim _ _)
    rw [hlast, hone, maxSlope_self, slope_self]
  · exact (hp.isMaxDestabilizing_head h).maxSlope_eq

/-- On the chain `0 < 1 < 2` with ranks `0, 1, 2` and degrees `0, 1, 1`, the maximal slope is `1`,
although the slope of the whole chain is `1 / 2`. -/
example :
    let D := ofLinearOrder (fun i : Fin 3 ↦ (i : ℕ)) Fin.val_strictMono ![(0 : ℚ), 1, 1]
    D.maxSlope 0 2 = 1 ∧ D.slope 0 2 = 1 / 2 := by
  intro D
  refine ⟨le_antisymm ((D.maxSlope_le_iff (by decide)).2 fun c _ _ ↦ ?_) ?_, ?_⟩
  · fin_cases c <;> norm_num [D, slope_def]
  · simpa [D, slope_def] using
      D.slope_le_maxSlope (by decide : (0 : Fin 3) < 1) (by decide : (1 : Fin 3) ≤ 2)
  · norm_num [D, slope_def]

end RankDegree

end TauCeti
