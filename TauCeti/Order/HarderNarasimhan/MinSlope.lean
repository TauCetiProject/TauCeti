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
import TauCeti.Order.HarderNarasimhan.Threshold

/-!
# The minimal slope of an interval

Let `D` be a rank and a degree on a lattice `L` (`TauCeti.RankDegree`). The minimal slope of an
interval `[a, b]` with `a < b` is the least slope `μ(c, b)` of an element `c ∈ [a, b)`. It is
attained, by the next-to-last term of the Harder–Narasimhan series, and it is the slope of the last
step of that series. For the lattice of saturated subbundles of a vector bundle `E` this is the
number usually written `μ_min(E)`, the least slope of a nonzero quotient bundle. It is the
counterpart of the maximal slope `TauCeti.RankDegree.maxSlope`.

## Main definitions

* `TauCeti.RankDegree.minSlope`: the minimal slope of an interval.

## Main results

* `TauCeti.RankDegree.isLeast_minSlope`: it is the least slope up to `b` on `[a, b)`.
* `TauCeti.RankDegree.le_minSlope_iff_mul_le_degree_sub`: a lower bound for the minimal slope is a
  linear lower bound for the degree of `b` over the elements of `[a, b]` in terms of the rank.
* `TauCeti.RankDegree.semistable_iff_minSlope_eq`: an interval is semistable exactly when its
  minimal slope is its slope.
* `TauCeti.RankDegree.IsHNSeries.minSlope_eq`: the minimal slope is the last slope of a
  Harder–Narasimhan series.

## References

* J.-B. Bost, *Algebraic leaves of algebraic foliations over number fields*, Publ. Math. IHÉS 93
  (2001), §4.1.
* É. Gaudron, *Pentes des fibrés vectoriels adéliques sur un corps global*, Rend. Sem. Mat. Univ.
  Padova 119 (2008), Déf. 5.4.
-/

public section

namespace TauCeti

namespace RankDegree

variable {L 𝕜 : Type*} [Lattice L] [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable (D : RankDegree L 𝕜) {a b c : L} {μ : 𝕜}

open scoped Classical in
/-- The minimal slope of the interval `[a, b]`: the least slope up to `b` of an element of
`[a, b)`, which is the slope of the last step of the Harder–Narasimhan series of `[a, b]`. It is
meaningful for `a < b`; otherwise it is `0`. -/
noncomputable def minSlope (a b : L) : 𝕜 :=
  if h : a < b then D.slope (D.hnSeries h.le).eraseLast.last b else 0

/-- The defining equation of the minimal slope: for `a < b` it is the slope up to `b` of the
next-to-last term of the Harder–Narasimhan series of `[a, b]`. -/
theorem minSlope_of_lt (hab : a < b) :
    D.minSlope a b = D.slope (D.hnSeries hab.le).eraseLast.last b :=
  dite_eq_left hab

/-- The minimal slope of an interval without elements above its start is `0`. -/
theorem minSlope_of_not_lt (h : ¬ a < b) : D.minSlope a b = 0 :=
  dite_eq_right h

/-- The minimal slope of the interval `[a, a]` is `0`. -/
@[simp]
theorem minSlope_self (a : L) : D.minSlope a a = 0 :=
  D.minSlope_of_not_lt (lt_irrefl a)

/-- The minimal slope is the last slope of a Harder–Narasimhan series. For a series with one term
both sides are `0`. -/
theorem IsHNSeries.minSlope_eq {D : RankDegree L 𝕜} {p : LTSeries L} (hp : D.IsHNSeries p) :
    D.minSlope p.head p.last = D.slope p.eraseLast.last p.last := by
  rcases p.head_le_last.lt_or_eq with h | h
  · rw [D.minSlope_of_lt h, ← hp.eq_hnSeries]
  · -- The next-to-last term lies between the head and the last term, which are equal.
    have h1 : p.head ≤ p.eraseLast.last := LTSeries.head_le_last p.eraseLast
    have h2 : p.eraseLast.last ≤ p.last := by
      rw [RelSeries.last_eraseLast]
      exact p.monotone (Fin.le_last _)
    rw [h, minSlope_self, le_antisymm h2 (h ▸ h1), slope_self]

/-- The minimal slope of `[a, b]` is the least slope up to `b` of an element of `[a, b)`. -/
theorem isLeast_minSlope (hab : a < b) :
    IsLeast ((D.slope · b) '' Set.Ico a b) (D.minSlope a b) := by
  have hp := D.isHNSeries_hnSeries hab.le
  rw [D.minSlope_of_lt hab]
  refine ⟨⟨_, ⟨?_, ?_⟩, rfl⟩, ?_⟩
  · simpa using LTSeries.head_le_last (D.hnSeries hab.le).eraseLast
  · simpa using (D.hnSeries hab.le).eraseLast_last_rel_last (D.length_hnSeries_ne_zero hab)
  · rintro _ ⟨c, ⟨hac, hcb⟩, rfl⟩
    simpa using hp.slope_eraseLast_last_le (c := c) (by simpa using hac) (by simpa using hcb)

/-- Every element `c` of `[a, b)` has slope up to `b` at least the minimal slope of `[a, b]`. -/
theorem minSlope_le_slope (hac : a ≤ c) (hcb : c < b) : D.minSlope a b ≤ D.slope c b :=
  (D.isLeast_minSlope (hac.trans_lt hcb)).2 ⟨c, ⟨hac, hcb⟩, rfl⟩

/-- The minimal slope of `[a, b]` is at least `μ` exactly when all slopes up to `b` on `[a, b)`
are at least `μ`. -/
theorem le_minSlope_iff (hab : a < b) :
    μ ≤ D.minSlope a b ↔ ∀ c, a ≤ c → c < b → μ ≤ D.slope c b := by
  simp [le_isGLB_iff (D.isLeast_minSlope hab).isGLB, mem_lowerBounds]

/-- The minimal slope of `[a, b]` is at least `μ` exactly when, for every `c ∈ [a, b]`, the degree
of `b` over `c` is at least `μ` times the rank of `b` over `c`. -/
theorem le_minSlope_iff_mul_le_degree_sub (hab : a < b) :
    μ ≤ D.minSlope a b ↔
      ∀ c, a ≤ c → c ≤ b → μ * (D.rank b - D.rank c) ≤ D.degree b - D.degree c := by
  rw [D.le_minSlope_iff hab]
  refine ⟨fun h c hac hcb ↦ ?_, fun h c hac hcb ↦ (D.le_slope_iff hcb).2 (h c hac hcb.le)⟩
  rcases hcb.lt_or_eq with hcb | rfl
  · exact (D.le_slope_iff hcb).1 (h c hac hcb)
  · simp

/-- For every `c ∈ [a, b]`, the degree of `b` over `c` is at least the minimal slope of `[a, b]`
times the rank of `b` over `c`. -/
theorem minSlope_mul_le_degree_sub (hac : a ≤ c) (hcb : c ≤ b) :
    D.minSlope a b * (D.rank b - D.rank c) ≤ D.degree b - D.degree c := by
  rcases (hac.trans hcb).lt_or_eq with hab | rfl
  · exact (D.le_minSlope_iff_mul_le_degree_sub hab).1 le_rfl c hac hcb
  · rw [le_antisymm hcb hac]
    simp

/-- The minimal slope of `[a, b]` is at most its slope, if `a ≤ b`. -/
theorem minSlope_le_slope_self (hab : a ≤ b) : D.minSlope a b ≤ D.slope a b := by
  rcases hab.lt_or_eq with hab | rfl
  · exact D.minSlope_le_slope le_rfl hab
  · simp

/-- The interval `[a, b]` is semistable exactly when its minimal slope is its slope. -/
theorem semistable_iff_minSlope_eq (hab : a ≤ b) :
    D.Semistable a b ↔ D.minSlope a b = D.slope a b := by
  rcases hab.lt_or_eq with hab | rfl
  · rw [semistable_iff_forall_slope_le, ← D.le_minSlope_iff hab]
    exact ⟨fun h ↦ (D.minSlope_le_slope_self hab.le).antisymm h, fun h ↦ h.ge⟩
  · simpa [semistable_iff] using fun c hac hca ↦ absurd hca hac.not_ge

/-- On the chain `0 < 1 < 2` with ranks `0, 1, 2` and degrees `0, 1, 1`, the minimal slope is `0`,
although the slope of the whole chain is `1 / 2`. -/
example :
    let D := ofLinearOrder (fun i : Fin 3 ↦ (i : ℕ)) Fin.val_strictMono ![(0 : ℚ), 1, 1]
    D.minSlope 0 2 = 0 := by
  intro D
  refine le_antisymm ?_ ((D.le_minSlope_iff (by decide)).2 fun c _ hc ↦ ?_)
  · simpa [D, slope_def] using
      D.minSlope_le_slope (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) < 2)
  · fin_cases c <;> simp_all [D, slope_def]

end RankDegree

end TauCeti
