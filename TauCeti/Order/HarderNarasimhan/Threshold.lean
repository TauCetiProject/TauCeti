/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.HarderNarasimhan.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.WellFounded
import Mathlib.Tactic.Linarith
import TauCeti.Order.LTSeries

/-!
# Threshold filtration of a lattice with a rank and a degree

Let `D` be a rank and degree on a lattice `L`, let `a ≤ b` and let `μ` be a number. The function
`x ↦ degree x - μ * rank x` is supermodular, so its maximizers on `[a, b]` are closed under joins.
The greatest maximizer of a supermodular function and this closure follow Stuhler and Grayson. The
same holds for the elements `x` that maximize it on `[a, x]`. The greatest maximizer on `[a, b]` is
the *threshold piece* of `[a, b]` at the *threshold* `μ`. For a Harder–Narasimhan series of `[a, b]`
it is the end of the steps of slope at least `μ`. Threshold pieces are preserved by pairs of maps
`l`, `u` (image and preimage) that are compatible with ranks, do not lower degrees of quotients and
respect the ends of the intervals; this is the order-theoretic form of the functoriality of the
Harder–Narasimhan filtration.

## Main definitions

* `TauCeti.RankDegree.IsThresholdPiece`: `c` lies in `[a, b]`, maximizes `degree x - μ * rank x` on
  `[a, b]`, and every maximizer in `[a, b]` lies below `c`.
* `TauCeti.RankDegree.thresholdPiece`: for `a ≤ b`, a chosen threshold piece of `[a, b]` at `μ`. By
  `IsThresholdPiece.eq_thresholdPiece`, every threshold piece equals it.
* `TauCeti.RankDegree.IsCompatible`: `l` and `u` preserve the ranks of the quotients
  `x / (x ⊓ u y)` and `l x / (l x ⊓ y)`, and do not lower their degrees. It holds for the identity
  maps (`isCompatible_id`) and is closed under composition (`IsCompatible.comp`).

## Main results

* `TauCeti.RankDegree.degree_sub_mul_rank_le_sup`: if `x` maximizes `degree z - μ * rank z` on
  `[a, x]` and `y` maximizes it on `[a, y]`, then `x ⊔ y` maximizes it on `[a, x ⊔ y]`.
* `TauCeti.RankDegree.isThresholdPiece_iff_forall_le_and_forall_lt`: for `a ≤ c ≤ b`, `c` is the
  threshold piece of `[a, b]` at `μ` exactly when the values at `x` in `[a, c]` are at most the
  value at `c`, and the values at `x` in `(c, b]` are strictly less.
* `TauCeti.RankDegree.exists_isThresholdPiece`: for `a ≤ b`, the interval `[a, b]` has a
  threshold piece at every number `μ`.
* `TauCeti.RankDegree.IsHNSeries.isThresholdPiece_iff`: for a Harder–Narasimhan series `p` and a
  term `p i`, `p i` is the threshold piece of `[p.head, p.last]` at `μ` exactly when each step up to
  `p i` has slope at least `μ` and each later step has slope less than `μ`.
* `TauCeti.RankDegree.IsHNSeries.isThresholdPiece_succ`: the upper end of each step of a
  Harder–Narasimhan series is the threshold piece at the slope of this step.
* `TauCeti.RankDegree.IsHNSeries.isThresholdPiece_succ_iff`: the common end of two consecutive steps
  is the threshold piece at `μ` exactly when `μ` lies between their slopes.
* `TauCeti.RankDegree.IsHNSeries.isThresholdPiece_succ_min`: for `ν` larger than the slope of the
  later step, this is the case at the minimum of `ν` and the slope of the earlier step.
* `TauCeti.RankDegree.IsHNSeries.exists_eq_of_isThresholdPiece`: every threshold piece of
  `[p.head, p.last]` is a term of the Harder–Narasimhan series `p`.
* `TauCeti.RankDegree.IsHNSeries.slope_eraseLast_last_le`: the last step of a Harder–Narasimhan
  series `p` has at most the slope of `[c, p.last]`, for every `c` in `[p.head, p.last)`.
* `TauCeti.RankDegree.IsHNSeries.eraseLast_last_le_of_slope_eq`: if these slopes are equal, the
  next-to-last term of `p` is at most `c`.
* `TauCeti.RankDegree.left_le_thresholdPiece`, `thresholdPiece_le_right` and `thresholdPiece_mono`:
  the chosen threshold piece lies in the interval and is monotone in its ends.
* `TauCeti.RankDegree.IsCompatible.galoisConnection`: compatible maps form a Galois connection.
* `TauCeti.RankDegree.galoisConnection_of_rank_add_rank_inf`: if the rank identity holds for all
  `x` and `y`, then `l` and `u` form a Galois connection.
* `TauCeti.RankDegree.IsThresholdPiece.map_le`: for a threshold piece `c` at `ν` and a threshold
  piece `d` at `μ` with `μ ≤ ν`, compatible maps with `l a ≤ a'` and `l b ≤ b'` give `l c ≤ d`.
* `TauCeti.RankDegree.Semistable.map_le_of_slope_lt_slope`: if `a ≤ b`, `a' ≤ b'`, `[a, b]` is
  semistable and every `[a', x]` with `x` in `(a', b']` has slope smaller than that of `[a, b]`,
  compatible maps with `l a ≤ a'` and `l b ≤ b'` give `l b ≤ a'`.

## References

* Y. André, *Slope filtrations*, Confluentes Math. 1 (2009), §1.
* U. Stuhler, *Eine Bemerkung zur Reduktionstheorie quadratischer Formen*, Arch. Math. 27 (1976),
  604–610.
* D. R. Grayson, *Reduction theory using semistability*, Comment. Math. Helv. 59 (1984), 600–634.
-/

public section

namespace TauCeti

namespace RankDegree

variable {L 𝕜 : Type*} [Lattice L] [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable (D : RankDegree L 𝕜) {a b c d x : L} {μ ν : 𝕜}

/-- The function `x ↦ degree x - μ * rank x` is supermodular. -/
theorem degree_sub_mul_rank_add_le (μ : 𝕜) (x y : L) :
    (D.degree x - μ * D.rank x) + (D.degree y - μ * D.rank y) ≤
      (D.degree (x ⊔ y) - μ * D.rank (x ⊔ y)) + (D.degree (x ⊓ y) - μ * D.rank (x ⊓ y)) := by
  have h := congrArg (μ * ·) (D.cast_rank_sup_add_cast_rank_inf x y)
  simp only [mul_add] at h
  linarith [D.degree_add_degree_le x y]

/-- If `x` maximizes `degree z - μ * rank z` on `[a, x]` and `y` maximizes it on `[a, y]`, then
`x ⊔ y` maximizes it on `[a, x ⊔ y]`. -/
theorem degree_sub_mul_rank_le_sup {y : L} (hax : a ≤ x) (hay : a ≤ y)
    (hx : ∀ z, a ≤ z → z ≤ x → D.degree z - μ * D.rank z ≤ D.degree x - μ * D.rank x)
    (hy : ∀ z, a ≤ z → z ≤ y → D.degree z - μ * D.rank z ≤ D.degree y - μ * D.rank y)
    (z : L) (haz : a ≤ z) (hz : z ≤ x ⊔ y) :
    D.degree z - μ * D.rank z ≤ D.degree (x ⊔ y) - μ * D.rank (x ⊔ y) := by
  have h1 := D.degree_sub_mul_rank_add_le μ z x
  have h2 := hx (z ⊓ x) (le_inf haz hax) inf_le_right
  have h3 := D.degree_sub_mul_rank_add_le μ (z ⊔ x) y
  have h4 := hy ((z ⊔ x) ⊓ y) (le_inf (hax.trans le_sup_right) hay) inf_le_right
  have h5 : z ⊔ x ⊔ y = x ⊔ y :=
    le_antisymm (sup_le (sup_le hz le_sup_left) le_sup_right) (sup_le_sup_right le_sup_right _)
  rw [h5] at h3
  linarith

/-- `c` is the threshold piece of the interval `[a, b]` at `μ`: it lies in `[a, b]`, maximizes
`degree x - μ * rank x` there, and lies above every other maximizer. -/
structure IsThresholdPiece (a b : L) (μ : 𝕜) (c : L) : Prop where
  /-- The element `c` lies above `a`. -/
  left_le : a ≤ c
  /-- The element `c` lies below `b`. -/
  le_right : c ≤ b
  /-- The element `c` maximizes `degree x - μ * rank x` on `[a, b]`. -/
  sub_le (x : L) : a ≤ x → x ≤ b → D.degree x - μ * D.rank x ≤ D.degree c - μ * D.rank c
  /-- Every maximizer in `[a, b]` lies below `c`. -/
  le_of_sub_eq (x : L) : a ≤ x → x ≤ b →
    D.degree x - μ * D.rank x = D.degree c - μ * D.rank c → x ≤ c

omit [IsStrictOrderedRing 𝕜] in
/-- The threshold piece of an interval at a given number is unique. -/
theorem IsThresholdPiece.unique {D : RankDegree L 𝕜} (h : D.IsThresholdPiece a b μ c)
    (h' : D.IsThresholdPiece a b μ d) : c = d :=
  have he := le_antisymm (h'.sub_le c h.left_le h.le_right) (h.sub_le d h'.left_le h'.le_right)
  le_antisymm (h'.le_of_sub_eq c h.left_le h.le_right he)
    (h.le_of_sub_eq d h'.left_le h'.le_right he.symm)

/-- An element `c ∈ [a, b]` is the threshold piece of `[a, b]` at `μ` exactly when the values of
`degree x - μ * rank x` on `[a, c]` are at most the value at `c`, and those on `(c, b]` are strictly
less than it. -/
theorem isThresholdPiece_iff_forall_le_and_forall_lt (hac : a ≤ c) (hcb : c ≤ b) :
    D.IsThresholdPiece a b μ c ↔
      (∀ x, a ≤ x → x ≤ c → D.degree x - μ * D.rank x ≤ D.degree c - μ * D.rank c) ∧
        ∀ x, c < x → x ≤ b → D.degree x - μ * D.rank x < D.degree c - μ * D.rank c := by
  refine ⟨fun h ↦ ⟨fun x hax hxc ↦ h.sub_le x hax (hxc.trans hcb), fun x hcx hxb ↦ ?_⟩,
    fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · have hax := hac.trans hcx.le
    exact (h.sub_le x hax hxb).lt_of_ne fun he ↦ (h.le_of_sub_eq x hax hxb he).not_gt hcx
  have key (x : L) (hax : a ≤ x) (hxb : x ≤ b) :
      D.degree x - μ * D.rank x ≤ D.degree c - μ * D.rank c ∧
        (D.degree x - μ * D.rank x = D.degree c - μ * D.rank c → x ≤ c) := by
    have hinf := hlo (x ⊓ c) (le_inf hax hac) inf_le_right
    have h := D.degree_sub_mul_rank_add_le μ x c
    rcases (le_sup_right : c ≤ x ⊔ c).lt_or_eq with hlt | heq
    · have := hhi _ hlt (sup_le hxb hcb)
      exact ⟨by linarith, fun _ ↦ by linarith⟩
    · rw [← heq] at h
      exact ⟨by linarith, fun _ ↦ le_sup_left.trans heq.ge⟩
  exact ⟨hac, hcb, fun x hax hxb ↦ (key x hax hxb).1, fun x hax hxb ↦ (key x hax hxb).2⟩

/-- On a semistable interval `[a, b]` of slope at least `μ`, the value of
`degree x - μ * rank x` at every `x ∈ [a, b]` is at most the value at `b`. -/
theorem Semistable.degree_sub_mul_rank_le {D : RankDegree L 𝕜} (h : D.Semistable a b)
    (hμ : μ ≤ D.slope a b) (hax : a ≤ x) (hxb : x ≤ b) :
    D.degree x - μ * D.rank x ≤ D.degree b - μ * D.rank b := by
  have h1 := h.degree_sub_le hax hxb
  have h2 := D.degree_sub_degree_eq_slope_mul (hax.trans hxb)
  have h3 := mul_le_mul_of_nonneg_right hμ (D.cast_rank_sub_cast_rank_nonneg hxb)
  linarith

/-- On a semistable interval `[a, b]` of slope less than `μ`, the function
`degree x - μ * rank x` is smaller at every `x ∈ (a, b]` than at `a`. -/
theorem Semistable.degree_sub_mul_rank_lt {D : RankDegree L 𝕜} (h : D.Semistable a b)
    (hμ : D.slope a b < μ) (hax : a < x) (hxb : x ≤ b) :
    D.degree x - μ * D.rank x < D.degree a - μ * D.rank a := by
  have h1 := h.degree_sub_le hax.le hxb
  have h2 := mul_lt_mul_of_pos_right hμ (D.cast_rank_sub_cast_rank_pos hax)
  linarith

/-- A term `p i` of a Harder–Narasimhan series `p` is the threshold piece of `[p.head, p.last]` at
`μ` exactly when the steps before `p i` have slope at least `μ` and the steps after `p i` have slope
less than `μ`. -/
theorem IsHNSeries.isThresholdPiece_iff {D : RankDegree L 𝕜} {p : LTSeries L} (hp : D.IsHNSeries p)
    {i : Fin (p.length + 1)} :
    D.IsThresholdPiece p.head p.last μ (p i) ↔
      (∀ j : Fin p.length, j.succ ≤ i → μ ≤ D.slope (p j.castSucc) (p j.succ)) ∧
        ∀ j : Fin p.length, i ≤ j.castSucc → D.slope (p j.castSucc) (p j.succ) < μ := by
  refine ⟨fun h ↦ ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · -- Compare with the step that ends at `p i`.
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 ((Fin.succ_pos j).trans_le hj).ne'
    have hk : p k.castSucc < p k.succ := p.strictMono Fin.castSucc_lt_succ
    have h1 := h.sub_le _ (p.monotone (Fin.zero_le k.castSucc)) (p.monotone (Fin.le_last _))
    refine ((D.le_slope_iff hk).2 (by linarith)).trans
      (hp.strictAnti_slope.antitone (Fin.succ_le_succ_iff.1 hj))
  · -- Compare with the step that starts at `p i`.
    obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 (hj.trans_lt (Fin.castSucc_lt_last j)).ne
    have hk : p k.castSucc < p k.succ := p.strictMono Fin.castSucc_lt_succ
    have h1 := ((D.isThresholdPiece_iff_forall_le_and_forall_lt h.left_le h.le_right).1 h).2 _ hk
      (p.monotone (Fin.le_last _))
    refine (hp.strictAnti_slope.antitone (Fin.castSucc_le_castSucc_iff.1 hj)).trans_lt
      (lt_of_not_ge fun hle ↦ ?_)
    linarith [(D.le_slope_iff hk).1 hle]
  · -- Below `p i` by induction on the steps, above it by the degree bound along the series.
    have below (k : Fin (p.length + 1)) : k ≤ i → ∀ x, p 0 ≤ x → x ≤ p k →
        D.degree x - μ * D.rank x ≤ D.degree (p k) - μ * D.rank (p k) := by
      induction k using Fin.induction with
      | zero => exact fun _ x h0 hx ↦ by rw [le_antisymm hx h0]
      | succ j ih =>
        intro hj x h0 hx
        have hstep : p j.castSucc ≤ p j.succ := p.monotone Fin.castSucc_lt_succ.le
        have h1 := ih (Fin.castSucc_lt_succ.le.trans hj) (x ⊓ p j.castSucc)
          (le_inf h0 (p.monotone (Fin.zero_le _))) inf_le_right
        have h2 := (hp.semistable j).degree_sub_mul_rank_le (hlo j hj) le_sup_right
          (sup_le hx hstep)
        linarith [D.degree_sub_mul_rank_add_le μ x (p j.castSucc)]
    have above (x : L) (hix : p i < x) (hx : x ≤ p.last) :
        D.degree x - μ * D.rank x < D.degree (p i) - μ * D.rank (p i) := by
      have h := hp.degree_sub_le i μ hhi x hix.le hx
      exact lt_of_le_of_ne (by linarith [h.1]) fun he ↦ hix.ne' (h.2 (by linarith))
    exact (D.isThresholdPiece_iff_forall_le_and_forall_lt (p.monotone (Fin.zero_le i))
      (p.monotone (Fin.le_last i))).2 ⟨below i le_rfl, above⟩

/-- The upper end of each step of a Harder–Narasimhan series is the threshold piece at the slope of
this step. -/
theorem IsHNSeries.isThresholdPiece_succ {D : RankDegree L 𝕜} {p : LTSeries L}
    (hp : D.IsHNSeries p) (i : Fin p.length) :
    D.IsThresholdPiece p.head p.last (D.slope (p i.castSucc) (p i.succ)) (p i.succ) :=
  hp.isThresholdPiece_iff.2
    ⟨fun _ hk ↦ hp.strictAnti_slope.antitone (Fin.succ_le_succ_iff.1 hk),
      fun _ hk ↦ hp.strictAnti_slope (Fin.succ_le_castSucc_iff.1 hk)⟩

/-- For consecutive steps `i` and `j` of a Harder–Narasimhan series, the common end `p i.succ` of
the two steps is the threshold piece of `[p.head, p.last]` at `μ` exactly when `μ` is larger than
the slope of the step `j` and at most the slope of the step `i`. -/
theorem IsHNSeries.isThresholdPiece_succ_iff {D : RankDegree L 𝕜} {p : LTSeries L}
    (hp : D.IsHNSeries p) {i j : Fin p.length} (hij : i.succ = j.castSucc) :
    D.IsThresholdPiece p.head p.last μ (p i.succ) ↔
      D.slope (p j.castSucc) (p j.succ) < μ ∧ μ ≤ D.slope (p i.castSucc) (p i.succ) := by
  rw [hp.isThresholdPiece_iff, and_comm]
  refine and_congr ⟨fun h ↦ h j hij.le, fun h k hk ↦ ?_⟩ ⟨fun h ↦ h i le_rfl, fun h k hk ↦ ?_⟩
  · exact (hp.strictAnti_slope.antitone (Fin.castSucc_le_castSucc_iff.1 (hij.ge.trans hk))).trans_lt
      h
  · exact h.trans (hp.strictAnti_slope.antitone (Fin.succ_le_succ_iff.1 hk))

/-- For consecutive steps `i` and `j` of a Harder–Narasimhan series and `ν` larger than the slope of
the step `j`, the common end `p i.succ` of the two steps is the threshold piece of
`[p.head, p.last]` at the minimum of `ν` and the slope of the step `i`. -/
theorem IsHNSeries.isThresholdPiece_succ_min {D : RankDegree L 𝕜} {p : LTSeries L}
    (hp : D.IsHNSeries p) {i j : Fin p.length} (hij : i.succ = j.castSucc) {ν : 𝕜}
    (hν : D.slope (p j.castSucc) (p j.succ) < ν) :
    D.IsThresholdPiece p.head p.last (min (D.slope (p i.castSucc) (p i.succ)) ν) (p i.succ) :=
  (hp.isThresholdPiece_succ_iff hij).2
    ⟨lt_min (hp.strictAnti_slope (Fin.succ_le_castSucc_iff.1 hij.le)) hν, min_le_left _ _⟩

/-- Every threshold piece of `[p.head, p.last]`, for a Harder–Narasimhan series `p`, is a term of
`p`. -/
theorem IsHNSeries.exists_eq_of_isThresholdPiece {D : RankDegree L 𝕜} {p : LTSeries L}
    (hp : D.IsHNSeries p) (hc : D.IsThresholdPiece p.head p.last μ c) : ∃ i, p i = c := by
  -- Take the last index `i` such that all steps up to `p i` have slope at least `μ`.
  obtain ⟨i, hi, hmax⟩ := (Set.toFinite {i : Fin (p.length + 1) | ∀ j : Fin p.length, j.succ ≤ i →
    μ ≤ D.slope (p j.castSucc) (p j.succ)}).exists_maximal
      ⟨0, fun j hj ↦ absurd hj (Fin.succ_pos j).not_ge⟩
  refine ⟨i, (hp.isThresholdPiece_iff.2 ⟨hi, fun j hj ↦ lt_of_not_ge fun hμ ↦ ?_⟩).unique hc⟩
  exact (hj.trans_lt Fin.castSucc_lt_succ).not_ge (hmax (fun k hk ↦
    hμ.trans (hp.strictAnti_slope.antitone (Fin.succ_le_succ_iff.1 hk)))
      (hj.trans Fin.castSucc_lt_succ.le))

/-- The last step of a Harder–Narasimhan series has the least slope among the quotients: for `c`
in `[p.head, p.last)`, its slope is at most the slope of `[c, p.last]`. -/
theorem IsHNSeries.slope_eraseLast_last_le {D : RankDegree L 𝕜} {p : LTSeries L}
    (hp : D.IsHNSeries p) (hac : p.head ≤ c) (hc : c < p.last) :
    D.slope p.eraseLast.last p.last ≤ D.slope c p.last := by
  obtain ⟨j, hj, hj'⟩ := p.exists_succ_eq_last_and_castSucc_eq_last_eraseLast
    (RelSeries.length_ne_zero_of_nontrivial
      ⟨_, p.head_mem, _, p.last_mem, (hac.trans_lt hc).ne⟩)
  have hlast := hp.isThresholdPiece_succ j
  rw [hj] at hlast
  rw [← hj', D.le_slope_iff hc]
  linarith [hlast.sub_le c hac hc.le]

/-- If `[c, p.last]` has the slope of the last step of a Harder–Narasimhan series, then the
next-to-last term of the series is at most `c`. For subbundles this says that the quotient of least
slope and largest rank is the last one. -/
theorem IsHNSeries.eraseLast_last_le_of_slope_eq {D : RankDegree L 𝕜} {p : LTSeries L}
    (hp : D.IsHNSeries p) (hac : p.head ≤ c) (hc : c ≤ p.last)
    (h : D.slope c p.last = D.slope p.eraseLast.last p.last) : p.eraseLast.last ≤ c := by
  rcases hc.lt_or_eq with hc | rfl
  swap
  · exact p.last_eraseLast.trans_le (p.monotone (Fin.le_last _))
  obtain ⟨j, hj, hj'⟩ := p.exists_succ_eq_last_and_castSucc_eq_last_eraseLast
    (RelSeries.length_ne_zero_of_nontrivial
      ⟨_, p.head_mem, _, p.last_mem, (hac.trans_lt hc).ne⟩)
  rw [← hj'] at h ⊢
  by_cases h0 : j.castSucc = 0
  · rwa [h0, p.apply_zero]
  -- `p j.castSucc` is the threshold piece at the slope of the step `i` before the last one, and
  -- `c ⊓ p j.castSucc` has at least its value at the smaller slope of the last step.
  obtain ⟨i, hi⟩ := Fin.exists_succ_eq.2 h0
  have hij : i < j := Fin.castSucc_lt_castSucc_iff.1 (Fin.castSucc_lt_succ.trans_eq hi)
  have hν := hp.isThresholdPiece_succ i
  have hlast := hp.isThresholdPiece_succ j
  have hμ : D.slope (p j.castSucc) (p j.succ) < D.slope (p i.castSucc) (p i.succ) :=
    hp.strictAnti_slope hij
  rw [hi] at hν hμ
  rw [hj] at hlast hμ
  have h1 := hν.sub_le (c ⊓ p j.castSucc) (le_inf hac hν.left_le) (inf_le_left.trans hc.le)
  have h2 := D.degree_sub_mul_rank_add_le (D.slope (p j.castSucc) p.last) c (p j.castSucc)
  have h3 := hlast.sub_le (c ⊔ p j.castSucc) (hac.trans le_sup_left)
    (sup_le hc.le hν.le_right)
  have h4 := D.degree_sub_degree_eq_slope_mul hc.le
  have h5 := D.degree_sub_degree_eq_slope_mul hν.le_right
  rw [h] at h4
  have h6 : (D.rank (p j.castSucc) : 𝕜) - D.rank (c ⊓ p j.castSucc) ≤ 0 :=
    le_of_mul_le_mul_left (a := D.slope (p i.castSucc) (p j.castSucc) -
      D.slope (p j.castSucc) p.last) (by linarith) (sub_pos.2 hμ)
  exact inf_eq_right.1 (D.eq_of_le_of_rank_le inf_le_right (Nat.cast_le.1 (sub_nonpos.1 h6)))

/-! ### Functoriality -/

/-- The maps `l : L → L'` and `u : L' → L` are compatible with `D` and `D'` if each quotient
`x / (x ⊓ u y)` has the rank of `l x / (l x ⊓ y)` and at most its degree. For a morphism of vector
bundles, `l` takes a subbundle to the saturation of its image and `u` takes a subbundle of the
target to its preimage. -/
structure IsCompatible {L' : Type*} [Lattice L'] (D : RankDegree L 𝕜) (D' : RankDegree L' 𝕜)
    (l : L → L') (u : L' → L) : Prop where
  /-- The quotients `x / (x ⊓ u y)` and `l x / (l x ⊓ y)` have the same rank. -/
  rank_add_rank_inf (x : L) (y : L') :
    D.rank x + D'.rank (l x ⊓ y) = D'.rank (l x) + D.rank (x ⊓ u y)
  /-- The degree of `x / (x ⊓ u y)` is at most the degree of `l x / (l x ⊓ y)`. -/
  degree_add_degree_inf_le (x : L) (y : L') :
    D.degree x + D'.degree (l x ⊓ y) ≤ D'.degree (l x) + D.degree (x ⊓ u y)

omit [IsStrictOrderedRing 𝕜] in
/-- The identity maps are compatible with `D` and `D`. -/
theorem isCompatible_id : IsCompatible D D id id :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ le_rfl⟩

section Map

variable {L' : Type*} [Lattice L'] {D} {D' : RankDegree L' 𝕜} {a' b' d : L'} {l : L → L'}
  {u : L' → L}

omit [IsStrictOrderedRing 𝕜] in
/-- If `l : L → L'` and `u : L' → L` satisfy `rank x - rank (x ⊓ u y) = rank (l x) - rank (l x ⊓ y)`
(stated without subtraction), then they form a Galois connection. -/
theorem galoisConnection_of_rank_add_rank_inf
    (hrank : ∀ x y, D.rank x + D'.rank (l x ⊓ y) = D'.rank (l x) + D.rank (x ⊓ u y)) :
    GaloisConnection l u := fun x y ↦ by
  have h := hrank x y
  refine ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩
  · rw [inf_eq_left.2 hxy] at h
    exact inf_eq_left.1 (D.eq_of_le_of_rank_le inf_le_left (by omega))
  · rw [inf_eq_left.2 hxy] at h
    exact inf_eq_left.1 (D'.eq_of_le_of_rank_le inf_le_left (by omega))

omit [IsStrictOrderedRing 𝕜] in
/-- Compatible maps form a Galois connection. -/
theorem IsCompatible.galoisConnection (hlu : IsCompatible D D' l u) : GaloisConnection l u :=
  galoisConnection_of_rank_add_rank_inf hlu.rank_add_rank_inf

/-- Compatible pairs of maps compose: the images compose as `l₂ ∘ l` and the preimages as
`u ∘ u₂`. -/
theorem IsCompatible.comp {L'' : Type*} [Lattice L''] {D'' : RankDegree L'' 𝕜} {l₂ : L' → L''}
    {u₂ : L'' → L'} (h₂ : IsCompatible D' D'' l₂ u₂) (h₁ : IsCompatible D D' l u) :
    IsCompatible D D'' (l₂ ∘ l) (u ∘ u₂) where
  rank_add_rank_inf x z := by
    have := h₁.rank_add_rank_inf x (u₂ z)
    have := h₂.rank_add_rank_inf (l x) z
    simp only [Function.comp_apply]
    omega
  degree_add_degree_inf_le x z := by
    have := h₁.degree_add_degree_inf_le x (u₂ z)
    have := h₂.degree_add_degree_inf_le (l x) z
    simp only [Function.comp_apply]
    linarith

/-- Let `l`, `u` be compatible with `l a ≤ a'` and `l b ≤ b'`, let `d` be the threshold piece of
`[a', b']` at `μ`, and let `c ∈ [a, b]` satisfy `degree x - ν * rank x ≤ degree c - ν * rank c` for
all `x ∈ [a, b]`, where `μ ≤ ν`. Then `l c ≤ d`. -/
theorem IsThresholdPiece.map_le_of_forall_sub_le (hd : D'.IsThresholdPiece a' b' μ d) (hμν : μ ≤ ν)
    (hlu : IsCompatible D D' l u)
    (ha : l a ≤ a') (hb : l b ≤ b') (hac : a ≤ c) (hcb : c ≤ b)
    (hc : ∀ x, a ≤ x → x ≤ b → D.degree x - ν * D.rank x ≤ D.degree c - ν * D.rank c) :
    l c ≤ d := by
  have gc := hlu.galoisConnection
  have h1 := hc (c ⊓ u d) (le_inf hac (gc.le_u (ha.trans hd.left_le))) (inf_le_left.trans hcb)
  have h2 := hlu.degree_add_degree_inf_le c d
  have h3 : ν * ((D.rank c : 𝕜) + D'.rank (l c ⊓ d)) =
      ν * (D'.rank (l c) + D.rank (c ⊓ u d)) := by
    exact_mod_cast congrArg (fun n : ℕ ↦ ν * (n : 𝕜)) (hlu.rank_add_rank_inf c d)
  have h4 := D'.degree_sub_mul_rank_add_le ν (l c) d
  have h5 := mul_le_mul_of_nonneg_left (Nat.cast_le (α := 𝕜).2
    (D'.rank_le_rank (le_sup_right : d ≤ l c ⊔ d))) (sub_nonneg.2 hμν)
  have hal : a' ≤ l c ⊔ d := hd.left_le.trans le_sup_right
  have hlb : l c ⊔ d ≤ b' := sup_le ((gc.monotone_l hcb).trans hb) hd.le_right
  refine le_sup_left.trans (hd.le_of_sub_eq _ hal hlb (le_antisymm (hd.sub_le _ hal hlb) ?_))
  linarith

/-- Let `l`, `u` be compatible with `l a ≤ a'` and `l b ≤ b'`, and let `μ ≤ ν`. Then `l` sends the
threshold piece of `[a, b]` at `ν` below the threshold piece of `[a', b']` at `μ`. -/
theorem IsThresholdPiece.map_le (hc : D.IsThresholdPiece a b ν c)
    (hd : D'.IsThresholdPiece a' b' μ d)
    (hμν : μ ≤ ν)
    (hlu : IsCompatible D D' l u)
    (ha : l a ≤ a') (hb : l b ≤ b') : l c ≤ d :=
  hd.map_le_of_forall_sub_le hμν hlu ha hb hc.left_le hc.le_right hc.sub_le

/-- Let `a ≤ b` and `a' ≤ b'`, let `[a, b]` be semistable, and let every `[a', x]` with
`x ∈ (a', b']` have slope smaller than that of `[a, b]`. If `l`, `u` are compatible with `l a ≤ a'`
and `l b ≤ b'`, then `l b ≤ a'`. -/
theorem Semistable.map_le_of_slope_lt_slope (hs : D.Semistable a b) (hab : a ≤ b)
    (hab' : a' ≤ b') (hslope : ∀ x, a' < x → x ≤ b' → D'.slope a' x < D.slope a b)
    (hlu : IsCompatible D D' l u)
    (ha : l a ≤ a') (hb : l b ≤ b') : l b ≤ a' := by
  have hd : D'.IsThresholdPiece a' b' (D.slope a b) a' := by
    refine (D'.isThresholdPiece_iff_forall_le_and_forall_lt le_rfl hab').2
      ⟨fun x h1 h2 ↦ by rw [le_antisymm h2 h1], fun x h1 h2 ↦ ?_⟩
    have := (lt_of_not_ge fun h ↦ (hslope x h1 h2).not_ge ((D'.le_slope_iff h1).2 h) :
      D'.degree x - D'.degree a' < D.slope a b * (D'.rank x - D'.rank a'))
    linarith
  exact hd.map_le_of_forall_sub_le le_rfl hlu ha hb hab le_rfl
    fun x hax hxb ↦ hs.degree_sub_mul_rank_le le_rfl hax hxb

end Map

/-- If `x ∈ [a, b]` maximizes `degree z - ν * rank z` on `[a, x]` for some `ν ≥ μ`, then `x` lies
below the threshold piece of `[a, b]` at `μ`. -/
theorem IsThresholdPiece.le_of_forall_sub_le {D : RankDegree L 𝕜} (hc : D.IsThresholdPiece a b μ c)
    (hμν : μ ≤ ν) (hax : a ≤ x) (hxb : x ≤ b)
    (hx : ∀ z, a ≤ z → z ≤ x → D.degree z - ν * D.rank z ≤ D.degree x - ν * D.rank x) : x ≤ c :=
  hc.map_le_of_forall_sub_le hμν (isCompatible_id D) le_rfl hxb hax le_rfl hx

/-- Let `c` be the threshold piece of `[a, b]` at `ν` and `d` that of `[a', b']` at `μ`. If `μ ≤ ν`,
`a ≤ a'` and `b ≤ b'`, then `c ≤ d`. -/
theorem IsThresholdPiece.le_of_le {D : RankDegree L 𝕜} {a' b' : L} (hc : D.IsThresholdPiece a b ν c)
    (hd : D.IsThresholdPiece a' b' μ d) (hμν : μ ≤ ν) (ha : a ≤ a') (hb : b ≤ b') : c ≤ d :=
  hc.map_le hd hμν (isCompatible_id D) ha hb

/-! ### Existence -/

/-- Every interval `[a, b]` with `a ≤ b` has a threshold piece at every threshold `μ`. No finiteness
or maximality hypothesis on the degree is needed, because ranks are natural numbers. -/
theorem exists_isThresholdPiece (hab : a ≤ b) (μ : 𝕜) : ∃ c, D.IsThresholdPiece a b μ c := by
  induction hn : D.rank b - D.rank a using Nat.strong_induction_on generalizing a with
  | _ n ih =>
  by_cases h : ∃ x, a < x ∧ x ≤ b ∧ D.degree a - μ * D.rank a ≤ D.degree x - μ * D.rank x
  · -- An `x` of least rank with this property maximizes `degree z - μ * rank z` on `[a, x]`.
    obtain ⟨x, ⟨hax, hxb, hx⟩, hmin⟩ := (measure D.rank).wf.has_min
      {x | a < x ∧ x ≤ b ∧ D.degree a - μ * D.rank a ≤ D.degree x - μ * D.rank x} h
    have hmax (z : L) (haz : a ≤ z) (hzx : z ≤ x) :
        D.degree z - μ * D.rank z ≤ D.degree x - μ * D.rank x := by
      by_contra! hlt
      have haz' : a < z := haz.lt_of_ne (by rintro rfl; exact hlt.not_ge hx)
      have hzx' : z < x := hzx.lt_of_ne (by rintro rfl; exact lt_irrefl _ hlt)
      exact hmin z ⟨haz', hzx.trans hxb, hx.trans hlt.le⟩ (D.rank_lt_rank hzx')
    -- The threshold piece of `[x, b]` is the threshold piece of `[a, b]`.
    obtain ⟨c, hc⟩ := ih _ (by have := D.rank_lt_rank hax; have := D.rank_le_rank hxb; omega)
      hxb rfl
    refine ⟨c, (D.isThresholdPiece_iff_forall_le_and_forall_lt (hax.le.trans hc.left_le)
      hc.le_right).2 ⟨fun z haz hzc ↦ ?_,
        ((D.isThresholdPiece_iff_forall_le_and_forall_lt hc.left_le hc.le_right).1 hc).2⟩⟩
    have h1 := hmax (z ⊓ x) (le_inf haz hax.le) inf_le_right
    have h2 := hc.sub_le (z ⊔ x) le_sup_right (sup_le (hzc.trans hc.le_right) hxb)
    linarith [D.degree_sub_mul_rank_add_le μ z x]
  · push Not at h
    exact ⟨a, (D.isThresholdPiece_iff_forall_le_and_forall_lt le_rfl hab).2
      ⟨fun x hax hxa ↦ by rw [le_antisymm hxa hax], h⟩⟩

/-- The threshold piece of the interval `[a, b]` with `a ≤ b` at `μ`: the greatest maximizer of
`degree x - μ * rank x` on `[a, b]`. -/
noncomputable def thresholdPiece (hab : a ≤ b) (μ : 𝕜) : L :=
  (D.exists_isThresholdPiece hab μ).choose

/-- The element `thresholdPiece` is a threshold piece. -/
theorem isThresholdPiece_thresholdPiece (hab : a ≤ b) (μ : 𝕜) :
    D.IsThresholdPiece a b μ (D.thresholdPiece hab μ) :=
  (D.exists_isThresholdPiece hab μ).choose_spec

/-- Every threshold piece is the element `thresholdPiece`. -/
theorem IsThresholdPiece.eq_thresholdPiece {D : RankDegree L 𝕜} (hc : D.IsThresholdPiece a b μ c) :
    c = D.thresholdPiece (hc.left_le.trans hc.le_right) μ :=
  hc.unique (D.isThresholdPiece_thresholdPiece _ _)

/-- The threshold piece of `[a, b]` lies above `a`. -/
theorem left_le_thresholdPiece (hab : a ≤ b) (μ : 𝕜) : a ≤ D.thresholdPiece hab μ :=
  (D.isThresholdPiece_thresholdPiece hab μ).left_le

/-- The threshold piece of `[a, b]` lies below `b`. -/
theorem thresholdPiece_le_right (hab : a ≤ b) (μ : 𝕜) : D.thresholdPiece hab μ ≤ b :=
  (D.isThresholdPiece_thresholdPiece hab μ).le_right

/-- At a fixed threshold `μ`, the threshold piece is monotone in both ends of the interval. -/
theorem thresholdPiece_mono {a' b' : L} (hab : a ≤ b) (hab' : a' ≤ b') (ha : a ≤ a') (hb : b ≤ b')
    (μ : 𝕜) : D.thresholdPiece hab μ ≤ D.thresholdPiece hab' μ :=
  (D.isThresholdPiece_thresholdPiece hab μ).le_of_le (D.isThresholdPiece_thresholdPiece hab' μ)
    le_rfl ha hb

/-- For `a ≤ b`, the threshold piece of `[a, b]` at `μ` is antitone in `μ`. -/
theorem thresholdPiece_antitone (hab : a ≤ b) : Antitone (D.thresholdPiece hab) := fun _ _ hμν ↦
  (D.isThresholdPiece_thresholdPiece hab _).le_of_le (D.isThresholdPiece_thresholdPiece hab _) hμν
    le_rfl le_rfl

end RankDegree

end TauCeti
