/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Order.RelSeries
public import TauCeti.Order.Lattice.Submodular
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.Order.SuccPred.Nat
import Mathlib.Tactic.Linarith
import TauCeti.Order.LTSeries.Basic

/-!
# Harder–Narasimhan filtrations in a lattice with a rank and a degree

Let `L` be a lattice carrying a strictly monotone *rank* `rank : L → ℕ` that is modular,
`rank (a ⊔ b) + rank (a ⊓ b) = rank a + rank b`, and a *degree* `degree : L → 𝕜` with values in a
linearly ordered field that is supermodular,
`degree a + degree b ≤ degree (a ⊔ b) + degree (a ⊓ b)`. The basic example is the lattice of
saturated subbundles of a vector bundle `E` on a smooth projective curve: the join of two saturated
subbundles is the saturation of their sum, which can only raise the degree, and the rank is the
dimension of the generic fibre. The slope of an interval `[a, b]` with `a < b` is
`(degree b - degree a) / (rank b - rank a)`; the interval is semistable when no `c ∈ (a, b]` has
slope over `a` larger than the slope of `[a, b]`.

The Harder–Narasimhan theorem in this setting says that every interval `[a, b]` has a unique chain
`a = a₀ < a₁ < ⋯ < a_k = b` whose successive intervals are semistable with strictly decreasing
slopes. The step `a₁` is the *maximal destabilizing* element of `[a, b]`: the greatest element of
`(a, b]` of maximal slope over `a`. No finiteness or boundedness of the degree is assumed: that the
slope over `a` attains its maximum on `(a, b]` follows from supermodularity, see
`TauCeti.RankDegree.exists_slope_max`.

For vector bundles on a curve this is the classical Harder–Narasimhan filtration. Applied to the
degree shifted by the partial sums of a dominant tuple `T` (see
`TauCeti.RankDegree.shift`), it gives the canonical `T`-Harder–Narasimhan filtration used in the
truncation of automorphic forms and stacks of shtukas.

## Main definitions

* `TauCeti.RankDegree`: a modular strictly monotone rank and a supermodular degree on a lattice.
* `TauCeti.RankDegree.slope`: the slope of an interval.
* `TauCeti.RankDegree.Semistable`: semistability of an interval.
* `TauCeti.RankDegree.IsMaxDestabilizing`: the maximal destabilizing element of an interval.
* `TauCeti.RankDegree.IsHNSeries`: a series with semistable steps of strictly decreasing slopes.
* `TauCeti.RankDegree.maxDestabilizing`: the maximal destabilizing element of an interval.
* `TauCeti.RankDegree.hnSeries`: the Harder–Narasimhan series of an interval.
* `TauCeti.RankDegree.ofLinearOrder`: a strictly monotone rank and an arbitrary degree on a linear
  order.

## Main results

* `TauCeti.RankDegree.Semistable.degree_inf_sub_le`: the degree bound for the meets of any element
  with the two ends of a semistable interval.
* `TauCeti.RankDegree.exists_slope_max`: the slope over `a` attains its maximum on `(a, b]`.
* `TauCeti.RankDegree.IsHNSeries.isMaxDestabilizing`: each step of a Harder–Narasimhan series is
  the maximal destabilizing element of the interval from the previous step to the end.
* `TauCeti.RankDegree.IsHNSeries.eq`: a Harder–Narasimhan series is determined by its endpoints.
* `TauCeti.RankDegree.existsUnique_isHNSeries`: existence and uniqueness of the Harder–Narasimhan
  series of an interval.
* `TauCeti.RankDegree.IsHNSeries.eq_hnSeries`: every Harder–Narasimhan series is the one chosen by
  `TauCeti.RankDegree.hnSeries`.
* `TauCeti.RankDegree.hnSeries_one`: the first step of the Harder–Narasimhan series is the maximal
  destabilizing element.
* `TauCeti.RankDegree.IsHNSeries.length_eq_one_iff`: the series is trivial exactly when the
  interval is semistable.
* `TauCeti.RankDegree.semistable_iff_forall_slope_le`: `[a, b]` is semistable exactly when
  `[c, b]` has at least the slope of `[a, b]` for every `c` in `[a, b)`.
* `TauCeti.RankDegree.IsHNSeries.slope_eraseLast_last_le`: the last step of a Harder–Narasimhan
  series `p` has at most the slope of `[c, p.last]`, for every `c` in `[p.head, p.last)`.
* `TauCeti.RankDegree.IsHNSeries.eraseLast_last_le_of_slope_eq`: if these slopes are equal, the
  next-to-last term of `p` is at most `c`.

## References

* G. Harder, M. S. Narasimhan, *On the cohomology groups of moduli spaces of vector bundles on
  curves*, Math. Ann. 212 (1975), 215–248.
* S. S. Shatz, *The decomposition and specialization of algebraic families of vector bundles*,
  Compositio Math. 35 (1977), §§1–3.
* Y. André, *Slope filtrations*, Confluentes Math. 1 (2009), §1.
-/

public section

namespace TauCeti

/-- A rank and a degree on a lattice: a strictly monotone modular rank function with values in
`ℕ` and a supermodular degree function with values in `𝕜`. Supermodularity of the degree is
recorded as submodularity of its negative. -/
@[ext]
structure RankDegree (L 𝕜 : Type*) [Lattice L] [Neg 𝕜] [Add 𝕜] [LE 𝕜] where
  /-- The rank. -/
  rank : L → ℕ
  /-- The degree. -/
  degree : L → 𝕜
  /-- The rank is strictly monotone. -/
  rank_strictMono : StrictMono rank
  /-- The rank is modular. -/
  rank_sup_add_rank_inf (a b : L) : rank (a ⊔ b) + rank (a ⊓ b) = rank a + rank b
  /-- The degree is supermodular. -/
  isSubmodular_neg_degree : IsSubmodular fun a ↦ -degree a

namespace RankDegree

variable {L 𝕜 : Type*} [Lattice L] [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable (D : RankDegree L 𝕜) {a b c d e x y z : L}

/-! ### Rank and degree -/

omit [IsStrictOrderedRing 𝕜] in
theorem rank_lt_rank (h : a < b) : D.rank a < D.rank b :=
  D.rank_strictMono h

omit [IsStrictOrderedRing 𝕜] in
theorem rank_le_rank (h : a ≤ b) : D.rank a ≤ D.rank b :=
  D.rank_strictMono.monotone h

omit [IsStrictOrderedRing 𝕜] in
/-- An element below another of at most its rank is equal to it. -/
theorem eq_of_le_of_rank_le (h : a ≤ b) (hr : D.rank b ≤ D.rank a) : a = b :=
  h.eq_of_not_lt fun hlt ↦ (D.rank_lt_rank hlt).not_ge hr

/-- The supermodular inequality for the degree. -/
theorem degree_add_degree_le (a b : L) :
    D.degree a + D.degree b ≤ D.degree (a ⊔ b) + D.degree (a ⊓ b) := by
  have := D.isSubmodular_neg_degree.apply a b
  linarith

theorem cast_rank_sup_add_cast_rank_inf (a b : L) :
    (D.rank (a ⊔ b) : 𝕜) + D.rank (a ⊓ b) = D.rank a + D.rank b := by
  exact_mod_cast D.rank_sup_add_rank_inf a b

theorem cast_rank_sub_cast_rank_pos (h : a < b) : (0 : 𝕜) < D.rank b - D.rank a :=
  sub_pos.2 (Nat.cast_lt.2 (D.rank_lt_rank h))

theorem cast_rank_sub_cast_rank_nonneg (h : a ≤ b) : (0 : 𝕜) ≤ D.rank b - D.rank a :=
  sub_nonneg.2 (Nat.cast_le.2 (D.rank_le_rank h))

/-! ### Slopes -/

/-- The slope of the interval `[a, b]`: the degree difference divided by the rank difference. It
is meaningful for `a < b`; for `a = b` it is `0`. -/
def slope (a b : L) : 𝕜 :=
  (D.degree b - D.degree a) / (D.rank b - D.rank a)

omit [IsStrictOrderedRing 𝕜] in
theorem slope_def (a b : L) :
    D.slope a b = (D.degree b - D.degree a) / (D.rank b - D.rank a) :=
  (rfl)

omit [IsStrictOrderedRing 𝕜] in
@[simp]
theorem slope_self (a : L) : D.slope a a = 0 := by
  simp [slope_def]

/-- Over an interval `a ≤ b`, the degree difference is the slope times the rank difference. -/
theorem degree_sub_degree_eq_slope_mul (h : a ≤ b) :
    D.degree b - D.degree a = D.slope a b * (D.rank b - D.rank a) := by
  rcases h.lt_or_eq with h | rfl
  · rw [slope_def, div_mul_cancel₀ _ (D.cast_rank_sub_cast_rank_pos h).ne']
  · simp

theorem slope_le_iff (h : a < b) {μ : 𝕜} :
    D.slope a b ≤ μ ↔ D.degree b - D.degree a ≤ μ * (D.rank b - D.rank a) := by
  rw [slope_def, div_le_iff₀ (D.cast_rank_sub_cast_rank_pos h)]

theorem le_slope_iff (h : a < b) {μ : 𝕜} :
    μ ≤ D.slope a b ↔ μ * (D.rank b - D.rank a) ≤ D.degree b - D.degree a := by
  rw [slope_def, le_div_iff₀ (D.cast_rank_sub_cast_rank_pos h)]

/-- Of two elements of the same rank above `a`, the one of larger degree has the larger slope. -/
theorem slope_le_slope_of_rank_eq (hae : a < e) (hr : D.rank e = D.rank c)
    (hd : D.degree e ≤ D.degree c) : D.slope a e ≤ D.slope a c := by
  rw [slope_def, slope_def, ← hr]
  exact div_le_div_of_nonneg_right (by linarith) (D.cast_rank_sub_cast_rank_pos hae).le

/-! ### Semistability -/

/-- The interval `[a, b]` is semistable if no `c ∈ (a, b]` has slope over `a` larger than the
slope of `[a, b]`. -/
def Semistable (a b : L) : Prop :=
  ∀ c, a < c → c ≤ b → D.slope a c ≤ D.slope a b

omit [IsStrictOrderedRing 𝕜] in
theorem semistable_iff :
    D.Semistable a b ↔ ∀ c, a < c → c ≤ b → D.slope a c ≤ D.slope a b :=
  Iff.rfl

/-- If every `x ∈ (a, b]` has slope over `a` at most `μ`, then every `c ∈ [a, b]` has degree over
`a` at most `μ` times its rank over `a`. -/
theorem degree_sub_le_of_forall_slope_le {μ : 𝕜} (hμ : ∀ x, a < x → x ≤ b → D.slope a x ≤ μ)
    (hac : a ≤ c) (hcb : c ≤ b) :
    D.degree c - D.degree a ≤ μ * (D.rank c - D.rank a) := by
  rcases hac.lt_or_eq with hac | rfl
  · exact (D.slope_le_iff hac).1 (hμ c hac hcb)
  · simp

/-- In a semistable interval `[a, b]`, every `c ∈ [a, b]` has degree over `a` at most the slope of
`[a, b]` times its rank over `a`. -/
theorem Semistable.degree_sub_le {D : RankDegree L 𝕜} (h : D.Semistable a b) (hac : a ≤ c)
    (hcb : c ≤ b) : D.degree c - D.degree a ≤ D.slope a b * (D.rank c - D.rank a) :=
  D.degree_sub_le_of_forall_slope_le h hac hcb

/-- If `a ≤ b` and `[a, b]` is semistable, then for every `c` the degree of `c ⊓ b` over `c ⊓ a`
is at most the slope of `[a, b]` times the rank of `c ⊓ b` over `c ⊓ a`. -/
theorem Semistable.degree_inf_sub_le {D : RankDegree L 𝕜} (h : D.Semistable a b) (hab : a ≤ b)
    (c : L) :
    D.degree (c ⊓ b) - D.degree (c ⊓ a) ≤ D.slope a b * (D.rank (c ⊓ b) - D.rank (c ⊓ a)) := by
  -- `c ⊓ b` and `a` meet in `c ⊓ a`, and their join lies in `[a, b]`.
  have hmeet : c ⊓ b ⊓ a = c ⊓ a := by rw [inf_assoc, inf_eq_right.2 hab]
  have hdeg := D.degree_add_degree_le (c ⊓ b) a
  have hrank := D.cast_rank_sup_add_cast_rank_inf (c ⊓ b) a
  rw [hmeet] at hdeg hrank
  have hstep := h.degree_sub_le (c := c ⊓ b ⊔ a) le_sup_right (sup_le inf_le_right hab)
  have hμ : D.slope a b * (D.rank (c ⊓ b ⊔ a) - D.rank a) =
      D.slope a b * (D.rank (c ⊓ b) - D.rank (c ⊓ a)) := by
    congr 1
    linarith
  linarith

/-- The interval `[a, b]` is semistable exactly when every `c ∈ [a, b)` has slope up to `b` at
least the slope of `[a, b]`. -/
theorem semistable_iff_forall_slope_le :
    D.Semistable a b ↔ ∀ c, a ≤ c → c < b → D.slope a b ≤ D.slope c b := by
  rw [semistable_iff]
  constructor
  · intro h c hac hcb
    have h1 := D.degree_sub_degree_eq_slope_mul (hac.trans hcb.le)
    have h2 := Semistable.degree_sub_le (D := D) h hac hcb.le
    exact (D.le_slope_iff hcb).2 (by linarith)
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
  have h1 := h.degree_sub_le (le_inf le_sup_right hab : a ≤ x) inf_le_right
  have h2 := D.degree_sub_degree_eq_slope_mul hab
  have hrk : (D.rank (c ⊔ b) : 𝕜) - D.rank (c ⊔ a) = D.rank b - D.rank x := by linarith
  rw [hrk]
  linarith

/-! ### Maximal destabilizing elements -/

/-- `c` is the maximal destabilizing element of the interval `[a, b]`: it lies in `(a, b]`, has
maximal slope over `a` among the elements of `(a, b]`, and lies above every element of `(a, b]`
of that slope. -/
structure IsMaxDestabilizing (a b c : L) : Prop where
  /-- The element `c` lies strictly above `a`. -/
  left_lt : a < c
  /-- The element `c` lies below `b`. -/
  le_right : c ≤ b
  /-- The slope of `[a, c]` is maximal among the elements of `(a, b]`. -/
  slope_le (e : L) : a < e → e ≤ b → D.slope a e ≤ D.slope a c
  /-- Every element of `(a, b]` of the maximal slope lies below `c`. -/
  le_of_slope_eq (e : L) : a < e → e ≤ b → D.slope a e = D.slope a c → e ≤ c

namespace IsMaxDestabilizing

variable {D}

omit [IsStrictOrderedRing 𝕜] in
/-- The maximal destabilizing element of an interval is unique. -/
theorem unique {c' : L} (h : D.IsMaxDestabilizing a b c) (h' : D.IsMaxDestabilizing a b c') :
    c = c' :=
  have hs := le_antisymm (h'.slope_le c h.left_lt h.le_right) (h.slope_le c' h'.left_lt h'.le_right)
  le_antisymm (h'.le_of_slope_eq c h.left_lt h.le_right hs)
    (h.le_of_slope_eq c' h'.left_lt h'.le_right hs.symm)

omit [IsStrictOrderedRing 𝕜] in
/-- The interval up to the maximal destabilizing element is semistable. -/
theorem semistable (h : D.IsMaxDestabilizing a b c) : D.Semistable a c :=
  fun e hae hec ↦ h.slope_le e hae (hec.trans h.le_right)

/-- Above the maximal destabilizing element `c` of `[a, b]`, every element of `(c, b]` has slope
over `c` strictly less than the slope of `[a, c]`. -/
theorem slope_lt (h : D.IsMaxDestabilizing a b c) (hcd : c < d) (hdb : d ≤ b) :
    D.slope c d < D.slope a c := by
  by_contra! hle
  have had : a < d := h.left_lt.trans hcd
  have h1 := D.degree_sub_degree_eq_slope_mul h.left_lt.le
  have h2 := (D.le_slope_iff hcd).1 hle
  have h3 : D.slope a c ≤ D.slope a d := (D.le_slope_iff had).2 (by linarith)
  exact (h.le_of_slope_eq d had hdb (le_antisymm (h.slope_le d had hdb) h3)).not_gt hcd

end IsMaxDestabilizing

omit [IsStrictOrderedRing 𝕜] in
/-- An interval `[a, b]` with `a < b` is semistable exactly when `b` is its maximal destabilizing
element. -/
theorem semistable_iff_isMaxDestabilizing (hab : a < b) :
    D.Semistable a b ↔ D.IsMaxDestabilizing a b b :=
  ⟨fun h ↦ ⟨hab, le_rfl, h, fun _ _ heb _ ↦ heb⟩, IsMaxDestabilizing.semistable⟩

/-- The elements of `(a, b]` of maximal slope over `a` are closed under joins. -/
theorem slope_sup_eq (hac : a < c) (hcb : c ≤ b) (hae : a < e) (heb : e ≤ b)
    (hmax : ∀ x, a < x → x ≤ b → D.slope a x ≤ D.slope a c) (he : D.slope a e = D.slope a c) :
    D.slope a (c ⊔ e) = D.slope a c := by
  set μ := D.slope a c
  have hace : a < c ⊔ e := hac.trans_le le_sup_left
  have hinf := D.degree_sub_le_of_forall_slope_le hmax (le_inf hac.le hae.le)
    (inf_le_left.trans hcb)
  have hc := D.degree_sub_degree_eq_slope_mul hac.le
  have he' := D.degree_sub_degree_eq_slope_mul hae.le
  rw [he] at he'
  have hsup := D.degree_add_degree_le c e
  have hrk : μ * D.rank (c ⊔ e) + μ * D.rank (c ⊓ e) = μ * D.rank c + μ * D.rank e := by
    rw [← mul_add, ← mul_add, D.cast_rank_sup_add_cast_rank_inf]
  refine le_antisymm (hmax _ hace (sup_le hcb heb)) ((D.le_slope_iff hace).2 ?_)
  linarith

/-! ### Existence of the maximal destabilizing element -/

/-- The slope over `a` attains its maximum on `(a, b]`: some `c ∈ (a, b]` has slope over `a` at
least that of every `e ∈ (a, b]`. No bound on the degree is needed; supermodularity suffices. -/
theorem exists_slope_max (hab : a < b) :
    ∃ c, a < c ∧ c ≤ b ∧ ∀ e, a < e → e ≤ b → D.slope a e ≤ D.slope a c := by
  classical
  induction hn : D.rank b using Nat.strong_induction_on generalizing b with
  | ind n ih =>
    subst hn
    by_cases hs : D.Semistable a b
    · exact ⟨b, hab, le_rfl, hs⟩
    set μ := D.slope a b
    rw [semistable_iff] at hs
    push Not at hs
    obtain ⟨y₀, hay₀, hy₀b, hμ₀⟩ := hs
    -- Among the elements of slope larger than `μ`, take one `y` of greatest rank. The maximum on
    -- `(a, y]`, which exists by induction on the rank, is the maximum on `(a, b]`.
    let P : ℕ → Prop := fun n ↦ ∃ y, a < y ∧ y ≤ b ∧ μ < D.slope a y ∧ D.rank y = n
    have hP₀ : P (D.rank y₀) := ⟨y₀, hay₀, hy₀b, hμ₀, rfl⟩
    obtain ⟨y, hay, hyb, hμ, hry⟩ := Nat.findGreatest_spec (D.rank_le_rank hy₀b) hP₀
    have hyb' : y < b := hyb.lt_of_ne fun h ↦ hμ.ne (by rw [h])
    obtain ⟨c, hac, hcy, hc⟩ := ih _ (D.rank_lt_rank hyb') hay rfl
    refine ⟨c, hac, hcy.trans hyb, fun e hae heb ↦ ?_⟩
    by_contra! hlt
    set σ := D.slope a c
    have hσ : μ < σ := hμ.trans_le (hc y hay le_rfl)
    -- The join `y ⊔ e` has greater rank than `y`, so its slope is at most `μ`.
    have hsup : D.slope a (y ⊔ e) ≤ μ := by
      by_contra! h
      have hrk : D.rank (y ⊔ e) ≤ D.rank y := hry ▸ Nat.le_findGreatest
        (D.rank_le_rank (sup_le hyb heb)) ⟨y ⊔ e, hay.trans_le le_sup_left, sup_le hyb heb, h, rfl⟩
      have hey : e ≤ y := le_sup_right.trans (D.eq_of_le_of_rank_le le_sup_left hrk).ge
      exact (hc e hae hey).not_gt hlt
    -- Then supermodularity shows that the slope of `y ⊓ e` is at least the slope of `e`,
    -- although the maximum `σ` on `(a, y]` is smaller than the slope of `e`.
    have hinf := D.degree_sub_le_of_forall_slope_le hc (le_inf hay.le hae.le) inf_le_left
    have h1 := (D.slope_le_iff (hay.trans_le le_sup_left)).1 hsup
    have h2 := lt_of_not_ge fun h ↦ hμ.not_ge ((D.slope_le_iff hay).2 h)
    have h3 := lt_of_not_ge fun h ↦ hlt.not_ge ((D.slope_le_iff hae).2 h)
    have h4 := D.degree_add_degree_le y e
    have h5 : μ * D.rank (y ⊔ e) + μ * D.rank (y ⊓ e) = μ * D.rank y + μ * D.rank e := by
      rw [← mul_add, ← mul_add, D.cast_rank_sup_add_cast_rank_inf]
    have h6 := mul_nonneg (sub_nonneg.2 hσ.le)
      (D.cast_rank_sub_cast_rank_nonneg (inf_le_right : y ⊓ e ≤ e))
    linarith

/-- Every interval `[a, b]` with `a < b` has a maximal destabilizing element. -/
theorem exists_isMaxDestabilizing (hab : a < b) :
    ∃ c, D.IsMaxDestabilizing a b c := by
  classical
  obtain ⟨c₀, hac₀, hc₀b, hmax⟩ := D.exists_slope_max hab
  -- Among the elements of maximal slope, take one of greatest rank.
  let P : ℕ → Prop := fun n ↦ ∃ c, a < c ∧ c ≤ b ∧ D.slope a c = D.slope a c₀ ∧ D.rank c = n
  have hP₀ : P (D.rank c₀) := ⟨c₀, hac₀, hc₀b, rfl, rfl⟩
  obtain ⟨c, hac, hcb, hμ, hrc⟩ := Nat.findGreatest_spec (D.rank_le_rank hc₀b) hP₀
  have hmax' : ∀ x, a < x → x ≤ b → D.slope a x ≤ D.slope a c := hμ ▸ hmax
  refine ⟨c, hac, hcb, hmax', fun e hae heb he ↦ ?_⟩
  have hce : c ≤ c ⊔ e := le_sup_left
  have hsup := D.slope_sup_eq hac hcb hae heb hmax' he
  have hrk : D.rank (c ⊔ e) ≤ D.rank c := hrc ▸ Nat.le_findGreatest
    (D.rank_le_rank (sup_le hcb heb)) ⟨c ⊔ e, hac.trans_le hce, sup_le hcb heb, hsup.trans hμ, rfl⟩
  exact le_sup_right.trans (D.eq_of_le_of_rank_le hce hrk).ge

/-- The maximal destabilizing element of an interval `[a, b]` with `a < b`. -/
noncomputable def maxDestabilizing (hab : a < b) : L :=
  (D.exists_isMaxDestabilizing hab).choose

theorem isMaxDestabilizing_maxDestabilizing (hab : a < b) :
    D.IsMaxDestabilizing a b (D.maxDestabilizing hab) :=
  (D.exists_isMaxDestabilizing hab).choose_spec

/-- A maximal destabilizing element is the chosen one. -/
theorem IsMaxDestabilizing.eq_maxDestabilizing {D : RankDegree L 𝕜}
    (hc : D.IsMaxDestabilizing a b c) :
    c = D.maxDestabilizing (hc.left_lt.trans_le hc.le_right) :=
  hc.unique (D.isMaxDestabilizing_maxDestabilizing _)

/-! ### Harder–Narasimhan series -/

/-- A Harder–Narasimhan series: a strictly increasing series `a₀ < a₁ < ⋯ < a_k` whose
successive intervals `[aᵢ, aᵢ₊₁]` are semistable, with strictly decreasing slopes. -/
structure IsHNSeries (p : LTSeries L) : Prop where
  /-- Each step of the series is semistable. -/
  semistable (i : Fin p.length) : D.Semistable (p i.castSucc) (p i.succ)
  /-- The slopes of the steps strictly decrease. -/
  strictAnti_slope : StrictAnti fun i : Fin p.length ↦ D.slope (p i.castSucc) (p i.succ)

/-- The basic estimate behind the Harder–Narasimhan theorem. Let `[x, y]` be semistable of slope
`μ`, and suppose that above `y`, up to `z`, the degree over `y` is at most `μ` times the rank over
`y`, with equality only at `y`. Then on `[x, z]` the degree over `x` is at most `μ` times the rank
over `x`, with equality only below `y`. -/
private theorem degree_sub_le_of_semistable (hxy : x < y) (hs : D.Semistable x y) (hyz : y ≤ z)
    (hrest : ∀ c, y ≤ c → c ≤ z →
      D.degree c - D.degree y ≤ D.slope x y * (D.rank c - D.rank y) ∧
      (D.degree c - D.degree y = D.slope x y * (D.rank c - D.rank y) → c = y))
    (hxc : x ≤ c) (hcz : c ≤ z) :
    D.degree c - D.degree x ≤ D.slope x y * (D.rank c - D.rank x) ∧
      (D.degree c - D.degree x = D.slope x y * (D.rank c - D.rank x) → c ≤ y) := by
  set μ := D.slope x y
  -- Split `c` along `y`: the part `c ⊓ y` lies in `[x, y]`, the part `c ⊔ y` in `[y, z]`.
  have h1 := D.degree_add_degree_le c y
  have h2 : μ * D.rank (c ⊔ y) + μ * D.rank (c ⊓ y) = μ * D.rank c + μ * D.rank y := by
    rw [← mul_add, ← mul_add, D.cast_rank_sup_add_cast_rank_inf]
  obtain ⟨h3, h3eq⟩ := hrest (c ⊔ y) le_sup_right (sup_le hcz hyz)
  have h4 := hs.degree_sub_le (le_inf hxc hxy.le) inf_le_right
  refine ⟨by linarith, fun heq ↦ le_sup_left.trans (h3eq ?_).le⟩
  linarith

/-- Degree bound along a Harder–Narasimhan series `p`: if every step from `p i` on has slope less
than `μ`, then every `c ∈ [p i, p.last]` has degree over `p i` at most `μ` times its rank over
`p i`, with equality only if `c = p i`. -/
theorem IsHNSeries.degree_sub_le {D : RankDegree L 𝕜} {p : LTSeries L}
    (hp : D.IsHNSeries p) (i : Fin (p.length + 1)) (μ : 𝕜)
    (hμ : ∀ j : Fin p.length, i ≤ j.castSucc → D.slope (p j.castSucc) (p j.succ) < μ)
    (c : L) (hic : p i ≤ c) (hc : c ≤ p.last) :
    D.degree c - D.degree (p i) ≤ μ * (D.rank c - D.rank (p i)) ∧
      (D.degree c - D.degree (p i) = μ * (D.rank c - D.rank (p i)) → c = p i) := by
  induction i using Fin.reverseInduction generalizing μ c with
  | last =>
    obtain rfl : c = p (Fin.last _) := le_antisymm hc hic
    simp
  | cast i ih =>
    have hxy : p i.castSucc < p i.succ := p.strictMono Fin.castSucc_lt_succ
    have hν := hμ i le_rfl
    obtain ⟨hb, -⟩ := degree_sub_le_of_semistable D hxy (hp.semistable i)
      (p.monotone (Fin.le_last _))
      (ih _ (fun j hj ↦ hp.strictAnti_slope (Fin.succ_le_castSucc_iff.1 hj))) hic hc
    have hr := D.cast_rank_sub_cast_rank_nonneg hic
    refine ⟨hb.trans (mul_le_mul_of_nonneg_right hν.le hr), fun he ↦ ?_⟩
    -- Equality with `μ` larger than the first slope forces the rank difference to vanish.
    have hzero : (D.rank c : 𝕜) - D.rank (p i.castSucc) = 0 := by
      by_contra hne
      have := mul_lt_mul_of_pos_right hν (lt_of_le_of_ne hr (Ne.symm hne))
      linarith
    rw [sub_eq_zero, Nat.cast_inj] at hzero
    exact (D.eq_of_le_of_rank_le hic hzero.le).symm

namespace IsHNSeries

variable {D} {p q : LTSeries L}

/-- Each step of a Harder–Narasimhan series is the maximal destabilizing element of the interval
from the previous step to the end of the series. -/
theorem isMaxDestabilizing (hp : D.IsHNSeries p) (i : Fin p.length) :
    D.IsMaxDestabilizing (p i.castSucc) p.last (p i.succ) := by
  have hxy : p i.castSucc < p i.succ := p.strictMono Fin.castSucc_lt_succ
  have key (c : L) (hxc : p i.castSucc ≤ c) (hc : c ≤ p.last) :=
    degree_sub_le_of_semistable D hxy (hp.semistable i) (p.monotone (Fin.le_last _))
      (hp.degree_sub_le i.succ _ fun j hj ↦ hp.strictAnti_slope (Fin.succ_le_castSucc_iff.1 hj))
      hxc hc
  refine ⟨hxy, p.monotone (Fin.le_last _), fun e hxe he ↦ ?_, fun e hxe he hse ↦ ?_⟩
  · exact (D.slope_le_iff hxe).2 (key e hxe.le he).1
  · refine (key e hxe.le he).2 ?_
    rw [D.degree_sub_degree_eq_slope_mul hxe.le, hse]

/-- The first step of a Harder–Narasimhan series of positive length is the maximal destabilizing
element of the whole interval. -/
theorem isMaxDestabilizing_head (hp : D.IsHNSeries p) (h : p.length ≠ 0) :
    D.IsMaxDestabilizing p.head p.last (p 1) := by
  have : NeZero p.length := ⟨h⟩
  have := hp.isMaxDestabilizing 0
  rwa [Fin.succ_zero_eq_one'] at this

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

/-- The last step of a Harder–Narasimhan series has the least slope among the quotients: for `c`
in `[p.head, p.last)`, its slope is at most the slope of `[c, p.last]`. -/
theorem slope_eraseLast_last_le (hp : D.IsHNSeries p) (hac : p.head ≤ c) (hc : c < p.last) :
    D.slope p.eraseLast.last p.last ≤ D.slope c p.last := by
  obtain ⟨j, hj, hj'⟩ := p.exists_succ_eq_last_and_castSucc_eq_last_eraseLast
      (RelSeries.length_ne_zero_of_nontrivial
      ⟨_, p.head_mem, _, p.last_mem, (hac.trans_lt hc).ne⟩)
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
  obtain ⟨j, hj, hj'⟩ := p.exists_succ_eq_last_and_castSucc_eq_last_eraseLast
      (RelSeries.length_ne_zero_of_nontrivial
      ⟨_, p.head_mem, _, p.last_mem, (hac.trans_lt hc).ne⟩)
  rw [← hj'] at h ⊢
  exact (hp.slope_mul_rank_last_sub_le hac hc.le j hj).2
    (h ▸ D.degree_sub_degree_eq_slope_mul hc.le)

/-- The terms of two Harder–Narasimhan series with the same endpoints agree at every index both
series reach. -/
private theorem apply_eq_apply (hp : D.IsHNSeries p) (hq : D.IsHNSeries q)
    (hhead : p.head = q.head) (hlast : p.last = q.last) :
    ∀ (k : ℕ) (hkp : k < p.length + 1) (hkq : k < q.length + 1), p ⟨k, hkp⟩ = q ⟨k, hkq⟩ := by
  intro k
  induction k with
  | zero => exact fun _ _ ↦ hhead
  | succ k ih =>
    intro hkp hkq
    have hk := ih (by omega) (by omega)
    have hp' := hp.isMaxDestabilizing ⟨k, by omega⟩
    have hq' := hq.isMaxDestabilizing ⟨k, by omega⟩
    simp only [Fin.castSucc_mk, Fin.succ_mk] at hp' hq'
    rw [hk, hlast] at hp'
    exact hp'.unique hq'

/-- A Harder–Narasimhan series is determined by its endpoints. -/
theorem eq (hp : D.IsHNSeries p) (hq : D.IsHNSeries q) (hhead : p.head = q.head)
    (hlast : p.last = q.last) : p = q := by
  have hpq := apply_eq_apply hp hq hhead hlast
  -- A shorter series would reach the common endpoint at an index where the longer one is
  -- still strictly below it.
  have hlen : ∀ {p q : LTSeries L}, (∀ (k : ℕ) (hkp : k < p.length + 1)
      (hkq : k < q.length + 1), p ⟨k, hkp⟩ = q ⟨k, hkq⟩) → p.last = q.last →
      ¬ p.length < q.length := by
    intro p q hpq hlast hlt
    have h1 := hpq p.length (by omega) (by omega)
    have h2 : q ⟨p.length, by omega⟩ < q.last :=
      q.strictMono (Fin.lt_def.2 hlt)
    exact h2.ne (h1.symm.trans hlast)
  have hlen_eq : p.length = q.length := le_antisymm
    (not_lt.1 (hlen (fun k h h' ↦ (hpq k h' h).symm) hlast.symm)) (not_lt.1 (hlen hpq hlast))
  refine RelSeries.ext hlen_eq (funext fun i ↦ ?_)
  exact hpq i i.isLt (hlen_eq ▸ i.isLt)

/-- A Harder–Narasimhan series with distinct endpoints consists of a single step exactly when
the interval between its endpoints is semistable. -/
theorem length_eq_one_iff (hp : D.IsHNSeries p) (h : p.head < p.last) :
    p.length = 1 ↔ D.Semistable p.head p.last := by
  have hne : p.length ≠ 0 := RelSeries.length_ne_zero_of_nontrivial
    ⟨_, p.head_mem, _, p.last_mem, h.ne⟩
  have hmd := hp.isMaxDestabilizing_head hne
  have : NeZero p.length := ⟨hne⟩
  -- The index `1` is the successor of `0`, so its value is `1`.
  have hval : ((1 : Fin (p.length + 1)) : ℕ) = 1 := by
    rw [← Fin.succ_zero_eq_one', Fin.val_succ, Fin.val_zero]
  constructor
  · intro h1
    have h1' : p 1 = p.last := congrArg p (Fin.ext (by rw [hval, Fin.val_last, h1]))
    exact h1' ▸ hmd.semistable
  · intro hs
    have hlast := hmd.unique ((D.semistable_iff_isMaxDestabilizing h).1 hs)
    have := congrArg Fin.val (p.strictMono.injective hlast)
    rw [hval, Fin.val_last] at this
    exact this.symm

end IsHNSeries

omit [IsStrictOrderedRing 𝕜] in
/-- The trivial series at a single point is a Harder–Narasimhan series. -/
theorem isHNSeries_singleton (a : L) :
    D.IsHNSeries (RelSeries.singleton {(a, b) : L × L | a < b} a) :=
  ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩

/-- Existence of Harder–Narasimhan series: every interval `[a, b]` with `a ≤ b` has a
Harder–Narasimhan series from `a` to `b`. -/
theorem exists_isHNSeries (hab : a ≤ b) :
    ∃ p : LTSeries L, p.head = a ∧ p.last = b ∧ D.IsHNSeries p := by
  classical
  choose f hf using fun x (hx : x < b) ↦ D.exists_isMaxDestabilizing hx
  -- Iterate the passage to the maximal destabilizing element of `[x, b]`, starting from `a`.
  let next : L → L := fun x ↦ if hx : x < b then f x hx else b
  let g : ℕ → L := fun k ↦ next^[k] a
  have g_succ (k : ℕ) : g (k + 1) = next (g k) := Function.iterate_succ_apply' next k a
  have next_of_lt (x : L) (hx : x < b) : next x = f x hx := by simp [next, hx]
  have next_le (x : L) : next x ≤ b := by
    by_cases hx : x < b
    · exact (next_of_lt _ hx ▸ hf _ hx).le_right
    · simp [next, hx]
  have g_le (k : ℕ) : g k ≤ b := by
    cases k with
    | zero => exact hab
    | succ k => exact g_succ k ▸ next_le _
  have g_md (k : ℕ) (hk : g k < b) : D.IsMaxDestabilizing (g k) b (g (k + 1)) := by
    rw [g_succ, next_of_lt _ hk]
    exact hf _ hk
  -- The ranks increase strictly until `b` is reached, so `b` is reached.
  have hex : ∃ n, g n = b := by
    by_contra! hne
    have hrk (k : ℕ) : D.rank a + k ≤ D.rank (g k) := by
      induction k with
      | zero => simp [g]
      | succ k ih =>
        have := D.rank_lt_rank (g_md k ((g_le k).lt_of_ne (hne k))).left_lt
        omega
    have := hrk (D.rank b + 1)
    have := D.rank_le_rank (g_le (D.rank b + 1))
    omega
  let n := Nat.find hex
  have g_lt (k : ℕ) (hk : k < n) : g k < b := (g_le k).lt_of_ne (Nat.find_min hex hk)
  have hslope (m : ℕ) (hm : m < n - 1) :
      D.slope (g (m + 1)) (g (m + 1 + 1)) < D.slope (g m) (g (m + 1)) :=
    (g_md m (g_lt m (by omega))).slope_lt (g_md (m + 1) (g_lt (m + 1) (by omega))).left_lt
      (g_le _)
  have hanti : StrictAntiOn (fun m ↦ D.slope (g m) (g (m + 1))) (Set.Iic (n - 1)) :=
    strictAntiOn_Iic_of_succ_lt fun m hm ↦ by simpa [Nat.succ_eq_succ] using hslope m hm
  refine ⟨LTSeries.mk n (fun i ↦ g i) ?_, rfl, Nat.find_spec hex, ?_, ?_⟩
  · exact Fin.strictMono_iff_lt_succ.2 fun i ↦ (g_md i (g_lt i i.isLt)).left_lt
  · intro i
    exact (g_md i (g_lt i i.isLt)).semistable
  · intro i j hij
    exact hanti (Nat.le_sub_one_of_lt (i.isLt : (i : ℕ) < n))
      (Nat.le_sub_one_of_lt (j.isLt : (j : ℕ) < n)) hij

/-- The Harder–Narasimhan theorem: every interval `[a, b]` with `a ≤ b` has a unique
Harder–Narasimhan series from `a` to `b`. -/
theorem existsUnique_isHNSeries (hab : a ≤ b) :
    ∃! p : LTSeries L, p.head = a ∧ p.last = b ∧ D.IsHNSeries p := by
  obtain ⟨p, hpa, hpb, hp⟩ := D.exists_isHNSeries hab
  exact ⟨p, ⟨hpa, hpb, hp⟩, fun q ⟨hqa, hqb, hq⟩ ↦ hq.eq hp (hqa.trans hpa.symm)
    (hqb.trans hpb.symm)⟩

/-- The Harder–Narasimhan series of an interval `[a, b]` with `a ≤ b`. -/
noncomputable def hnSeries (hab : a ≤ b) : LTSeries L :=
  (D.exists_isHNSeries hab).choose

@[simp]
theorem head_hnSeries (hab : a ≤ b) : (D.hnSeries hab).head = a :=
  (D.exists_isHNSeries hab).choose_spec.1

@[simp]
theorem last_hnSeries (hab : a ≤ b) : (D.hnSeries hab).last = b :=
  (D.exists_isHNSeries hab).choose_spec.2.1

theorem isHNSeries_hnSeries (hab : a ≤ b) :
    D.IsHNSeries (D.hnSeries hab) :=
  (D.exists_isHNSeries hab).choose_spec.2.2

/-- The Harder–Narasimhan series of an interval `[a, b]` with `a < b` has positive length. -/
theorem length_hnSeries_ne_zero (hab : a < b) :
    (D.hnSeries hab.le).length ≠ 0 :=
  RelSeries.length_ne_zero_of_nontrivial
    ⟨_, RelSeries.head_mem _, _, RelSeries.last_mem _, by simpa using hab.ne⟩

/-- The first step of the Harder–Narasimhan series of an interval `[a, b]` with `a < b` is its
maximal destabilizing element. -/
theorem hnSeries_one (hab : a < b) :
    D.hnSeries hab.le 1 = D.maxDestabilizing hab := by
  have hmd := (D.isHNSeries_hnSeries hab.le).isMaxDestabilizing_head (D.length_hnSeries_ne_zero hab)
  rw [head_hnSeries, last_hnSeries] at hmd
  exact hmd.eq_maxDestabilizing

/-- A Harder–Narasimhan series is the Harder–Narasimhan series of the interval between its
endpoints. -/
theorem IsHNSeries.eq_hnSeries {D : RankDegree L 𝕜} {p : LTSeries L} (hp : D.IsHNSeries p) :
    p = D.hnSeries p.head_le_last :=
  hp.eq (D.isHNSeries_hnSeries _) (D.head_hnSeries _).symm (D.last_hnSeries _).symm

section LinearOrder

variable {L 𝕜 : Type*} [LinearOrder L] [AddCommGroup 𝕜] [PartialOrder 𝕜]

/-- On a linearly ordered set every degree is supermodular, since the join and meet of two
elements are the two elements themselves; so a strictly monotone rank and an arbitrary degree form
a rank and degree. On `Fin (n + 1)` with the rank `Fin.val`, this encodes a finite sequence of
points `(k, degree k)` in the plane. -/
def ofLinearOrder (rank : L → ℕ) (hrank : StrictMono rank) (degree : L → 𝕜) :
    RankDegree L 𝕜 where
  rank := rank
  degree := degree
  rank_strictMono := hrank
  rank_sup_add_rank_inf a b := by
    rcases le_total a b with h | h <;> simp [h, add_comm]
  isSubmodular_neg_degree := (isSubmodular_def _).2 fun a b ↦ by
    rcases le_total a b with h | h <;> simp [h, add_comm]

@[simp]
theorem rank_ofLinearOrder (rank : L → ℕ) (hrank : StrictMono rank) (degree : L → 𝕜) :
    (ofLinearOrder rank hrank degree).rank = rank :=
  (rfl)

@[simp]
theorem degree_ofLinearOrder (rank : L → ℕ) (hrank : StrictMono rank) (degree : L → 𝕜) :
    (ofLinearOrder rank hrank degree).degree = degree :=
  (rfl)

end LinearOrder

end RankDegree

end TauCeti
