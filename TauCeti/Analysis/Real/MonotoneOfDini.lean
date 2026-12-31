/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.Analysis.Real.DiniDeriv
import Mathlib.Analysis.Real.Cardinality
import TauCeti.Topology.Order.IntermediateValue
import TauCeti.Topology.Order.LocalMonotone

/-!
# Monotonicity from Dini derivatives

A continuous function whose upper right Dini derivative is nonnegative at every point outside a
countable set is monotone (`monotoneOn_of_upperRightDini_nonneg`). No differentiability,
measurability or bounded variation is assumed. The countable exceptional set cannot be replaced by
an arbitrary null set: minus the Cantor function is continuous with derivative `0` off the null
Cantor set, yet it is not monotone.

The theorem is the case `m = 0` of the mean value inequality
`mul_sub_le_image_sub_of_le_upperRightDini`: if `m ≤ D⁺f` on `(a, b)` off a countable set and
`f` is continuous on `[a, b]`, then `m * (b - a) ≤ f b - f a`. Applying these to `-f` gives the
dual statements for the lower right Dini derivative, `image_sub_le_mul_sub_of_lowerRightDini_le` and
`antitoneOn_of_lowerRightDini_nonpos`. Mathlib's
`image_le_of_liminf_slope_right_lt_deriv_boundary` is a comparison principle of the same kind,
with a bound on the lower right difference quotients at every point. The two inequalities together
give Lipschitz bounds, `lipschitzOnWith_of_rightDini` on an order-connected set and
`lipschitzWith_of_rightDini` on the line.

Without continuity, both one-sided derivatives must be controlled at every point:
`monotoneOn_of_lowerDini_nonneg` shows that a function whose lower right Dini derivative is
nonnegative on `[a, b)` and whose lower left Dini derivative is nonnegative on `(a, b]` is monotone
on `[a, b]`. It follows from the mean value inequality `mul_sub_le_image_sub_of_le_lowerDini`
(for `a ≤ b`, `m * (b - a) ≤ f b - f a` under the same two-sided hypotheses with bound `m`) applied
with `m = 0` on each subinterval; the upper form of that inequality, with upper Dini derivatives
bounded above, is `image_sub_le_mul_sub_of_upperDini_le`. Perron major and minor functions, which
need not be continuous, rely on this monotonicity. The function equal to `0` for `x ≤ 0` and to
`-1` for `x > 0` has both left Dini derivatives `0` everywhere, yet it is not monotone: its right
difference quotients at `0` are `-1 / h`.

## Implementation notes

The mean value inequality follows Bruckner's proof. If it fails, tilting `f` by a slope slightly
below `m` gives a function `g` with `g b < g a`. Some level strictly between them is not taken by
`g` on the exceptional set, since the image of a countable set is countable and an open interval
of reals is not. The last point of `[a, b]` at which `g` reaches that level lies in `(a, b)`
outside the exceptional set, and the upper right Dini derivative of `f` there is below `m`. The
tilt and the last points are in `exists_lt_forall_mem_Ioo_exists_upperRightDini_le`, which the
almost-everywhere version in `TauCeti.Analysis.Real.MonotoneOfDini.AlmostEverywhere` also uses.

For `mul_sub_le_image_sub_of_le_lowerDini`, fix `c < m`. The two Dini bounds let us apply
`TauCeti.monotoneOn_Icc_of_eventually_le` to show that `t ↦ f t - c * t` is monotone on
`[a, b]`. Comparing endpoint values gives `c * (b - a) ≤ f b - f a`. Letting `c` approach
`m` from below gives the desired inequality. Applying it with `m = 0` on each subinterval
proves `monotoneOn_of_lowerDini_nonneg`.

## References

- A. M. Bruckner, *Differentiation of Real Functions*, Lecture Notes in Mathematics 659,
  Springer, 1978, Chapter XI, Theorem 4.1 and Corollary 4.2, p. 189.
- N. Bourbaki, *Functions of a Real Variable: Elementary Theory*, Springer, 2004, Chapter I, §2,
  Proposition 2, p. 13.
-/

public section

open Filter Set
open scoped NNReal Topology

namespace TauCeti.Real

/-- **Last points of a tilted function.** If `f` is continuous on `[a, b]` and violates the mean
value inequality `m * (b - a) ≤ f b - f a`, then for some slope `c < m` the tilted function
`g t = f t - c * t` satisfies `g b < g a`, and takes every level strictly between `g b` and `g a` at
a point `t ∈ (a, b)` after which it stays below `g t`. At such a point the upper right Dini
derivative of `f` is at most `c`. -/
theorem exists_lt_forall_mem_Ioo_exists_upperRightDini_le {f : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hlt : f b - f a < m * (b - a)) :
    ∃ c < m, f b - c * b < f a - c * a ∧ ∀ y ∈ Ioo (f b - c * b) (f a - c * a),
      ∃ t ∈ Ioo a b, f t - c * t = y ∧ (∀ u ∈ Ioc t b, f u - c * u < f t - c * t) ∧
        upperRightDini f t ≤ (c : EReal) := by
  have hab' : a < b := hab.lt_of_ne <| by rintro rfl; simp at hlt
  -- Any slope `c` strictly between that of the chord and `m` works.
  obtain ⟨c, hc, hcm⟩ := exists_between ((div_lt_iff₀ (sub_pos.2 hab')).2 hlt)
  rw [div_lt_iff₀ (sub_pos.2 hab')] at hc
  refine ⟨c, hcm, by linarith, fun y hy ↦ ?_⟩
  have hg : ContinuousOn (fun t ↦ f t - c * t) (Icc a b) := hf.sub (by fun_prop)
  -- Let `t` be the last point of `[a, b]` at which the tilted function reaches the level `y`.
  obtain ⟨t, ht, rfl, hafter⟩ := hg.exists_mem_Ioo_eq_and_forall_mem_Ioc_lt hab hy.2 hy.1
  refine ⟨t, ht, rfl, hafter, ?_⟩
  -- Every secant of `f` from `t` to a point of `(t, b]` has slope below `c`.
  rw [upperRightDini_def]
  refine limsup_le_of_le (h := ?_)
  filter_upwards [Ioc_mem_nhdsGT ht.2] with u hu
  have hs : (u - t) * slope f t u = f u - f t := sub_smul_slope f t u
  exact EReal.coe_le_coe_iff.2 (by nlinarith [hafter u hu, sub_pos.2 hu.1])

/-- **Mean value inequality for the upper right Dini derivative.** If `f` is continuous on
`[a, b]` and its upper right Dini derivative is at least `m` at every point of `(a, b)` outside a
countable set, then `m * (b - a) ≤ f b - f a` (cf. Bruckner, Chapter XI, Theorem 4.1). -/
theorem mul_sub_le_image_sub_of_le_upperRightDini {f : ℝ → ℝ} {a b m : ℝ} {s : Set ℝ}
    (hab : a ≤ b) (hs : s.Countable) (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ x ∈ Ioo a b, x ∉ s → (m : EReal) ≤ upperRightDini f x) :
    m * (b - a) ≤ f b - f a := by
  by_contra! hlt
  obtain ⟨c, hcm, hgab, hlevel⟩ := exists_lt_forall_mem_Ioo_exists_upperRightDini_le hab hf hlt
  -- Choose a level that the tilted function `t ↦ f t - c * t` does not take on `s`.
  obtain ⟨y, hy, hys⟩ :
      (Ioo (f b - c * b) (f a - c * a) \ (fun t ↦ f t - c * t) '' s).Nonempty := by
    refine sdiff_nonempty.mpr fun hsub ↦ ?_
    have := (hs.image _).mono hsub
    rw [Cardinal.Real.Ioo_countable_iff] at this
    exact this.not_gt hgab
  -- The last point `t` at that level is outside `s`, but `D⁺f(t) ≤ c < m`.
  obtain ⟨t, ht, hty, -, hdini⟩ := hlevel y hy
  have hts : t ∉ s := fun hts ↦ hys ⟨t, hts, hty⟩
  exact (EReal.coe_le_coe_iff.mp ((hf' t ht hts).trans hdini)).not_gt hcm

/-- **Mean value inequality for the lower right Dini derivative.** If `f` is continuous on
`[a, b]` and its lower right Dini derivative is at most `M` at every point of `(a, b)` outside a
countable set, then `f b - f a ≤ M * (b - a)`. -/
theorem image_sub_le_mul_sub_of_lowerRightDini_le {f : ℝ → ℝ} {a b M : ℝ} {s : Set ℝ}
    (hab : a ≤ b) (hs : s.Countable) (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ x ∈ Ioo a b, x ∉ s → lowerRightDini f x ≤ (M : EReal)) :
    f b - f a ≤ M * (b - a) := by
  have := mul_sub_le_image_sub_of_le_upperRightDini (f := -f) (m := -M) hab hs hf.neg
    fun x hx hxs ↦ by
      rw [upperRightDini_neg, EReal.coe_neg, EReal.neg_le_neg_iff]
      exact hf' x hx hxs
  simp only [Pi.neg_apply] at this
  linarith

/-- **Lipschitz functions from right Dini derivatives, on a set.** A function continuous on an
order-connected set `D` is `K`-Lipschitz on `D` as soon as, at every interior point of `D` outside a
countable set, its upper right Dini derivative is at least `-K` and its lower right Dini derivative
at most `K`. -/
theorem lipschitzOnWith_of_rightDini {f : ℝ → ℝ} {D s : Set ℝ} {K : ℝ≥0} (hD : D.OrdConnected)
    (hs : s.Countable) (hf : ContinuousOn f D)
    (hlow : ∀ x ∈ interior D, x ∉ s → ((-K : ℝ) : EReal) ≤ upperRightDini f x)
    (hup : ∀ x ∈ interior D, x ∉ s → lowerRightDini f x ≤ ((K : ℝ) : EReal)) :
    LipschitzOnWith K f D := by
  have hint {a b : ℝ} (ha : a ∈ D) (hb : b ∈ D) : Ioo a b ⊆ interior D :=
    interior_Icc.symm.subset.trans (interior_mono (hD.out ha hb))
  refine LipschitzOnWith.of_le_add_mul K fun x hx y hy ↦ ?_
  rw [Real.dist_eq]
  rcases le_total x y with hxy | hxy
  · have := mul_sub_le_image_sub_of_le_upperRightDini hxy hs (hf.mono (hD.out hx hy))
      fun z hz ↦ hlow z (hint hx hy hz)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy)]
    linarith
  · have := image_sub_le_mul_sub_of_lowerRightDini_le hxy hs (hf.mono (hD.out hy hx))
      fun z hz ↦ hup z (hint hy hx hz)
    rw [abs_of_nonneg (sub_nonneg.2 hxy)]
    linarith

/-- **Lipschitz functions from right Dini derivatives.** A continuous function is `K`-Lipschitz as
soon as its upper right Dini derivative is at least `-K` and its lower right Dini derivative at most
`K` at every point. -/
theorem lipschitzWith_of_rightDini {f : ℝ → ℝ} {K : ℝ≥0} (hf : Continuous f)
    (hlow : ∀ x, ((-K : ℝ) : EReal) ≤ upperRightDini f x)
    (hup : ∀ x, lowerRightDini f x ≤ ((K : ℝ) : EReal)) : LipschitzWith K f :=
  lipschitzOnWith_univ.1 <| lipschitzOnWith_of_rightDini ordConnected_univ countable_empty
    hf.continuousOn (fun x _ _ ↦ hlow x) fun x _ _ ↦ hup x

/-- **Monotonicity off a countable set.** A function continuous on an order-connected set `D`
whose upper right Dini derivative is nonnegative at every interior point of `D` outside a
countable set is monotone on `D` (Bruckner, Chapter XI, Corollary 4.2). -/
theorem monotoneOn_of_upperRightDini_nonneg {f : ℝ → ℝ} {D s : Set ℝ} (hD : D.OrdConnected)
    (hs : s.Countable) (hf : ContinuousOn f D)
    (hf' : ∀ x ∈ interior D, x ∉ s → 0 ≤ upperRightDini f x) : MonotoneOn f D := by
  intro x hx y hy hxy
  have hsub : Icc x y ⊆ D := hD.out hx hy
  have hint : Ioo x y ⊆ interior D := interior_Icc.symm.subset.trans (interior_mono hsub)
  have := mul_sub_le_image_sub_of_le_upperRightDini (m := 0) hxy hs (hf.mono hsub)
    fun z hz hzs ↦ by
      simpa using hf' z (hint hz) hzs
  linarith

/-- **Antitonicity off a countable set.** A function continuous on an order-connected set `D`
whose lower right Dini derivative is nonpositive at every interior point of `D` outside a
countable set is antitone on `D`. -/
theorem antitoneOn_of_lowerRightDini_nonpos {f : ℝ → ℝ} {D s : Set ℝ} (hD : D.OrdConnected)
    (hs : s.Countable) (hf : ContinuousOn f D)
    (hf' : ∀ x ∈ interior D, x ∉ s → lowerRightDini f x ≤ 0) : AntitoneOn f D := by
  intro x hx y hy hxy
  have hsub : Icc x y ⊆ D := hD.out hx hy
  have hint : Ioo x y ⊆ interior D := interior_Icc.symm.subset.trans (interior_mono hsub)
  have := image_sub_le_mul_sub_of_lowerRightDini_le (M := 0) hxy hs (hf.mono hsub)
    fun z hz hzs ↦ by
      simpa using hf' z (hint hz) hzs
  linarith

/-- **Mean value inequality without continuity.** Let `a ≤ b`. If `m` is at most the lower right
Dini derivative of `f` at every point of `[a, b)` and at most its lower left Dini derivative at
every point of `(a, b]`, then `m * (b - a) ≤ f b - f a`. No continuity is assumed. -/
theorem mul_sub_le_image_sub_of_le_lowerDini {f : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b)
    (hr : ∀ x ∈ Ico a b, (m : EReal) ≤ lowerRightDini f x)
    (hl : ∀ x ∈ Ioc a b, (m : EReal) ≤ lowerLeftDini f x) :
    m * (b - a) ≤ f b - f a := by
  refine le_of_tendsto ((tendsto_id (x := 𝓝 m)).mul_const (b - a) |>.mono_left
    (nhdsWithin_le_nhds (s := Iio m))) ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  have hlt : (c : EReal) < m := EReal.coe_lt_coe_iff.2 hc
  have htilt : MonotoneOn (fun t ↦ f t - c * t) (Icc a b) := by
    refine TauCeti.monotoneOn_Icc_of_eventually_le (fun x hx ↦ ?_) fun x hx ↦ ?_
    · have hx' := hlt.trans_le (hr x hx)
      rw [lowerRightDini_def] at hx'
      filter_upwards [eventually_lt_of_lt_liminf hx', self_mem_nhdsWithin] with y hy hxy
      have hs : (y - x) * slope f x y = f y - f x := sub_smul_slope f x y
      nlinarith [EReal.coe_lt_coe_iff.1 hy, sub_pos.2 (mem_Ioi.1 hxy)]
    · have hx' := hlt.trans_le (hl x hx)
      rw [lowerLeftDini_def] at hx'
      filter_upwards [eventually_lt_of_lt_liminf hx', self_mem_nhdsWithin] with y hy hyx
      have hs : (y - x) * slope f x y = f y - f x := sub_smul_slope f x y
      nlinarith [EReal.coe_lt_coe_iff.1 hy, sub_pos.2 (mem_Iio.1 hyx)]
  -- `change` unfolds the multiplication `(· * (b - a)) id c` of the limit statement
  change c * (b - a) ≤ f b - f a
  linarith [htilt (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab]

/-- **Mean value inequality without continuity, upper form.** Let `a ≤ b`. If the upper right Dini
derivative of `f` is at most `M` at every point of `[a, b)` and its upper left Dini derivative is
at most `M` at every point of `(a, b]`, then `f b - f a ≤ M * (b - a)`. No continuity is
assumed. -/
theorem image_sub_le_mul_sub_of_upperDini_le {f : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hr : ∀ x ∈ Ico a b, upperRightDini f x ≤ (M : EReal))
    (hl : ∀ x ∈ Ioc a b, upperLeftDini f x ≤ (M : EReal)) :
    f b - f a ≤ M * (b - a) := by
  have h := mul_sub_le_image_sub_of_le_lowerDini (f := -f) (m := -M) hab
    (fun x hx ↦ by rw [lowerRightDini_neg, EReal.coe_neg, EReal.neg_le_neg_iff]; exact hr x hx)
    (fun x hx ↦ by rw [lowerLeftDini_neg, EReal.coe_neg, EReal.neg_le_neg_iff]; exact hl x hx)
  simp only [Pi.neg_apply] at h
  linarith

/-- **Monotonicity without continuity.** A function whose lower right Dini derivative is
nonnegative at every point of `[a, b)` and whose lower left Dini derivative is nonnegative at every
point of `(a, b]` is monotone on `[a, b]`. -/
theorem monotoneOn_of_lowerDini_nonneg {f : ℝ → ℝ} {a b : ℝ}
    (hr : ∀ x ∈ Ico a b, 0 ≤ lowerRightDini f x)
    (hl : ∀ x ∈ Ioc a b, 0 ≤ lowerLeftDini f x) : MonotoneOn f (Icc a b) := by
  intro x hx y hy hxy
  have h := mul_sub_le_image_sub_of_le_lowerDini (f := f) (m := 0) hxy
    (fun z hz ↦ by simpa using hr z ⟨hx.1.trans hz.1, hz.2.trans_le hy.2⟩)
    (fun z hz ↦ by simpa using hl z ⟨hx.1.trans_lt hz.1, hz.2.trans hy.2⟩)
  simpa using h

end TauCeti.Real
