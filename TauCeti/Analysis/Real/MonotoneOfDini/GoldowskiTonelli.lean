/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Real.DiniDeriv
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Analysis.Real.MonotoneOfDini.AlmostEverywhere
import TauCeti.Topology.Baire.Lemmas
import TauCeti.Topology.Order.IntermediateValue

/-!
# The Goldowski–Tonelli theorem

Let `f` be continuous on an order-connected set `D ⊆ ℝ`. If `f` has a derivative, finite or
infinite, at every interior point of `D` outside a countable set, and this derivative is nonnegative
almost everywhere, then `f` is monotone on `D`. In contrast to the criterion
`TauCeti.Real.monotoneOn_of_ae_upperRightDini_nonneg`, the hypotheses do not exclude the derivative
`-∞` outside a countable set.

Only the right derivative is used, and only in the form of a dichotomy: at every interior point
outside a countable set, `D₊f > -∞` or `D⁺f < 0`, where `D₊f` and `D⁺f` are the lower and the upper
right Dini derivatives. If the right derivative exists in `[-∞, ∞]`, that is, `D₊f = D⁺f`, then one
of the two holds.

## The proof

The argument follows the plan of Saks, Chapter VI, Theorem 7.9, with the right Dini dichotomy
in place of the existence of a derivative. Thomson attributes the proof to Saks.

Let `U` be the interior of `D` and `P` the set of the points of `U` that have no neighbourhood on
which `f` is monotone. At the points of `U` outside `P`, `D⁺f ≥ 0`. If `P` were not empty, then by
the Baire category theorem for the locally closed set `P`, there would be an open interval `J ⊆ U`
that meets `P` and satisfies one of the following.

* `J ∩ P` is a single point, or there is a `c` such that `f y - f x ≥ c (y - x)` for `x ∈ J ∩ P`
  and `x < y`, `y ∈ J`. Then `D⁺f > -∞` on `J` with at most one exception, so `f` is monotone on `J`
  by the criterion above, and `J` does not meet `P`.
* There is a `c > 0` such that `f y - f x ≤ -c (y - x)` for `x ∈ J ∩ P` and `x < y`, `y ∈ J`. As
  `D⁺f ≥ 0` almost everywhere, there is a point of `J \ P` to the right of a point of `J ∩ P`. So
  some point `u` of `J ∩ P` is the left end of an interval on which `f` is monotone. This
  contradicts the inequality at `x = u`.

So `P` is empty, and `D⁺f ≥ 0` on `U`.

## Main results

These theorems are in the namespace `Set.OrdConnected`.

* `monotoneOn_of_ae_upperRightDini_nonneg_of_bot_lt_lowerRightDini_or_upperRightDini_lt_zero`
  gives monotonicity under the dichotomy `D₊f > -∞` or `D⁺f < 0`.
* `Set.OrdConnected.monotoneOn_of_ae_deriv_nonneg`: the **Goldowski–Tonelli theorem**, with a
  hypothesis on the right derivative only.
* `Set.OrdConnected.antitoneOn_of_ae_deriv_nonpos`: its form for antitone functions.

## References

* A. M. Bruckner, *Differentiation of Real Functions*, Lecture Notes in Mathematics 659, Springer,
  1978, Chapter XI, p. 174.
* S. Saks, *Theory of the Integral*, 2nd ed., Monografie Matematyczne 7, 1937, Chapter VI, §7,
  Theorem 7.9, pp. 206–207.
* B. S. Thomson, *Real Functions*, Lecture Notes in Mathematics 1170, Springer, 1985, §56, p. 137.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti.Real

/-- `x` has a neighbourhood in `U` on which `f` is monotone. -/
private def MonotoneNear (f : ℝ → ℝ) (U : Set ℝ) (x : ℝ) : Prop :=
  ∃ c d, x ∈ Ioo c d ∧ Ioo c d ⊆ U ∧ MonotoneOn f (Ioo c d)

/-- `D⁺f ≥ 0` at a point with a neighbourhood of monotonicity. -/
private theorem MonotoneNear.upperRightDini_nonneg {f : ℝ → ℝ} {U : Set ℝ} {x : ℝ}
    (h : MonotoneNear f U x) : 0 ≤ upperRightDini f x := by
  obtain ⟨c, d, hx, -, hmono⟩ := h
  refine (le_lowerRightDini_of_eventually_le_sub (d := 0) fun e he ↦ ?_).trans
    (lowerRightDini_le_upperRightDini f x)
  filter_upwards [Ioo_mem_nhdsGT hx.2] with y hy
  have := hmono hx ⟨hx.1.trans hy.1, hy.2⟩ hy.1.le
  nlinarith [mul_pos he (sub_pos.2 hy.1)]

/-- The points with a neighbourhood of monotonicity form an open set. -/
private theorem isOpen_setOf_monotoneNear (f : ℝ → ℝ) (U : Set ℝ) :
    IsOpen {y | MonotoneNear f U y} :=
  isOpen_iff_mem_nhds.2 fun _ ⟨p, q, hy, hpq⟩ ↦
    mem_of_superset (isOpen_Ioo.mem_nhds hy) fun _ hw ↦ ⟨p, q, hw, hpq⟩

/-- Let `D⁺f ≥ 0` almost everywhere on the open interval `(c, d)`. If `D⁺f > -∞` at the points of
`(c, d)` that have no neighbourhood of monotonicity, with countably many exceptions, then there are
no such points in `(c, d)`. -/
private theorem monotoneNear_of_mem_Ioo {f : ℝ → ℝ} {U s : Set ℝ} {c d : ℝ} (hf : ContinuousOn f U)
    (hae : ∀ᵐ x, x ∈ U → 0 ≤ upperRightDini f x) (hU : Ioo c d ⊆ U) (hs : s.Countable)
    (h : ∀ x ∈ Ioo c d, ¬MonotoneNear f U x → x ∉ s → ⊥ < upperRightDini f x) {x : ℝ}
    (hx : x ∈ Ioo c d) : MonotoneNear f U x := by
  refine ⟨c, d, hx, hU, monotoneOn_of_ae_upperRightDini_nonneg ordConnected_Ioo hs (hf.mono hU) ?_
    (hae.mono fun y hy hyJ ↦ hy (hU (interior_subset hyJ)))⟩
  intro y hy hys
  rw [interior_Ioo] at hy
  by_cases hM : MonotoneNear f U y
  · exact EReal.bot_lt_zero.trans_le hM.upperRightDini_nonneg
  · exact h y hy hM hys

/-- The points of `(a, b)` without a neighbourhood of monotonicity cannot all have a steep descent
to their right: if `D⁺f ≥ 0` almost everywhere and `f y - f x ≤ -c (y - x)` for each such point `x`
and all `y ∈ (x, b)`, where `c > 0`, then there is no such point. -/
private theorem monotoneNear_of_forall_sub_le {f : ℝ → ℝ} {U : Set ℝ} {a b c : ℝ}
    (hf : ContinuousOn f U) (hae : ∀ᵐ x, x ∈ U → 0 ≤ upperRightDini f x) (hU : Ioo a b ⊆ U)
    (hc : 0 < c) (h : ∀ x ∈ Ioo a b, ¬MonotoneNear f U x → ∀ y ∈ Ioo x b,
      f y - f x ≤ -c * (y - x)) {x : ℝ} (hx : x ∈ Ioo a b) : MonotoneNear f U x := by
  by_contra hxP
  -- `D⁺f < 0` at the points without a neighbourhood of monotonicity
  have hneg (y : ℝ) (hy : y ∈ Ioo a b) (hyP : ¬MonotoneNear f U y) : upperRightDini f y < 0 := by
    refine (upperRightDini_le_of_eventually_sub_le (d := -c) fun e he ↦ ?_).trans_lt
      (by exact_mod_cast neg_lt_zero.2 hc)
    filter_upwards [Ioo_mem_nhdsGT hy.2] with z hz
    nlinarith [h y hy hyP z hz, mul_pos he (sub_pos.2 hz.1)]
  -- so there is a point `z` in `(x, b)` with a neighbourhood of monotonicity
  obtain ⟨z, hzae, hz⟩ := (Measure.dense_of_ae hae).exists_between hx.2
  have hzJ : z ∈ Ioo a b := ⟨hx.1.trans hz.1, hz.2⟩
  have hzM : MonotoneNear f U z := by
    by_contra hzP
    exact (hneg z hzJ hzP).not_ge (hzae (hU hzJ))
  -- the last point `u` before `z` without such a neighbourhood
  have hcl : closure {y | MonotoneNear f U y}ᶜ = {y | MonotoneNear f U y}ᶜ :=
    (isOpen_setOf_monotoneNear f U).isClosed_compl.closure_eq
  obtain ⟨u, ⟨hxu, huz⟩, ⟨huP, -⟩, huN⟩ :=
    exists_mem_closure_inter_closure_Ioc_subset (P := {y | MonotoneNear f U y}ᶜ)
      (N := {y | MonotoneNear f U y}) hz.1 (subset_closure hxP) (by rw [hcl]; exact not_not.2 hzM)
      (fun y _ ↦ (em (MonotoneNear f U y)).symm)
  rw [hcl] at huP
  have huJ : u ∈ Ioo a b := ⟨hx.1.trans_le hxu, huz.trans hz.2⟩
  -- `f` is monotone on `[u, z)`, which contradicts the descent at `u`
  have hmono : MonotoneOn f (Ico u z) := by
    have hsub : Ico u z ⊆ U := fun y hy ↦ hU ⟨huJ.1.trans_le hy.1, hy.2.trans hz.2⟩
    refine monotoneOn_of_ae_upperRightDini_nonneg ordConnected_Ico countable_empty (hf.mono hsub)
      (fun y hy _ ↦ ?_) (hae.mono fun y hy hyJ ↦ hy (hsub (interior_subset hyJ)))
    rw [interior_Ico] at hy
    exact EReal.bot_lt_zero.trans_le (huN ⟨hy.1, hy.2.le⟩).upperRightDini_nonneg
  obtain ⟨w, huw, hwz⟩ := exists_between huz
  have h1 := h u huJ huP w ⟨huw, hwz.trans hz.2⟩
  have h2 := hmono (left_mem_Ico.2 huz) ⟨huw.le, hwz⟩ huw.le
  nlinarith [mul_pos hc (sub_pos.2 huw)]

/-- The points `p` such that the secants of `g` from `p` to the points `y ∈ U` with
`p < y < p + 1/(n + 1)` have slope at least `c`. -/
private def secantSet (g : ℝ → ℝ) (U : Set ℝ) (c : ℝ) (n : ℕ) : Set ℝ :=
  {p | ∀ y ∈ U, p < y → y < p + 1 / ((n : ℝ) + 1) → c * (y - p) ≤ g y - g p}

/-- If `g` is continuous on `P`, then the trace of `secantSet g U c n` on `P` is closed in `P`. -/
private theorem isClosed_preimage_secantSet {g : ℝ → ℝ} {P : Set ℝ} (hg : ContinuousOn g P)
    (U : Set ℝ) (c : ℝ) (n : ℕ) : IsClosed ((↑) ⁻¹' secantSet g U c n : Set P) := by
  have hg' : Continuous fun p : P ↦ g p := hg.domRestrict
  simp only [secantSet, ofPred_forall, preimage_iInter]
  refine isClosed_biInter fun y _ ↦ ?_
  refine isClosed_imp (isOpen_lt continuous_subtypeVal continuous_const) ?_
  refine isClosed_imp (isOpen_lt continuous_const (by fun_prop)) ?_
  exact isClosed_le (by fun_prop) (continuous_const.sub hg')

/-- If `r < D₊g(x)`, then `x` lies in `secantSet g U c m` for all large `m` and every `c ≤ r`. -/
private theorem exists_mem_secantSet {g : ℝ → ℝ} {x r : ℝ} (U : Set ℝ)
    (h : (r : EReal) < lowerRightDini g x) : ∃ n : ℕ, ∀ m ≥ n, ∀ c ≤ r, x ∈ secantSet g U c m := by
  rw [lowerRightDini_def] at h
  obtain ⟨u, hxu, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_lt_of_lt_liminf h)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hxu)
  refine ⟨n, fun m hm c hc y _ hxy hy ↦ ?_⟩
  have h1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := Nat.one_div_le_one_div hm
  have h2 : r < slope g x y := EReal.coe_lt_coe_iff.1 (hu ⟨hxy, by linarith⟩)
  rw [slope_def_field, lt_div_iff₀ (sub_pos.2 hxy)] at h2
  exact (mul_le_mul_of_nonneg_right hc (sub_pos.2 hxy).le).trans h2.le

/-- The dichotomy at a point `x`, in terms of the sets `secantSet`. -/
private theorem exists_mem_secantSet_or {f : ℝ → ℝ} {x : ℝ} (U : Set ℝ)
    (h : ⊥ < lowerRightDini f x ∨ upperRightDini f x < 0) :
    ∃ n : ℕ, x ∈ secantSet f U (-n) n ∨ x ∈ secantSet (-f) U (1 / ((n : ℝ) + 1)) n := by
  rcases h with h | h
  · obtain ⟨r, -, hr⟩ := EReal.lt_iff_exists_real_btwn.1 h
    obtain ⟨n, hn⟩ := exists_mem_secantSet U hr
    obtain ⟨k, hk⟩ := exists_nat_ge (-r)
    refine ⟨max n k, .inl (hn _ (le_max_left n k) _ ?_)⟩
    have : (k : ℝ) ≤ ((max n k : ℕ) : ℝ) := by exact_mod_cast le_max_right n k
    linarith
  · have h0 : 0 < lowerRightDini (-f) x := by
      rwa [lowerRightDini_neg, ← neg_zero, EReal.neg_lt_neg_iff]
    obtain ⟨r, hr0, hr⟩ := EReal.lt_iff_exists_real_btwn.1 h0
    obtain ⟨n, hn⟩ := exists_mem_secantSet U hr
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (EReal.coe_pos.1 hr0)
    exact ⟨max n k, .inr (hn _ (le_max_left n k) _
      ((Nat.one_div_le_one_div (le_max_right n k)).trans hk.le))⟩

/-- The Baire category step: a point without a neighbourhood of monotonicity gives an open interval
that contains such a point and on which the three alternatives hold uniformly. -/
private theorem exists_Ioo_of_not_monotoneNear {f : ℝ → ℝ} {U s : Set ℝ} (hU : IsOpen U)
    (hf : ContinuousOn f U) (hs : s.Countable)
    (h : ∀ x ∈ U, x ∉ s → ⊥ < lowerRightDini f x ∨ upperRightDini f x < 0) {x : ℝ} (hx : x ∈ U)
    (hxM : ¬MonotoneNear f U x) :
    ∃ p a b : ℝ, p ∈ Ioo a b ∧ Ioo a b ⊆ U ∧ ¬MonotoneNear f U p ∧
      ((∃ t, ∀ q ∈ Ioo a b, ¬MonotoneNear f U q → q = t) ∨
        (∃ c, ∀ q ∈ Ioo a b, ¬MonotoneNear f U q → ∀ y ∈ Ioo q b, c * (y - q) ≤ f y - f q) ∨
        ∃ c > 0, ∀ q ∈ Ioo a b, ¬MonotoneNear f U q → ∀ y ∈ Ioo q b,
          f y - f q ≤ -c * (y - q)) := by
  set P := {y | y ∈ U ∧ ¬MonotoneNear f U y}
  have hne : P.Nonempty := ⟨x, hx, hxM⟩
  have : LocallyCompactSpace P := (hU.isLocallyClosed.inter
    (isOpen_setOf_monotoneNear f U).isClosed_compl.isLocallyClosed).locallyCompactSpace
  have := hs.to_subtype
  have hfP : ContinuousOn f P := hf.mono fun y hy ↦ hy.1
  -- three countable families of relatively closed sets cover `P`
  let F : s ⊕ ℕ ⊕ ℕ → Set ℝ := Sum.elim (fun t ↦ {(t : ℝ)}) (Sum.elim
    (fun n ↦ secantSet f U (-n) n) (fun n ↦ secantSet (-f) U (1 / ((n : ℝ) + 1)) n))
  have hF : ∀ i, IsClosed ((↑) ⁻¹' F i : Set P) := by
    rintro (t | n | n)
    exacts [isClosed_singleton.preimage continuous_subtypeVal,
      isClosed_preimage_secantSet hfP U _ _, isClosed_preimage_secantSet hfP.neg U _ _]
  have hcov : P ⊆ ⋃ i, F i := by
    intro p hp
    by_cases hps : p ∈ s
    · exact mem_iUnion.2 ⟨.inl ⟨p, hps⟩, mem_singleton p⟩
    · obtain ⟨n, hn | hn⟩ := exists_mem_secantSet_or U (h p hp.1 hps)
      exacts [mem_iUnion.2 ⟨.inr (.inl n), hn⟩, mem_iUnion.2 ⟨.inr (.inr n), hn⟩]
  obtain ⟨i, V, hV, ⟨p, hpV, hpU, hpM⟩, hVF⟩ :=
    hne.exists_isOpen_inter_subset_of_subset_iUnion hF hcov
  -- an interval around `p` of length at most `1/(n + 1)` on which the alternative holds
  have key (n : ℕ) : ∃ a b : ℝ, p ∈ Ioo a b ∧ Ioo a b ⊆ V ∩ U ∧ b - a ≤ 1 / ((n : ℝ) + 1) := by
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 ((hV.inter hU).mem_nhds ⟨hpV, hpU⟩)
    obtain ⟨r, hr, hrm⟩ := exists_between (lt_min hε (half_pos (Nat.one_div_pos_of_nat (n := n))))
    rw [lt_min_iff] at hrm
    refine ⟨p - r, p + r, ⟨by linarith, by linarith⟩, ?_, by linarith⟩
    exact Real.ball_eq_Ioo p r ▸ (Metric.ball_subset_ball hrm.1.le).trans h
  rcases i with t | n | n
  · obtain ⟨a, b, hp, hab, -⟩ := key 0
    exact ⟨p, a, b, hp, hab.trans inter_subset_right, hpM, .inl ⟨t, fun q hq hqM ↦
      hVF ⟨(hab hq).1, (hab hq).2, hqM⟩⟩⟩
  · obtain ⟨a, b, hp, hab, hd⟩ := key n
    exact ⟨p, a, b, hp, hab.trans inter_subset_right, hpM, .inr (.inl ⟨-(n : ℝ), fun q hq hqM y hy ↦
      hVF ⟨(hab hq).1, (hab hq).2, hqM⟩ y (hab ⟨hq.1.trans hy.1, hy.2⟩).2 hy.1
        (by linarith [hq.1, hy.2])⟩)⟩
  · obtain ⟨a, b, hp, hab, hd⟩ := key n
    refine ⟨p, a, b, hp, hab.trans inter_subset_right, hpM, .inr (.inr ⟨1 / ((n : ℝ) + 1),
      by positivity, fun q hq hqM y hy ↦ ?_⟩)⟩
    have := hVF ⟨(hab hq).1, (hab hq).2, hqM⟩ y (hab ⟨hq.1.trans hy.1, hy.2⟩).2 hy.1
      (by linarith [hq.1, hy.2])
    simpa [neg_add_eq_sub] using neg_le_neg this

/-- Every point of the open set `U` has a neighbourhood on which `f` is monotone. -/
private theorem monotoneNear_of_mem {f : ℝ → ℝ} {U s : Set ℝ} (hU : IsOpen U)
    (hf : ContinuousOn f U) (hs : s.Countable)
    (h : ∀ x ∈ U, x ∉ s → ⊥ < lowerRightDini f x ∨ upperRightDini f x < 0)
    (hae : ∀ᵐ x, x ∈ U → 0 ≤ upperRightDini f x) {x : ℝ} (hx : x ∈ U) : MonotoneNear f U x := by
  by_contra hxM
  obtain ⟨p, a, b, hp, hsub, hpM, ⟨t, ht⟩ | ⟨c, hc⟩ | ⟨c, hc0, hc⟩⟩ :=
    exists_Ioo_of_not_monotoneNear hU hf hs h hx hxM
  · exact hpM (monotoneNear_of_mem_Ioo hf hae hsub (countable_singleton t)
      (fun y hy hyM hyt ↦ absurd (ht y hy hyM) hyt) hp)
  · refine hpM (monotoneNear_of_mem_Ioo hf hae hsub countable_empty (fun y hy hyM _ ↦ ?_) hp)
    refine (EReal.bot_lt_coe c).trans_le ((le_lowerRightDini_of_eventually_le_sub
      fun e he ↦ ?_).trans (lowerRightDini_le_upperRightDini f y))
    filter_upwards [Ioo_mem_nhdsGT hy.2] with z hz
    nlinarith [hc y hy hyM z hz, mul_pos he (sub_pos.2 hz.1)]
  · exact hpM (monotoneNear_of_forall_sub_le hf hae hsub hc0 hc hp)

end TauCeti.Real

namespace Set.OrdConnected

open TauCeti.Real

/-- **Monotonicity from right Dini derivatives.** Let `f` be continuous on an order-connected set
`D`. Assume that at every interior point of `D` outside a countable set, the lower right Dini
derivative of `f` is `> -∞` or the upper right Dini derivative is `< 0`. If the upper right Dini
derivative is nonnegative at almost every interior point of `D`, then `f` is monotone on `D`. -/
theorem monotoneOn_of_ae_upperRightDini_nonneg_of_bot_lt_lowerRightDini_or_upperRightDini_lt_zero
    {f : ℝ → ℝ} {D s : Set ℝ}
    (hD : D.OrdConnected) (hs : s.Countable) (hf : ContinuousOn f D)
    (h : ∀ x ∈ interior D, x ∉ s → ⊥ < lowerRightDini f x ∨ upperRightDini f x < 0)
    (hae : ∀ᵐ x, x ∈ interior D → 0 ≤ upperRightDini f x) : MonotoneOn f D :=
  monotoneOn_of_ae_upperRightDini_nonneg hD countable_empty hf (fun _ hx _ ↦
    EReal.bot_lt_zero.trans_le (monotoneNear_of_mem isOpen_interior (hf.mono interior_subset) hs h
      hae hx).upperRightDini_nonneg) hae

/-- **The Goldowski–Tonelli theorem.** Let `f` be continuous on an order-connected set `D`, and let
`f` have a right derivative in `[-∞, ∞]` at every interior point of `D` outside a countable set,
that is, the two right Dini derivatives agree there. If the upper right Dini derivative is
nonnegative at almost every interior point of `D`, then `f` is monotone on `D`. A derivative from
the left is not needed. -/
theorem monotoneOn_of_ae_deriv_nonneg {f : ℝ → ℝ} {D s : Set ℝ} (hD : D.OrdConnected)
    (hs : s.Countable) (hf : ContinuousOn f D)
    (hd : ∀ x ∈ interior D, x ∉ s → lowerRightDini f x = upperRightDini f x)
    (hae : ∀ᵐ x, x ∈ interior D → 0 ≤ upperRightDini f x) : MonotoneOn f D := by
  refine
    hD.monotoneOn_of_ae_upperRightDini_nonneg_of_bot_lt_lowerRightDini_or_upperRightDini_lt_zero
      hs hf (fun x hx hxs ↦ ?_) hae
  rw [hd x hx hxs]
  exact (lt_or_ge (upperRightDini f x) 0).symm.imp_left EReal.bot_lt_zero.trans_le

/-- **The Goldowski–Tonelli theorem for antitone functions.** Let `f` be continuous on an
order-connected set `D`, and let the two right Dini derivatives of `f` agree at every interior point
of `D` outside a countable set. If the lower right Dini derivative is nonpositive at almost every
interior point of `D`, then `f` is antitone on `D`. -/
theorem antitoneOn_of_ae_deriv_nonpos {f : ℝ → ℝ} {D s : Set ℝ} (hD : D.OrdConnected)
    (hs : s.Countable) (hf : ContinuousOn f D)
    (hd : ∀ x ∈ interior D, x ∉ s → lowerRightDini f x = upperRightDini f x)
    (hae : ∀ᵐ x, x ∈ interior D → lowerRightDini f x ≤ 0) : AntitoneOn f D := by
  have h := hD.monotoneOn_of_ae_deriv_nonneg (f := -f) hs hf.neg (fun x hx hxs ↦ by
    rw [lowerRightDini_neg, upperRightDini_neg, hd x hx hxs]) (hae.mono fun x hx hxD ↦ by
    simpa [upperRightDini_neg] using hx hxD)
  simpa using h.neg

end Set.OrdConnected
