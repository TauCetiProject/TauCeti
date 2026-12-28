/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Real.MonotoneOfDini
import TauCeti.MeasureTheory.Covering.OneDim
import TauCeti.Topology.Order.IntermediateValue

/-!
# Monotonicity from Dini derivatives almost everywhere

A function continuous on an order-connected set `D` is monotone on `D` as soon as its upper right
Dini derivative is nonnegative at almost every point of the interior of `D` and is `> -∞` at every
interior point outside a countable set (`monotoneOn_of_ae_upperRightDini_nonneg`). This weakens
the hypothesis of `monotoneOn_of_upperRightDini_nonneg`, which asks for `D⁺f ≥ 0` off a countable
set. Neither exceptional set can be enlarged to an arbitrary null set: minus the Cantor function is
continuous with derivative `0` off the null Cantor set, so its upper right Dini derivative is
nonnegative almost everywhere, yet it is not monotone; by the theorem, its upper right Dini
derivative is `-∞` on an uncountable set.

The theorem is the case `m = 0` of the mean value inequality
`mul_sub_le_image_sub_of_ae_le_upperRightDini`: if `f` is continuous on `[a, b]`, `m ≤ D⁺f` almost
everywhere on `(a, b)` and `D⁺f > -∞` on `(a, b)` off a countable set, then
`m * (b - a) ≤ f b - f a`. Applying these to `-f` gives the statements for the lower right Dini
derivative, `image_sub_le_mul_sub_of_ae_lowerRightDini_le` and
`antitoneOn_of_ae_lowerRightDini_nonpos`.

## Implementation notes

The proof follows Bruckner's proof of the countable case, with a measure-theoretic replacement for
the countability argument. If the mean value inequality fails, tilting `f` by a slope `m - ε`
slightly below `m` gives a continuous function `g` with `g b < g a`. Each level strictly between
`g b` and `g a` is the value of `g` at the last point of `[a, b]` where `g` reaches it, so the set
`L` of points `t ∈ (a, b)` with `g < g t` on `(t, b]` has an image of positive measure. On `L` the
upper right Dini derivative of `f` is at most `m - ε < m`, so `L` is null.

The contradiction is that `g` maps the points of `L` outside the countable exceptional set to a null
set. At such a point `t` some secants of `g` from `t` to points `u` arbitrarily close to its right
have slope at least `-K`, for a fixed `K`. The image intervals `[g u, g t]` then form a Vitali cover
of the image, each of length at most `K` times that of `[t, u]`, and because `g < g t` on `(t, b]`
disjoint image intervals come from disjoint intervals `[t, u]`. Choosing these inside an open set
of small measure containing the null set bounds the outer measure of the image.

## References

- A. M. Bruckner, *Differentiation of Real Functions*, Lecture Notes in Mathematics 659,
  Springer, 1978, Chapter XI, Theorem 4.1 and Corollary 4.3, p. 189.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Real

/-- Let `N` be a set of points `t < b` with `g < g t` on `(t, b]`, and let `F` be a family of
intervals `[t, u]` with `t ∈ N` and `t < u ≤ b`. If the image intervals `[g u, g t]` are pairwise
disjoint, then so are the intervals `[t, u]`. -/
private theorem pairwiseDisjoint_Icc_of_pairwiseDisjoint_uIcc {g : ℝ → ℝ} {N : Set ℝ} {b : ℝ}
    (hN : ∀ t ∈ N, t < b ∧ ∀ u ∈ Ioc t b, g u < g t) {F : Set (ℝ × ℝ)}
    (hF : ∀ p ∈ F, p.1 ∈ N ∧ p.1 < p.2 ∧ p.2 ≤ b)
    (hdisj : F.PairwiseDisjoint fun p ↦ uIcc (g p.1) (g p.2)) :
    F.PairwiseDisjoint fun p ↦ Icc p.1 p.2 := by
  -- If `[t, u]` and `[t', u']` meet with `t ≤ t'`, then `g t'` lies in `[g u, g t]`.
  have hmem (p : ℝ × ℝ) (hp : p ∈ F) (q : ℝ × ℝ) (hq : q ∈ F) (h₁ : p.1 ≤ q.1)
      (h₂ : q.1 ≤ p.2) : g q.1 ∈ uIcc (g p.1) (g p.2) := by
    obtain ⟨hpN, hp₁₂, hpb⟩ := hF p hp
    rw [uIcc_of_ge ((hN p.1 hpN).2 p.2 ⟨hp₁₂, hpb⟩).le]
    constructor
    · rcases h₂.eq_or_lt with h | h
      · rw [h]
      · exact ((hN q.1 (hF q hq).1).2 p.2 ⟨h, hpb⟩).le
    · rcases h₁.eq_or_lt with h | h
      · rw [h]
      · exact ((hN p.1 hpN).2 q.1 ⟨h, h₂.trans hpb⟩).le
  intro p hp q hq hpq
  refine Set.disjoint_left.2 fun z hzp hzq ↦ ?_
  rcases le_total p.1 q.1 with h | h
  · exact Set.disjoint_left.1 (hdisj hp hq hpq) (hmem p hp q hq h (hzq.1.trans hzp.2))
      left_mem_uIcc
  · exact Set.disjoint_left.1 (hdisj hp hq hpq) left_mem_uIcc
      (hmem q hq p hp h (hzp.1.trans hzq.2))

/-- Let `N` be a set of points `t < b` with `g < g t` on `(t, b]`, at which `g` is continuous from
the right and has secants `[t, u]` of slope at least `-K` with `u` arbitrarily close to the right of
`t`. Then the outer measure of `g '' N` is at most `K` times that of any open set containing `N`. -/
private theorem volume_image_le_mul_volume_of_isOpen {g : ℝ → ℝ} {N U : Set ℝ} {b : ℝ}
    {K : ℝ≥0} (hN : ∀ t ∈ N, t < b ∧ ∀ u ∈ Ioc t b, g u < g t)
    (hg : ∀ t ∈ N, ContinuousWithinAt g (Ioi t) t)
    (hK : ∀ t ∈ N, ∃ᶠ u in 𝓝[>] t, -(K * (u - t)) ≤ g u - g t) (hU : IsOpen U) (hNU : N ⊆ U) :
    volume (g '' N) ≤ K * volume U := by
  -- The family of secants `[t, u]` from points of `N`, inside `U`, of slope at least `-K`.
  let T : Set (ℝ × ℝ) := {p | p.1 ∈ N ∧ p.1 < p.2 ∧ p.2 ≤ b ∧ Icc p.1 p.2 ⊆ U ∧
    -(K * (p.2 - p.1)) ≤ g p.2 - g p.1}
  have hlt (p : ℝ × ℝ) (hp : p ∈ T) : g p.2 < g p.1 := (hN p.1 hp.1).2 p.2 ⟨hp.2.1, hp.2.2.1⟩
  refine volume_le_of_vitali_uIcc_cover (t := T) (c := fun p ↦ g p.1) (d := fun p ↦ g p.2)
    (fun p hp ↦ (hlt p hp).ne') ?_ fun F hFT hdisj ↦ ?_
  · -- The image intervals cover `g '' N` finely.
    rintro _ ⟨t, ht, rfl⟩ ε hε
    obtain ⟨u', htu', hu'U⟩ :=
      exists_Ico_subset_of_mem_nhds (hU.mem_nhds (hNU ht)) ⟨b, (hN t ht).1⟩
    have hev : ∀ᶠ u in 𝓝[>] t, t < u ∧ u ≤ b ∧ Icc t u ⊆ U ∧ |g u - g t| ≤ ε := by
      filter_upwards [self_mem_nhdsWithin, Ioc_mem_nhdsGT (hN t ht).1, Ioo_mem_nhdsGT htu',
        (hg t ht).tendsto.eventually (Metric.closedBall_mem_nhds (g t) hε)]
        with u htu hub huu' hgu
      exact ⟨htu, hub.2, (Icc_subset_Ico_right huu'.2).trans hu'U, hgu⟩
    obtain ⟨u, hu, htu, hub, hsub, hgu⟩ := ((hK t ht).and_eventually hev).exists
    exact ⟨(t, u), ⟨ht, htu, hub, hsub, hu⟩, rfl, hgu⟩
  · -- Disjoint image intervals come from disjoint secant intervals inside `U`.
    have hdisj' := pairwiseDisjoint_Icc_of_pairwiseDisjoint_uIcc hN
      (fun p hp ↦ ⟨(hFT hp).1, (hFT hp).2.1, (hFT hp).2.2.1⟩) hdisj
    calc ∑ p ∈ F, ENNReal.ofReal |g p.2 - g p.1|
        ≤ ∑ p ∈ F, K * volume (Icc p.1 p.2) := Finset.sum_le_sum fun p hp ↦ by
          have hp' := hFT hp
          rw [Real.volume_Icc, abs_of_neg (sub_neg.2 (hlt p hp')), ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_mul K.coe_nonneg]
          exact ENNReal.ofReal_le_ofReal (by linarith [hp'.2.2.2.2])
      _ = K * volume (⋃ p ∈ F, Icc p.1 p.2) := by
          rw [measure_biUnion_finset hdisj' fun _ _ ↦ measurableSet_Icc, Finset.mul_sum]
      _ ≤ K * volume U := by
          gcongr
          exact iUnion₂_subset fun p hp ↦ (hFT hp).2.2.2.1

/-- Let `N` be a set of points `t < b` with `g < g t` on `(t, b]`, at which `g` is continuous from
the right and has secants `[t, u]` of slope at least `-K` with `u` arbitrarily close to the right of
`t`. Then the outer measure of `g '' N` is at most `K` times that of `N`. -/
private theorem volume_image_le_mul_of_forall_mem_Ioc_lt {g : ℝ → ℝ} {N : Set ℝ} {b : ℝ}
    {K : ℝ≥0} (hN : ∀ t ∈ N, t < b ∧ ∀ u ∈ Ioc t b, g u < g t)
    (hg : ∀ t ∈ N, ContinuousWithinAt g (Ioi t) t)
    (hK : ∀ t ∈ N, ∃ᶠ u in 𝓝[>] t, -(K * (u - t)) ≤ g u - g t) :
    volume (g '' N) ≤ K * volume N := by
  -- Pass to the infimum over open sets containing `N`.
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  rcases eq_or_ne K 0 with rfl | hK0
  · have h0 := volume_image_le_mul_volume_of_isOpen hN hg hK isOpen_univ (subset_univ N)
    rw [ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero] at h0
    simp [h0]
  have hK0' : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast hK0
  obtain ⟨U, hNU, hU, hUr⟩ := Set.exists_isOpen_lt_of_lt N (r / K)
    ((ENNReal.lt_div_iff_mul_lt (Or.inl hK0') (Or.inl ENNReal.coe_ne_top)).2 (by rwa [mul_comm]))
  calc volume (g '' N) ≤ K * volume U := volume_image_le_mul_volume_of_isOpen hN hg hK hU hNU
    _ ≤ K * (r / K) := by gcongr
    _ ≤ r := ENNReal.mul_div_le

/-- Let `g` be continuous on `[a, b]` and let `L` be a null set of points `t ∈ (a, b)` with
`g < g t` on `(t, b]`. If, at every point of `L` outside a countable set, `g` has secants `[t, u]`
of slope at least some `c` with `u` arbitrarily close to the right of `t`, then `g '' L` is null. -/
private theorem volume_image_eq_zero_of_forall_mem_Ioc_lt {g : ℝ → ℝ} {a b : ℝ} {L s : Set ℝ}
    (hs : s.Countable) (hg : ContinuousOn g (Icc a b))
    (hL : ∀ t ∈ L, t ∈ Ioo a b ∧ ∀ u ∈ Ioc t b, g u < g t) (hL0 : volume L = 0)
    (hc : ∀ t ∈ L, t ∉ s → ∃ c : ℝ, ∃ᶠ u in 𝓝[>] t, c * (u - t) ≤ g u - g t) :
    volume (g '' L) = 0 := by
  -- Sort the points of `L \ s` by a natural number `k` with secants of slope at least `-k`.
  set N : ℕ → Set ℝ :=
    fun k ↦ {t | t ∈ L \ s ∧ ∃ᶠ u in 𝓝[>] t, -(((k : ℝ≥0) : ℝ) * (u - t)) ≤ g u - g t}
  have hcover : L \ s ⊆ ⋃ k, N k := by
    intro t ht
    obtain ⟨c, hc⟩ := hc t ht.1 ht.2
    obtain ⟨k, hk⟩ := exists_nat_ge (-c)
    refine mem_iUnion.2 ⟨k, ht, (hc.and_eventually self_mem_nhdsWithin).mono
      fun u ⟨hu, htu⟩ ↦ ?_⟩
    rw [NNReal.coe_natCast]
    nlinarith [hu, mul_nonneg (sub_pos.2 htu).le (by linarith : 0 ≤ (k : ℝ) + c)]
  -- Each `N k` is null, and so is its image.
  have himage : volume (g '' (L \ s)) = 0 := by
    refine measure_mono_null (image_mono hcover) ?_
    rw [image_iUnion]
    refine measure_iUnion_null fun k ↦ nonpos_iff_eq_zero.1 ?_
    calc volume (g '' N k) ≤ (k : ℝ≥0) * volume (N k) :=
          volume_image_le_mul_of_forall_mem_Ioc_lt (N := N k) (b := b)
            (fun t ht ↦ ⟨(hL t ht.1.1).1.2, (hL t ht.1.1).2⟩)
            (fun t ht ↦ (hg.continuousAt
              (Icc_mem_nhds (hL t ht.1.1).1.1 (hL t ht.1.1).1.2)).continuousWithinAt)
            fun t ht ↦ ht.2
      _ = 0 := by rw [measure_mono_null (fun t (ht : t ∈ N k) ↦ ht.1.1) hL0, mul_zero]
  -- The image of the countable set `s` is countable.
  refine measure_mono_null ?_ (measure_union_null himage ((hs.image g).measure_zero volume))
  rw [← image_union, sdiff_union_self]
  exact image_mono subset_union_left

/-- **Mean value inequality for the upper right Dini derivative, almost everywhere.** If `f` is
continuous on `[a, b]`, its upper right Dini derivative is at least `m` at almost every point of
`(a, b)` and is `> -∞` at every point of `(a, b)` outside a countable set, then
`m * (b - a) ≤ f b - f a` (cf. Bruckner, Chapter XI, Theorem 4.1 and Corollary 4.3). -/
theorem mul_sub_le_image_sub_of_ae_le_upperRightDini {f : ℝ → ℝ} {a b m : ℝ} {s : Set ℝ}
    (hab : a ≤ b) (hs : s.Countable) (hf : ContinuousOn f (Icc a b))
    (hbot : ∀ x ∈ Ioo a b, x ∉ s → ⊥ < upperRightDini f x)
    (hae : ∀ᵐ x, x ∈ Ioo a b → (m : EReal) ≤ upperRightDini f x) :
    m * (b - a) ≤ f b - f a := by
  by_contra! hlt
  have hab : a < b := hab.lt_of_ne <| by rintro rfl; simp at hlt
  -- Tilt `f` by a slope `m - ε` just below `m`, so that the tilted function decreases.
  set ε := (m * (b - a) - (f b - f a)) / (2 * (b - a)) with hε_def
  have hε : 0 < ε := div_pos (by linarith) (by linarith)
  have hεab : ε * (b - a) * 2 = m * (b - a) - (f b - f a) := by rw [hε_def]; field_simp
  let g (t : ℝ) := f t - (m - ε) * t
  have hg : ContinuousOn g (Icc a b) := hf.sub (by fun_prop)
  have hgab : g b < g a := by simp only [g]; linarith
  -- The points of `(a, b)` after which `g` stays strictly below its value there.
  set L := {t ∈ Ioo a b | ∀ u ∈ Ioc t b, g u < g t}
  -- Every level strictly between `g b` and `g a` is taken on `L`, at the last point reaching it.
  have hlevel : Ioo (g b) (g a) ⊆ g '' L := fun y hy ↦ by
    obtain ⟨t, ht, hgt, hafter⟩ := hg.exists_mem_Ioo_eq_and_forall_mem_Ioc_lt hab.le hy.2 hy.1
    exact ⟨t, ⟨ht, fun u hu ↦ hgt ▸ hafter u hu⟩, hgt⟩
  -- On `L` the upper right Dini derivative of `f` is at most `m - ε`, so `L` is null.
  have hdini (t : ℝ) (ht : t ∈ L) : upperRightDini f t ≤ ((m - ε : ℝ) : EReal) := by
    rw [upperRightDini_def]
    refine limsup_le_of_le (h := ?_)
    filter_upwards [Ioc_mem_nhdsGT ht.1.2] with u hu
    have hgu : g u < g t := ht.2 u hu
    have hs : (u - t) * slope f t u = f u - f t := sub_smul_slope f t u
    simp only [g] at hgu
    exact EReal.coe_le_coe_iff.2 (by nlinarith [sub_pos.2 hu.1])
  have hL : volume L = 0 := by
    have hsub : L ⊆ {x | ¬(x ∈ Ioo a b → (m : EReal) ≤ upperRightDini f x)} := fun t ht hmt ↦
      (EReal.coe_le_coe_iff.1 ((hmt ht.1).trans (hdini t ht))).not_gt (by linarith)
    exact measure_mono_null hsub (ae_iff.1 hae)
  -- Off `s`, the upper right Dini derivative of `f` is `> -∞`, so `g` has secants of slope
  -- bounded below arbitrarily close to the right; hence `g '' L` is null.
  have hgL : volume (g '' L) = 0 := by
    refine volume_image_eq_zero_of_forall_mem_Ioc_lt hs hg (fun t ht ↦ ht) hL fun t ht hts ↦ ?_
    obtain ⟨r, -, hr⟩ := EReal.lt_iff_exists_real_btwn.1 (hbot t ht.1 hts)
    rw [upperRightDini_def] at hr
    refine ⟨r - (m - ε), ((frequently_lt_of_lt_limsup (by isBoundedDefault) hr).and_eventually
      self_mem_nhdsWithin).mono fun u ⟨hu, htu⟩ ↦ ?_⟩
    have hs : (u - t) * slope f t u = f u - f t := sub_smul_slope f t u
    have hru : r < slope f t u := EReal.coe_lt_coe_iff.1 hu
    simp only [g]
    nlinarith [mul_pos (sub_pos.2 htu) (sub_pos.2 hru)]
  have hpos : 0 < volume (g '' L) :=
    (by simpa [Real.volume_Ioo] using hgab : 0 < volume (Ioo (g b) (g a))).trans_le
      (measure_mono hlevel)
  exact hpos.ne' hgL

/-- **Mean value inequality for the lower right Dini derivative, almost everywhere.** If `f` is
continuous on `[a, b]`, its lower right Dini derivative is at most `M` at almost every point of
`(a, b)` and is `< ∞` at every point of `(a, b)` outside a countable set, then
`f b - f a ≤ M * (b - a)`. -/
theorem image_sub_le_mul_sub_of_ae_lowerRightDini_le {f : ℝ → ℝ} {a b M : ℝ} {s : Set ℝ}
    (hab : a ≤ b) (hs : s.Countable) (hf : ContinuousOn f (Icc a b))
    (htop : ∀ x ∈ Ioo a b, x ∉ s → lowerRightDini f x < ⊤)
    (hae : ∀ᵐ x, x ∈ Ioo a b → lowerRightDini f x ≤ (M : EReal)) :
    f b - f a ≤ M * (b - a) := by
  have := mul_sub_le_image_sub_of_ae_le_upperRightDini (f := -f) (m := -M) hab hs hf.neg
    (fun x hx hxs ↦ by
      rw [upperRightDini_neg, ← EReal.neg_top, EReal.neg_lt_neg_iff]
      exact htop x hx hxs)
    (by
      filter_upwards [hae] with x hx hxab
      rw [upperRightDini_neg, EReal.coe_neg, EReal.neg_le_neg_iff]
      exact hx hxab)
  simp only [Pi.neg_apply] at this
  linarith

/-- **Monotonicity from Dini derivatives almost everywhere.** A function continuous on an
order-connected set `D` is monotone on `D` if its upper right Dini derivative is nonnegative at
almost every point of the interior of `D` and is `> -∞` at every interior point of `D` outside a
countable set (Bruckner, Chapter XI, Corollary 4.3). -/
theorem monotoneOn_of_ae_upperRightDini_nonneg {f : ℝ → ℝ} {D s : Set ℝ} (hD : D.OrdConnected)
    (hs : s.Countable) (hf : ContinuousOn f D)
    (hbot : ∀ x ∈ interior D, x ∉ s → ⊥ < upperRightDini f x)
    (hae : ∀ᵐ x, x ∈ interior D → 0 ≤ upperRightDini f x) : MonotoneOn f D := by
  intro x hx y hy hxy
  have hsub : Icc x y ⊆ D := hD.out hx hy
  have hint : Ioo x y ⊆ interior D := interior_Icc.symm.subset.trans (interior_mono hsub)
  have := mul_sub_le_image_sub_of_ae_le_upperRightDini (m := 0) hxy hs (hf.mono hsub)
    (fun z hz ↦ hbot z (hint hz)) (by
      filter_upwards [hae] with z hz hzxy
      simpa using hz (hint hzxy))
  linarith

/-- **Antitonicity from Dini derivatives almost everywhere.** A function continuous on an
order-connected set `D` is antitone on `D` if its lower right Dini derivative is nonpositive at
almost every point of the interior of `D` and is `< ∞` at every interior point of `D` outside a
countable set. -/
theorem antitoneOn_of_ae_lowerRightDini_nonpos {f : ℝ → ℝ} {D s : Set ℝ} (hD : D.OrdConnected)
    (hs : s.Countable) (hf : ContinuousOn f D)
    (htop : ∀ x ∈ interior D, x ∉ s → lowerRightDini f x < ⊤)
    (hae : ∀ᵐ x, x ∈ interior D → lowerRightDini f x ≤ 0) : AntitoneOn f D := by
  intro x hx y hy hxy
  have hsub : Icc x y ⊆ D := hD.out hx hy
  have hint : Ioo x y ⊆ interior D := interior_Icc.symm.subset.trans (interior_mono hsub)
  have := image_sub_le_mul_sub_of_ae_lowerRightDini_le (M := 0) hxy hs (hf.mono hsub)
    (fun z hz ↦ htop z (hint hz)) (by
      filter_upwards [hae] with z hz hzxy
      simpa using hz (hint hzxy))
  linarith

end TauCeti.Real
