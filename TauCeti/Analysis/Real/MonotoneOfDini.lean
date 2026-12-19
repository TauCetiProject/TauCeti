/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Real.DiniDeriv
import Mathlib.Analysis.Real.Cardinality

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
with a bound on the lower right difference quotients at every point.

Without continuity, bounds on both lower Dini derivatives at every point suffice: if the lower
right one is at least `m` on `[a, b)` and the lower left one is at least `m` on `(a, b]`, then
`m * (b - a) ≤ f b - f a` (`mul_sub_le_image_sub_of_le_lowerDini`), and for `m = 0` the function is
monotone on `[a, b]` (`monotoneOn_of_lowerDini_nonneg`). Both sides are needed: the function equal
to `0` on `(-∞, 0]` and to `-1` on `(0, ∞)` has lower left Dini derivative `0` everywhere.

## Implementation notes

The mean value inequality follows Bruckner's proof. If it fails, tilting `f` by a slope slightly
below `m` gives a function `g` with `g b < g a`. Some level strictly between them is not taken by
`g` on the exceptional set, since the image of a countable set is countable and an open interval
of reals is not. The last point of `[a, b]` at which `g` reaches that level lies in `(a, b)`
outside the exceptional set, and the upper right Dini derivative of `f` there is below `m`.

The inequality without continuity is a continuous induction. For `c < m` let `S` be the set of
`t ∈ [a, b]` with `c * (t - a) ≤ f t - f a`. The bound on the lower left derivative at `sup S` puts
`sup S` in `S`, and the bound on the lower right derivative there shows that `sup S = b`.

## References

- A. M. Bruckner, *Differentiation of Real Functions*, Lecture Notes in Mathematics 659,
  Springer, 1978, Chapter XI, Theorem 4.1 and Corollary 4.2, p. 189.
- N. Bourbaki, *Functions of a Real Variable: Elementary Theory*, Springer, 2004, Chapter I, §2,
  Proposition 2, p. 13.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti.Real

/-- **Mean value inequality for the upper right Dini derivative.** If `f` is continuous on
`[a, b]` and its upper right Dini derivative is at least `m` at every point of `(a, b)` outside a
countable set, then `m * (b - a) ≤ f b - f a` (cf. Bruckner, Chapter XI, Theorem 4.1). -/
theorem mul_sub_le_image_sub_of_le_upperRightDini {f : ℝ → ℝ} {a b m : ℝ} {s : Set ℝ}
    (hab : a ≤ b) (hs : s.Countable) (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ x ∈ Ioo a b, x ∉ s → (m : EReal) ≤ upperRightDini f x) :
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
  -- Choose a level strictly between `g b` and `g a` that `g` does not take on `s`.
  obtain ⟨y, hy, hys⟩ : (Ioo (g b) (g a) \ g '' s).Nonempty := by
    refine sdiff_nonempty.mpr fun hsub ↦ ?_
    have := (hs.image g).mono hsub
    rw [Cardinal.Real.Ioo_countable_iff] at this
    exact this.not_gt hgab
  -- Let `t` be the last point of `[a, b]` at which `g` reaches the level `y`.
  have hT : IsCompact (Icc a b ∩ g ⁻¹' Ici y) :=
    isCompact_Icc.of_isClosed_subset (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      inter_subset_left
  obtain ⟨t, ⟨htab, hty⟩, htmax⟩ :=
    hT.exists_isGreatest ⟨a, ⟨left_mem_Icc.mpr hab.le, hy.2.le⟩⟩
  have hafter : ∀ u ∈ Ioc t b, g u < y := fun u hu ↦ by
    by_contra! hyu
    exact hu.1.not_ge (htmax ⟨⟨htab.1.trans hu.1.le, hu.2⟩, hyu⟩)
  have htb : t < b := htab.2.lt_of_ne <| by rintro rfl; exact (hty.trans_lt hy.1).false
  -- Continuity from the right forces `g t = y`, so `t` lies in `(a, b)` outside `s`.
  have hgt : g t = y := by
    have hcont : Tendsto g (𝓝[Ioc t b] t) (𝓝 (g t)) :=
      (hg t htab).mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left htab.1))
    have := left_nhdsWithin_Ioc_neBot htb
    exact le_antisymm
      (le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun u hu ↦ (hafter u hu).le)) hty
  have hta : a < t := htab.1.lt_of_ne <| by rintro rfl; exact hy.2.ne' hgt
  have hts : t ∉ s := fun hts ↦ hys ⟨t, hts, hgt⟩
  -- Every secant of `f` from `t` to a point of `(t, b]` has slope below `m - ε`.
  have hslope : ∀ u ∈ Ioc t b, slope f t u < m - ε := fun u hu ↦ by
    have hgu : g u < g t := hgt ▸ hafter u hu
    have hs : (u - t) * slope f t u = f u - f t := sub_smul_slope f t u
    simp only [g] at hgu
    nlinarith [sub_pos.mpr hu.1]
  have hdini : upperRightDini f t ≤ ((m - ε : ℝ) : EReal) := by
    rw [upperRightDini_def]
    refine limsup_le_of_le (h := ?_)
    filter_upwards [Ioc_mem_nhdsGT htb] with u hu
    exact EReal.coe_le_coe_iff.mpr (hslope u hu).le
  exact (EReal.coe_le_coe_iff.mp ((hf' t ⟨hta, htb⟩ hts).trans hdini)).not_gt (by linarith)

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

/-- **Mean value inequality without continuity.** If the lower right Dini derivative of `f` is at
least `m` at every point of `[a, b)` and its lower left Dini derivative is at least `m` at every
point of `(a, b]`, then `m * (b - a) ≤ f b - f a`. No continuity is assumed. -/
theorem mul_sub_le_image_sub_of_le_lowerDini {f : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b)
    (hr : ∀ x ∈ Ico a b, (m : EReal) ≤ lowerRightDini f x)
    (hl : ∀ x ∈ Ioc a b, (m : EReal) ≤ lowerLeftDini f x) :
    m * (b - a) ≤ f b - f a := by
  obtain rfl | hab' := hab.eq_or_lt
  · simp
  rw [← le_div_iff₀ (sub_pos.mpr hab')]
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  rw [le_div_iff₀ (sub_pos.mpr hab')]
  have hcm : (c : EReal) < m := EReal.coe_lt_coe_iff.mpr hc
  -- Continuous induction on the set where the inequality with slope `c` holds.
  let S : Set ℝ := {t ∈ Icc a b | c * (t - a) ≤ f t - f a}
  have haS : a ∈ S := ⟨left_mem_Icc.mpr hab, by simp⟩
  have hSb : BddAbove S := ⟨b, fun t ht ↦ ht.1.2⟩
  have has : a ≤ sSup S := le_csSup hSb haS
  have hsb : sSup S ≤ b := csSup_le ⟨a, haS⟩ fun t ht ↦ ht.1.2
  -- The supremum belongs to the set, by the bound from the left.
  have hsS : sSup S ∈ S := by
    by_contra hs
    have has' : a < sSup S := has.lt_of_ne fun h ↦ hs (h ▸ haS)
    have hev := eventually_lt_of_lt_liminf <|
      (lowerLeftDini_def f (sSup S)) ▸ hcm.trans_le (hl _ ⟨has', hsb⟩)
    obtain ⟨l, hl, hlS⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hev
    obtain ⟨t, htS, hlt⟩ := exists_lt_of_lt_csSup ⟨a, haS⟩ hl
    have hts : t < sSup S := (le_csSup hSb htS).lt_of_ne fun h ↦ hs (h ▸ htS)
    have hslope : c < slope f (sSup S) t := EReal.coe_lt_coe_iff.mp (hlS ⟨hlt, hts⟩)
    rw [slope_comm, slope_def_field, lt_div_iff₀ (sub_pos.mpr hts)] at hslope
    exact hs ⟨⟨has, hsb⟩, by linarith [htS.2]⟩
  -- The supremum is `b`, by the bound from the right.
  obtain hs | hs := hsb.eq_or_lt
  · exact hs ▸ hsS.2
  have hev := eventually_lt_of_lt_liminf <|
    (lowerRightDini_def f (sSup S)) ▸ hcm.trans_le (hr _ ⟨has, hs⟩)
  obtain ⟨t, hct, ht⟩ := (hev.and (Ioc_mem_nhdsGT hs)).exists
  have hslope : c < slope f (sSup S) t := EReal.coe_lt_coe_iff.mp hct
  rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr ht.1)] at hslope
  have htS : t ∈ S := ⟨⟨has.trans ht.1.le, ht.2⟩, by linarith [hsS.2]⟩
  exact absurd (le_csSup hSb htS) ht.1.not_ge

/-- **Monotonicity without continuity.** A function whose lower right Dini derivative is nonnegative
on `[a, b)` and whose lower left Dini derivative is nonnegative on `(a, b]` is monotone on
`[a, b]`. No continuity is assumed. -/
theorem monotoneOn_of_lowerDini_nonneg {f : ℝ → ℝ} {a b : ℝ}
    (hr : ∀ x ∈ Ico a b, 0 ≤ lowerRightDini f x)
    (hl : ∀ x ∈ Ioc a b, 0 ≤ lowerLeftDini f x) : MonotoneOn f (Icc a b) := by
  intro x hx y hy hxy
  have := mul_sub_le_image_sub_of_le_lowerDini (f := f) (m := 0) hxy
    (fun z hz ↦ by simpa using hr z ⟨hx.1.trans hz.1, hz.2.trans_le hy.2⟩)
    (fun z hz ↦ by simpa using hl z ⟨hx.1.trans_lt hz.1, hz.2.trans hy.2⟩)
  linarith

end TauCeti.Real
