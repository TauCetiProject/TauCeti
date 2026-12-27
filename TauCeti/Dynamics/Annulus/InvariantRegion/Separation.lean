/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ContinuousLog.Basic
public import TauCeti.Dynamics.Annulus.InvariantRegion.Verticals
import TauCeti.Topology.Order.OrderEmbedding

/-!
# A logarithm criterion for separating verticals

Let `U` be an open connected region of the strip `ℝ × Y` containing the bottom line, where `Y` is an
interval of `ℝ` with a least element. If for every point `p` outside `U` the function `z ↦ z - p`
has a continuous logarithm on `U`, for instance because `U` is simply connected, then each column of
the vertical part of `U` separates its two sides:
`TauCeti.hasSeparatingVerticals_of_hasContinuousLogOn`.

If the whole vertical at `x` lies in `U`, then it is the column at `x`, and no preconnected set that
avoids it joins its two sides. Otherwise the proof compares the logarithm with the two principal
branches of the argument of `z - p`, where `p` is the lowest point outside `U` on the vertical at
`x`. The branch cut along the vertical below `p` is continuous on every set that does not meet the
column at `x`, and the branch cut along the vertical above `p` is continuous on the bottom line. A
preconnected set joining the two sides would make the two branches differ by the same constant on
both sides of `x`, but these constants differ by `2π`
(`TauCeti.mk_bot_notMem_of_hasContinuousLogOn`).

## Main definitions

* `TauCeti.stripSub j p q`: the difference `q - p` of two points of the strip, as a complex number.
-/

public section

open Set

namespace TauCeti

variable {Y : Type*} [LinearOrder Y] {j : Y ↪o ℝ} {U : Set (ℝ × Y)} {p q : ℝ × Y}

/-- The difference `q - p` of two points of the strip `ℝ × Y`, read in the plane `ℂ` through the
embedding `(x, y) ↦ x + i j(y)`. -/
def stripSub (j : Y ↪o ℝ) (p q : ℝ × Y) : ℂ := ⟨q.1 - p.1, j q.2 - j p.2⟩

@[simp]
theorem stripSub_re (j : Y ↪o ℝ) (p q : ℝ × Y) : (stripSub j p q).re = q.1 - p.1 := (rfl)

@[simp]
theorem stripSub_im (j : Y ↪o ℝ) (p q : ℝ × Y) : (stripSub j p q).im = j q.2 - j p.2 := (rfl)

@[simp]
theorem stripSub_eq_zero_iff : stripSub j p q = 0 ↔ q = p := by
  simp [Complex.ext_iff, sub_eq_zero, Prod.ext_iff]

variable [TopologicalSpace Y] [OrderTopology Y]

/-- The difference `q - p` depends continuously on `q`. -/
theorem continuous_stripSub (hj : (range j).OrdConnected) (p : ℝ × Y) :
    Continuous (stripSub j p) := by
  have hjc := (j.isEmbedding_of_ordConnected hj).continuous
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_fst.sub continuous_const).prodMk
      ((hjc.comp continuous_snd).sub continuous_const))

variable [OrderBot Y]

/-- Let `p` be a point of the strip, and `K` a preconnected set that does not meet the
vertical below `p`. If `z ↦ z - p` has a continuous logarithm on a set containing `K` and the bottom
line, then `K` does not contain points of the bottom line on both sides of `p`. -/
theorem mk_bot_notMem_of_hasContinuousLogOn (hj : (range j).OrdConnected)
    {K E : Set (ℝ × Y)} (hK : IsPreconnected K) (hKE : K ⊆ E) (hKp : ∀ q ∈ K, q.1 = p.1 → p.2 < q.2)
    (hlog : HasContinuousLogOn (stripSub j p) E) {t t' : ℝ} (ht : t < p.1) (ht' : p.1 < t')
    (hE : Icc t t' ×ˢ {⊥} ⊆ E) (htK : (t, ⊥) ∈ K) : (t', ⊥) ∉ K := by
  intro htK'
  obtain ⟨L, hL, hexp⟩ := hasContinuousLogOn_iff.1 hlog
  have hsm (c : ℂ) {s : Set (ℝ × Y)} : ContinuousOn (fun q ↦ c * stripSub j p q) s :=
    (continuous_const.mul (continuous_stripSub hj p)).continuousOn
  -- The branch cut along the vertical below `p`, on `K`.
  have hs : ∀ q ∈ K, -Complex.I * stripSub j p q ∈ Complex.slitPlane := by
    intro q hq
    rw [Complex.mem_slitPlane_iff]
    by_cases h : q.1 = p.1
    · exact .inl (by simpa using hKp q hq h)
    · exact .inr (by simpa [sub_eq_zero, eq_comm] using h)
  have h₁ := sub_eq_sub_of_exp_eq_mul_exp hK (hL.mono hKE)
    ((hsm (-Complex.I)).clog hs) (c := Complex.I)
    (fun q hq ↦ by
      rw [hexp q (hKE hq), Complex.exp_log (Complex.slitPlane_ne_zero (hs q hq)), ← mul_assoc]
      simp) htK htK'
  -- The branch cut along the vertical above `p`, on the bottom line.
  have hp' : j ⊥ < j p.2 := by
    -- The function `z ↦ z - p` vanishes at `p`, so `p` is not on the bottom line.
    refine j.lt_iff_lt.2 (bot_lt_iff_ne_bot.2 fun hp ↦ ?_)
    exact Complex.exp_ne_zero (L p) ((hexp p (hE ⟨⟨ht.le, ht'.le⟩, hp⟩)).trans
      (stripSub_eq_zero_iff.2 rfl))
  have hs' : ∀ q ∈ Icc t t' ×ˢ ({⊥} : Set Y), Complex.I * stripSub j p q ∈ Complex.slitPlane := by
    rintro ⟨x, y⟩ ⟨-, rfl⟩
    exact Complex.mem_slitPlane_iff.2 (.inl (by simpa using hp'))
  have h₂ := sub_eq_sub_of_exp_eq_mul_exp (isPreconnected_Icc.prod isPreconnected_singleton)
    (hL.mono hE) ((hsm Complex.I).clog hs') (c := -Complex.I)
    (fun q hq ↦ by
      rw [hexp q (hE hq), Complex.exp_log (Complex.slitPlane_ne_zero (hs' q hq)), ← mul_assoc]
      simp) (z := (t, ⊥)) (w := (t', ⊥)) ⟨⟨le_rfl, (ht.trans ht').le⟩, rfl⟩
      ⟨⟨(ht.trans ht').le, le_rfl⟩, rfl⟩
  -- On the left of `p` the two branches differ by `π`, and on the right by `-π`.
  have harg₁ := Complex.arg_neg_eq_arg_add_pi_of_im_neg
    (x := Complex.I * stripSub j p (t, ⊥)) (by simpa using ht)
  have harg₂ := Complex.arg_neg_eq_arg_sub_pi_of_im_pos
    (x := Complex.I * stripSub j p (t', ⊥)) (by simpa using ht')
  have e₁ := congrArg Complex.im h₁
  have e₂ := congrArg Complex.im h₂
  simp only [Complex.sub_im, Complex.log_im, neg_mul] at e₁ e₂
  rw [harg₁, harg₂] at e₁
  linarith [Real.pi_pos]

/-- **A criterion for separating verticals.** Let `U` be an open preconnected region of the strip
containing the bottom line. If for every `p ∉ U` the function `z ↦ z - p` has a continuous logarithm
on `U`, then the columns of the vertical part of `U` separate their two sides. -/
theorem hasSeparatingVerticals_of_hasContinuousLogOn (hj : (range j).OrdConnected) (hUo : IsOpen U)
    (hU : IsPreconnected U) (hbot : ∀ x, (x, ⊥) ∈ U)
    (hlog : ∀ p ∉ U, HasContinuousLogOn (stripSub j p) U) : HasSeparatingVerticals U where
  isOpen := hUo
  isPreconnected := hU
  mk_bot_mem := hbot
  disjoint_sides x := by
    refine disjoint_left.2 fun q hql hqr ↦ ?_
    obtain ⟨K, hKU, hKc, hqK, t, ht, htK⟩ := mem_leftSide_iff.1 hql
    obtain ⟨K', hKU', hKc', hqK', t', ht', htK'⟩ := mem_rightSide_iff.1 hqr
    have hKK' := hKc.union q hqK hqK' hKc'
    by_cases hne : ∃ y, (x, y) ∉ U
    swap
    · -- The whole vertical at `x` is the column at `x`, and `K ∪ K'` has to cross it.
      push Not at hne
      obtain ⟨r, hr, rfl⟩ := (hKK'.image Prod.fst continuous_fst.continuousOn).ordConnected.out
        (mem_image_of_mem _ (.inl htK)) (mem_image_of_mem _ (.inr htK')) ⟨ht.le, ht'.le⟩
      exact (union_subset hKU hKU' hr).2
        (mem_verticalColumn_iff.2 ⟨mem_verticalPart_iff.2 fun z _ ↦ hne z, rfl⟩)
    -- The lowest point outside `U` on the vertical at `x`.
    obtain ⟨y₀, hy₀, hmin⟩ := exists_mk_notMem_forall_lt_mem hj hUo hne
    -- A set avoiding the column at `x` meets the vertical at `x` only above `y₀`.
    have hK : ∀ r ∈ K ∪ K', r.1 = x → y₀ < r.2 := by
      rintro ⟨_, y⟩ hr rfl
      have hr' := union_subset hKU hKU' hr
      refine lt_of_le_of_ne (le_of_not_gt fun h ↦ hr'.2 (mem_verticalColumn_iff.2
        ⟨mem_verticalPart_iff.2 fun z hz ↦ hmin z (hz.trans_lt h), rfl⟩)) ?_
      rintro rfl
      exact hy₀ hr'.1
    refine mk_bot_notMem_of_hasContinuousLogOn hj (p := (x, y₀)) (E := U)
      hKK' ((union_subset hKU hKU').trans sdiff_subset) hK (hlog _ hy₀) ht ht' ?_ (.inl htK)
      (.inr htK')
    rintro ⟨s, _⟩ ⟨-, rfl⟩
    exact hbot s

end TauCeti
