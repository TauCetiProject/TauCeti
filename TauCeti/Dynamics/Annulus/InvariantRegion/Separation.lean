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
interval of `ℝ` with a least element. If no whole vertical lies in `U`, and if for every point `p`
outside `U` the function `z ↦ z - p` has a continuous logarithm on `U`, for instance because `U` is
simply connected, then each column of the vertical part of `U` separates its two sides:
`TauCeti.isVerticalRegion_of_hasContinuousLogOn`.

The proof compares the logarithm with the two principal branches of the argument of `z - p`, where
`p` is the lowest point outside `U` on the vertical at `x`. The branch cut along the vertical below
`p` is continuous on every set that does not meet the column at `x`, and the branch cut along the
vertical above `p` is continuous on the bottom line. A preconnected set joining the two sides would
make the two branches differ by the same constant on both sides of `x`, but these constants differ
by `2π` (`TauCeti.not_mk_bot_mem_of_hasContinuousLogOn`).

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

/-- Two logarithms of functions with constant quotient differ by a constant on a preconnected
set. -/
private theorem sub_eq_sub_of_exp_eq {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsPreconnected K) {f g : X → ℂ} (hf : ContinuousOn f K) (hg : ContinuousOn g K) {c : ℂ}
    (hc : c ≠ 0) (h : ∀ z ∈ K, Complex.exp (f z) = c * Complex.exp (g z)) {z w : X} (hz : z ∈ K)
    (hw : w ∈ K) : f z - g z = f w - g w := by
  have hP := hK.image (fun z ↦ f z - g z - Complex.log c) ((hf.sub hg).sub continuousOn_const)
  refine sub_left_injective (eq_of_isPreconnected_of_forall_exp_eq_one hP ?_
    (mem_image_of_mem _ hz) (mem_image_of_mem _ hw))
  rintro _ ⟨z, hz, rfl⟩
  rw [Complex.exp_sub, Complex.exp_sub, h z hz, Complex.exp_log hc,
    mul_div_cancel_right₀ _ (Complex.exp_ne_zero _), div_self hc]

variable [OrderBot Y]

/-- Let `p` be a point above the bottom line, and `K` a preconnected set that does not meet the
vertical below `p`. If `z ↦ z - p` has a continuous logarithm on a set containing `K` and the bottom
line, then `K` does not contain points of the bottom line on both sides of `p`. -/
theorem not_mk_bot_mem_of_hasContinuousLogOn (hj : (range j).OrdConnected) (hp : ⊥ < p.2)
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
  have h₁ := sub_eq_sub_of_exp_eq hK (hL.mono hKE)
    ((hsm (-Complex.I)).clog hs) Complex.I_ne_zero
    (fun q hq ↦ by
      rw [hexp q (hKE hq), Complex.exp_log (Complex.slitPlane_ne_zero (hs q hq)), ← mul_assoc]
      simp) htK htK'
  -- The branch cut along the vertical above `p`, on the bottom line.
  have hp' : j ⊥ < j p.2 := j.lt_iff_lt.2 hp
  have hs' : ∀ q ∈ Icc t t' ×ˢ ({⊥} : Set Y), Complex.I * stripSub j p q ∈ Complex.slitPlane := by
    rintro ⟨x, y⟩ ⟨-, rfl⟩
    exact Complex.mem_slitPlane_iff.2 (.inl (by simpa using hp'))
  have h₂ := sub_eq_sub_of_exp_eq (isPreconnected_Icc.prod isPreconnected_singleton) (hL.mono hE)
    ((hsm Complex.I).clog hs') (neg_ne_zero.2 Complex.I_ne_zero)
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
containing the bottom line, such that no whole vertical lies in `U`. If for every `p ∉ U` the
function `z ↦ z - p` has a continuous logarithm on `U`, then the columns of the vertical part of `U`
separate their two sides. -/
theorem isVerticalRegion_of_hasContinuousLogOn (hj : (range j).OrdConnected) (hUo : IsOpen U)
    (hU : IsPreconnected U) (hbot : ∀ x, (x, ⊥) ∈ U) (hne : ∀ x, ∃ y, (x, y) ∉ U)
    (hlog : ∀ p ∉ U, HasContinuousLogOn (stripSub j p) U) : IsVerticalRegion U where
  isOpen := hUo
  isPreconnected := hU
  mk_bot_mem := hbot
  disjoint_sides x := by
    refine disjoint_left.2 fun q hql hqr ↦ ?_
    obtain ⟨K, hKU, hKc, hqK, t, ht, htK⟩ := mem_leftSide_iff.1 hql
    obtain ⟨K', hKU', hKc', hqK', t', ht', htK'⟩ := mem_rightSide_iff.1 hqr
    -- The lowest point outside `U` on the vertical at `x`.
    obtain ⟨y₀, hy₀, hmin⟩ : ∃ y₀, (x, y₀) ∉ U ∧ ∀ y < y₀, (x, y) ∈ U := by
      obtain ⟨y₁, hy₁⟩ := hne x
      have hcl : IsClosed {y | (x, y) ∉ U} :=
        (hUo.preimage (by fun_prop : Continuous fun y : Y ↦ (x, y))).isClosed_compl
      have hcomp : IsCompact (Iic y₁) := by
        rw [← Icc_bot]
        exact j.isCompact_Icc_of_ordConnected hj ⊥ y₁
      obtain ⟨y₀, ⟨hy₀₁, hy₀⟩, h⟩ :=
        (hcomp.inter_right hcl).exists_isLeast ⟨y₁, self_mem_Iic, hy₁⟩
      exact ⟨y₀, hy₀, fun y hy ↦ of_not_not fun hyU ↦ hy.not_ge (h ⟨hy.le.trans hy₀₁, hyU⟩)⟩
    -- A set avoiding the column at `x` meets the vertical at `x` only above `y₀`.
    have hK : ∀ r ∈ K ∪ K', r.1 = x → y₀ < r.2 := by
      rintro ⟨_, y⟩ hr rfl
      have hr' := union_subset hKU hKU' hr
      refine lt_of_le_of_ne (le_of_not_gt fun h ↦ hr'.2 (mem_verticalColumn_iff.2
        ⟨mem_verticalPart_iff.2 fun z hz ↦ hmin z (hz.trans_lt h), rfl⟩)) ?_
      rintro rfl
      exact hy₀ hr'.1
    refine not_mk_bot_mem_of_hasContinuousLogOn hj (p := (x, y₀)) (E := U)
      (bot_lt_iff_ne_bot.2 (by rintro rfl; exact hy₀ (hbot x))) (hKc.union q hqK hqK' hKc')
      ((union_subset hKU hKU').trans sdiff_subset) hK (hlog _ hy₀) ht ht' ?_ (.inl htK) (.inr htK')
    rintro ⟨s, _⟩ ⟨-, rfl⟩
    exact hbot s

end TauCeti
