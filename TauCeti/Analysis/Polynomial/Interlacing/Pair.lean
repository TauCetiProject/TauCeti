/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.Interlacing.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Polynomial.Colex.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Common interlacing of two polynomials

`TauCeti.commonlyInterlaced_pair_iff` characterizes common interlacing by real-rootedness of
the entire segment between two polynomials of equal degree with positive leading coefficients.
This lets one check a binary interlacing family by varying a single probability.

At `x + i/t` for positive `t`, each real root `r` contributes an angle
`π/2 + arctan (t * (r - x))`. The constant parts cancel in the difference of the two sums.
Interlacing keeps this difference strictly between `-π` and `π`, so the values cannot cancel.
Conversely, a gap in the interlacing makes the difference approach at least `2π` in one
order as `t` increases. It must pass through `π`, where some convex combination vanishes.

## References

* A. W. Marcus, D. A. Spielman, N. Srivastava, *Interlacing families I: bipartite Ramanujan
  graphs of all degrees*, arXiv:1304.4132v2, Lemma 4.5 (two-member case, attributed there to
  Dedieu, Fell and Chudnovsky–Seymour).
-/

open Polynomial Finset Real Filter Topology
open Complex (I)
open scoped ComplexConjugate

namespace TauCeti

noncomputable section

private def phase (p : ℝ[X]) (x t : ℝ) : ℝ :=
  ∑ j ∈ range p.natDegree, arctan (t * (p.sortedRoots.getD j 0 - x))

variable {f g : ℝ[X]}

private theorem aeval_polar (hf : f.Splits) (hl : 0 < f.leadingCoeff) (x t : ℝ) (ht : 0 < t) :
    ∃ a : ℝ, 0 < a ∧ aeval ((x : ℂ) + I / t) f =
      I ^ f.natDegree * (a * Complex.exp (↑(phase f x t) * I)) := by
  let z := (x : ℂ) + I / t
  have hlen : f.sortedRoots.length = f.natDegree := by
    rw [length_sortedRoots, hf.natDegree_eq_card_roots]
  have hev : aeval z f = (f.leadingCoeff : ℂ) *
      ∏ j ∈ range f.natDegree, (z - ↑(f.sortedRoots.getD j 0)) := by
    rw [(hf.map (algebraMap ℝ ℂ)).aeval_eq_prod_aroots, aroots_def, hf.roots_map,
      ← coe_sortedRoots, Multiset.map_map, Multiset.map_coe, Multiset.prod_coe,
      ← Fin.prod_univ_fun_getElem, ← hlen, prod_range]
    congr 1
    refine prod_congr rfl fun i _ ↦ ?_
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt]
  have him (r : ℝ) : (z - r).im = t⁻¹ := by
    simp [z, div_eq_mul_inv, ← Complex.ofReal_inv]
  have hpos (r : ℝ) : 0 < (z - r).im := by rw [him]; exact inv_pos.mpr ht
  have polar (r : ℝ) : z - r = I * ↑‖z - r‖ * Complex.exp (↑(arctan (t * (r - x))) * I) := by
    have hu : (z - r).re / (z - r).im = -(t * (r - x)) := by
      rw [him, div_inv_eq_mul]
      simp [z, div_eq_mul_inv]
      ring
    have he := Complex.norm_mul_exp_arg_mul_I (z - r)
    rw [Complex.arg_eq_pi_div_two_sub_arctan_of_im_pos (hpos r), hu, arctan_neg,
      sub_neg_eq_add, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_ofNat, add_mul,
      Complex.exp_add, Complex.exp_pi_div_two_mul_I] at he
    exact he.symm.trans (by ring)
  refine ⟨f.leadingCoeff * ∏ j ∈ range f.natDegree, ‖z - ↑(f.sortedRoots.getD j 0)‖, ?_, ?_⟩
  · exact mul_pos hl (prod_pos fun _ _ ↦ norm_pos_iff.mpr (Complex.ne_zero_of_im_pos (hpos _)))
  rw [hev]
  rw [prod_congr rfl (fun i (_ : i ∈ range f.natDegree) ↦ polar (f.sortedRoots.getD i 0))]
  simp only [prod_mul_distrib, prod_const, card_range,
    phase, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_sum, sum_mul, Complex.exp_sum]
  ring

private theorem phase_sub_lt_pi (hdeg : f.natDegree = g.natDegree)
    (h : ∀ j, j + 1 < f.natDegree → f.sortedRoots.getD (j + 1) 0 ≤ g.sortedRoots.getD j 0)
    (x t : ℝ) (ht : 0 < t) : phase f x t - phase g x t < π := by
  unfold phase
  rw [← hdeg]
  cases hn : f.natDegree with
  | zero => simp [pi_pos]
  | succ n =>
    rw [sum_range_succ', sum_range_succ]
    have hs : ∑ j ∈ range n, arctan (t * (f.sortedRoots.getD (j + 1) 0 - x)) ≤
        ∑ j ∈ range n, arctan (t * (g.sortedRoots.getD j 0 - x)) := by
      refine sum_le_sum fun j hj ↦ arctan_mono (mul_le_mul_of_nonneg_left
        (sub_le_sub_right (h j ?_) x) ht.le)
      rw [hn]
      exact Nat.succ_lt_succ (mem_range.mp hj)
    linarith [arctan_lt_pi_div_two (t * (f.sortedRoots.getD 0 0 - x)),
      neg_pi_div_two_lt_arctan (t * (g.sortedRoots.getD n 0 - x))]

private theorem segment_ne_zero (hf : f.Splits) (hg : g.Splits)
    (hdeg : f.natDegree = g.natDegree) (hl : 0 < f.leadingCoeff) (hl' : 0 < g.leadingCoeff)
    {x t : ℝ} (ht : 0 < t) (h₁ : phase f x t - phase g x t < π)
    (h₂ : phase g x t - phase f x t < π) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    aeval ((x : ℂ) + I / t) (C s * f + C (1 - s) * g) ≠ 0 := by
  obtain ⟨a, ha, he⟩ := aeval_polar hf hl x t ht
  obtain ⟨b, hb, he'⟩ := aeval_polar hg hl' x t ht
  -- Rotate both values by the midpoint angle so that both real parts are positive.
  let m := (phase f x t + phase g x t) / 2
  have hc : 0 < cos (phase f x t - m) :=
    cos_pos_of_mem_Ioo ⟨by unfold m; linarith, by unfold m; linarith⟩
  have hd : 0 < cos (phase g x t - m) :=
    cos_pos_of_mem_Ioo ⟨by unfold m; linarith, by unfold m; linarith⟩
  intro hz
  rw [map_add, map_mul, map_mul, aeval_C, aeval_C, he, he', hdeg] at hz
  have hI : I ^ g.natDegree ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have hrot : (s : ℂ) * a * Complex.exp (↑(phase f x t - m) * I) +
      ↑(1 - s : ℝ) * b * Complex.exp (↑(phase g x t - m) * I) = 0 := by
    apply mul_left_cancel₀ hI
    simp only [Complex.ofReal_sub, Complex.ofReal_one, sub_mul _ _ I, Complex.exp_sub, mul_zero]
    simp only [Complex.coe_algebraMap] at hz
    push_cast at hz
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← mul_div_assoc]
    apply div_eq_zero_iff.mpr
    left
    linear_combination hz
  have hr := congrArg Complex.re hrot
  simp only [Complex.add_re, ← Complex.ofReal_mul, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Complex.zero_re] at hr
  rcases hs.1.eq_or_lt with h | h
  · subst s; simp [hb.ne', hd.ne'] at hr
  · exact (add_pos_of_pos_of_nonneg (mul_pos (mul_pos h ha) hc)
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) hb.le) hd.le)).ne' hr

private theorem phase_sub_ne_pi (hf : f.Splits) (hg : g.Splits)
    (hdeg : f.natDegree = g.natDegree) (hl : 0 < f.leadingCoeff) (hl' : 0 < g.leadingCoeff)
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, (C s * f + C (1 - s) * g).Splits)
    (x t : ℝ) (ht : 0 < t) : phase f x t - phase g x t ≠ π := by
  obtain ⟨a, ha, he⟩ := aeval_polar hf hl x t ht
  obtain ⟨b, hb, he'⟩ := aeval_polar hg hl' x t ht
  intro heq
  rw [sub_eq_iff_eq_add.mp heq, Complex.ofReal_add, add_mul, Complex.exp_add,
    Complex.exp_pi_mul_I, hdeg] at he
  let s := b / (a + b)
  have hs : 0 < s := by unfold s; positivity
  have hs' : s < 1 := (div_lt_one (by positivity : 0 < a + b)).mpr (by linarith)
  have hp : 0 < (C s * f + C (1 - s) * g).leadingCoeff := by
    apply leadingCoeff_add_pos <;> rw [leadingCoeff_mul, leadingCoeff_C]
    · exact mul_pos hs hl
    · exact mul_pos (sub_pos.mpr hs') hl'
  obtain ⟨c, hc, hc'⟩ := aeval_polar (h s ⟨hs.le, hs'.le⟩) hp x t ht
  have hn : aeval ((x : ℂ) + I / t) (C s * f + C (1 - s) * g) ≠ 0 := by
    rw [hc']
    exact mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero)
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') (Complex.exp_ne_zero _))
  apply hn
  rw [map_add, map_mul, map_mul, aeval_C, aeval_C, he, he']
  have hab : (a : ℂ) + b ≠ 0 := by exact_mod_cast (add_pos ha hb).ne'
  simp only [s, Complex.coe_algebraMap, Complex.ofReal_div, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_one]
  field_simp
  ring

/-- The limiting contribution of a root to the centered angle on the vertical line at `x`. -/
private def boundary (x r : ℝ) : ℝ :=
  if x < r then π / 2 else if r < x then -(π / 2) else 0

private theorem phase_tendsto (p : ℝ[X]) (x : ℝ) :
    Tendsto (phase p x) atTop
      (𝓝 (∑ i ∈ range p.natDegree, boundary x (p.sortedRoots.getD i 0))) := by
  unfold phase
  refine tendsto_finsetSum _ fun i _ ↦ ?_
  generalize p.sortedRoots.getD i 0 = r
  rcases lt_trichotomy x r with hr | hr | hr
  · rw [boundary, ite_eq_left hr]
    exact (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp
      (tendsto_id.atTop_mul_const (sub_pos.mpr hr))
  · simp [← hr, boundary]
  · rw [boundary, ite_eq_right hr.not_gt, ite_eq_left hr]
    exact (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atBot).comp
      (tendsto_id.atTop_mul_const_of_neg (sub_neg.mpr hr))

private theorem boundary_sum_gap (hf : f.Splits) (hg : g.Splits)
    (hdeg : f.natDegree = g.natDegree) {j : ℕ} (hj : j + 1 < f.natDegree)
    {x : ℝ} (hx : g.sortedRoots.getD j 0 < x) (hx' : x < f.sortedRoots.getD (j + 1) 0) :
    2 * π ≤ (∑ i ∈ range f.natDegree, boundary x (f.sortedRoots.getD i 0)) -
      ∑ i ∈ range g.natDegree, boundary x (g.sortedRoots.getD i 0) := by
  have anti (p : ℝ[X]) (hp : p.Splits) :
      AntitoneOn (fun i ↦ p.sortedRoots.getD i 0) (Set.Iio p.natDegree) := by
    apply antitoneOn_of_succ_le Set.ordConnected_Iio
    intro i _ _ hi
    apply sortedRoots_getD_succ_le_getD
    rwa [length_sortedRoots, ← hp.natDegree_eq_card_roots]
  have hleft (i : ℕ) (hi : i ≤ j + 1) : x < f.sortedRoots.getD i 0 :=
    hx'.trans_le (anti f hf (hi.trans_lt hj) hj hi)
  have hright (i : ℕ) (hi : j ≤ i) (hin : i < f.natDegree) : g.sortedRoots.getD i 0 < x := by
    rw [hdeg] at hin
    exact (anti g hg (hi.trans_lt hin) hin hi).trans_lt hx
  -- Indices j and j + 1 contribute π each. All other differences are nonnegative.
  rw [← hdeg, ← sum_sub_distrib]
  have hsub : {j, j + 1} ⊆ range f.natDegree := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    exact mem_range.mpr (by omega)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub ?_)
  · rw [sum_insert (by simp), sum_singleton]
    simp only [ite_true, ite_false, boundary, hleft j (by omega), hx', hx, hx.not_gt,
      hright (j + 1) (by omega) hj, (hright (j + 1) (by omega) hj).not_gt]
    linarith
  · intro i hi _
    rcases le_total i (j + 1) with hi' | hi'
    · rw [boundary, ite_eq_left (hleft i hi')]
      unfold boundary
      split_ifs <;> linarith [pi_pos]
    · have hix := hright i (by omega) (mem_range.mp hi)
      simp only [boundary, ite_eq_right hix.not_gt, ite_eq_left hix]
      split_ifs <;> linarith [pi_pos]

private theorem sortedRoots_le_of_splits_segment (hf : f.Splits) (hg : g.Splits)
    (hdeg : f.natDegree = g.natDegree) (hl : 0 < f.leadingCoeff) (hl' : 0 < g.leadingCoeff)
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, (C s * f + C (1 - s) * g).Splits)
    (j : ℕ) (hj : j + 1 < f.natDegree) :
    f.sortedRoots.getD (j + 1) 0 ≤ g.sortedRoots.getD j 0 := by
  by_contra! hgap
  obtain ⟨x, hx, hx'⟩ := exists_between hgap
  have hb := boundary_sum_gap hf hg hdeg hj hx hx'
  have hlim := (phase_tendsto f x).sub (phase_tendsto g x)
  obtain ⟨T, hT, hlarge⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hlim.eventually (lt_mem_nhds (by linarith [pi_pos] : π < _)))).exists
  have hc : Continuous (fun t ↦ phase f x t - phase g x t) := by
    unfold phase
    fun_prop
  have hz : phase f x 0 - phase g x 0 = 0 := by simp [phase]
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hT.le hc.continuousOn
    (show π ∈ Set.Icc (phase f x 0 - phase g x 0) (phase f x T - phase g x T) from
      ⟨hz.trans_le pi_pos.le, hlarge.le⟩)
  rcases ht.1.eq_or_lt with hzero | hpos
  · subst t
    exact pi_pos.ne (hz.symm.trans he)
  · exact phase_sub_ne_pi hf hg hdeg hl hl' h x t hpos he

/-- Two polynomials of the same degree with positive leading coefficients are commonly
interlaced exactly when every convex combination splits over the reals. The endpoints
of the segment supply real-rootedness of the two polynomials (Marcus–Spielman–Srivastava,
Lemma 4.5). -/
public theorem commonlyInterlaced_pair_iff (hdeg : f.natDegree = g.natDegree)
    (hl : 0 < f.leadingCoeff) (hl' : 0 < g.leadingCoeff) :
    CommonlyInterlaced ![f, g] ↔
      ∀ s ∈ Set.Icc (0 : ℝ) 1, (C s * f + C (1 - s) * g).Splits := by
  constructor
  · intro h s hs
    have hu (z : ℂ) (hz : 0 < z.im) : aeval z (C s * f + C (1 - s) * g) ≠ 0 := by
      have ht := inv_pos.mpr hz
      have he : (z.re : ℂ) + I / ↑z.im⁻¹ = z := by
        rw [Complex.ofReal_inv, div_inv_eq_mul, mul_comm, Complex.re_add_im]
      rw [← he]
      exact segment_ne_zero (h.splits 0) (h.splits 1) hdeg hl hl' ht
        (phase_sub_lt_pi hdeg (fun _ hj ↦ h.sortedRoots_getD_succ_le 0 1 hj) _ _ ht)
        (phase_sub_lt_pi hdeg.symm (fun _ hj ↦ h.sortedRoots_getD_succ_le 1 0 hj) _ _ ht) hs
    refine Splits.of_splits_algebraMap (A := ℂ) (IsAlgClosed.splits _) fun z hz ↦ ?_
    rw [mem_rootSet'] at hz
    rcases lt_trichotomy z.im 0 with hi | hi | hi
    · exact absurd (by rw [aeval_conj, hz.2, map_zero]) (hu (conj z) (by simpa using hi))
    · exact ⟨z.re, Complex.ext (by simp) (by simp [hi])⟩
    · exact absurd hz.2 (hu z hi)
  · intro h
    have hf : f.Splits := by simpa using h 1 ⟨zero_le_one, le_rfl⟩
    have hg : g.Splits := by simpa using h 0 ⟨le_rfl, zero_le_one⟩
    have hall (i : Fin 2) : (![f, g] i).Splits := by fin_cases i <;> assumption
    refine commonlyInterlaced_iff.mpr ⟨hall, fun i k j hj ↦ ?_⟩
    by_cases hik : i = k
    · subst k
      exact sortedRoots_getD_succ_le_getD (by
        rwa [length_sortedRoots, ← (hall i).natDegree_eq_card_roots])
    fin_cases i <;> fin_cases k
    · exact (hik rfl).elim
    · exact sortedRoots_le_of_splits_segment hf hg hdeg hl hl' h j hj
    · refine sortedRoots_le_of_splits_segment hg hf hdeg.symm hl' hl ?_ j hj
      intro s hs
      rw [add_comm]
      simpa only [sub_sub_cancel] using h (1 - s) ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
    · exact (hik rfl).elim

end

end TauCeti
