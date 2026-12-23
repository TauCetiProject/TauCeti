/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.Interlacing.Basic
public import Mathlib.Data.Fin.VecNotation
import TauCeti.Analysis.Complex.Polynomial.LowerHalfPlane
import TauCeti.Analysis.Polynomial.Interlacing.ConvexCombination
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Common interlacing of two polynomials

`TauCeti.commonlyInterlaced_pair_iff` characterizes common interlacing by real-rootedness of
the entire segment between two polynomials of equal degree with positive leading coefficients.
This lets one check a binary interlacing family by varying a single probability.

At `x + i/t` for positive `t`, each real root `r` contributes an angle
`π/2 + arctan (t * (r - x))`. The constant parts cancel in the difference of the two sums.
Interlacing keeps this difference strictly between `-π` and `π`, so the values cannot cancel.
The converse follows from `TauCeti.commonlyInterlaced_pair_of_forall_splits`.

## References

* A. W. Marcus, D. A. Spielman, N. Srivastava, *Interlacing families I: bipartite Ramanujan
  graphs of all degrees*, arXiv:1304.4132v2, Lemma 4.5 (two-member case, attributed there to
  Dedieu, Fell and Chudnovsky–Seymour).
-/

open Polynomial Finset Real
open Complex (I)

namespace TauCeti

noncomputable section

private def phase (p : ℝ[X]) (x t : ℝ) : ℝ :=
  ∑ j ∈ range p.natDegree, arctan (t * (p.sortedRoots.getD j 0 - x))

variable {f g : ℝ[X]}

private theorem aeval_eq_prod_sortedRoots_getD (hf : f.Splits) (z : ℂ) :
    aeval z f = (f.leadingCoeff : ℂ) *
      ∏ j ∈ range f.natDegree, (z - ↑(f.sortedRoots.getD j 0)) := by
  have hlen : f.sortedRoots.length = f.natDegree := by
    rw [length_sortedRoots, hf.natDegree_eq_card_roots]
  rw [(hf.map (algebraMap ℝ ℂ)).aeval_eq_prod_aroots, aroots_def, hf.roots_map]
  rw [← coe_sortedRoots, Multiset.map_map]
  simp only [Multiset.map_coe, Multiset.prod_coe]
  rw [← Fin.prod_univ_fun_getElem, ← hlen, prod_range]
  congr 1
  refine prod_congr rfl fun i _ ↦ ?_
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt]

private theorem aeval_polar (hf : f.Splits) (hl : 0 < f.leadingCoeff) (x t : ℝ) (ht : 0 < t) :
    ∃ a : ℝ, 0 < a ∧ aeval ((x : ℂ) + I / t) f =
      I ^ f.natDegree * (a * Complex.exp (↑(phase f x t) * I)) := by
  let z := (x : ℂ) + I / t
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
      sub_neg_eq_add] at he
    push_cast at he
    simp only [add_mul, Complex.exp_add, Complex.exp_pi_div_two_mul_I] at he
    exact he.symm.trans (by ring)
  refine ⟨f.leadingCoeff * ∏ j ∈ range f.natDegree, ‖z - ↑(f.sortedRoots.getD j 0)‖, ?_, ?_⟩
  · exact mul_pos hl (prod_pos fun _ _ ↦ norm_pos_iff.mpr (Complex.ne_zero_of_im_pos (hpos _)))
  rw [aeval_eq_prod_sortedRoots_getD hf z]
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
    linear_combination (Complex.exp (↑m * I))⁻¹ * hz
  have hr := congrArg Complex.re hrot
  simp only [Complex.add_re, ← Complex.ofReal_mul, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Complex.zero_re] at hr
  rcases hs.1.eq_or_lt with h | h
  · subst s; simp [hb.ne', hd.ne'] at hr
  · exact (add_pos_of_pos_of_nonneg (mul_pos (mul_pos h ha) hc)
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) hb.le) hd.le)).ne' hr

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
    exact splits_of_aeval_ne_zero_of_im_pos hu
  · intro h
    apply commonlyInterlaced_pair_of_forall_splits hdeg (mul_pos hl hl')
    simpa only [smul_eq_C_mul] using h

end

end TauCeti
