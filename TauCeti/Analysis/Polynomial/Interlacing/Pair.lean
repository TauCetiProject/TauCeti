/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.Interlacing.Basic
public import Mathlib.Data.Fin.VecNotation
import TauCeti.Algebra.Order.Ring.Basic
import TauCeti.Analysis.Complex.Polynomial.LowerHalfPlane
import TauCeti.Analysis.Polynomial.Interlacing.ConvexCombination
import TauCeti.Analysis.SpecialFunctions.Complex.Arctan

/-!
# Common interlacing of two polynomials

`TauCeti.commonlyInterlaced_pair_iff` characterizes common interlacing by real-rootedness of
the entire segment between two polynomials of equal degree whose leading
coefficients have the same strict sign.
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

private theorem aeval_polar (hf : f.Splits) (x t : ℝ) (ht : 0 < t) :
    ∃ a : ℝ, 0 < a ∧ aeval ((x : ℂ) + I / t) f =
      I ^ f.natDegree * (↑(f.leadingCoeff * a) * Complex.exp (↑(phase f x t) * I)) := by
  let z := (x : ℂ) + I / t
  let radius (r : ℝ) := t⁻¹ * √(1 + (t * (r - x)) ^ 2)
  have polar (r : ℝ) : z - r = I * ↑(radius r) * Complex.exp (↑(arctan (t * (r - x))) * I) := by
    have factor : z - r = I / t * (1 + ↑(t * (r - x)) * I) := by
      simp only [z, Complex.ofReal_mul, Complex.ofReal_sub]
      field_simp
      ring_nf
      simp [Complex.I_sq, sub_eq_add_neg]
    rw [factor, Complex.one_add_mul_I_eq_sqrt_mul_exp]
    simp only [radius, Complex.ofReal_mul, Complex.ofReal_inv, div_eq_mul_inv, mul_assoc]
  refine ⟨∏ j ∈ range f.natDegree, radius (f.sortedRoots.getD j 0), ?_, ?_⟩
  · exact prod_pos fun _ _ ↦ by unfold radius; positivity
  rw [hf.aeval_eq_prod_sortedRoots_getD z]
  simp only [Complex.coe_algebraMap]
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
    (hdeg : f.natDegree = g.natDegree) (hlc : 0 < f.leadingCoeff * g.leadingCoeff)
    {x t : ℝ} (ht : 0 < t) (h₁ : phase f x t - phase g x t < π)
    (h₂ : phase g x t - phase f x t < π) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    aeval ((x : ℂ) + I / t) (C s * f + C (1 - s) * g) ≠ 0 := by
  obtain ⟨a, ha, he⟩ := aeval_polar hf x t ht
  obtain ⟨b, hb, he'⟩ := aeval_polar hg x t ht
  -- Rotate both values by the midpoint angle so the real parts have the same strict sign.
  let m := (phase f x t + phase g x t) / 2
  have hc : 0 < cos (phase f x t - m) :=
    cos_pos_of_mem_Ioo ⟨by unfold m; linarith, by unfold m; linarith⟩
  have hd : 0 < cos (phase g x t - m) :=
    cos_pos_of_mem_Ioo ⟨by unfold m; linarith, by unfold m; linarith⟩
  intro hz
  rw [map_add, map_mul, map_mul, aeval_C, aeval_C, he, he', hdeg] at hz
  have hI : I ^ g.natDegree ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have hrot : (s : ℂ) * ↑(f.leadingCoeff * a) * Complex.exp (↑(phase f x t - m) * I) +
      ↑(1 - s : ℝ) * ↑(g.leadingCoeff * b) * Complex.exp (↑(phase g x t - m) * I) = 0 := by
    apply mul_left_cancel₀ hI
    simp only [Complex.ofReal_sub, Complex.ofReal_one, sub_mul _ _ I, Complex.exp_sub, mul_zero]
    simp only [Complex.coe_algebraMap, Complex.ofReal_sub, Complex.ofReal_one] at hz
    linear_combination (Complex.exp (↑m * I))⁻¹ * hz
  have hr := congrArg Complex.re hrot
  simp only [Complex.add_re, ← Complex.ofReal_mul, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Complex.zero_re] at hr
  have hab : 0 < f.leadingCoeff * a * (g.leadingCoeff * b) := by
    rw [mul_mul_mul_comm]
    exact mul_pos hlc (mul_pos ha hb)
  rw [mul_assoc, mul_assoc (1 - s)] at hr
  apply mul_add_mul_ne_zero_of_mul_pos _ hs.1 (sub_nonneg.mpr hs.2) (by simp) hr
  rw [mul_mul_mul_comm]
  exact mul_pos hab (mul_pos hc hd)

/-- Two polynomials of the same degree whose leading coefficients have the same strict sign
are commonly interlaced exactly when every convex combination splits over the reals. The endpoints
of the segment supply real-rootedness of the two polynomials (Marcus–Spielman–Srivastava,
Lemma 4.5). -/
public theorem commonlyInterlaced_pair_iff (hdeg : f.natDegree = g.natDegree)
    (hlc : 0 < f.leadingCoeff * g.leadingCoeff) :
    CommonlyInterlaced ![f, g] ↔
      ∀ s ∈ Set.Icc (0 : ℝ) 1, (C s * f + C (1 - s) * g).Splits := by
  constructor
  · intro h s hs
    have hu (z : ℂ) (hz : 0 < z.im) : aeval z (C s * f + C (1 - s) * g) ≠ 0 := by
      have ht := inv_pos.mpr hz
      have he : (z.re : ℂ) + I / ↑z.im⁻¹ = z := by
        rw [Complex.ofReal_inv, div_inv_eq_mul, mul_comm, Complex.re_add_im]
      rw [← he]
      exact segment_ne_zero (h.splits 0) (h.splits 1) hdeg hlc ht
        (phase_sub_lt_pi hdeg (fun _ hj ↦ h.sortedRoots_getD_succ_le 0 1 hj) _ _ ht)
        (phase_sub_lt_pi hdeg.symm (fun _ hj ↦ h.sortedRoots_getD_succ_le 1 0 hj) _ _ ht) hs
    exact splits_of_aeval_ne_zero_of_im_pos hu
  · intro h
    apply commonlyInterlaced_pair_of_forall_splits hdeg hlc
    simpa only [smul_eq_C_mul] using h

end

end TauCeti
