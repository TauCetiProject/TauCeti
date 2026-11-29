/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Multiplicity
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.Window

/-!
# Changing the height in the truncated zeta zero sum

A bounded change of height adds only zeros in two short bands of the critical strip. The local
zero count, with multiplicity, bounds the extra terms of the sharp Perron sum even when a zero
lies exactly at the upper endpoint. This is the change-of-height argument in H. Davenport,
*Multiplicative Number Theory*, 3rd ed., §17.
-/

public section

open Complex Finset Set

namespace TauCeti.LFunctions

/-- There is a uniform logarithmic bound for the completed zeta multiplicities in any
finite subset of the band `|Im z - t| ≤ 1`. -/
theorem exists_sum_zetaZeroMult_le_of_abs_im_sub_le :
    ∃ C > (0 : ℝ), ∀ (t : ℝ) (s : Finset ℂ), (∀ z ∈ s, |z.im - t| ≤ 1) →
      (∑ z ∈ s, (zetaZeroMult z : ℝ)) ≤ C * Real.log (|t| + 2) := by
  classical
  obtain ⟨C, hC⟩ := exists_finsum_analyticOrderAt_riemannZeta_le 2 4
  refine ⟨|C| + 1, by positivity, fun t s hs ↦ ?_⟩
  let c : ℂ := 2 + t * I
  let A := riemannZetaZerosClosedBall c 4
  have hsum := hC c (by simp [c])
  rw [finsum_subtype_eq_finsum_cond (f := fun z ↦ ((analyticOrderAt riemannZeta z).toNat : ℝ))]
    at hsum
  rw [finsum_cond_eq_sum_of_cond_iff (t := A) (fun z ↦ ((analyticOrderAt riemannZeta z).toNat : ℝ))
    (fun {_} _ ↦ mem_riemannZetaZerosClosedBall.symm)] at hsum
  have hsub : s.filter (fun z ↦ zetaZeroMult z ≠ 0) ⊆ A := by
    intro z hz
    obtain ⟨hz, hm⟩ := Finset.mem_filter.mp hz
    obtain ⟨h0, h1⟩ := re_mem_Ioo_of_zetaZeroMult_ne_zero hm
    exact mem_riemannZetaZerosClosedBall_two_add (abs_le.mpr ⟨by linarith, by linarith⟩)
      ((hs z hz).trans (by norm_num)) (zetaZeroMult_ne_zero_iff_riemannZeta_eq_zero.mp hm).1
  calc
    (∑ z ∈ s, (zetaZeroMult z : ℝ)) = ∑ z ∈ s.filter (fun z ↦ zetaZeroMult z ≠ 0),
        (zetaZeroMult z : ℝ) := by
      symm
      exact Finset.sum_filter_of_ne fun z _ h ↦ by exact_mod_cast h
    _ ≤ ∑ z ∈ A, ((analyticOrderAt riemannZeta z).toNat : ℝ) := by
      refine (Finset.sum_le_sum fun z hz ↦ le_of_eq ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)
      have hre := re_mem_Ioo_of_zetaZeroMult_ne_zero (Finset.mem_filter.mp hz).2
      exact_mod_cast zetaZeroMult_eq_analyticOrderNatAt_riemannZeta (Gammaℝ_ne_zero_of_re_pos hre.1)
    _ ≤ C * Real.log (|t| + 2) := by
      have hc : c.im = t := by simp [c]
      rwa [hc] at hsum
    _ ≤ (|C| + 1) * Real.log (|t| + 2) :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self C])
        (Real.log_nonneg (by linarith [abs_nonneg t]))

/-- The completed zeta multiplicities with absolute ordinate in `(T, T + 1]` have total
at most a constant times `log (T + 2)`, uniformly for `T ≥ 0`. -/
theorem exists_sum_zetaZeroMult_le_of_abs_im_mem_Ioc :
    ∃ C > (0 : ℝ), ∀ (T : ℝ) (s : Finset ℂ), 0 ≤ T →
      (∀ z ∈ s, |z.im| ∈ Ioc T (T + 1)) →
      (∑ z ∈ s, (zetaZeroMult z : ℝ)) ≤ C * Real.log (T + 2) := by
  classical
  obtain ⟨C, hC, hcount⟩ := exists_sum_zetaZeroMult_le_of_abs_im_sub_le
  refine ⟨2 * C, by positivity, fun T s hT hband ↦ ?_⟩
  have hpos := hcount T (s.filter (fun z ↦ 0 ≤ z.im)) fun z hz ↦ by
    obtain ⟨hz, hp⟩ := Finset.mem_filter.mp hz
    obtain ⟨hlo, hhi⟩ := hband z hz
    rw [abs_of_nonneg hp] at hlo hhi
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hneg := hcount (-T) (s.filter (fun z ↦ ¬0 ≤ z.im)) fun z hz ↦ by
    obtain ⟨hz, hn⟩ := Finset.mem_filter.mp hz
    obtain ⟨hlo, hhi⟩ := hband z hz
    rw [abs_of_neg (lt_of_not_ge hn)] at hlo hhi
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_of_nonneg hT] at hpos
  rw [abs_neg, abs_of_nonneg hT] at hneg
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun z ↦ 0 ≤ z.im)]
  linarith

/-- Moving the symmetric inclusive cutoff from `T` to `H ∈ [T,T+1]` changes the Perron zero sum
by at most `C x log(T+2) / T`. Neither endpoint needs to avoid the zero ordinates. -/
theorem exists_norm_zetaZeroSum_sub_le_of_height :
    ∃ C > (0 : ℝ), ∀ {x T H : ℝ}, 1 ≤ x → 0 < T → T ≤ H → H ≤ T + 1 →
      ‖(∑ᶠ z ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-H) H, (zetaZeroMult z : ℂ) * ((x : ℂ) ^ z / z)) -
       (∑ᶠ z ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-T) T, (zetaZeroMult z : ℂ) * ((x : ℂ) ^ z / z))‖ ≤
        C * x * Real.log (T + 2) / T := by
  classical
  obtain ⟨C, hC, hcount⟩ := exists_sum_zetaZeroMult_le_of_abs_im_mem_Ioc
  refine ⟨C, hC, fun {x T H} hx hT hTH hHT ↦ ?_⟩
  let f : ℂ → ℂ := fun z ↦ (zetaZeroMult z : ℂ) * ((x : ℂ) ^ z / z)
  let R (u : ℝ) := Icc (0 : ℝ) 1 ×ℂ Icc (-u) u
  have hsub : Function.support f ⊆ Function.support zetaZeroMult := by
    intro z hz h
    exact hz (by simp [f, h])
  have hfin : (R H ∩ Function.support zetaZeroMult).Finite :=
    (isCompact_Icc.reProdIm isCompact_Icc).isBounded.finite_inter_support_zetaZeroMult
  have hmono : R T ⊆ R H := fun _ hz ↦ ⟨hz.1, Icc_subset_Icc (neg_le_neg hTH) hTH hz.2⟩
  -- The difference is supported on the larger rectangle minus the smaller closed rectangle.
  have hdiff := finsum_mem_add_sdiff' (f := f) hmono (hfin.subset (inter_subset_inter_right _ hsub))
  let A := (R H \ R T) ∩ Function.support zetaZeroMult
  have hA : A.Finite := hfin.subset fun _ hz ↦ ⟨hz.1.1, hz.2⟩
  have hsum : (∑ᶠ z ∈ R H, f z) - (∑ᶠ z ∈ R T, f z) = ∑ z ∈ hA.toFinset, f z := by
    rw [← hdiff, add_sub_cancel_left]
    rw [← finsum_mem_eq_finite_toFinset_sum f hA]
    exact finsum_mem_inter_support_eq' f _ _ fun _ hz ↦ ⟨fun h ↦ ⟨h, hsub hz⟩, And.left⟩
  rw [hsum]
  have hband (z) (hz : z ∈ hA.toFinset) : |z.im| ∈ Ioc T (T + 1) := by
    have hm := hA.mem_toFinset.mp hz
    exact ⟨lt_of_not_ge fun h ↦ hm.1.2 ⟨hm.1.1.1, abs_le.mp h⟩,
      (abs_le.mpr hm.1.1.2).trans hHT⟩
  have hlocal := hcount T hA.toFinset hT.le hband
  -- In this band `‖z‖ > T` and `Re z ≤ 1`, so each kernel costs at most `x / T`.
  calc
    ‖∑ z ∈ hA.toFinset, f z‖ ≤ ∑ z ∈ hA.toFinset, ‖f z‖ := norm_sum_le _ _
    _ ≤ ∑ z ∈ hA.toFinset, (zetaZeroMult z : ℝ) * (x / T) := by
      refine Finset.sum_le_sum fun z hz ↦ ?_
      dsimp only [f]
      rw [norm_mul, norm_natCast, norm_div,
        norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hx)]
      gcongr
      · exact (Real.rpow_le_rpow_of_exponent_le hx (hA.mem_toFinset.mp hz).1.1.1.2).trans_eq
          (Real.rpow_one x)
      · exact (hband z hz).1.le.trans (abs_im_le_norm z)
    _ ≤ C * x * Real.log (T + 2) / T := by
      rw [← Finset.sum_mul]
      calc
        _ ≤ (C * Real.log (T + 2)) * (x / T) :=
          mul_le_mul_of_nonneg_right hlocal (by positivity)
        _ = _ := by ring

end TauCeti.LFunctions
