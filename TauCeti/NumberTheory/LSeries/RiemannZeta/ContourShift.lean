/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.RiemannZeta.Perron
import TauCeti.NumberTheory.LSeries.RiemannZeta.PerronEdges
import TauCeti.NumberTheory.LSeries.RiemannZeta.ZeroSum.Basic

/-!
# The Riemann zeta Perron contour at a safe height

Move the left edge to minus infinity at fixed height. The trivial zero residues sum to the
logarithmic correction, and the two horizontal edges account for the entire contour error
at the safe height `H`. Moving the nontrivial-zero sum back to the requested cutoff `T`
adds an error bounded by a constant times `x * log (T + 2) / T`.
This estimates the integral side of the truncated explicit formula without any assumption
on the distance of the argument from prime powers. See Davenport, *Multiplicative Number
Theory*, 3rd ed., §17.
-/

public section

open Complex Filter Set
open scoped Real Topology

namespace TauCeti

open LFunctions

private theorem exists_norm_integral_riemannZeta_perron_div_sub_residue_at_safe_height_le :
    ∃ C > (0 : ℝ), ∀ T ≥ (2 : ℝ), ∃ H ∈ Icc T (T + 1), ∀ {x c : ℝ}, 1 < x → 1 < c →
      ‖(∫ t in (-H)..H, riemannZetaPerronIntegrand x (c + t * I)) / (2 * π : ℂ) -
          ((x : ℂ) - (Real.log (2 * π) : ℂ) -
            (∑ z ∈ zetaZerosWithinHeight H, (zetaZeroMult z : ℂ) * ((x : ℂ) ^ z / z)) -
            (1 / 2 : ℂ) * (Real.log (1 - x⁻¹ ^ 2) : ℂ))‖ ≤
        C * Real.log (T + 2) ^ 2 / T * (x ^ c * ((Real.log x)⁻¹ + (Real.log x)⁻¹ ^ 2)) := by
  obtain ⟨B, hB, hheight⟩ := exists_norm_integral_riemannZeta_perron_horizontal_le
  refine ⟨B / π, div_pos hB Real.pi_pos, fun T hT ↦ ?_⟩
  obtain ⟨H, hH, hbound⟩ := hheight T hT
  refine ⟨H, hH, fun {x c} hx hc ↦ ?_⟩
  have hH₀ : 0 < H := (by linarith : 0 < T).trans_le hH.1
  have hclear (z) (hz : z ∈ zetaZerosWithinHeight H) : |z.im| < H := by
    obtain ⟨hm, hzH⟩ := mem_zetaZerosWithinHeight.mp hz
    exact lt_of_le_of_ne hzH fun he ↦ (hbound z.im he).1 z.re (by
      rw [re_add_im]; exact (zetaZeroMult_ne_zero_iff_riemannZeta_eq_zero.mp hm).1)
  let V := ∫ t in (-H)..H, riemannZetaPerronIntegrand x (c + t * I)
  let p : ℂ := 2 * π
  let S := (x : ℂ) - (Real.log (2 * π) : ℂ) -
    ∑ z ∈ zetaZerosWithinHeight H, (zetaZeroMult z : ℂ) * ((x : ℂ) ^ z / z)
  let a (M : ℕ) : ℝ := -(2 * (M : ℝ) + 1 / 2)
  let L (M : ℕ) := ∫ t in (-H)..H, riemannZetaPerronIntegrand x (a M + t * I)
  have hL : Tendsto L atTop (𝓝 0) := by
    simpa only [L, a, ofReal_neg, riemannZetaPerronIntegrand_def] using
      tendsto_integral_riemannZeta_perron_left hx H
  have hR := ((hasSum_residue_riemannZetaPerronIntegrand_neg_two_mul_nat_add_one
    (hx.trans_le (le_abs_self x))).congr_fun fun j ↦ by
      rw [neg_mul, residue_riemannZetaPerronIntegrand_neg_two_mul_nat_add_one]).tendsto_sum_nat
  have hlim := (tendsto_const_nhds (x := V) (f := atTop)).sub
    (hL.add (((tendsto_const_nhds (x := S)).add hR).const_mul p))
  have hp : ‖p‖ = 2 * π := by simp [p]
  have hp₀ : p ≠ 0 := norm_ne_zero_iff.mp (by rw [hp]; positivity)
  -- Take limits only of the left edge and the trivial zero residues. The horizontal
  -- edges may vary with the left abscissa, but their uniform bound survives the limit.
  let E := B * Real.log (T + 2) ^ 2 / T * (x ^ c * ((Real.log x)⁻¹ + (Real.log x)⁻¹ ^ 2))
  have h := le_of_tendsto' (b := 2 * E) hlim.norm fun M ↦ by
    have hs := intervalIntegral_riemannZetaPerronIntegrand_eq_uShaped_add_two_pi_mul_sum_residue
      (by linarith : x ≠ 0) hc hH₀ hclear M
    have hdiff : V - (L M + p * (S + ∑ j ∈ Finset.range M,
        ((x : ℂ)⁻¹ ^ 2) ^ (j + 1) / (2 * (j + 1)))) =
        ((∫ u in (a M)..c, riemannZetaPerronIntegrand x (u + H * I)) -
          (∫ u in (a M)..c, riemannZetaPerronIntegrand x (u + (-H : ℝ) * I))) / I := by
      dsimp only [V, L, a, p, S]
      rw [hs]
      ring
    have hac : a M ≤ c := by dsimp [a]; linarith [M.cast_nonneg (α := ℝ)]
    rw [hdiff, norm_div, norm_I, div_one]
    have ht := (hbound H (abs_of_pos hH₀)).2 hx hac
    have hb := (hbound (-H) (by simp [abs_of_pos hH₀])).2 hx hac
    refine (norm_sub_le ..).trans ?_
    simpa only [E, riemannZetaPerronIntegrand_def, two_mul] using add_le_add ht hb
  rw [zero_add] at h
  have heq : V / p - (S - (1 / 2 : ℂ) * (Real.log (1 - x⁻¹ ^ 2) : ℂ)) =
      (V - p * (S + (-(1 / 2 : ℂ) * (Real.log (1 - x⁻¹ ^ 2) : ℂ)))) / p := by
    field_simp; ring
  rw [heq, norm_div, hp]
  exact (div_le_div_of_nonneg_right h (by positivity)).trans_eq (by dsimp [E]; ring)

/-- The contour estimate for the truncated explicit formula for `ζ`. One height
`H ∈ [T,T+1]` works for every argument `x > 1` and abscissa `c > 1`. The integral uses
height `H`, but the zero sum includes exactly the nontrivial zeros with `|Im ρ| ≤ T`, counted
with multiplicity. The trivial zeros contribute the term `-(1/2) log (1 - x⁻²)` to the main
term. In particular, the stated cutoff `T ≥ 2` need not avoid zero ordinates. -/
theorem exists_norm_integral_riemannZeta_perron_div_sub_residue_le :
    ∃ C > (0 : ℝ), ∀ T ≥ (2 : ℝ), ∃ H ∈ Icc T (T + 1), ∀ {x c : ℝ}, 1 < x → 1 < c →
      ‖(∫ t in (-H)..H, riemannZetaPerronIntegrand x (c + t * I)) / (2 * π : ℂ) -
          ((x : ℂ) - (Real.log (2 * π) : ℂ) -
            (∑ z ∈ zetaZerosWithinHeight T, (zetaZeroMult z : ℂ) * ((x : ℂ) ^ z / z)) -
            (1 / 2 : ℂ) * (Real.log (1 - x⁻¹ ^ 2) : ℂ))‖ ≤
        C * Real.log (T + 2) / T *
          (Real.log (T + 2) * (x ^ c * ((Real.log x)⁻¹ + (Real.log x)⁻¹ ^ 2)) + x) := by
  obtain ⟨A, hA, hs⟩ := exists_norm_integral_riemannZeta_perron_div_sub_residue_at_safe_height_le
  obtain ⟨B, -, hz⟩ := exists_norm_finsum_zetaZeroMult_mul_cpow_div_sub_le
  refine ⟨max A B, hA.trans_le (le_max_left ..), fun T hT ↦ ?_⟩
  obtain ⟨H, hH, hshift⟩ := hs T hT
  refine ⟨H, hH, fun {x c} hx hc ↦ ?_⟩
  let Z (t : ℝ) := ∑ z ∈ zetaZerosWithinHeight t, (zetaZeroMult z : ℂ) * ((x : ℂ) ^ z / z)
  let R (t : ℝ) := (x : ℂ) - (Real.log (2 * π) : ℂ) - Z t -
    (1 / 2 : ℂ) * (Real.log (1 - x⁻¹ ^ 2) : ℂ)
  have heq : R H - R T = Z T - Z H := by dsimp [R]; ring
  have hzeros : ‖Z H - Z T‖ ≤ B * x * Real.log (T + 2) / T := by
    simpa only [Z, ← nsmul_eq_mul, sum_zetaZerosWithinHeight_eq_finsum] using
      hz hx.le (by linarith : 0 < T) hH.1 hH.2
  refine (norm_sub_le_norm_sub_add_norm_sub _ (R H) (R T)).trans ?_
  rw [heq, norm_sub_rev (Z T) (Z H)]
  refine (add_le_add (hshift hx hc) hzeros).trans ?_
  calc
    _ = A * (Real.log (T + 2) / T *
          (Real.log (T + 2) * (x ^ c * ((Real.log x)⁻¹ + (Real.log x)⁻¹ ^ 2)))) +
          B * (Real.log (T + 2) / T * x) := by ring
    _ ≤ max A B * (Real.log (T + 2) / T *
          (Real.log (T + 2) * (x ^ c * ((Real.log x)⁻¹ + (Real.log x)⁻¹ ^ 2)))) +
          max A B * (Real.log (T + 2) / T * x) := by
      have hlog : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
      have hlx := (Real.log_pos hx).le
      gcongr
      · exact le_max_left ..
      · exact le_max_right ..
    _ = _ := by ring

end TauCeti
