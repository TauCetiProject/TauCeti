/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BandTrig.Interpolation
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Fourier.Monomial

/-!
# Trigonometric interpolation on an even grid

The trigonometric interpolant on the `2N` equispaced nodes of the circle uses the frequencies
`-N, …, N`. The two endpoint frequencies agree on the grid, so each receives half the discrete
Fourier coefficient of their common residue modulo `2N`. The interpolant is continuous and
agrees with the sampled function at each node for positive `N`. Its continuous Fourier
coefficients are the weighted discrete coefficients on the band and vanish outside it.
For a positive grid size and a continuous input with summable Fourier coefficients, each
discrete coefficient is the sum of the continuous coefficients over one residue class
modulo `2N`. The discrete coefficients themselves are periodic modulo `2N`.

## References

* J. Shen, T. Tang and L.-L. Wang, *Spectral Methods: Algorithms, Analysis and Applications*,
  Springer, 2011, (2.50)–(2.51), pp. 35–36, for the symmetric interpolant and its coefficients.
* The related half-open-band interpolation theorem `NASC.existsUnique_trigonometric_interpolant`
  in [lean-NASC](https://github.com/bjbraams/lean-NASC).
-/

public section

noncomputable section

open Finset
open scoped Real

namespace TauCeti

/-- The collection of nodes `πj/N` on the circle of period `2π`, indexed by `j : ℕ`. -/
def trigNode (N j : ℕ) : AddCircle (2 * π) := ((π * j / N : ℝ) : AddCircle (2 * π))

/-- The real representative `πj/N` of `trigNode N j`. -/
theorem trigNode_def (N j : ℕ) :
    trigNode N j = ((π * j / N : ℝ) : AddCircle (2 * π)) := (rfl)

/-- The zero-indexed node is the origin of the circle. -/
@[simp]
theorem trigNode_zero (N : ℕ) : trigNode N 0 = 0 := by
  simp [trigNode_def]

/-- The discrete Fourier coefficient of the samples of `u` at the `2N` equispaced nodes of the
circle, as a normalized sum of samples against the negative Fourier mode. -/
theorem trigInterpCoeff_eq_sum_trigNode (N : ℕ) (u : AddCircle (2 * π) → ℂ) (k : ℤ) :
    trigInterpCoeff N (fun t : ℝ ↦ u t) k = (2 * N : ℂ)⁻¹ *
      ∑ j ∈ range (2 * N), u (trigNode N j) * AddCircle.fourier (-k) (trigNode N j) := by
  simp only [trigInterpCoeff_def, trigNode_def, AddCircle.fourier_coe_two_pi]
  push_cast
  refine congrArg _ (sum_congr rfl fun j _ ↦ ?_)
  ring_nf

/-- The discrete coefficients are periodic in the frequency with period `2N`. -/
@[simp]
theorem trigInterpCoeff_add_mul_two_mul (N : ℕ) (u : AddCircle (2 * π) → ℂ) (k l : ℤ) :
    trigInterpCoeff N (fun t : ℝ ↦ u t) (k + l * (2 * N)) =
      trigInterpCoeff N (fun t : ℝ ↦ u t) k := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have : NeZero N := ⟨hN.ne'⟩
  simpa only [trigInterpCoeff_eq_sampleDFT, Nat.cast_mul, Nat.cast_ofNat] using
    sampleDFT_add_mul_natCast (2 * N) (fun x : ℝ ↦ u (x : AddCircle (2 * π))) k l

/-- The degree-`N` trigonometric interpolant of the samples of `u` on the `2N` equispaced nodes.
The frequencies `-N` and `N` each carry half their discrete coefficient. -/
def trigInterpolant (N : ℕ) (u : AddCircle (2 * π) → ℂ) (x : AddCircle (2 * π)) : ℂ :=
  ∑ k ∈ Icc (-(N : ℤ)) N,
    (trigInterpCoeff N (fun t : ℝ ↦ u t) k / (if |k| = N then 2 else 1)) * AddCircle.fourier k x

/-- The interpolant as a Fourier sum over the symmetric band, with the endpoint weights. -/
theorem trigInterpolant_def (N : ℕ) (u : AddCircle (2 * π) → ℂ) (x : AddCircle (2 * π)) :
    trigInterpolant N u x = ∑ k ∈ Icc (-(N : ℤ)) N,
      (trigInterpCoeff N (fun t : ℝ ↦ u t) k / (if |k| = N then 2 else 1)) *
        AddCircle.fourier k x := (rfl)

private theorem trigInterpolant_eq_sum_fourier_smul (N : ℕ) (u : AddCircle (2 * π) → ℂ) :
    trigInterpolant N u = fun x ↦ ∑ k ∈ Icc (-(N : ℤ)) N,
      AddCircle.fourier k x •
        (trigInterpCoeff N (fun t : ℝ ↦ u t) k / (if |k| = N then 2 else 1)) := by
  funext x
  simp only [trigInterpolant_def, smul_eq_mul, mul_comm (AddCircle.fourier _ _)]

/-- The trigonometric interpolant is continuous for arbitrary sample data. -/
@[fun_prop]
theorem continuous_trigInterpolant (N : ℕ) (u : AddCircle (2 * π) → ℂ) :
    Continuous (trigInterpolant N u) := by
  rw [trigInterpolant_eq_sum_fourier_smul]
  exact continuous_sum_fourier_smul _ _

/-- The continuous Fourier coefficients of the interpolant are the discrete coefficients on
`[-N, N]`, halved at the endpoints, and zero outside that band. -/
@[simp]
theorem fourierCoeff_trigInterpolant (N : ℕ) (u : AddCircle (2 * π) → ℂ) (k : ℤ) :
    @AddCircle.fourierCoeff (2 * π) ⟨Real.two_pi_pos⟩ ℂ _ _ (trigInterpolant N u) k =
      if |k| ≤ N then trigInterpCoeff N (fun t : ℝ ↦ u t) k / (if |k| = N then 2 else 1)
      else 0 := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  rw [trigInterpolant_eq_sum_fourier_smul, fourierCoeff_sum_fourier_smul]
  simp only [Set.indicator_apply, mem_coe, mem_Icc, abs_le]

/-- `TauCeti.trigInterpolant_trigNode` at the nodes `j < 2N` of one period. -/
private theorem trigInterpolant_trigNode_of_lt {N : ℕ} (u : AddCircle (2 * π) → ℂ) {j : ℕ}
    (hj : j < 2 * N) : trigInterpolant N u (trigNode N j) = u (trigNode N j) := by
  have : NeZero N := ⟨by omega⟩
  let summand (k : ℤ) := trigInterpCoeff N (fun t : ℝ ↦ u t) k * AddCircle.fourier k (trigNode N j)
  have hend : summand (-(N : ℤ)) = summand N := by
    -- the coefficients at `-N` and `N = -N + 2N` agree by periodicity
    have hc : trigInterpCoeff N (fun t : ℝ ↦ u t) (-(N : ℤ)) =
        trigInterpCoeff N (fun t : ℝ ↦ u t) N := by
      rw [← trigInterpCoeff_add_mul_two_mul N u (-(N : ℤ)) 1]
      congr 1
      ring
    simp only [summand, hc, trigNode_def, AddCircle.fourier_coe_two_pi]
    congr 1
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    refine ⟨-(j : ℤ), ?_⟩
    have : (N : ℂ) ≠ 0 := NeZero.ne _
    push_cast
    field_simp
    ring
  calc
    trigInterpolant N u (trigNode N j) = ∑ k ∈ band N, summand k := by
      simp only [trigInterpolant_def, div_mul_eq_mul_div, band_def]
      -- `summand k / w` is the summand of the interpolant after `div_mul_eq_mul_div`.
      change ∑ k ∈ Icc (-(N : ℤ)) N, summand k / (if |k| = N then 2 else 1) = _
      rw [Icc_eq_cons_Ico (by omega), sum_cons, Ico_eq_cons_Ioo (by omega)]
      simp only [sum_cons, abs_neg, abs_of_nonneg (Int.natCast_nonneg N), ite_true, hend]
      rw [sum_congr rfl (fun k hk ↦ by rw [ite_eq_right (abs_lt.2 (mem_Ioo.1 hk)).ne, div_one])]
      ring
    _ = trigInterp N (fun t : ℝ ↦ u t) (π * j / N) := by
      simp only [trigInterp_def, bandTrigPoly_def, summand, trigNode_def,
        AddCircle.fourier_coe_two_pi]
    _ = u (trigNode N j) := trigInterp_apply_node (fun t : ℝ ↦ u t) hj

/-- Shifting the index by `2N` gives the same node. -/
private theorem trigNode_add_two_mul (N j : ℕ) : trigNode N (j + 2 * N) = trigNode N j := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [trigNode_def, trigNode_def, ← AddCircle.coe_add_period (2 * π) (π * j / N)]
  congr 1
  push_cast
  field_simp

/-- For a positive grid size, the trigonometric interpolant agrees with the input at every node
`πj/N`, `j : ℕ`. -/
@[simp]
theorem trigInterpolant_trigNode {N : ℕ} (u : AddCircle (2 * π) → ℂ) (hN : N ≠ 0) {j : ℕ} :
    trigInterpolant N u (trigNode N j) = u (trigNode N j) := by
  -- the node `j` is the node `j % 2N` of the first period
  have hnode (q r : ℕ) : trigNode N (r + 2 * N * q) = trigNode N r := by
    induction q with
    | zero => simp
    | succ q ih => rw [mul_add_one, ← add_assoc, trigNode_add_two_mul, ih]
  have h := trigInterpolant_trigNode_of_lt u (Nat.mod_lt j (by omega : 0 < 2 * N))
  rwa [← hnode (j / (2 * N)), Nat.mod_add_div] at h

local instance instFactTwoPiPosTrigInterpolation : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- For a positive grid size and a continuous input with summable Fourier coefficients, the
discrete coefficient at `k` is the sum of the continuous coefficients with frequencies congruent
to `k` modulo `2N`. -/
theorem hasSum_trigInterpCoeff (N : ℕ) [NeZero N] {u : AddCircle (2 * π) → ℂ}
    (hu : Continuous u) (hs : Summable (AddCircle.fourierCoeff u)) (k : ℤ) :
    HasSum (fun l : ℤ ↦ AddCircle.fourierCoeff u (k + l * (2 * N)))
      (trigInterpCoeff N (fun t : ℝ ↦ u t) k) := by
  have hlift (n : ℤ) :
      AddCircle.fourierCoeffOn Real.two_pi_pos (fun x : ℝ ↦ u (x : AddCircle (2 * π))) n =
        AddCircle.fourierCoeff u n := by
    simpa only [zero_add] using (fourierCoeff_eq_fourierCoeffOn 0 u n).symm
  rw [trigInterpCoeff_eq_sampleDFT]
  have h := (hasSum_sampleDFT_and_norm_sub_le (N := 2 * N)
    (fun x : ℝ ↦ u (x : AddCircle (2 * π)))
    (hu.comp (AddCircle.continuous_mk' _)).continuousOn
    (by simpa only [hlift] using summable_norm_iff.2 hs) k).1
  simpa only [hlift, Nat.cast_mul, Nat.cast_ofNat] using h

end TauCeti
