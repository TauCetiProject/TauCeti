/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BandTrig.Interpolation
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Monomial

/-!
# Trigonometric interpolation on an even grid

The trigonometric interpolant on the `2N` equispaced nodes of the circle uses the frequencies
`-N, …, N`. The two endpoint frequencies agree on the grid, so each receives half the discrete
Fourier coefficient of their common residue modulo `2N`. The interpolant is continuous and
agrees with the sampled function at each node for positive `N`. Its continuous Fourier
coefficients are the weighted discrete coefficients on the band and vanish outside it.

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

/-- The discrete Fourier coefficient at `k`, normalized by `2N`, from the samples of `u` at
the `2N` equispaced nodes on the circle. The empty grid gives coefficient zero. -/
def discreteCoeff (N : ℕ) (u : AddCircle (2 * π) → ℂ) (k : ℤ) : ℂ :=
  trigInterpCoeff N (fun x : ℝ ↦ u x) k

/-- The discrete coefficient vanishes on the empty grid. -/
@[simp]
theorem discreteCoeff_zero_left (u : AddCircle (2 * π) → ℂ) (k : ℤ) : discreteCoeff 0 u k = 0 :=
  trigInterpCoeff_zero_left (fun x : ℝ ↦ u x) k

/-- For `N > 0`, the discrete coefficient is `sampleDFT` of the periodic lift to `ℝ` on the
grid of size `2N`. -/
theorem discreteCoeff_eq_sampleDFT (N : ℕ) [NeZero N] (u : AddCircle (2 * π) → ℂ) (k : ℤ) :
    discreteCoeff N u k = sampleDFT (2 * N) (fun x : ℝ ↦ u (x : AddCircle (2 * π))) k :=
  trigInterpCoeff_eq_sampleDFT (fun x : ℝ ↦ u x) k

/-- The discrete coefficient as a normalized sum of samples against the negative Fourier mode. -/
theorem discreteCoeff_def (N : ℕ) (u : AddCircle (2 * π) → ℂ) (k : ℤ) :
    discreteCoeff N u k = (2 * N : ℂ)⁻¹ *
      ∑ j ∈ range (2 * N), u (trigNode N j) * AddCircle.fourier (-k) (trigNode N j) := by
  simp only [discreteCoeff, trigInterpCoeff_def, trigNode_def, AddCircle.fourier_coe_two_pi,
    Nat.cast_mul, Nat.cast_ofNat, Int.cast_neg, neg_mul]
  push_cast
  rfl

/-- The degree-`N` trigonometric interpolant of the samples of `u` on the `2N` equispaced nodes.
The frequencies `-N` and `N` each carry half their discrete coefficient. -/
def trigInterpolant (N : ℕ) (u : AddCircle (2 * π) → ℂ) (x : AddCircle (2 * π)) : ℂ :=
  ∑ k ∈ Icc (-(N : ℤ)) N,
    (discreteCoeff N u k / (if |k| = N then 2 else 1)) * AddCircle.fourier k x

/-- The interpolant as a Fourier sum over the symmetric band, with the endpoint weights. -/
theorem trigInterpolant_def (N : ℕ) (u : AddCircle (2 * π) → ℂ) (x : AddCircle (2 * π)) :
    trigInterpolant N u x = ∑ k ∈ Icc (-(N : ℤ)) N,
      (discreteCoeff N u k / (if |k| = N then 2 else 1)) * AddCircle.fourier k x := (rfl)

private theorem trigInterpolant_eq_sum_fourier_smul (N : ℕ) (u : AddCircle (2 * π) → ℂ) :
    trigInterpolant N u = fun x ↦ ∑ k ∈ Icc (-(N : ℤ)) N,
      AddCircle.fourier k x • (discreteCoeff N u k / (if |k| = N then 2 else 1)) := by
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
theorem fourierCoeff_trigInterpolant (N : ℕ) (u : AddCircle (2 * π) → ℂ) (k : ℤ) :
    @AddCircle.fourierCoeff (2 * π) ⟨Real.two_pi_pos⟩ ℂ _ _ (trigInterpolant N u) k =
      if |k| ≤ N then discreteCoeff N u k / (if |k| = N then 2 else 1) else 0 := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  rw [trigInterpolant_eq_sum_fourier_smul, fourierCoeff_sum_fourier_smul]
  simp only [Set.indicator_apply, mem_coe, mem_Icc, abs_le]

/-- The trigonometric interpolant agrees with the input at every node `j < 2N`. -/
@[simp]
theorem trigInterpolant_trigNode {N : ℕ} (u : AddCircle (2 * π) → ℂ) {j : ℕ}
    (hj : j < 2 * N) : trigInterpolant N u (trigNode N j) = u (trigNode N j) := by
  have : NeZero N := ⟨by omega⟩
  let summand (k : ℤ) := discreteCoeff N u k * AddCircle.fourier k (trigNode N j)
  have hend : summand (-(N : ℤ)) = summand N := by
    have hc : discreteCoeff N u (-(N : ℤ)) = discreteCoeff N u N := by
      simp only [discreteCoeff_eq_sampleDFT, sampleDFT_def, Int.cast_neg, Int.cast_natCast,
        (ZMod.neg_eq_self_iff (N : ZMod (2 * N))).2
          (.inr (by rw [ZMod.val_natCast_of_lt (by omega)]))]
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
      change ∑ k ∈ Icc (-(N : ℤ)) N, summand k / (if |k| = N then 2 else 1) = _
      rw [Icc_eq_cons_Ico (by omega), sum_cons, Ico_eq_cons_Ioo (by omega)]
      simp only [sum_cons, abs_neg, abs_of_nonneg (Int.natCast_nonneg N), ite_true, hend]
      rw [sum_congr rfl (fun k hk ↦ by rw [ite_eq_right (abs_lt.2 (mem_Ioo.1 hk)).ne, div_one])]
      ring
    _ = trigInterp N (fun x : ℝ ↦ u x) (π * j / N) := by
      simp only [trigInterp_def, bandTrigPoly_def, summand, discreteCoeff, trigNode_def,
        AddCircle.fourier_coe_two_pi]
    _ = u (trigNode N j) := trigInterp_apply_node (fun x : ℝ ↦ u x) hj

end TauCeti
