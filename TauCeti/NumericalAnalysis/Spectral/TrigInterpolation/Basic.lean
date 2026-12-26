/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Aliasing
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Fourier.ZMod
import TauCeti.Data.ZMod.FinEquiv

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

The interpolant `TauCeti.trigInterp` of
`TauCeti.NumericalAnalysis.Spectral.TrigInterpolation.Band` uses instead the half-open band
`-N ≤ k < N` on `ℝ`, with no halved endpoint. The two agree at the nodes but in general not
elsewhere.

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

private theorem trigNode_eq_coe_two_pi_mul_div (N j : ℕ) :
    trigNode N j = ((2 * π * j / ((2 * N : ℕ) : ℝ) : ℝ) : AddCircle (2 * π)) := by
  rw [trigNode_def]
  congr 1
  simp only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc, mul_div_mul_left _ _ (two_ne_zero' ℝ)]

private theorem fourier_trigNode_val (N : ℕ) [NeZero N] (j : ZMod (2 * N)) (k : ℤ) :
    AddCircle.fourier k (trigNode N j.val) = ZMod.stdAddChar (j * (k : ZMod (2 * N))) := by
  rw [trigNode_eq_coe_two_pi_mul_div]
  exact ZMod.fourier_mul_val_div_eq_stdAddChar (ne_of_gt Real.two_pi_pos) j k

/-- The discrete Fourier coefficient at `k`, normalized by `2N`, from the samples of `u` at
the `2N` equispaced nodes on the circle. The empty grid gives coefficient zero. -/
def discreteCoeff (N : ℕ) (u : AddCircle (2 * π) → ℂ) (k : ℤ) : ℂ :=
  if h : N = 0 then 0 else
    letI : NeZero N := ⟨h⟩
    sampleDFT (2 * N) (fun x : ℝ ↦ u (x : AddCircle (2 * π))) k

/-- The discrete coefficient vanishes on the empty grid. -/
@[simp]
theorem discreteCoeff_zero_left (u : AddCircle (2 * π) → ℂ) (k : ℤ) : discreteCoeff 0 u k = 0 := by
  simp [discreteCoeff]

/-- For `N > 0`, the discrete coefficient is `sampleDFT` of the periodic lift to `ℝ` on the
grid of size `2N`. -/
theorem discreteCoeff_eq_sampleDFT (N : ℕ) [NeZero N] (u : AddCircle (2 * π) → ℂ) (k : ℤ) :
    discreteCoeff N u k = sampleDFT (2 * N) (fun x : ℝ ↦ u (x : AddCircle (2 * π))) k := by
  simp only [discreteCoeff, dite_eq_right (NeZero.ne N)]

private theorem discreteCoeff_eq_dft (N : ℕ) [NeZero N] (u : AddCircle (2 * π) → ℂ) (k : ℤ) :
    discreteCoeff N u k = ((2 * N : ℕ) : ℂ)⁻¹ *
      ZMod.dft (fun j : ZMod (2 * N) ↦ u (trigNode N j.val)) (k : ZMod (2 * N)) := by
  simp only [discreteCoeff_eq_sampleDFT, sampleDFT_def, trigNode_eq_coe_two_pi_mul_div]

/-- The discrete coefficient as a normalized sum of samples against the negative Fourier mode. -/
theorem discreteCoeff_def (N : ℕ) (u : AddCircle (2 * π) → ℂ) (k : ℤ) :
    discreteCoeff N u k = (2 * N : ℂ)⁻¹ *
      ∑ j ∈ range (2 * N), u (trigNode N j) * AddCircle.fourier (-k) (trigNode N j) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have : NeZero N := ⟨hN.ne'⟩
  rw [discreteCoeff_eq_dft, ZMod.dft_apply, ← ZMod.sum_val_eq_sum_range
    (fun j ↦ u (trigNode N j) * AddCircle.fourier (-k) (trigNode N j))]
  simp only [Nat.cast_mul, Nat.cast_ofNat, fourier_trigNode_val, Int.cast_neg, mul_neg, smul_eq_mul]
  congr 1
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- The discrete coefficients are periodic in the frequency with period `2N`. -/
@[simp]
theorem discreteCoeff_add_mul_two_mul (N : ℕ) (u : AddCircle (2 * π) → ℂ) (k l : ℤ) :
    discreteCoeff N u (k + l * (2 * N)) = discreteCoeff N u k := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have : NeZero N := ⟨hN.ne'⟩
  simpa only [discreteCoeff_eq_sampleDFT, Nat.cast_mul, Nat.cast_ofNat] using
    sampleDFT_add_mul_natCast (2 * N) (fun x : ℝ ↦ u (x : AddCircle (2 * π))) k l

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
@[simp]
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
  let samples : ZMod (2 * N) → ℂ := fun z ↦ u (trigNode N z.val)
  let summand (k : ZMod (2 * N)) :=
    ((2 * N : ℕ) : ℂ)⁻¹ * ZMod.dft samples k * ZMod.stdAddChar ((j : ZMod (2 * N)) * k)
  have hval := ZMod.val_natCast_of_lt hj
  calc
    trigInterpolant N u (trigNode N j) =
        ∑ k ∈ Icc (-(N : ℤ)) N, summand (k : ZMod (2 * N)) / (if |k| = N then 2 else 1) := by
      conv_lhs => rw [← hval]
      simp only [trigInterpolant_def, discreteCoeff_eq_dft, fourier_trigNode_val,
        div_mul_eq_mul_div, summand, samples]
    _ = ∑ k ∈ Ico (-(N : ℤ)) N, summand (k : ZMod (2 * N)) := by
      -- The two endpoint frequencies are the same residue modulo `2N`.
      rw [Icc_eq_cons_Ico (by omega), sum_cons, Ico_eq_cons_Ioo (by omega)]
      simp only [sum_cons, abs_neg, abs_of_nonneg (Int.natCast_nonneg N), ite_true, Int.cast_neg,
        Int.cast_natCast, (ZMod.neg_eq_self_iff (N : ZMod (2 * N))).2
          (.inr (by rw [ZMod.val_natCast_of_lt (by omega)]))]
      rw [sum_congr rfl (fun k hk ↦ by rw [ite_eq_right (abs_lt.2 (mem_Ioo.1 hk)).ne, div_one])]
      ring
    _ = u (trigNode N j) := by
      have htop : -(N : ℤ) + ↑(2 * N) = (N : ℤ) := by omega
      have h := ZMod.sum_Ico_inv_smul_stdAddChar_smul_dft samples (-(N : ℤ)) (j : ZMod (2 * N))
      rw [htop] at h
      conv_rhs => rw [← hval]
      refine (sum_congr rfl fun k _ ↦ ?_).trans h
      rw [smul_eq_mul, smul_eq_mul, mul_comm (ZMod.stdAddChar _), ← mul_assoc]

local instance instFactTwoPiPosTrigInterpolation : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- For a positive grid size and a continuous input with summable Fourier coefficients, the
discrete coefficient at `k` is the sum of the continuous coefficients with frequencies congruent
to `k` modulo `2N`. -/
theorem hasSum_discreteCoeff (N : ℕ) [NeZero N] {u : AddCircle (2 * π) → ℂ}
    (hu : Continuous u) (hs : Summable (AddCircle.fourierCoeff u)) (k : ℤ) :
    HasSum (fun l : ℤ ↦ AddCircle.fourierCoeff u (k + l * (2 * N))) (discreteCoeff N u k) := by
  have hlift (n : ℤ) :
      AddCircle.fourierCoeffOn Real.two_pi_pos (fun x : ℝ ↦ u (x : AddCircle (2 * π))) n =
        AddCircle.fourierCoeff u n := by
    simpa only [zero_add] using (fourierCoeff_eq_fourierCoeffOn 0 u n).symm
  rw [discreteCoeff_eq_sampleDFT]
  have h := (hasSum_sampleDFT_and_norm_sub_le (N := 2 * N)
    (fun x : ℝ ↦ u (x : AddCircle (2 * π)))
    (hu.comp (AddCircle.continuous_mk' _)).continuousOn
    (by simpa only [hlift] using summable_norm_iff.2 hs) k).1
  simpa only [hlift, Nat.cast_mul, Nat.cast_ofNat] using h

end TauCeti
