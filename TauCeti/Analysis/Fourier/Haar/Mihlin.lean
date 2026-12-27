/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Reciprocal
public import TauCeti.Analysis.Fourier.Multiplier.Mihlin.WhitneyProfile
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The Mihlin bound of the reciprocal Haar cutoff on one Whitney shape

The Fourier transform of the even Haar correlation does not vanish on the reference band
`[1/2, 1]`, and its reciprocal and the derivative of the reciprocal are bounded by `π² / 4` and
`2π` there. Let `s` be a Whitney shape whose `i`-th coordinate is outer, so that every cube of
shape `s` at scale `2 ^ k` lies in `2 ^ k ≤ |ξ i| ≤ 2 ^ (k + 1)`. Reading the reciprocal at
`|ξ i| / 2 ^ (k + 1)` on each of these cubes gives a symbol with isotropic Mihlin bound
`π² / 4 + 2π < 9`.

On the cubes of shape `s` this symbol inverts the Fourier transform of the Haar convolution
dilated to their scale in the coordinate `i`. It is the factor which recovers sharp
frequency projections on the dilates of one Whitney cube from randomized Haar convolutions in a
single coordinate, in the proof of the isotropic Mihlin multiplier theorem.

## Main statements

* `TauCeti.mihlinBound_dyadicWhitneyProfile_inv_fourier_shiftCorrelation_haarStep`: the Mihlin
  bound `9`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Lemma 5.3.22 and the proof of Theorem 5.5.10.
-/

public noncomputable section

open Set
open scoped NNReal FourierTransform

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace ℂ X]

omit [Fintype ι] [DecidableEq ι] in
/-- If the `i`-th coordinate of the shape `s` is outer, the rescaled coordinate `t` on the cubes
of shape `s` has `|t| / 2` in the reference band `[1/2, 1]`. -/
private theorem abs_div_two_mem_Icc_of_mem_Ico {s : ι → Fin 4} {i : ι} (hi : s i = 0 ∨ s i = 3)
    {t : ℝ} (ht : t ∈ Ico ((s i : ℝ) - 2) ((s i : ℝ) - 1)) : |t| / 2 ∈ Icc (1 / 2 : ℝ) 1 := by
  rcases hi with h | h <;> rw [h] at ht <;> norm_num at ht
  · rw [abs_of_neg (by linarith)]
    constructor <;> linarith
  · rw [abs_of_pos (by linarith)]
    constructor <;> linarith

omit [Fintype ι] [DecidableEq ι] in
/-- If the `i`-th coordinate of the shape `s` is outer, the rescaled coordinate `t` on the open
cubes of shape `s` is nonzero and has `|t| / 2` in the open reference band `(1/2, 1)`. -/
private theorem abs_div_two_mem_Ioo_of_mem_Ioo {s : ι → Fin 4} {i : ι} (hi : s i = 0 ∨ s i = 3)
    {t : ℝ} (ht : t ∈ Ioo ((s i : ℝ) - 2) ((s i : ℝ) - 1)) :
    |t| / 2 ∈ Ioo (1 / 2 : ℝ) 1 ∧ t ≠ 0 := by
  rcases hi with h | h <;> rw [h] at ht <;> norm_num at ht
  · rw [abs_of_neg (by linarith)]
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · rw [abs_of_pos (by linarith)]
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

omit [Fintype ι] [DecidableEq ι] in
/-- On a Whitney cube separated from zero in coordinate `i`, the reciprocal Haar profile
cancels the Fourier factor of the Haar convolution at the corresponding coordinate scale.
This identity includes the faces of the half-open cube and both signs of the coordinate. -/
@[simp]
theorem dyadicWhitneyProfile_inv_fourier_shiftCorrelation_haarStep_mul [Finite ι]
    {s : ι → Fin 4} {i : ι} (hi : s i = 0 ∨ s i = 3) {k : ℤ}
    {ξ : EuclideanSpace ℝ ι}
    (hξ : WithLp.ofLp ξ ∈ dyadicCube k (dyadicWhitneyPosition s)) :
    dyadicWhitneyProfile s i (fun t ↦
      (𝓕 (fun y ↦ ((shiftCorrelation (E := ℝ) haarStep y : ℝ) : ℂ)) (|t| / 2))⁻¹) ξ *
        𝓕 (fun y ↦ ((shiftCorrelation (E := ℝ) haarStep y : ℝ) : ℂ)) (ξ i / 2 ^ k / 2) = 1 := by
  classical
  let := Fintype.ofFinite ι
  have hs : s ∈ dyadicWhitneyShapes := mem_dyadicWhitneyShapes.mpr ⟨i, hi⟩
  have hband := abs_div_two_mem_Icc_of_mem_Ico hi
    (div_mem_Ico_of_mem_dyadicCube_whitneyPosition hξ)
  have hne : 𝓕 (fun y ↦ ((shiftCorrelation (E := ℝ) haarStep y : ℝ) : ℂ))
      (|ξ i / 2 ^ k| / 2) ≠ 0 :=
    norm_pos_iff.mp ((by positivity : 0 < 4 / Real.pi ^ 2).trans_le
      (le_norm_fourier_shiftCorrelation_haarStep hband))
  have habs : |ξ i / 2 ^ k| / 2 = |ξ i / 2 ^ k / 2| := by
    simp only [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [habs, fourier_shiftCorrelation_haarStep_abs] at hne
  rw [dyadicWhitneyProfile_of_mem hs hξ, habs, fourier_shiftCorrelation_haarStep_abs,
    inv_mul_cancel₀ hne]

/-- **The reciprocal Haar cutoff on one Whitney shape has Mihlin bound nine.** Let the `i`-th
coordinate of the Whitney shape `s` be outer (`s i = 0` or `s i = 3`). The symbol equal, on the
Whitney cube of shape `s` at scale `2 ^ k`, to the reciprocal of the Fourier transform of the even
Haar correlation at `|ξ i| / 2 ^ (k + 1)`, and to zero elsewhere, times the identity of a complex
normed space, has isotropic Mihlin bound `9` at every exponent `1 ≤ p`. -/
theorem mihlinBound_dyadicWhitneyProfile_inv_fourier_shiftCorrelation_haarStep {p : ℝ}
    (hp : 1 ≤ p) {s : ι → Fin 4} {i : ι} (hi : s i = 0 ∨ s i = 3) :
    MihlinBound p (fun ξ ↦ dyadicWhitneyProfile s i (fun t ↦
      (𝓕 (fun y ↦ ((shiftCorrelation (E := ℝ) haarStep y : ℝ) : ℂ)) (|t| / 2))⁻¹) ξ •
        ContinuousLinearMap.id ℂ X) 9 := by
  set ρ : ℝ → ℂ := fun ξ ↦ (𝓕 (fun y ↦ ((shiftCorrelation (E := ℝ) haarStep y : ℝ) : ℂ)) ξ)⁻¹
    with hρ
  have hd (t : ℝ) (ht : t ∈ Ioo ((s i : ℝ) - 2) ((s i : ℝ) - 1)) :
      HasDerivAt (fun t ↦ ρ (|t| / 2)) (((SignType.sign t : ℝ) / 2) • deriv ρ (|t| / 2)) t := by
    have hρd : HasDerivAt ρ (deriv ρ (|t| / 2)) (|t| / 2) :=
      (differentiableAt_inv_fourier_shiftCorrelation_haarStep
        (Ioo_subset_Icc_self (abs_div_two_mem_Ioo_of_mem_Ioo hi ht).1)).hasDerivAt
    exact hρd.scomp t ((hasDerivAt_abs (abs_div_two_mem_Ioo_of_mem_Ioo hi ht).2).div_const 2)
  have hgm : Measurable fun t ↦ ρ (|t| / 2) := by
    simp_rw [hρ, inv_fourier_shiftCorrelation_haarStep]
    fun_prop
  have hg : ContDiffOn ℝ 1 (fun t ↦ ρ (|t| / 2)) (Ioo ((s i : ℝ) - 2) ((s i : ℝ) - 1)) :=
    fun t ht ↦ ((contDiffAt_inv_fourier_shiftCorrelation_haarStep
      (Ioo_subset_Icc_self (abs_div_two_mem_Ioo_of_mem_Ioo hi ht).1)).comp t
        ((contDiffAt_abs (abs_div_two_mem_Ioo_of_mem_Ioo hi ht).2).div_const 2)).contDiffWithinAt
  have hK (t : ℝ) (ht : t ∈ Ioo ((s i : ℝ) - 2) ((s i : ℝ) - 1)) :
      ‖deriv (fun t ↦ ρ (|t| / 2)) t‖ ≤ Real.pi.toNNReal := by
    have hsign : ‖(SignType.sign t : ℝ) / 2‖ = 1 / 2 := by
      rcases (abs_div_two_mem_Ioo_of_mem_Ioo hi ht).2.lt_or_gt with h | h <;> simp [h]
    rw [(hd t ht).deriv, norm_smul, hsign, Real.coe_toNNReal _ Real.pi_pos.le]
    linarith [norm_deriv_inv_fourier_shiftCorrelation_haarStep_le
      (Ioo_subset_Icc_self (abs_div_two_mem_Ioo_of_mem_Ioo hi ht).1)]
  refine (mihlinBound_dyadicWhitneyProfile_smul_id hp (mem_dyadicWhitneyShapes.mpr ⟨i, hi⟩) hgm
    hg (M := (Real.pi ^ 2 / 4).toNNReal) (fun t ht ↦
      (norm_inv_fourier_shiftCorrelation_haarStep_le
        (abs_div_two_mem_Icc_of_mem_Ico hi ht)).trans_eq
          (Real.coe_toNNReal _ (by positivity)).symm) hK).mono ?_
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ Real.pi_pos.le]
  nlinarith [Real.pi_gt_three, Real.pi_lt_d2]

end TauCeti
