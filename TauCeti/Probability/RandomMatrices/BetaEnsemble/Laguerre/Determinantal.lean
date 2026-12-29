/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrices.BetaEnsemble.Laguerre.Basic
public import TauCeti.Probability.RandomMatrices.LaguerreUnitary.Kernel

/-!
# The Laguerre beta ensemble at `β = 2`

At `β = 2` the Laguerre beta ensemble with parameter `α > -1` has the weight
`∏ᵢ 1_{xᵢ > 0} xᵢ ^ α e^{-xᵢ} ∏_{i<j} (xᵢ - xⱼ)²`, which is the Laguerre unitary weight. Its
partition function is therefore the Laguerre–Selberg integral at `β = 2`,
`n! ∏_{k<n} k! Γ(k + α + 1)`, and the ensemble is the labelled finite determinantal ensemble of the
orthonormal Laguerre functions `φₖ`, `k < n`, with reference measure Lebesgue measure on
`(0, ∞)`. Its gap probabilities and count laws are thus finite determinants built from the
Laguerre kernel `TauCeti.Probability.laguerreKernel α n`.

## Main results

* `TauCeti.Probability.laguerreBetaPartition_two`: the partition function at `β = 2`.
* `TauCeti.Probability.laguerreBetaEnsemble_two_eq_determinantalEnsemble`: at `β = 2` the
  ensemble is the determinantal ensemble of the orthonormal Laguerre functions.

## References

* P. J. Forrester, *Log-Gases and Random Matrices*, Princeton University Press (2010),
  Chapters 3–5.
-/

public section

noncomputable section

open MeasureTheory Matrix Real Set
open scoped Nat

namespace TauCeti.Probability

variable {α : ℝ}

/-- On the positive orthant the Laguerre beta weight at `β = 2` is the Laguerre unitary weight
`∏ⱼ xⱼ ^ α e^{-xⱼ} det (V(x)) ²`. -/
private theorem laguerreBetaWeight_two_of_forall_pos {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) :
    laguerreBetaWeight 2 α n x = (∏ j, x j ^ α * rexp (-x j)) * det (vandermonde x) ^ 2 := by
  rw [laguerreBetaWeight_of_forall_pos hx, rpow_two, sq_abs]
  norm_num

/-- **The Laguerre–Selberg integral at `β = 2`**: for `α > -1` the partition function of the
Laguerre beta ensemble at `β = 2` is `n! ∏_{k<n} k! Γ(k + α + 1)`. -/
theorem laguerreBetaPartition_two (hα : -1 < α) (n : ℕ) :
    laguerreBetaPartition 2 α n = n ! * ∏ i : Fin n, ((i : ℕ)! * Gamma ((i : ℕ) + α + 1)) := by
  have hs : MeasurableSet (Set.univ.pi fun _ : Fin n ↦ Ioi (0 : ℝ)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
  rw [laguerreBetaPartition_def, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Set.univ.pi fun _ : Fin n ↦ Ioi (0 : ℝ)) fun x hx ↦ ?_,
    setIntegral_congr_fun hs fun x hx ↦ laguerreBetaWeight_two_of_forall_pos fun i ↦ hx i trivial,
    integral_laguerreWeight_mul_det_vandermonde_sq hα n]
  exact laguerreBetaWeight_of_exists_nonpos (by simpa [Set.mem_univ_pi] using hx)

/-- **The Laguerre beta ensemble at `β = 2` is determinantal**: for `α > -1` it is the labelled
determinantal ensemble of the orthonormal Laguerre functions `φₖ`, `k < n`, with reference measure
Lebesgue measure on `(0, ∞)`, the Laguerre unitary ensemble. -/
theorem laguerreBetaEnsemble_two_eq_determinantalEnsemble (hα : -1 < α) (n : ℕ) :
    laguerreBetaEnsemble 2 α n =
      determinantalEnsemble (volume.restrict (Ioi 0))
        (fun k : Fin n ↦ laguerreEnsembleFunction α k) := by
  have hs : MeasurableSet (Set.univ.pi fun _ : Fin n ↦ Ioi (0 : ℝ)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
  rw [determinantalEnsemble_laguerreEnsembleFunction hα n, ← withDensity_indicator hs,
    laguerreBetaEnsemble_def]
  refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Set.univ.pi fun _ : Fin n ↦ Ioi (0 : ℝ)
  · dsimp only
    rw [indicator_of_mem hx, laguerreBetaPDFReal_def, laguerreBetaPartition_two hα,
      laguerreBetaWeight_two_of_forall_pos fun i ↦ hx i trivial, div_eq_inv_mul]
  · dsimp only
    rw [indicator_of_notMem hx, laguerreBetaPDFReal_def, laguerreBetaWeight_of_exists_nonpos
      (by simpa [Set.mem_univ_pi] using hx), mul_zero, ENNReal.ofReal_zero]

end TauCeti.Probability
