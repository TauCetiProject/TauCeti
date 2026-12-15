/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Topology.Algebra.Order.Field
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum

/-!

# Total lattice gap over the 1D Z₂ transfer matrix

The 1D Z₂ (Ising) transfer matrix `z2Transfer β`, its two eigenpairs, and the string
tension as the log-ratio of the two transfer-matrix eigenvalues (the inverse correlation
length), with the closed form `-log (tanh β)`; plus the total gap as the minimum of the
tension against the path-graph spectral factor.

## Main results

* `TauCeti.TightBinding.z2Transfer`: the 1D Z₂ transfer matrix.
* `TauCeti.TightBinding.z2Transfer_mulVec_one_one`,
  `TauCeti.TightBinding.z2Transfer_mulVec_one_neg`: its two eigenpairs.
* `TauCeti.TightBinding.stringTension`: log-ratio of the two eigenvalues.
* `TauCeti.TightBinding.stringTension_eq_neg_log_tanh`: the closed form.
* `TauCeti.TightBinding.latticeTotalGap`,
  `TauCeti.TightBinding.latticeTotalGap_pos`: total gap and its positivity.
-/

@[expose] public section

namespace TauCeti.TightBinding

open Real SimpleGraph Matrix

/-! ## The 1D Z₂ transfer matrix and its eigenpairs -/

/-- The 1D Z₂ (Ising) transfer matrix at inverse temperature `β`. -/
noncomputable def z2Transfer (β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.exp β, Real.exp (-β); Real.exp (-β), Real.exp β]

/-- The top eigenvalue `e^β + e^-β` of the transfer matrix. -/
noncomputable def gapPlus (β : ℝ) : ℝ := Real.exp β + Real.exp (-β)

/-- The second eigenvalue `e^β - e^-β` of the transfer matrix. -/
noncomputable def gapMinus (β : ℝ) : ℝ := Real.exp β - Real.exp (-β)

/-- The `+` eigenpair: `T *ᵥ ![1, 1] = gapPlus • ![1, 1]`. -/
lemma z2Transfer_mulVec_one_one (β : ℝ) :
    z2Transfer β *ᵥ ![1, 1] = gapPlus β • ![1, 1] := by
  have h0 : (z2Transfer β *ᵥ ![1, 1]) 0 = (gapPlus β • ![1, 1]) 0 := by
    simp only [z2Transfer, gapPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.smul_apply, smul_eq_mul, mul_one]
  have h1 : (z2Transfer β *ᵥ ![1, 1]) 1 = (gapPlus β • ![1, 1]) 1 := by
    simp only [z2Transfer, gapPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.smul_apply, smul_eq_mul, mul_one]
    ring
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- The `-` eigenpair: `T *ᵥ ![1, -1] = gapMinus • ![1, -1]`. -/
lemma z2Transfer_mulVec_one_neg (β : ℝ) :
    z2Transfer β *ᵥ ![1, -1] = gapMinus β • ![1, -1] := by
  have h0 : (z2Transfer β *ᵥ ![1, -1]) 0 = (gapMinus β • ![1, -1]) 0 := by
    simp only [z2Transfer, gapMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.smul_apply, smul_eq_mul]
    ring
  have h1 : (z2Transfer β *ᵥ ![1, -1]) 1 = (gapMinus β • ![1, -1]) 1 := by
    simp only [z2Transfer, gapMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.smul_apply, smul_eq_mul]
    ring
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Both eigenvalues are ordered `0 < gapMinus β < gapPlus β` for `β > 0`. -/
lemma gapMinus_pos {β : ℝ} (hβ : 0 < β) : 0 < gapMinus β := by
  unfold gapMinus
  have h : Real.exp (-β) < Real.exp β := Real.exp_lt_exp.mpr (by linarith)
  linarith

lemma gapPlus_pos (β : ℝ) : 0 < gapPlus β := by
  unfold gapPlus
  positivity

lemma gapMinus_lt_gapPlus (β : ℝ) : gapMinus β < gapPlus β := by
  unfold gapPlus gapMinus
  have hpos : 0 < Real.exp (-β) := Real.exp_pos _
  linarith

/-! ## String tension as the eigenvalue log-ratio -/

/-- The string tension: log-ratio of the two transfer-matrix eigenvalues, i.e. the inverse
correlation length of the 1D Z₂ chain. -/
noncomputable def stringTension (β : ℝ) : ℝ := log (gapPlus β / gapMinus β)

/-- `stringTension β > 0` for `β > 0`, since the eigenvalue ratio exceeds `1`. -/
lemma stringTension_pos {β : ℝ} (hβ : 0 < β) : 0 < stringTension β := by
  have hminus : 0 < gapMinus β := gapMinus_pos hβ
  have hlt : gapMinus β < gapPlus β := gapMinus_lt_gapPlus β
  unfold stringTension
  exact Real.log_pos ((one_lt_div hminus).mpr hlt)

/-- Closed form: the eigenvalue ratio is `(tanh β)⁻¹`. -/
lemma gapRatio_eq_inv_tanh {β : ℝ} (hβ : 0 < β) :
    gapPlus β / gapMinus β = (tanh β)⁻¹ := by
  have hsinh : 0 < sinh β := sinh_pos_iff.mpr hβ
  have hcosh : 0 < cosh β := cosh_pos β
  have he : Real.exp β + Real.exp (-β) = 2 * cosh β := by rw [Real.cosh_eq]; ring
  have ho : Real.exp β - Real.exp (-β) = 2 * sinh β := by rw [Real.sinh_eq]; ring
  unfold gapPlus gapMinus
  rw [he, ho, tanh_eq_sinh_div_cosh]
  field_simp [hsinh.ne', hcosh.ne']

/-- The string tension equals `-log (tanh β)` for `β > 0`. -/
lemma stringTension_eq_neg_log_tanh {β : ℝ} (hβ : 0 < β) :
    stringTension β = -log (tanh β) := by
  unfold stringTension
  rw [gapRatio_eq_inv_tanh hβ, log_inv]

/-! ## Total gap against the path-graph spectrum -/

/-- Combined minimum of the path-graph spectral factor `(pathGraph N).largestEigenvalue / 2`
and `stringTension β`. -/
noncomputable def latticeTotalGap (N : ℕ) [Nonempty (Fin N)] (β : ℝ) : ℝ :=
  min ((pathGraph N).largestEigenvalue / 2) (stringTension β)

/-- Positivity of `latticeTotalGap N β` for `2 ≤ N` and `0 < β`. -/
lemma latticeTotalGap_pos {N : ℕ} [Nonempty (Fin N)] (hN : 2 ≤ N) {β : ℝ} (hβ : 0 < β) :
    0 < latticeTotalGap N β := by
  unfold latticeTotalGap
  rw [lt_min_iff]
  refine ⟨?_, stringTension_pos hβ⟩
  rw [largestEigenvalue_pathGraph]
  have hden : (3 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hlt : π / ((N : ℝ) + 1) < π / 2 :=
    div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
  have hpos : 0 < π / ((N : ℝ) + 1) := div_pos Real.pi_pos (by linarith)
  have hneg : -(π / 2) < π / ((N : ℝ) + 1) := by linarith [Real.pi_pos, hpos]
  have hcos : 0 < cos (π / ((N : ℝ) + 1)) := cos_pos_of_mem_Ioo ⟨hneg, hlt⟩
  linarith

end TauCeti.TightBinding
