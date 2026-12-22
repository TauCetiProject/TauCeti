/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.LinearAlgebra.Vandermonde
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Logarithms of Vandermonde determinants on separated blocks

When a small block of nodes is followed by a block whose magnitudes are close to positive
weights, each cross difference contributes approximately the logarithm of its weight.
`Real.abs_sum_sum_log_sub_sub_le` bounds the sum of the cross logarithms directly, with no
distinctness assumption. `Real.abs_log_det_vandermonde_append_sub_le` subtracts the internal log
Vandermonde determinants of both blocks, leaving only this cross term. This is the cross term in
estimating a Weyl dimension from the weights of successive theta lifts (cf. Levent Alpöge's
[`Formalism.MainNotions.StandardLattice.part_five_all_of_explicit`][alpoege]).

[alpoege]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/SharpRestriction/GlobalSchurBounds/TheoremThreeOfExplicitAndCompact.lean
-/

public section

open Finset Matrix

namespace Real

/-- For disjoint blocks of distinct nodes, concatenation adds the logarithms of all cross
magnitudes to the sum of the two log Vandermonde determinants. No ordering of the values
is required: the real logarithm is insensitive to the sign of a nonzero argument. -/
theorem log_det_vandermonde_append {n m : ℕ} {u : Fin n → ℝ} {v : Fin m → ℝ}
    (hu : Function.Injective u) (hv : Function.Injective v) (huv : ∀ i j, u i ≠ v j) :
    log (vandermonde (Fin.append u v)).det =
      log (vandermonde u).det + log (vandermonde v).det + ∑ i, ∑ j, log (v j - u i) := by
  have hdu := det_vandermonde_ne_zero_iff.mpr hu
  have hdv := det_vandermonde_ne_zero_iff.mpr hv
  have h (i : Fin n) (j : Fin m) : v j - u i ≠ 0 := sub_ne_zero.mpr (huv i j).symm
  have hp (i : Fin n) : ∏ j, (v j - u i) ≠ 0 := prod_ne_zero_iff.mpr fun j _ ↦ h i j
  rw [det_vandermonde_append,
    log_mul (mul_ne_zero hdu hdv) (prod_ne_zero_iff.mpr fun i _ ↦ hp i),
    log_mul hdu hdv, log_prod (fun i _ ↦ hp i)]
  congr 1
  exact sum_congr rfl fun i _ ↦ log_prod fun j _ ↦ h i j

/-- If every `|u i|` is at most `S`, every `|v j|` is within `E` of a weight `w j ≥ W`, and
`S + E < W`, then the sum of `log (v j - u i)` over all cross pairs is within
`n * m * ((S + E) / (W - (S + E)))` of `n * ∑ j, log (w j)`. Neither block needs distinct
entries, a sign, or an ordering. -/
theorem abs_sum_sum_log_sub_sub_le {n m : ℕ} {u : Fin n → ℝ} {v w : Fin m → ℝ} {S E W : ℝ}
    (hS : ∀ i, |u i| ≤ S) (hE : ∀ j, |(|v j|) - w j| ≤ E) (hW : ∀ j, W ≤ w j)
    (hsep : S + E < W) :
    |∑ i, ∑ j, log (v j - u i) - n * ∑ j, log (w j)| ≤
      (n : ℝ) * m * ((S + E) / (W - (S + E))) := by
  have hgap (i : Fin n) (j : Fin m) : |(|v j - u i|) - w j| ≤ S + E := calc
    _ = |(|v j - u i| - |v j|) + (|v j| - w j)| := by rw [sub_add_sub_cancel]
    _ ≤ |(|v j - u i|) - (|v j|)| + |(|v j|) - w j| := abs_add_le _ _
    _ ≤ S + E := by
      refine add_le_add ((abs_abs_sub_abs_le_abs_sub (v j - u i) (v j)).trans ?_) (hE j)
      simpa only [sub_sub_cancel_left, abs_neg] using hS i
  have hcross (i : Fin n) (j : Fin m) : W - (S + E) ≤ |v j - u i| := by
    linarith [(abs_le.mp (hgap i j)).1, hW j]
  have hlog (i : Fin n) (j : Fin m) :
      |log (v j - u i) - log (w j)| ≤ (S + E) / (W - (S + E)) := by
    have hnonneg : 0 ≤ S + E := (abs_nonneg _).trans (hgap i j)
    rw [← log_abs (v j - u i), le_div_iff₀ (sub_pos.mpr hsep), mul_comm]
    exact (mul_abs_log_sub_log_le (hcross i j) (by linarith [hW j])).trans (hgap i j)
  have hweight : (n : ℝ) * ∑ j, log (w j) = ∑ _i : Fin n, ∑ j, log (w j) := by simp
  rw [hweight]
  simp only [← sum_sub_distrib]
  calc
    _ ≤ ∑ i, |∑ j, (log (v j - u i) - log (w j))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin m, (S + E) / (W - (S + E)) :=
      sum_le_sum fun i _ ↦ (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ hlog i j)
    _ = _ := by simp [mul_assoc]

/-- If every `|u i|` is at most `S`, every `|v j|` is within `E` of a weight `w j ≥ W`, and
`S + E < W`, then for blocks of distinct nodes the log Vandermonde determinant of `Fin.append u v`,
minus the log Vandermonde determinants of `u` and of `v` and minus `n * ∑ j, log (w j)`, has
absolute value at most `n * m * ((S + E) / (W - (S + E)))`. -/
theorem abs_log_det_vandermonde_append_sub_le {n m : ℕ} {u : Fin n → ℝ} {v w : Fin m → ℝ}
    {S E W : ℝ} (hu : Function.Injective u) (hv : Function.Injective v)
    (hS : ∀ i, |u i| ≤ S) (hE : ∀ j, |(|v j|) - w j| ≤ E) (hW : ∀ j, W ≤ w j)
    (hsep : S + E < W) :
    |log (vandermonde (Fin.append u v)).det - log (vandermonde u).det -
      log (vandermonde v).det - n * ∑ j, log (w j)| ≤
      (n : ℝ) * m * ((S + E) / (W - (S + E))) := by
  have huv (i : Fin n) (j : Fin m) : u i ≠ v j := by
    intro heq
    have hu' := hS i
    rw [heq] at hu'
    linarith [(abs_le.mp (hE j)).1, hW j]
  rw [log_det_vandermonde_append hu hv huv, add_assoc, add_sub_cancel_left, add_sub_cancel_left]
  exact abs_sum_sum_log_sub_sub_le hS hE hW hsep

end Real
