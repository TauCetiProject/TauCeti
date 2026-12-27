/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.Pi
public import TauCeti.Algebra.BigOperators.Fin
public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.MeasureTheory.Function.Lp.Operator.SchurMultiplier.HormanderMikhlin.Basic
import TauCeti.Analysis.Calculus.ContDiff.OffDiagonal
import TauCeti.Analysis.Calculus.CoordinateDeriv.MultiIndex

/-!
# The Hörmander–Mikhlin–Schur norm through partial derivatives

On `ℝⁿ` the Hörmander–Mikhlin–Schur norm of a symbol is often written with the partial derivatives
`∂^γ`, `γ` a multi-index, in place of the Fréchet derivatives of `TauCeti.hmsNorm`:

`∑_{|γ| ≤ σ} ess sup |x - y| ^ |γ| (|∂_x^γ M (x, y)| + |∂_y^γ M (x, y)|)`, `σ = ⌊n / 2⌋ + 1`

(`TauCeti.hmsMultiIndexNorm`). For symbols of class `C^σ` off the diagonal the two are equivalent,
with constants that depend only on `n`: the multi-index form is at most
`#{γ : |γ| ≤ σ}` times the norm (`TauCeti.hmsMultiIndexNorm_le_mul_hmsNorm`), because `∂^γ` is the
Fréchet derivative evaluated on standard basis vectors, and the norm is at most `n ^ σ` times the
multi-index form (`TauCeti.hmsNorm_le_mul_hmsMultiIndexNorm`), because the operator norm of a
`k`-linear form on `ℝⁿ` is at most the sum of its `n ^ k` coefficients.

The partial derivative `∂^γ f` is `TauCeti.coordinateDeriv` along the word
`TauCeti.multiIndexWord γ`, which lists the index `i` exactly `γ i` times.

## References

* J. M. Conde-Alonso, A. M. González-Pérez, J. Parcet and E. Tablate, *Schur multipliers in
  Schatten–von Neumann classes*, Ann. of Math. (2) **198** (2023), 1229–1260, Theorem A.
-/

public section

noncomputable section

open MeasureTheory Module Set Filter
open scoped ENNReal Finset

namespace TauCeti

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The integrand of order `k` for the partial derivatives along a word `w` of indices:
`|x - y| ^ k (|∂_x^w M (x, y)| + |∂_y^w M (x, y)|)`. -/
private def wordTerm (k : ℕ) (w : List (Fin n)) (M : CoordinateSpace n × CoordinateSpace n → F)
    (q : CoordinateSpace n × CoordinateSpace n) : ℝ≥0∞ :=
  ‖q.1 - q.2‖ₑ ^ k * (‖coordinateDeriv w (fun x ↦ M (x, q.2)) q.1‖ₑ +
    ‖coordinateDeriv w (fun y ↦ M (q.1, y)) q.2‖ₑ)

/-- The **multi-index form of the Hörmander–Mikhlin–Schur norm** of a symbol `M` on `ℝⁿ × ℝⁿ`:
`∑_{|γ| ≤ σ} ess sup |x - y| ^ |γ| (|∂_x^γ M (x, y)| + |∂_y^γ M (x, y)|) ∈ [0, ∞]`, with
`σ = ⌊n / 2⌋ + 1`. The sum is over the multi-indices `γ : Fin n → ℕ`, grouped by their order. -/
def hmsMultiIndexNorm (M : CoordinateSpace n × CoordinateSpace n → F) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (n / 2 + 2), ∑ γ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k,
    essSup (fun q : CoordinateSpace n × CoordinateSpace n ↦ ‖q.1 - q.2‖ₑ ^ k *
      (‖coordinateDeriv (List.ofFn (multiIndexWord γ)) (fun x ↦ M (x, q.2)) q.1‖ₑ +
        ‖coordinateDeriv (List.ofFn (multiIndexWord γ)) (fun y ↦ M (q.1, y)) q.2‖ₑ))
      ((volume : Measure (CoordinateSpace n)).prod volume)

theorem hmsMultiIndexNorm_def (M : CoordinateSpace n × CoordinateSpace n → F) :
    hmsMultiIndexNorm M = ∑ k ∈ Finset.range (n / 2 + 2),
      ∑ γ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k,
        essSup (fun q : CoordinateSpace n × CoordinateSpace n ↦ ‖q.1 - q.2‖ₑ ^ k *
          (‖coordinateDeriv (List.ofFn (multiIndexWord γ)) (fun x ↦ M (x, q.2)) q.1‖ₑ +
            ‖coordinateDeriv (List.ofFn (multiIndexWord γ)) (fun y ↦ M (q.1, y)) q.2‖ₑ))
          ((volume : Measure (CoordinateSpace n)).prod volume) :=
  (rfl)

private theorem hmsMultiIndexNorm_eq (M : CoordinateSpace n × CoordinateSpace n → F) :
    hmsMultiIndexNorm M = ∑ k ∈ Finset.range (n / 2 + 2),
      ∑ γ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k,
        essSup (wordTerm k (List.ofFn (multiIndexWord γ)) M)
          ((volume : Measure (CoordinateSpace n)).prod volume) :=
  (rfl)

/-! ### The comparison -/

/-- **The multi-index form is controlled by the Hörmander–Mikhlin–Schur norm**: it is at most
`#{γ : |γ| ≤ σ}` times the norm, `σ = ⌊n / 2⌋ + 1`, for symbols of class `C^σ` off the
diagonal. -/
theorem hmsMultiIndexNorm_le_mul_hmsNorm
    {M : CoordinateSpace n × CoordinateSpace n → F}
    (hM : ContDiffOn ℝ (n / 2 + 1 : ℕ) M {q | q.1 ≠ q.2}) :
    hmsMultiIndexNorm M ≤ (∑ k ∈ Finset.range (n / 2 + 2),
      #(Finset.piAntidiag (Finset.univ : Finset (Fin n)) k) : ℕ) * hmsNorm M := by
  rw [hmsMultiIndexNorm_eq, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun γ hγ ↦ ?_
  have hkn : k ≤ finrank ℝ (CoordinateSpace n) / 2 + 1 := by
    rw [finrank_euclideanSpace_fin]
    exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  refine le_trans (essSup_mono_ae ?_) (essSup_iteratedFDeriv_le_hmsNorm hkn M)
  have hlen : (List.ofFn (multiIndexWord γ)).length = k := by
    simpa using (Finset.mem_piAntidiag.1 hγ).1
  have hk' : ((List.ofFn (multiIndexWord γ)).length : WithTop ℕ∞) ≤ (n / 2 + 1 : ℕ) := by
    rw [hlen]
    exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  filter_upwards [hM.ae_contDiffAt_slices] with q hq
  have h₁ := ENNReal.ofReal_le_ofReal (norm_coordinateDeriv_le _ (hq.1.of_le hk'))
  have h₂ := ENNReal.ofReal_le_ofReal (norm_coordinateDeriv_le _ (hq.2.of_le hk'))
  rw [hlen, ofReal_norm, ofReal_norm] at h₁ h₂
  exact mul_le_mul_right (add_le_add h₁ h₂) _

/-- **The Hörmander–Mikhlin–Schur norm is controlled by its multi-index form**: it is at most
`n ^ σ` times it, `σ = ⌊n / 2⌋ + 1`, for symbols of class `C^σ` off the diagonal. -/
theorem hmsNorm_le_mul_hmsMultiIndexNorm [NeZero n]
    {M : CoordinateSpace n × CoordinateSpace n → F}
    (hM : ContDiffOn ℝ (n / 2 + 1 : ℕ) M {q | q.1 ≠ q.2}) :
    hmsNorm M ≤ (n ^ (n / 2 + 1) : ℕ) * hmsMultiIndexNorm M := by
  rw [hmsMultiIndexNorm_eq, hmsNorm_def, finrank_euclideanSpace_fin, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hkn : k ≤ n / 2 + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hk' : (k : WithTop ℕ∞) ≤ (n / 2 + 1 : ℕ) := by exact_mod_cast hkn
  calc
    _ ≤ essSup (∑ r : Fin k → Fin n,
          wordTerm k (List.ofFn (multiIndexWord (wordMultiIndex r))) M)
        ((volume : Measure (CoordinateSpace n)).prod volume) := by
      refine essSup_mono_ae ?_
      filter_upwards [hM.ae_contDiffAt_slices] with q hq
      have hq₁ := hq.1.of_le hk'
      have hq₂ := hq.2.of_le hk'
      have h₁ := norm_iteratedFDeriv_le_sum_coordinateDeriv hq₁
      have h₂ := norm_iteratedFDeriv_le_sum_coordinateDeriv hq₂
      simp only [coordinateDeriv_ofFn_eq_coordinateDeriv_multiIndexWord hq₁] at h₁
      simp only [coordinateDeriv_ofFn_eq_coordinateDeriv_multiIndexWord hq₂] at h₂
      simp only [Finset.sum_apply, wordTerm, ← Finset.mul_sum, Finset.sum_add_distrib,
        ← ofReal_norm, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
      gcongr
    _ ≤ ∑ r : Fin k → Fin n,
          essSup (wordTerm k (List.ofFn (multiIndexWord (wordMultiIndex r))) M)
        ((volume : Measure (CoordinateSpace n)).prod volume) :=
      Finset.le_sum_of_subadditive (essSup · _) essSup_const_bot.le ENNReal.essSup_add_le _ _
    _ ≤ #(Finset.univ : Finset (Fin k → Fin n)) •
        ∑ γ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k,
          essSup (wordTerm k (List.ofFn (multiIndexWord γ)) M)
            ((volume : Measure (CoordinateSpace n)).prod volume) :=
      Finset.sum_le_card_nsmul _ _ _ fun r _ ↦ Finset.single_le_sum_of_canonicallyOrdered
        (f := fun γ ↦ essSup (wordTerm k (List.ofFn (multiIndexWord γ)) M)
          ((volume : Measure (CoordinateSpace n)).prod volume)) (wordMultiIndex_mem_piAntidiag r)
    _ ≤ _ := by
      rw [nsmul_eq_mul]
      gcongr
      simpa using Nat.pow_le_pow_right (NeZero.pos n) hkn

end TauCeti
