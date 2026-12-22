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
import Mathlib.Data.Fintype.Fin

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

/-! ### Partial derivatives at a point -/

/-- At a point where `f` is `C^k`, a partial derivative of order `k` is bounded by the `k`-th
Fréchet derivative. -/
private theorem eNorm_coordinateDeriv_le {f : CoordinateSpace n → F} {x : CoordinateSpace n}
    {w : List (Fin n)} (hf : ContDiffAt ℝ w.length f x) :
    ‖coordinateDeriv w f x‖ₑ ≤ ‖iteratedFDeriv ℝ w.length f x‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, coordinateDeriv_eq_iteratedFDerivAlong]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := hf.norm_iteratedFDerivAlong_le (w.map fun j ↦ EuclideanSpace.single j (1 : ℝ))
    (by simp)
  rw [List.length_map] at h
  simpa [Function.comp_def] using h

/-- At a point where `f` is `C^k`, the `k`-th Fréchet derivative is bounded by the sum of the
partial derivatives along the words of length `k`. -/
private theorem eNorm_iteratedFDeriv_le_sum {k : ℕ} {f : CoordinateSpace n → F}
    {x : CoordinateSpace n} (hf : ContDiffAt ℝ k f x) :
    ‖iteratedFDeriv ℝ k f x‖ₑ ≤ ∑ r : Fin k → Fin n, ‖coordinateDeriv (List.ofFn r) f x‖ₑ := by
  have h (r : Fin k → Fin n) : coordinateDeriv (List.ofFn r) f x =
      iteratedFDeriv ℝ k f x fun i ↦ EuclideanSpace.single (r i) 1 := by
    rw [coordinateDeriv_eq_iteratedFDerivAlong, List.map_ofFn,
      hf.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv le_rfl]
    rfl
  simp only [h, ← ofReal_norm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
  exact ENNReal.ofReal_le_ofReal (iteratedFDeriv ℝ k f x).norm_le_sum_single

/-- The multi-index of a word, counting the occurrences of each index. -/
private def wordIndex {k : ℕ} (r : Fin k → Fin n) (i : Fin n) : ℕ := #{j | r j = i}

private theorem wordIndex_mem {k : ℕ} (r : Fin k → Fin n) :
    wordIndex r ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k := by
  have h := Finset.card_eq_sum_card_fiberwise (f := r) (s := Finset.univ) (t := Finset.univ)
    fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _)
  have hsum : ∑ i, wordIndex r i = k := by
    simpa only [wordIndex, Finset.card_univ, Fintype.card_fin] using h.symm
  exact Finset.mem_piAntidiag.2 ⟨hsum, by simp⟩

/-- A word is a permutation of the ordered word with the same multi-index. -/
private theorem perm_multiIndexWord {k : ℕ} (r : Fin k → Fin n) :
    (List.ofFn r).Perm (List.ofFn (multiIndexWord (wordIndex r))) := by
  refine List.perm_iff_count.2 fun i ↦ ?_
  rw [List.count_ofFn, List.count_ofFn, card_filter_multiIndexWord_eq, wordIndex]

/-- At a point where `f` is `C^k`, partial derivatives of order `k` depend only on the
multi-index of the word. -/
private theorem coordinateDeriv_ofFn_eq {k : ℕ} {f : CoordinateSpace n → F}
    {x : CoordinateSpace n} (hf : ContDiffAt ℝ k f x) (r : Fin k → Fin n) :
    coordinateDeriv (List.ofFn r) f x =
      coordinateDeriv (List.ofFn (multiIndexWord (wordIndex r))) f x := by
  rw [coordinateDeriv_eq_iteratedFDerivAlong, coordinateDeriv_eq_iteratedFDerivAlong]
  exact ((perm_multiIndexWord r).map _).iteratedFDerivAlong_eq_of_contDiffAt hf (by simp)

/-! ### The comparison -/

/-- **The multi-index form is controlled by the Hörmander–Mikhlin–Schur norm**: it is at most
`#{γ : |γ| ≤ σ}` times the norm, `σ = ⌊n / 2⌋ + 1`, for symbols of class `C^σ` off the
diagonal. -/
theorem hmsMultiIndexNorm_le_mul_hmsNorm
    {M : CoordinateSpace n × CoordinateSpace n → F}
    (hM : ContDiffOn ℝ (n / 2 + 1 : ℕ) M {q | q.1 ≠ q.2}) :
    hmsMultiIndexNorm M ≤ (∑ k ∈ Finset.range (n / 2 + 2),
      #(Finset.piAntidiag (Finset.univ : Finset (Fin n)) k) : ℕ) * hmsNorm M := by
  rw [hmsMultiIndexNorm_eq, hmsNorm_def, finrank_euclideanSpace_fin, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun γ hγ ↦ ?_
  refine le_trans (essSup_mono_ae ?_) (Finset.single_le_sum_of_canonicallyOrdered (f := fun k ↦
    essSup (fun q : CoordinateSpace n × CoordinateSpace n ↦ ‖q.1 - q.2‖ₑ ^ k *
      (‖iteratedFDeriv ℝ k (fun x ↦ M (x, q.2)) q.1‖ₑ +
        ‖iteratedFDeriv ℝ k (fun y ↦ M (q.1, y)) q.2‖ₑ)) _) hk)
  have hlen : (List.ofFn (multiIndexWord γ)).length = k := by
    simpa using (Finset.mem_piAntidiag.1 hγ).1
  have hk' : ((List.ofFn (multiIndexWord γ)).length : WithTop ℕ∞) ≤ (n / 2 + 1 : ℕ) := by
    rw [hlen]
    exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  filter_upwards [hM.ae_contDiffAt_slices] with q hq
  have h₁ := eNorm_coordinateDeriv_le (hq.1.of_le hk')
  have h₂ := eNorm_coordinateDeriv_le (hq.2.of_le hk')
  rw [hlen] at h₁ h₂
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
    _ ≤ essSup (∑ r : Fin k → Fin n, wordTerm k (List.ofFn (multiIndexWord (wordIndex r))) M)
        ((volume : Measure (CoordinateSpace n)).prod volume) := by
      refine essSup_mono_ae ?_
      filter_upwards [hM.ae_contDiffAt_slices] with q hq
      have hq₁ := hq.1.of_le hk'
      have hq₂ := hq.2.of_le hk'
      have h₁ := eNorm_iteratedFDeriv_le_sum hq₁
      have h₂ := eNorm_iteratedFDeriv_le_sum hq₂
      simp only [coordinateDeriv_ofFn_eq hq₁] at h₁
      simp only [coordinateDeriv_ofFn_eq hq₂] at h₂
      simp only [Finset.sum_apply, wordTerm, ← Finset.mul_sum, Finset.sum_add_distrib]
      exact mul_le_mul_right (add_le_add h₁ h₂) _
    _ ≤ ∑ r : Fin k → Fin n, essSup (wordTerm k (List.ofFn (multiIndexWord (wordIndex r))) M)
        ((volume : Measure (CoordinateSpace n)).prod volume) :=
      Finset.le_sum_of_subadditive (essSup · _) essSup_const_bot.le ENNReal.essSup_add_le _ _
    _ ≤ #(Finset.univ : Finset (Fin k → Fin n)) •
        ∑ γ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k,
          essSup (wordTerm k (List.ofFn (multiIndexWord γ)) M)
            ((volume : Measure (CoordinateSpace n)).prod volume) :=
      Finset.sum_le_card_nsmul _ _ _ fun r _ ↦ Finset.single_le_sum_of_canonicallyOrdered
        (f := fun γ ↦ essSup (wordTerm k (List.ofFn (multiIndexWord γ)) M)
          ((volume : Measure (CoordinateSpace n)).prod volume)) (wordIndex_mem r)
    _ ≤ _ := by
      rw [nsmul_eq_mul]
      gcongr
      simpa using Nat.pow_le_pow_right (NeZero.pos n) hkn

end TauCeti
