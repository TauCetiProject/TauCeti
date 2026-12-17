/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import TauCeti.Algebra.Order.BigOperators.Majorization
import TauCeti.Analysis.Convex.HardyLittlewoodPolya

/-!
# Shannon entropy and majorization

The Shannon entropy of a real vector `p` on a finite type `ι` is `∑ i, -p i log (p i)`, with
`0 log 0 = 0`. It is used for nonnegative vectors, where `t ↦ -t log t` is strictly concave, so the
entropy reverses the majorization order: a more spread out vector has the larger entropy. Among the
probability vectors the uniform one has the largest entropy, `log (card ι)`, and the vertices
`Pi.single i 1` have the smallest, `0`.

The entropy `TauCeti.labelEntropy` of a finite-valued random variable is this entropy of its vector
of probabilities, and the von Neumann entropy of a Hermitian matrix is this entropy of its
eigenvalues (`Matrix.IsHermitian.vonNeumannEntropy_eq_sum_negMulLog`).

## Main definitions

* `TauCeti.entropy`: the Shannon entropy `∑ i, negMulLog (p i)` of a real vector `p`.

## Main results

* `TauCeti.Majorizes.entropy_le`, `TauCeti.Majorizes.entropy_eq_iff`: if `p` is majorized by
  `q ≥ 0`, then `entropy q ≤ entropy p`, with equality exactly when `p` is a rearrangement of `q`.
* `TauCeti.entropy_le_entropy_mulVec`: a doubly stochastic matrix does not decrease the entropy.
* `TauCeti.entropy_le_log_card`: a probability vector `p` has `entropy p ≤ log (card ι)`, with
  equality exactly for the uniform vector.
* `TauCeti.entropy_nonneg`, `TauCeti.entropy_eq_zero_iff`: a probability vector has nonnegative
  entropy, which vanishes exactly at the vertices `Pi.single i 1`.

## References

* A. W. Marshall, I. Olkin, B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd edition, Springer, 2011, 3.D.1, p. 101.
-/

public section

open Finset Matrix Real

namespace TauCeti

variable {ι : Type*} [Fintype ι] {p q : ι → ℝ}

/-- The **Shannon entropy** `∑ i, -p i log (p i)` of a real vector, with `0 log 0 = 0`. -/
noncomputable def entropy (p : ι → ℝ) : ℝ := ∑ i, negMulLog (p i)

/-- The defining formula of `TauCeti.entropy`. -/
theorem entropy_def (p : ι → ℝ) : entropy p = ∑ i, negMulLog (p i) := (rfl)

/-- The zero vector has entropy zero. -/
@[simp] theorem entropy_zero : entropy (0 : ι → ℝ) = 0 := by
  simp [entropy_def]

/-- Every vertex of the probability simplex has entropy zero. -/
@[simp] theorem entropy_single_one [DecidableEq ι] (i : ι) :
    entropy (Pi.single i (1 : ℝ)) = 0 := by
  rw [entropy_def]
  refine sum_eq_zero fun j _ ↦ ?_
  rcases eq_or_ne j i with rfl | hj <;> simp [*]

/-- The uniform vector has entropy equal to the logarithm of the cardinality. -/
theorem entropy_uniform (ι : Type*) [Fintype ι] :
    entropy (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) = log (Fintype.card ι) := by
  by_cases h : (Fintype.card ι : ℝ) = 0 <;> simp [entropy_def, negMulLog, h]

/-- **Entropy is Schur-concave** on nonnegative vectors: if `p` is majorized by `q ≥ 0`, then
`entropy q ≤ entropy p`. -/
theorem Majorizes.entropy_le (hpq : Majorizes p q) (hq : 0 ≤ q) : entropy q ≤ entropy p := by
  have h := hpq.sum_le_sum_of_convexOn concaveOn_negMulLog.neg hq
  simpa only [entropy_def, Pi.neg_apply, sum_neg_distrib, neg_le_neg_iff] using h

/-- The equality case of the Schur-concavity of entropy: if `p` is majorized by `q ≥ 0`, then the
two entropies agree exactly when `p` is a rearrangement of `q`. -/
theorem Majorizes.entropy_eq_iff (hpq : Majorizes p q) (hq : 0 ≤ q) :
    entropy p = entropy q ↔ ∃ σ : Equiv.Perm ι, p = q ∘ σ := by
  have h := hpq.sum_eq_sum_iff_of_strictConvexOn strictConcaveOn_negMulLog.neg hq
  simpa only [entropy_def, Pi.neg_apply, sum_neg_distrib, neg_inj] using h

/-- **Mixing increases entropy**: for a doubly stochastic matrix `D` and a nonnegative vector `p`,
`entropy p ≤ entropy (D *ᵥ p)`. -/
theorem entropy_le_entropy_mulVec [DecidableEq ι] {D : Matrix ι ι ℝ}
    (hD : D ∈ doublyStochastic ℝ ι) (hp : 0 ≤ p) : entropy p ≤ entropy (D *ᵥ p) :=
  (majorizes_mulVec_of_mem_doublyStochastic hD p).entropy_le hp

/-- **The uniform vector maximizes entropy, and only it**: a probability vector `p` on a finite type
`ι` has `entropy p ≤ log (card ι)`, with equality exactly when every `p i` is `(card ι)⁻¹`. -/
theorem entropy_le_log_card (hp : 0 ≤ p) (hp1 : ∑ i, p i = 1) :
    entropy p ≤ log (Fintype.card ι) ∧
      (entropy p = log (Fintype.card ι) ↔ p = fun _ ↦ (Fintype.card ι : ℝ)⁻¹) := by
  have hmaj : Majorizes (fun _ ↦ (Fintype.card ι : ℝ)⁻¹) p := by
    simpa only [hp1, one_div] using majorizes_const_sum_div_card p
  rw [← entropy_uniform ι]
  refine ⟨hmaj.entropy_le hp, fun h ↦ ?_, fun h ↦ congrArg entropy h⟩
  obtain ⟨σ, hσ⟩ := (hmaj.entropy_eq_iff hp).1 h.symm
  funext i
  simpa using (congrFun hσ (σ.symm i)).symm

/-- A probability vector has nonnegative entropy. -/
theorem entropy_nonneg (hp : 0 ≤ p) (hp1 : ∑ i, p i = 1) : 0 ≤ entropy p := by
  rw [entropy_def]
  exact sum_nonneg fun i _ ↦
    negMulLog_nonneg (hp i) (hp1 ▸ single_le_sum (fun j _ ↦ hp j) (mem_univ i))

/-- A probability vector has entropy zero exactly when it is a vertex `Pi.single i 1` of the
simplex. -/
theorem entropy_eq_zero_iff [DecidableEq ι] (hp : 0 ≤ p) (hp1 : ∑ i, p i = 1) :
    entropy p = 0 ↔ ∃ i, p = Pi.single i 1 := by
  have hle (i : ι) : p i ≤ 1 := hp1 ▸ single_le_sum (fun j _ ↦ hp j) (mem_univ i)
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [entropy_def] at h
    have h01 (i : ι) : p i = 0 ∨ p i = 1 := by
      have hi : 0 ≤ p i := hp i
      have := (sum_eq_zero_iff_of_nonneg fun j _ ↦ negMulLog_nonneg (hp j) (hle j)).1 h i
        (mem_univ i)
      rw [negMulLog] at this
      rcases mul_eq_zero.1 this with h0 | hlog
      · exact .inl (neg_eq_zero.1 h0)
      · rcases log_eq_zero.1 hlog with h0 | h1 | h1
        exacts [.inl h0, .inr h1, by linarith]
    obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
      by_contra! h0
      simp [h0] at hp1
    have hi1 : p i = 1 := (h01 i).resolve_left hi
    refine ⟨i, funext fun j ↦ ?_⟩
    rcases eq_or_ne j i with rfl | hj
    · simpa using hi1
    have hrest : ∑ k ∈ univ.erase i, p k = 0 := by
      linarith [add_sum_erase univ p (mem_univ i)]
    simpa [hj] using (sum_eq_zero_iff_of_nonneg fun k _ ↦ hp k).1 hrest j (by simp [hj])
  · rintro ⟨i, rfl⟩
    exact entropy_single_one i

end TauCeti
