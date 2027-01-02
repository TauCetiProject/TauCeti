/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import TauCeti.Algebra.Order.BigOperators.Majorization
public import TauCeti.Analysis.Convex.StdSimplex.ProbabilitySimplex
import TauCeti.Algebra.BigOperators.Pi
import TauCeti.Analysis.Convex.HardyLittlewoodPolya
import TauCeti.Analysis.SpecialFunctions.Log.NegMulLog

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

* `TauCeti.entropy_eq_neg_sum_mul_log`: the Shannon entropy equals `-∑ i, p i * log (p i)`.
* `TauCeti.strictConcaveOn_entropy_Ici`, `TauCeti.strictConcaveOn_entropy_simplex`: the Shannon
  entropy is strictly concave on the nonnegative orthant and on the probability simplex.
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

/-- The Shannon entropy equals `-∑ i, p i * log (p i)`. -/
theorem entropy_eq_neg_sum_mul_log (p : ι → ℝ) : entropy p = -∑ i, p i * log (p i) := by
  simp only [entropy_def, negMulLog, neg_mul, sum_neg_distrib]

/-- Reindexing a vector by an equivalence preserves its entropy. -/
@[simp] theorem entropy_comp_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι) (p : ι → ℝ) :
    entropy (p ∘ e) = entropy p := by
  rw [entropy_def, entropy_def]
  exact e.sum_comp fun i ↦ negMulLog (p i)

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
@[simp] theorem entropy_uniform (ι : Type*) [Fintype ι] :
    entropy (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) = log (Fintype.card ι) := by
  by_cases h : (Fintype.card ι : ℝ) = 0 <;> simp [entropy_def, negMulLog, h]

/-- The Shannon entropy is strictly concave on the nonnegative orthant. -/
theorem strictConcaveOn_entropy_Ici : StrictConcaveOn ℝ (Set.Ici (0 : ι → ℝ)) entropy := by
  refine ⟨convex_Ici 0, fun p hp q hq hne a b ha hb hab ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  simp only [entropy_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  refine sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, mem_univ i₀, ?_⟩
  · simpa only [smul_eq_mul] using concaveOn_negMulLog.right (hp i) (hq i) ha.le hb.le hab
  · simpa only [smul_eq_mul] using strictConcaveOn_negMulLog.right (hp i₀) (hq i₀) hi₀ ha hb hab

/-- The Shannon entropy is strictly concave on the probability simplex. -/
theorem strictConcaveOn_entropy_simplex : StrictConcaveOn ℝ (simplex ι) entropy :=
  strictConcaveOn_entropy_Ici.subset (fun _ h ↦ (mem_simplex_iff.mp h).left) (convex_simplex ι)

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
    have hzero := (sum_eq_zero_iff_of_nonneg fun j _ ↦ negMulLog_nonneg (hp j) (hle j)).1 h
    obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
      by_contra! h0
      simp [h0] at hp1
    have h01 := (negMulLog_eq_zero_iff (hp i)).mp (hzero i (mem_univ i))
    exact ⟨i, Pi.eq_single_of_apply_eq_sum hp hp1 (h01.resolve_left hi)⟩
  · rintro ⟨i, rfl⟩
    exact entropy_single_one i

end TauCeti
