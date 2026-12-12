/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Function.L2Space

import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Probability.StrongLaw

/-!
# Mean squared Frobenius norms of random matrices

Square-integrability of the entries controls the expected squared Frobenius norm.
For entries with the same law, the mean squared Frobenius norm is the number of entries
times the second absolute moment of that law, regardless of dependence.

For the `n × n` corners of an array with pairwise independent, identically distributed,
square-integrable entries, the strong law of large numbers upgrades this to an almost-sure
statement: the squared Frobenius norm divided by the number `n ^ 2` of entries converges almost
surely to the second absolute moment of an entry. In the normalization `Xₙ / √n` of non-Hermitian
random matrices this says that `‖Xₙ / √n‖_F ^ 2 / n`, the second moment of the singular-value
measure of `Xₙ / √n`, stays almost surely bounded. This is the almost-sure form of hypothesis (i)
of the replacement principle (Tao–Vu–Krishnapur 2010, Theorem 2.1), and the bounded-Frobenius
hypothesis of `Matrix.ae_tendsto_eigenvalueMeasure_of_ae_tendsto_singularValueMeasure`.

## Main results

* `TauCeti.Probability.integrable_frobenius_norm_sq` and
  `TauCeti.Probability.integral_frobenius_norm_sq_of_identDistrib`: integrability and the mean
  of the squared Frobenius norm.
* `TauCeti.Probability.ae_tendsto_frobenius_norm_sq_div_sq`: the almost-sure limit of the
  normalized squared Frobenius norms of the square corners of an i.i.d. array.

## References

* T. Tao, V. Vu, with an appendix by M. Krishnapur, *Random matrices: universality of ESDs and
  the circular law*, Ann. Probab. 38 (2010), Theorem 2.1.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Frobenius

namespace TauCeti.Probability

variable {Ω p n E : Type*} [MeasurableSpace Ω] [Fintype p] [Fintype n]
  [SeminormedAddCommGroup E] {P : Measure Ω} {X : Ω → Matrix p n E}

/-- The squared Frobenius norm of a matrix with square-integrable entries is integrable. -/
theorem integrable_frobenius_norm_sq (hX : ∀ i j, MemLp (fun ω ↦ X ω i j) 2 P) :
    Integrable (fun ω ↦ ‖X ω‖ ^ 2) P := by
  simp_rw [Matrix.frobenius_norm_sq_eq_sum_norm_sq]
  refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
  have hnorm : MemLp (fun ω ↦ ‖X ω i j‖) 2 P :=
    (hX i j).of_le_eNorm (hX i j).aestronglyMeasurable.norm (.of_forall fun _ ↦ by simp)
  exact hnorm.integrable_sq

/-- With a common entry law the expected squared Frobenius norm is the entry count times
the second absolute moment. For non-square-integrable data both Bochner integrals are zero. -/
theorem integral_frobenius_norm_sq_of_identDistrib [MeasurableSpace E] [OpensMeasurableSpace E]
    {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {Z : Ω' → E}
    (hid : ∀ i j, IdentDistrib (fun ω ↦ X ω i j) Z P Q) :
    (∫ ω, ‖X ω‖ ^ 2 ∂P) =
      (Fintype.card p * Fintype.card n : ℝ) * ∫ ω, ‖Z ω‖ ^ 2 ∂Q := by
  have hsq (i : p) (j : n) : IdentDistrib (fun ω ↦ ‖X ω i j‖ ^ 2) (fun ω ↦ ‖Z ω‖ ^ 2) P Q :=
    (hid i j).comp (by fun_prop : Measurable (fun z : E ↦ ‖z‖ ^ 2))
  by_cases hZ : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) Q
  · have hint (i : p) (j : n) := (hsq i j).integrable_iff.2 hZ
    simp_rw [Matrix.frobenius_norm_sq_eq_sum_norm_sq]
    rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j)]
    simp_rw [integral_finsetSum _ (fun j _ ↦ hint _ j), fun i j ↦ (hsq i j).integral_eq]
    simp [mul_assoc]
  rw [integral_undef hZ, mul_zero]
  rcases isEmpty_or_nonempty p with hp | hp
  · simp [Matrix.frobenius_norm_sq_eq_sum_norm_sq]
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [Matrix.frobenius_norm_sq_eq_sum_norm_sq]
  apply integral_undef
  obtain ⟨i⟩ := hp
  obtain ⟨j⟩ := hn
  intro hX
  apply hZ
  refine (hsq i j).integrable_iff.1 (hX.mono' (hsq i j).aemeasurable_fst.aestronglyMeasurable ?_)
  refine .of_forall fun ω ↦ ?_
  rw [Real.norm_of_nonneg (sq_nonneg _), Matrix.frobenius_norm_sq_eq_sum_norm_sq]
  exact (Finset.single_le_sum (fun k _ ↦ sq_nonneg (‖X ω i k‖)) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ sq_nonneg (‖X ω k l‖))
      (Finset.mem_univ i))

/-- **Strong law for normalized Frobenius norms.** If the entries of an array indexed by `ℕ × ℕ`
are pairwise independent and identically distributed with finite second moment, then almost surely
the squared Frobenius norms of the `n × n` corners, divided by the number `n ^ 2` of entries,
converge to the second absolute moment of an entry. -/
theorem ae_tendsto_frobenius_norm_sq_div_sq [MeasurableSpace E] [OpensMeasurableSpace E]
    {x : ℕ × ℕ → Ω → E} (h2 : MemLp (x (0, 0)) 2 P)
    (hind : Pairwise fun ij kl ↦ IndepFun (x ij) (x kl) P)
    (hid : ∀ ij, IdentDistrib (x ij) (x (0, 0)) P P) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun k : ℕ ↦ ‖Matrix.of fun i j : Fin k ↦ x (i, j) ω‖ ^ 2 / (k : ℝ) ^ 2) Filter.atTop
      (nhds (∫ ω, ‖x (0, 0) ω‖ ^ 2 ∂P)) := by
  have hsq : Measurable fun v : E ↦ ‖v‖ ^ 2 := by fun_prop
  have hnorm : MemLp (fun ω ↦ ‖x (0, 0) ω‖) 2 P :=
    h2.of_le_eNorm h2.aestronglyMeasurable.norm (.of_forall fun _ ↦ by simp)
  filter_upwards [ae_tendsto_inv_smul_sum_fin_prod_fin (X := fun ij ω ↦ ‖x ij ω‖ ^ 2)
    hnorm.integrable_sq (fun _ _ h ↦ (hind h).comp hsq hsq) (fun ij ↦ (hid ij).comp hsq)]
    with ω hω
  simpa only [Matrix.frobenius_norm_sq_eq_sum_norm_sq, Matrix.of_apply, ← Fintype.sum_prod_type',
    smul_eq_mul, div_eq_inv_mul] using hω

end TauCeti.Probability
