/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
import TauCeti.MeasureTheory.Function.ConditionalExpectation

/-!
# Pairing of martingale differences

Let `f` be an `X`-valued and `G` an `X⋆`-valued martingale for the same filtration. At each step
the mixed terms `G n (f (n + 1) - f n)` and `(G (n + 1) - G n) (f n)` integrate to zero, because
the differences have vanishing conditional expectations. Hence the integral of the pairing
`G n (f n)` splits along the differences:

`∫ G n (f n) = ∫ (G 0 (f 0) + ∑_{j < n} (G (j + 1) - G j) (f (j + 1) - f j))`.

This is the starting point of the duality between martingale type and cotype.

## Main results

* `MeasureTheory.Martingale.integral_apply_eq_integral_add_sum`: the pairing of an `X⋆`-valued
  and an `X`-valued martingale splits along their differences.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Section 3.5, pp. 238–244.
-/

public section

open Finset

namespace MeasureTheory.Martingale

variable {Ω X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {m₀ : MeasurableSpace Ω}
  {μ : Measure Ω} {f : ℕ → Ω → X} {G : ℕ → Ω → StrongDual ℝ X}

/-- The pairing of two differences is integrable when the pairings of the levels are. -/
private theorem integrable_apply_sub_sub {j : ℕ}
    (hint : ∀ i ≤ j + 1, ∀ k ≤ j + 1, Integrable (fun ω ↦ G i ω (f k ω)) μ) :
    Integrable (fun ω ↦ (G (j + 1) ω - G j ω) (f (j + 1) ω - f j ω)) μ := by
  refine (((hint (j + 1) le_rfl (j + 1) le_rfl).sub (hint (j + 1) le_rfl j j.le_succ)).sub
    ((hint j j.le_succ (j + 1) le_rfl).sub (hint j j.le_succ j j.le_succ))).congr
    (.of_forall fun ω ↦ ?_)
  simp only [Pi.sub_apply, map_sub, sub_apply]
  abel

variable {ℱ : Filtration ℕ m₀} [SigmaFiniteFiltration μ ℱ] [CompleteSpace X]

/-- One step of the pairing identity: the pairing at time `n + 1` is the pairing at time `n` plus
the pairing of the differences, because the mixed terms `G n (f (n + 1) - f n)` and
`(G (n + 1) - G n) (f n)` integrate to zero. -/
private theorem integral_apply_succ (hG : Martingale G ℱ μ) (hf : Martingale f ℱ μ) {n : ℕ}
    (hint : ∀ i ≤ n + 1, ∀ j ≤ n + 1, Integrable (fun ω ↦ G i ω (f j ω)) μ) :
    ∫ ω, G (n + 1) ω (f (n + 1) ω) ∂μ = ∫ ω, G n ω (f n ω) ∂μ +
      ∫ ω, (G (n + 1) ω - G n ω) (f (n + 1) ω - f n ω) ∂μ := by
  have h₀ : ∫ ω, G n ω (f (n + 1) ω - f n ω) ∂μ = 0 := by
    rw [← TauCeti.MeasureTheory.integral_bilin_sub_condExp
      (ContinuousLinearMap.id ℝ (StrongDual ℝ X)) (ℱ.le n)
      (hG.stronglyMeasurable n).aestronglyMeasurable (hf.integrable (n + 1))]
    refine integral_congr_ae ?_
    filter_upwards [hf.condExp_ae_eq n.le_succ] with ω hω
    simp [hω]
  have h₁ : ∫ ω, (G (n + 1) ω - G n ω) (f n ω) ∂μ = 0 := by
    rw [← TauCeti.MeasureTheory.integral_bilin_sub_condExp
      (ContinuousLinearMap.id ℝ (StrongDual ℝ X)).flip (ℱ.le n)
      (hf.stronglyMeasurable n).aestronglyMeasurable (hG.integrable (n + 1))]
    refine integral_congr_ae ?_
    filter_upwards [hG.condExp_ae_eq n.le_succ] with ω hω
    simp [hω]
  have hnn := hint n n.le_succ n n.le_succ
  have hG₀ : Integrable (fun ω ↦ G n ω (f (n + 1) ω - f n ω)) μ :=
    ((hint n n.le_succ (n + 1) le_rfl).sub hnn).congr (.of_forall fun ω ↦ by simp)
  have hG₁ : Integrable (fun ω ↦ (G (n + 1) ω - G n ω) (f n ω)) μ :=
    ((hint (n + 1) le_rfl n n.le_succ).sub hnn).congr (.of_forall fun ω ↦ by simp)
  have h₂ : Integrable (fun ω ↦ G n ω (f n ω) + G n ω (f (n + 1) ω - f n ω)) μ := hnn.add hG₀
  have h₃ : Integrable (fun ω ↦ G n ω (f n ω) + G n ω (f (n + 1) ω - f n ω) +
      (G (n + 1) ω - G n ω) (f n ω)) μ := h₂.add hG₁
  calc ∫ ω, G (n + 1) ω (f (n + 1) ω) ∂μ
      = ∫ ω, G n ω (f n ω) ∂μ + ∫ ω, G n ω (f (n + 1) ω - f n ω) ∂μ +
          ∫ ω, (G (n + 1) ω - G n ω) (f n ω) ∂μ +
          ∫ ω, (G (n + 1) ω - G n ω) (f (n + 1) ω - f n ω) ∂μ := by
        rw [← integral_add hnn hG₀, ← integral_add h₂ hG₁,
          ← integral_add h₃ (integrable_apply_sub_sub hint)]
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        simp only [map_sub, sub_apply]
        abel
    _ = _ := by rw [h₀, h₁, add_zero, add_zero]

/-- **Pairing of martingale differences.** Let `f` be an `X`-valued and `G` an `X⋆`-valued
martingale for the same filtration, and suppose that the pairings `G i (f j)`, `i, j ≤ n`, are
integrable. Then the integral of the pairing at time `n` splits along the differences:

`∫ G n (f n) = ∫ (G 0 (f 0) + ∑_{j < n} (G (j + 1) - G j) (f (j + 1) - f j))`. -/
theorem integral_apply_eq_integral_add_sum
    (hG : Martingale G ℱ μ) (hf : Martingale f ℱ μ) {n : ℕ}
    (hint : ∀ i ≤ n, ∀ j ≤ n, Integrable (fun ω ↦ G i ω (f j ω)) μ) :
    ∫ ω, G n ω (f n ω) ∂μ =
      ∫ ω, (G 0 ω (f 0 ω) + ∑ j ∈ range n, (G (j + 1) ω - G j ω) (f (j + 1) ω - f j ω)) ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrest : Integrable (fun ω ↦ G 0 ω (f 0 ω) +
        ∑ j ∈ range n, (G (j + 1) ω - G j ω) (f (j + 1) ω - f j ω)) μ :=
      (hint 0 (by omega) 0 (by omega)).add (integrable_finsetSum _ fun j hj ↦
        integrable_apply_sub_sub fun i hi k hk ↦ hint i (by simp at hj; omega) k
          (by simp at hj; omega))
    simp_rw [sum_range_succ, ← add_assoc]
    rw [integral_add hrest (integrable_apply_sub_sub hint),
      ← ih fun i hi j hj ↦ hint i (by omega) j (by omega), integral_apply_succ hG hf hint]

end MeasureTheory.Martingale
