/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Combinatorics.Additive.Energy
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Fourth moments and additive energy

For an orthonormal system of continuous functions in which multiplication adds
frequencies, the fourth moment of a sum with all coefficients equal to one counts equal
pair sums.
This applies both to integer frequencies on a circle and to the coordinate characters
on a product torus, so the two moments can be compared by counting alone.
-/

public section

open MeasureTheory Finset
open scoped ENNReal Combinatorics.Additive

/-- The fourth moment of a sum from an orthonormal system closed under multiplication
by addition of indices equals the additive energy of the finite index set. -/
theorem Orthonormal.eLpNorm_sum_pow_four_eq_addEnergy
    {X Γ : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] [Add Γ] [DecidableEq Γ] {φ : Γ → C(X, ℂ)}
    (hφ : Orthonormal ℂ fun i ↦ ContinuousMap.toLp 2 μ ℂ (φ i))
    (hmul : ∀ i j x, φ (i + j) x = φ i x * φ j x) (s : Finset Γ) :
    eLpNorm (fun x ↦ ∑ i ∈ s, φ i x) 4 μ ^ 4 = E[s] := by
  let F := ∑ p ∈ s ×ˢ s, φ (p.1 + p.2)
  have hF (x : X) : F x = (∑ i ∈ s, φ i x) ^ 2 := by
    simp only [F, _root_.sum_apply, sum_product, hmul, sq, sum_mul_sum]
  have hsq : eLpNorm F 2 μ = eLpNorm (fun x ↦ ∑ i ∈ s, φ i x) 4 μ ^ 2 := by
    rw [← eLpNorm_norm F F.continuous.aestronglyMeasurable]
    simp_rw [hF, norm_pow]
    have hm : Continuous fun x ↦ ∑ i ∈ s, φ i x := by fun_prop
    simpa [show (4 : NNReal) / 2 = 2 by norm_num] using
      eLpNorm_norm_sq (q := 4) (μ := μ) hm.aestronglyMeasurable
  have hL : ‖ContinuousMap.toLp 2 μ ℂ F‖ₑ = eLpNorm F 2 μ := by
    rw [Lp.eNorm_def, eLpNorm_congr_ae (F.coeFn_toLp (𝕜 := ℂ) (p := 2) μ)]
  rw [show 4 = 2 * 2 from rfl, pow_mul, ← hsq, ← hL, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _)]
  unfold F
  rw [map_sum, TauCeti.norm_sum_sq_eq_re_sum_inner (𝕜 := ℂ), addEnergy_eq_card_filter,
    ← sum_product']
  simp_rw [orthonormal_iff_ite.mp hφ]
  rw [sum_boole]
  simp

/-- On a circle with normalized Haar measure, the fourth moment of the trigonometric
polynomial with coefficient one on each frequency in `s` is the additive energy of `s`. -/
theorem Finset.eLpNorm_sum_fourier_pow_four {T : ℝ} [Fact (0 < T)] (s : Finset ℤ) :
    eLpNorm (fun x : AddCircle T ↦ ∑ i ∈ s, AddCircle.fourier i x) 4
      AddCircle.haarAddCircle ^ 4 = E[s] :=
  Orthonormal.eLpNorm_sum_pow_four_eq_addEnergy (μ := AddCircle.haarAddCircle (T := T))
    (φ := AddCircle.fourier)
    AddCircle.orthonormal_fourier (fun _ _ _ ↦ AddCircle.fourier_add) s
