/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.LittlewoodPaley
import TauCeti.Analysis.Fourier.LittlewoodPaley.L2SquareFunction
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# `Lᵖ` functions in homogeneous Besov spaces of order zero

The homogeneous Littlewood–Paley blocks are bounded on `Lᵖ` uniformly in the frequency, so
`Lᵖ ⊆ \dot B^0_{p,∞}` for every `1 ≤ p ≤ ∞`, with a bound depending only on the bump function
(`TauCeti.HomogeneousBesovSpace.exists_toDistr_eq_toTemperedDistribution_and_norm_le`).

For functions with values in a Hilbert space, Plancherel's theorem gives
`∑ⱼ ‖Pⱼ f‖₂² ≤ C ‖f‖₂²`, so `L² ⊆ \dot B^0_{2,2}`
(`TauCeti.HomogeneousBesovSpace.exists_toDistr_eq_toTemperedDistribution_and_norm_le_two`).

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.3
  (homogeneous Besov spaces and their comparison with `Lᵖ`).
-/

public section

open MeasureTheory TemperedDistribution
open scoped ENNReal SchwartzMap

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

namespace TauCeti.HomogeneousBesovSpace

variable (F) in
/-- **`Lᵖ ⊆ \dot B^0_{p,∞}`** for `1 ≤ p ≤ ∞`, with a bound depending only on `φ`: the blocks are
bounded on `Lᵖ` uniformly in the frequency. -/
theorem exists_toDistr_eq_toTemperedDistribution_and_norm_le (φ : ContDiffBump (0 : E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp F p (volume : Measure E)),
      ∃ v : HomogeneousBesovSpace F φ 0 p ∞, v.toDistr = f ∧ ‖v‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC⟩ := exists_homogeneousLittlewoodPaleyBlock_eq_and_norm_le (F := F) φ
  refine ⟨max C 0, le_max_right _ _, fun {p} _ f ↦ ?_⟩
  choose g hg hgn using fun j ↦ hC j f
  have hK : 0 ≤ max C 0 * ‖f‖ := by positivity
  -- The bound `C ‖f‖`, as a constant sequence in `ℓ^∞(ℤ)`.
  let b : lp (fun _ : ℤ ↦ ℝ) ∞ := ⟨fun _ ↦ max C 0 * ‖f‖, memℓp_infty_iff.2
    ⟨max C 0 * ‖f‖, by rintro _ ⟨j, rfl⟩; exact (Real.norm_of_nonneg hK).le⟩⟩
  obtain ⟨v, hv, hvn⟩ := exists_toDistr_eq_and_norm_le_of_homogeneousLittlewoodPaleyBlock_eq
    (s := 0) g b hg fun j ↦ by
      rw [zero_mul, Real.rpow_zero, one_mul]
      exact (hgn j).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg f))
  exact ⟨v, hv, hvn.trans (lp.norm_le_of_forall_le hK fun _ ↦ (Real.norm_of_nonneg hK).le)⟩

variable (G) in
/-- **`L² ⊆ \dot B^0_{2,2}`** for functions with values in a Hilbert space, with a bound depending
only on `φ`, by Plancherel's theorem. -/
theorem exists_toDistr_eq_toTemperedDistribution_and_norm_le_two (φ : ContDiffBump (0 : E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Lp G 2 (volume : Measure E),
      ∃ v : HomogeneousBesovSpace G φ 0 2 2, v.toDistr = f ∧ ‖v‖ ≤ C * ‖f‖ := by
  obtain ⟨L, hL⟩ := φ.exists_sum_sq_littlewoodPaley_le
  set m : ℤ → Lp ℂ ∞ (volume : Measure E) := fun j ↦
    (φ.memLp_ofReal_littlewoodPaley j ∞ ENNReal.top_ne_zero).toLp _
  have hm (j : ℤ) : m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ) :=
    (φ.memLp_ofReal_littlewoodPaley j ∞ ENNReal.top_ne_zero).coeFn_toLp
  refine ⟨√L, Real.sqrt_nonneg _, fun f ↦ ?_⟩
  have hsum := φ.hasSum_norm_fourierMultiplierCLM_littlewoodPaley_sq hm f
  -- The square function is bounded by `L ‖f‖²`, because at most `L` cutoffs overlap.
  have hle : ∑' j, ‖Lp.fourierMultiplierCLM G (m j) f‖ ^ 2 ≤ L * ‖f‖ ^ 2 := by
    rw [hsum.tsum_eq, ← Lp.norm_fourier_eq f, Lp.norm_sq_eq_integral_of_ae_eq .rfl,
      ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun ξ ↦ ?_) ?_ (.of_forall fun ξ ↦ ?_)
    · exact mul_nonneg ((φ.hasSum_sq_littlewoodPaley ξ).nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)
    · exact ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1
        (Lp.memLp _)).const_mul _
    · exact mul_le_mul_of_nonneg_right
        (hasSum_le_of_sum_le (φ.hasSum_sq_littlewoodPaley ξ) fun t ↦ hL t ξ) (sq_nonneg _)
  -- The norms of the blocks, as a sequence in `ℓ²(ℤ)`.
  let b : lp (fun _ : ℤ ↦ ℝ) 2 := ⟨fun j ↦ ‖Lp.fourierMultiplierCLM G (m j) f‖,
    (memℓp_gen_iff (by simp)).2 (by simpa using hsum.summable)⟩
  have hb (j : ℤ) : b j = ‖Lp.fourierMultiplierCLM G (m j) f‖ := rfl
  obtain ⟨v, hv, hvn⟩ := exists_toDistr_eq_and_norm_le_of_homogeneousLittlewoodPaleyBlock_eq
    (s := 0) (fun j ↦ Lp.fourierMultiplierCLM G (m j) f) b
    (fun j ↦ homogeneousLittlewoodPaleyBlock_toTemperedDistribution φ (hm j) f) fun j ↦ by
      rw [zero_mul, Real.rpow_zero, one_mul]
      exact le_rfl
  refine ⟨v, hv, hvn.trans (lp.norm_le_of_tsum_le (by simp) (by positivity) ?_)⟩
  simp only [hb, norm_norm, ENNReal.toReal_ofNat, Real.rpow_ofNat, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg L)]
  exact hle

end TauCeti.HomogeneousBesovSpace
