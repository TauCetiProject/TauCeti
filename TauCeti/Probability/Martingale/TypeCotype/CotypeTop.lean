/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.MaximalInequality.Lp
public import TauCeti.Probability.Martingale.TypeCotype

/-!
# Martingale cotype `∞`

Martingale cotype `∞` bounds the maximal jump `TauCeti.jumpMax f N`, the largest of `‖f 0‖` and
the norms of the differences `f (j + 1) - f j` for `j < N`, by the terminal value `f N`. Every
Banach space has martingale cotype `∞`, with constant `2` for the outer exponent `∞` and
`2 p / (p - 1)` for the outer exponents `1 < p < ∞`.

Both bounds rest on the pointwise estimate `TauCeti.jumpMax_le_two_mul`: each difference is at
most twice the largest of the norms `‖f j‖`, `j ≤ N`.

* For the outer exponent `∞`, conditional expectation contracts the essential supremum, so each
  level `f j = E[f N | ℱ j]` has essential supremum at most that of `f N`. This needs no
  finiteness of the measure.
* For `1 < p < ∞`, Doob's `Lᵖ` maximal inequality
  (`MeasureTheory.Martingale.eLpNorm_partialSups_norm_le`) bounds the running maximum of the norms
  in `Lᵖ` by `p / (p - 1)` times the terminal value.

A martingale cotype bound with a finite exponent `q` gives the bound for the maximal jump with
the same constant (`TauCeti.MartingaleCotypeBound.eLpNorm_jumpMax_le`), as the `ℓ^∞` norm is at
most the `ℓ^q` norm.

## Main results

* `MeasureTheory.Martingale.eLpNorm_jumpMax_top_le`: the maximal jump of a martingale has
  essential supremum at most twice that of the terminal value.
* `MeasureTheory.Martingale.eLpNorm_jumpMax_le`: for a finite measure and `1 < p < ∞`, the
  maximal jump has `Lᵖ` norm at most `2 p / (p - 1)` times that of the terminal value.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Section 3.5, pp. 238–244.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Martingale

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {ℱ : Filtration ℕ m}
  {f : ℕ → Ω → E}

/-- **Every Banach space has martingale cotype `∞`, outer exponent `∞`.** The maximal jump of a
martingale up to time `N` has essential supremum at most twice that of the terminal value `f N`.
The measure need not be finite. -/
theorem eLpNorm_jumpMax_top_le (hf : Martingale f ℱ μ) (N : ℕ) :
    eLpNorm (TauCeti.jumpMax f N) ∞ μ ≤ 2 * eLpNorm (f N) ∞ μ := by
  have hm (j : ℕ) : AEStronglyMeasurable (f j) μ :=
    ((hf.stronglyAdapted j).mono (ℱ.le j)).aestronglyMeasurable
  -- Each level `f j = E[f N | ℱ j]` has essential supremum at most that of `f N`.
  have hlevel (j : ℕ) (hj : j ≤ N) : ∀ᵐ ω ∂μ, ‖f j ω‖ₑ ≤ eLpNorm (f N) ∞ μ := by
    have hle : eLpNorm (f j) ∞ μ ≤ eLpNorm (f N) ∞ μ :=
      (eLpNorm_congr_ae (hf.condExp_ae_eq hj).symm).trans_le
        (eLpNorm_condExp_le_eLpNorm _ le_top)
    filter_upwards [ae_le_eLpNormEssSup (f := f j) (μ := μ)] with ω hω
    exact hω.trans ((eLpNorm_exponent_top (hm j)).symm.trans_le hle)
  have hall : ∀ᵐ ω ∂μ, ∀ j ≤ N, ‖f j ω‖ₑ ≤ eLpNorm (f N) ∞ μ := by
    refine ae_all_iff.2 fun j ↦ ?_
    by_cases hj : j ≤ N
    · filter_upwards [hlevel j hj] with ω hω _ using hω
    · exact .of_forall fun _ h ↦ absurd h hj
  rw [eLpNorm_exponent_top (TauCeti.aemeasurable_jumpMax fun j _ ↦ hm j).aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  filter_upwards [hall] with ω hω
  rw [eNorm_eq_self]
  exact TauCeti.jumpMax_le_two_mul hω

/-- **Every Banach space has martingale cotype `∞`, outer exponents `1 < p < ∞`.** For a finite
measure, the maximal jump of a martingale up to time `N` has `Lᵖ` norm at most `2 p / (p - 1)`
times that of the terminal value `f N`. -/
theorem eLpNorm_jumpMax_le [IsFiniteMeasure μ] (hf : Martingale f ℱ μ) (N : ℕ) {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    eLpNorm (TauCeti.jumpMax f N) p μ ≤ 2 * (p / (p - 1)) * eLpNorm (f N) p μ := by
  set M := partialSups (fun k ω ↦ ‖f k ω‖) N
  have hm (j : ℕ) : AEStronglyMeasurable (f j) μ :=
    ((hf.stronglyAdapted j).mono (ℱ.le j)).aestronglyMeasurable
  -- Pointwise, the maximal jump is at most twice the running maximum `M` of the norms.
  have hpt (ω : Ω) : TauCeti.jumpMax f N ω ≤ ‖(2 : ℝ) • M ω‖ₑ := by
    have hle (j : ℕ) (hj : j ≤ N) : ‖f j ω‖ ≤ M ω :=
      le_partialSups_of_le (fun k ω ↦ ‖f k ω‖) hj ω
    have hM : 0 ≤ M ω := (norm_nonneg _).trans (hle 0 (Nat.zero_le N))
    rw [eNorm_smul, Real.eNorm_of_nonneg hM, Real.eNorm_of_nonneg zero_le_two,
      ENNReal.ofReal_ofNat]
    exact TauCeti.jumpMax_le_two_mul fun j hj ↦ by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hle j hj)
  calc eLpNorm (TauCeti.jumpMax f N) p μ ≤ eLpNorm ((2 : ℝ) • M) p μ :=
        eLpNorm_mono_eNorm (TauCeti.aemeasurable_jumpMax fun j _ ↦ hm j).aestronglyMeasurable
          fun ω ↦ by simpa only [eNorm_eq_self, Pi.smul_apply] using hpt ω
    _ = 2 * eLpNorm M p μ := by
        rw [eLpNorm_const_smul, Real.eNorm_of_nonneg zero_le_two, ENNReal.ofReal_ofNat]
    _ ≤ 2 * (p / (p - 1) * eLpNorm (f N) p μ) := by
        gcongr
        exact hf.eLpNorm_partialSups_norm_le N hp hp_top
    _ = 2 * (p / (p - 1)) * eLpNorm (f N) p μ := (mul_assoc _ _ _).symm

end MeasureTheory.Martingale
