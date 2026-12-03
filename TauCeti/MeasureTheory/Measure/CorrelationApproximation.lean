/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.SetSemiring
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.MeasureTheory.Measure.MeasuredSets
import TauCeti.Analysis.Normed.Ring.ProdSubProd
import TauCeti.MeasureTheory.OuterMeasure.SymmDiff

/-!
# Limits of multiple correlations from a generating ring of sets

Mixing of higher order asks that multiple correlations `μ.real (⋂ i, f a i ⁻¹' A i)` of
measurable sets `A i`, indexed by a finite type, along maps `f a i` preserving the measure of
measurable sets, tend to `∏ i, μ.real (A i)` along a filter on the parameters `a`. For a finite
measure it is enough to check this for sets from a ring of sets generating the σ-algebra and
covering the space up to a null set
(`TauCeti.tendsto_measureReal_iInter_preimage_of_isSetRing`). Every measurable set is approximated
in measure by members of the ring (Mathlib's
`MeasureTheory.exists_measure_symmDiff_lt_of_generateFrom_isSetRing`), and both the correlation
and the product move by at most `c ^ n` times the sum of the approximation errors, where `n` is the
number of sets and `c ≥ 1` bounds the measures of all sets (Tau Ceti's
`TauCeti.MeasureTheory.abs_toReal_iInter_sub_le_sum_toReal_symmDiff` bounds the change of the
correlation). The maps need not be measurable: only the measures of preimages of measurable sets
enter, so the statement applies both to iterates of a measure-preserving map and to translations
by an invariant group action.

## Main results

* `TauCeti.tendsto_measureReal_iInter_preimage_of_isSetRing`: a limit of multiple correlations
  that holds on a generating ring of sets holds for all measurable sets.
-/

public section

open Filter MeasureTheory Set Topology TauCeti.MeasureTheory
open scoped symmDiff

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Multiple correlations from a generating ring of sets.** Let `μ` be a finite measure, let
`f a i : X → X` (for parameters `a` and indices `i` in a finite type `ι`) preserve the measure of
measurable sets, and let `C` be a ring of sets generating the σ-algebra and covering the space up
to a null set by countably many members. If `μ.real (⋂ i, f a i ⁻¹' A i) → ∏ i, μ.real (A i)`
along a filter `l` whenever all `A i` lie in `C`, then the same limit holds for all measurable
`A i`. -/
theorem tendsto_measureReal_iInter_preimage_of_isSetRing [IsFiniteMeasure μ] {α ι : Type*}
    [Fintype ι] {l : Filter α} {f : α → ι → X → X}
    (hf : ∀ a i ⦃s : Set X⦄, MeasurableSet s → μ (f a i ⁻¹' s) = μ s)
    {C : Set (Set X)} (hC : IsSetRing C)
    (hcover : ∃ D : Set (Set X), D.Countable ∧ D ⊆ C ∧ μ (⋃₀ D)ᶜ = 0)
    (hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom C)
    (h : ∀ ⦃A : ι → Set X⦄, (∀ i, A i ∈ C) →
      Tendsto (fun a ↦ μ.real (⋂ i, f a i ⁻¹' A i)) l (𝓝 (∏ i, μ.real (A i))))
    ⦃A : ι → Set X⦄ (hA : ∀ i, MeasurableSet (A i)) :
    Tendsto (fun a ↦ μ.real (⋂ i, f a i ⁻¹' A i)) l (𝓝 (∏ i, μ.real (A i))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Every factor of the products is at most `c`, so they move by at most `c ^ n` times the sum of
  -- the approximation errors.
  set n := Fintype.card ι with hn
  set c : ℝ := max 1 (μ.real univ)
  have hc : 1 ≤ c ^ n := one_le_pow₀ (le_max_left _ _)
  have hδ : 0 < ε / (3 * (n + 1) * c ^ n) := by positivity
  choose B hBC hBA using fun i ↦ exists_measure_symmDiff_lt_of_generateFrom_isSetRing hC hcover
    hgen (hA i) (ENNReal.ofReal_pos.2 hδ)
  have hB (i : ι) : MeasurableSet (B i) := by
    rw [hgen]
    exact MeasurableSpace.measurableSet_generateFrom (hBC i)
  have herr : c ^ n * ∑ i, μ.real (B i ∆ A i) < ε / 3 := by
    calc c ^ n * ∑ i, μ.real (B i ∆ A i)
        ≤ c ^ n * ∑ _i : ι, ε / (3 * (n + 1) * c ^ n) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum fun i _ ↦ (ENNReal.toReal_lt_of_lt_ofReal (hBA i)).le
      _ = ε / 3 * (n / (n + 1)) := by
          rw [Finset.sum_const, Finset.card_univ, ← hn, nsmul_eq_mul]
          field_simp
      _ < ε / 3 := mul_lt_of_lt_one_right (by positivity)
          ((div_lt_one (by positivity)).2 (lt_add_one _))
  have hsum : 0 ≤ ∑ i, μ.real (B i ∆ A i) := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  filter_upwards [Metric.tendsto_nhds.1 (h hBC) (ε / 3) (by positivity)] with a ha
  have h₁ : |μ.real (⋂ i, f a i ⁻¹' A i) - μ.real (⋂ i, f a i ⁻¹' B i)| ≤
      c ^ n * ∑ i, μ.real (B i ∆ A i) := by
    refine (abs_toReal_iInter_sub_le_sum_toReal_symmDiff fun i ↦ measure_ne_top μ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) (le_mul_of_one_le_left hsum hc)
    rw [← preimage_symmDiff, hf a i ((hA i).symmDiff (hB i)), symmDiff_comm, measureReal_def]
  have h₃ : |∏ i, μ.real (B i) - ∏ i, μ.real (A i)| ≤ c ^ n * ∑ i, μ.real (B i ∆ A i) := by
    have hle (s : Set X) : ‖μ.real s‖ ≤ c := by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (subset_univ s)).trans (le_max_right _ _)
    have := norm_prod_sub_prod_le_pow_mul_sum_norm_sub Finset.univ (a := fun i ↦ μ.real (B i))
      (b := fun i ↦ μ.real (A i)) (fun i _ ↦ hle _) fun i _ ↦ hle _
    simp only [Real.norm_eq_abs, Finset.card_univ] at this
    refine this.trans (mul_le_mul (pow_le_pow_right₀ (le_max_left _ _) (Nat.sub_le n 1))
      (Finset.sum_le_sum fun i _ ↦ abs_toReal_sub_le_toReal_symmDiff (measure_ne_top μ _)
        (measure_ne_top μ _)) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity))
  rw [Real.dist_eq] at ha ⊢
  calc |μ.real (⋂ i, f a i ⁻¹' A i) - ∏ i, μ.real (A i)|
      ≤ |μ.real (⋂ i, f a i ⁻¹' A i) - μ.real (⋂ i, f a i ⁻¹' B i)| +
          (|μ.real (⋂ i, f a i ⁻¹' B i) - ∏ i, μ.real (B i)| +
            |∏ i, μ.real (B i) - ∏ i, μ.real (A i)|) :=
        (abs_sub_le _ _ _).trans (add_le_add_right (abs_sub_le _ _ _) _)
    _ < ε / 3 + (ε / 3 + ε / 3) := by
        gcongr
        exacts [h₁.trans_lt herr, h₃.trans_lt herr]
    _ = ε := by ring

end TauCeti
