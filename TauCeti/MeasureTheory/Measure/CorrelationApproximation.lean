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

/-!
# Limits of multiple correlations from a generating ring of sets

Mixing of higher order asks that multiple correlations `μ.real (⋂ i, f a i ⁻¹' A i)` of
measurable sets `A₀, …, A_k`, along maps `f a i` preserving the measure of measurable sets, tend
to `∏ i, μ.real (A i)` along a filter on the parameters `a`. For a finite measure it is enough to
check this for sets from a ring of sets generating the σ-algebra and covering the space up to a
null set (`TauCeti.tendsto_measureReal_iInter_preimage_of_isSetRing`). Every measurable set is
approximated in measure by members of the ring (Mathlib's
`MeasureTheory.exists_measure_symmDiff_lt_of_generateFrom_isSetRing`), and both the correlation and
the product move by at most `c ^ k` times the sum of the approximation errors, where `c` bounds
the measures of all sets. The maps need not be measurable: only the measures of preimages of
measurable sets enter, so the statement applies both to iterates of a measure-preserving map and to
translations by an invariant group action.

## Main results

* `TauCeti.tendsto_measureReal_iInter_preimage_of_isSetRing`: a limit of multiple correlations
  that holds on a generating ring of sets holds for all measurable sets.
-/

public section

open Filter MeasureTheory Set Topology
open scoped symmDiff

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- For a finite measure, two arbitrary sets differ in real measure by at most the real measure of
their symmetric difference. -/
private theorem abs_measureReal_sub_le_measureReal_symmDiff_of_isFiniteMeasure [IsFiniteMeasure μ]
    (s t : Set X) : |μ.real s - μ.real t| ≤ μ.real (s ∆ t) := by
  have key (s t : Set X) : μ.real s ≤ μ.real t + μ.real (s ∆ t) :=
    (measureReal_mono fun x hx ↦ by
      by_cases ht : x ∈ t
      exacts [.inl ht, .inr (.inl ⟨hx, ht⟩)]).trans (measureReal_union_le t (s ∆ t))
  rw [abs_sub_le_iff]
  constructor
  · linarith [key s t]
  · have := key t s
    rw [symmDiff_comm] at this
    linarith

/-- The intersections of two finite families of sets differ in measure by at most the sum of the
measures of the pointwise symmetric differences. -/
private theorem abs_measureReal_iInter_sub_le {ι : Type*} [Fintype ι] [IsFiniteMeasure μ]
    (s t : ι → Set X) : |μ.real (⋂ i, s i) - μ.real (⋂ i, t i)| ≤ ∑ i, μ.real (s i ∆ t i) := by
  refine (abs_measureReal_sub_le_measureReal_symmDiff_of_isFiniteMeasure _ _).trans
    ((measureReal_mono fun x hx ↦ ?_).trans (measureReal_iUnion_fintype_le _))
  simp only [mem_symmDiff, mem_iInter, not_forall] at hx
  simp only [mem_iUnion, mem_symmDiff]
  rcases hx with ⟨hxs, i, hxt⟩ | ⟨hxt, i, hxs⟩
  exacts [⟨i, .inl ⟨hxs i, hxt⟩⟩, ⟨i, .inr ⟨hxt i, hxs⟩⟩]

/-- **Multiple correlations from a generating ring of sets.** Let `μ` be a finite measure, let
`f a i : X → X` (for parameters `a` and `i : Fin (k + 1)`) preserve the measure of measurable sets,
and let `C` be a ring of sets generating the σ-algebra and covering the space up to a null set by
countably many members. If `μ.real (⋂ i, f a i ⁻¹' A i) → ∏ i, μ.real (A i)` along a filter `l`
whenever all `A₀, …, A_k` lie in `C`, then the same limit holds for all measurable
`A₀, …, A_k`. -/
theorem tendsto_measureReal_iInter_preimage_of_isSetRing [IsFiniteMeasure μ] {α : Type*}
    {l : Filter α} {k : ℕ} {f : α → Fin (k + 1) → X → X}
    (hf : ∀ a i ⦃s : Set X⦄, MeasurableSet s → μ (f a i ⁻¹' s) = μ s)
    {C : Set (Set X)} (hC : IsSetRing C)
    (hcover : ∃ D : Set (Set X), D.Countable ∧ D ⊆ C ∧ μ (⋃₀ D)ᶜ = 0)
    (hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom C)
    (h : ∀ ⦃A : Fin (k + 1) → Set X⦄, (∀ i, A i ∈ C) →
      Tendsto (fun a ↦ μ.real (⋂ i, f a i ⁻¹' A i)) l (𝓝 (∏ i, μ.real (A i))))
    ⦃A : Fin (k + 1) → Set X⦄ (hA : ∀ i, MeasurableSet (A i)) :
    Tendsto (fun a ↦ μ.real (⋂ i, f a i ⁻¹' A i)) l (𝓝 (∏ i, μ.real (A i))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Every factor of the products is at most `c`, so they move by at most `c ^ k` times the sum of
  -- the approximation errors.
  set c : ℝ := max 1 (μ.real univ)
  have hc : 1 ≤ c ^ k := one_le_pow₀ (le_max_left _ _)
  have hδ : 0 < ε / (3 * (k + 1) * c ^ k) := by positivity
  choose B hBC hBA using fun i ↦ exists_measure_symmDiff_lt_of_generateFrom_isSetRing hC hcover
    hgen (hA i) (ENNReal.ofReal_pos.2 hδ)
  have hB (i : Fin (k + 1)) : MeasurableSet (B i) := by
    rw [hgen]
    exact MeasurableSpace.measurableSet_generateFrom (hBC i)
  have herr : c ^ k * ∑ i, μ.real (B i ∆ A i) < ε / 3 := by
    calc c ^ k * ∑ i, μ.real (B i ∆ A i)
        < c ^ k * ∑ _i : Fin (k + 1), ε / (3 * (k + 1) * c ^ k) := by
          refine mul_lt_mul_of_pos_left ?_ (by positivity)
          exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
            ENNReal.toReal_lt_of_lt_ofReal (hBA i)
      _ = ε / 3 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
          push_cast
          ring
  have hsum : 0 ≤ ∑ i, μ.real (B i ∆ A i) := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  filter_upwards [Metric.tendsto_nhds.1 (h hBC) (ε / 3) (by positivity)] with a ha
  have h₁ : |μ.real (⋂ i, f a i ⁻¹' A i) - μ.real (⋂ i, f a i ⁻¹' B i)| ≤
      c ^ k * ∑ i, μ.real (B i ∆ A i) := by
    refine (abs_measureReal_iInter_sub_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) (le_mul_of_one_le_left hsum hc)
    rw [← preimage_symmDiff, measureReal_def, hf a i ((hA i).symmDiff (hB i)), symmDiff_comm,
      ← measureReal_def]
  have h₃ : |∏ i, μ.real (B i) - ∏ i, μ.real (A i)| ≤ c ^ k * ∑ i, μ.real (B i ∆ A i) := by
    have hle (s : Set X) : ‖μ.real s‖ ≤ c := by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (subset_univ s)).trans (le_max_right _ _)
    have := norm_prod_sub_prod_le_pow_mul_sum_norm_sub Finset.univ (a := fun i ↦ μ.real (B i))
      (b := fun i ↦ μ.real (A i)) (fun i _ ↦ hle _) fun i _ ↦ hle _
    simp only [Real.norm_eq_abs, Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at this
    exact this.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      abs_measureReal_sub_le_measureReal_symmDiff_of_isFiniteMeasure _ _) (by positivity))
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
