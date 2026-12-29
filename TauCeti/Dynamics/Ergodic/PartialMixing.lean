/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Ergodicity from sets that meet along the orbit

A map `T` preserving a measure `μ` is ergodic if for any two measurable sets `A`, `B` of nonzero
measure some preimage `T^(-n) B` meets `A` in a set of nonzero measure
(`MeasureTheory.MeasurePreserving.ergodic_of_forall_exists_measure_inter_preimage_ne_zero`).

In particular this holds if `μ` is finite and `T` is *mixing up to a bounded gap*: there are `c > 0`
and `τ` such that `c μ(A) μ(B) ≤ ∑ g ≤ τ, μ(A ∩ T^(-(n + g)) B)` for all measurable sets `A`, `B`
and all large `n` (`MeasureTheory.MeasurePreserving.ergodic_of_eventually_mul_le_sum`). Such a map
need not be mixing: the swap of two points of equal mass has the property with `τ = 1`.
-/

public section

open Filter Set

namespace MeasureTheory.MeasurePreserving

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}

/-- A measure-preserving map is ergodic if for any two measurable sets `A`, `B` of nonzero measure
some preimage of `B` under an iterate meets `A` in a set of nonzero measure. The measure may be
infinite. -/
theorem ergodic_of_forall_exists_measure_inter_preimage_ne_zero (hT : MeasurePreserving T μ μ)
    (h : ∀ A B : Set X, MeasurableSet A → MeasurableSet B → μ A ≠ 0 → μ B ≠ 0 →
      ∃ n : ℕ, μ (A ∩ T^[n] ⁻¹' B) ≠ 0) : Ergodic T μ := by
  refine ⟨hT, .of_preimage_eq_of_measurable hT.measurable hT.quasiMeasurePreserving
    fun A hA hinv ↦ eventuallyEmptyOrUniv_iff'.2 ?_⟩
  rw [ae_eq_empty, ae_eq_univ]
  by_contra! hne
  -- An invariant set `A` meets no preimage of its complement.
  obtain ⟨n, hn⟩ := h A Aᶜ hA hA.compl hne.1 hne.2
  have hit : T^[n] ⁻¹' A = A := by
    rw [preimage_iterate_eq]
    exact Function.iterate_fixed hinv n
  rw [preimage_compl, hit, inter_compl_self, measure_empty] at hn
  exact hn rfl

/-- A map which preserves a finite measure and is mixing up to a bounded gap is ergodic. -/
theorem ergodic_of_eventually_mul_le_sum [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {c : ℝ} (hc : 0 < c) {τ : ℕ}
    (hmix : ∀ A B : Set X, MeasurableSet A → MeasurableSet B → ∀ᶠ n : ℕ in atTop,
      c * (μ.real A * μ.real B) ≤
        ∑ g ∈ Finset.range (τ + 1), μ.real (A ∩ T^[n + g] ⁻¹' B)) : Ergodic T μ := by
  refine hT.ergodic_of_forall_exists_measure_inter_preimage_ne_zero fun A B hA hB hA0 hB0 ↦ ?_
  obtain ⟨n, hn⟩ := (hmix A B hA hB).exists
  have hpos : 0 < c * (μ.real A * μ.real B) :=
    mul_pos hc (mul_pos (ENNReal.toReal_pos hA0 (measure_ne_top μ A))
      (ENNReal.toReal_pos hB0 (measure_ne_top μ B)))
  obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hpos.trans_le hn).ne'
  exact ⟨n + g, fun h ↦ hg (by rw [measureReal_def, h, ENNReal.toReal_zero])⟩

end MeasureTheory.MeasurePreserving
