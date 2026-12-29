/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Mixing up to a bounded gap implies ergodicity

A map `T` preserving a finite measure `μ` is *mixing up to a bounded gap* if there are `c > 0` and
`τ` such that `c μ(A) μ(B) ≤ ∑ g ≤ τ, μ(A ∩ T^(-(n + g)) B)` for all measurable sets `A`, `B` and
all large `n`. Such a map is ergodic
(`MeasureTheory.MeasurePreserving.ergodic_of_eventually_mul_le_sum`), but it need not be mixing: the
swap of two points of equal mass has the property with `τ = 1`.
-/

public section

open Filter Set

namespace MeasureTheory.MeasurePreserving

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}

/-- A map which preserves a finite measure and is mixing up to a bounded gap is ergodic. -/
theorem ergodic_of_eventually_mul_le_sum [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {c : ℝ} (hc : 0 < c) {τ : ℕ}
    (hmix : ∀ A B : Set X, MeasurableSet A → MeasurableSet B → ∀ᶠ n : ℕ in atTop,
      c * (μ.real A * μ.real B) ≤
        ∑ g ∈ Finset.range (τ + 1), μ.real (A ∩ T^[n + g] ⁻¹' B)) : Ergodic T μ := by
  refine ⟨hT, .of_preimage_eq_of_measurable hT.measurable hT.quasiMeasurePreserving
    fun A hA hinv ↦ ?_⟩
  -- For an invariant set `A` and `B = Aᶜ` the right-hand side vanishes.
  obtain ⟨n, hn⟩ := (hmix A Aᶜ hA hA.compl).exists
  have hzero (g : ℕ) : μ.real (A ∩ T^[n + g] ⁻¹' Aᶜ) = 0 := by
    have hit : T^[n + g] ⁻¹' A = A := by
      rw [preimage_iterate_eq]
      exact Function.iterate_fixed hinv _
    rw [preimage_compl, hit, inter_compl_self, measureReal_empty]
  simp only [hzero, Finset.sum_const_zero] at hn
  have h0 : μ.real A * μ.real Aᶜ = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hn hc) (by positivity)
  rcases mul_eq_zero.1 h0 with h0 | h0
  · exact eventuallyEmptyOrUniv_iff'.2 (.inl (ae_eq_empty.2
      ((measureReal_eq_zero_iff (measure_ne_top μ _)).1 h0)))
  · exact eventuallyEmptyOrUniv_iff'.2 (.inr (ae_eq_univ.2
      ((measureReal_eq_zero_iff (measure_ne_top μ _)).1 h0)))

end MeasureTheory.MeasurePreserving
