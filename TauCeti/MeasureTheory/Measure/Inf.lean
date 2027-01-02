/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# The infimum of two measures

The infimum `μ ⊓ ν` of two measures on `X` has total mass at most `μ E + ν Eᶜ` for every event `E`.
If the infimum is σ-finite, what remains of `μ` and of `ν` after subtracting it is mutually singular
(`MeasureTheory.Measure.mutuallySingular_sub_inf`). This file shows that some event attains the
bound, for arbitrary measures `μ` and `ν`
(`MeasureTheory.Measure.exists_measurableSet_add_compl_eq_inf_apply_univ`). It also shows that a
part which is singular with respect to `μ` does not contribute to the infimum with `μ`
(`MeasureTheory.Measure.MutuallySingular.inf_add_eq_inf`).
-/

public section

open Set

open scoped ENNReal

namespace MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X]

/-- If `μ ⊓ ν` is σ-finite, the remainders `μ - μ ⊓ ν` and `ν - μ ⊓ ν` are mutually singular. -/
theorem mutuallySingular_sub_inf (μ ν : Measure X) [SigmaFinite (μ ⊓ ν)] :
    μ - μ ⊓ ν ⟂ₘ ν - μ ⊓ ν := by
  refine mutuallySingular_of_disjoint fun ξ hξμ hξν ↦ ?_
  -- it is enough that a common lower bound `ξ` of the remainders vanishes on each set of a spanning
  -- sequence, on which `μ ⊓ ν` is finite
  have h_null (n : ℕ) : ξ (spanningSets (μ ⊓ ν) n) = 0 := by
    set s := spanningSets (μ ⊓ ν) n
    have hs : MeasurableSet s := measurableSet_spanningSets _ _
    have : IsFiniteMeasure ((μ ⊓ ν).restrict s) :=
      isFiniteMeasure_restrict.2 (measure_spanningSets_lt_top _ _).ne
    have h_le (τ : Measure X) (hτ : μ ⊓ ν ≤ τ) (hξ : ξ ≤ τ - μ ⊓ ν) :
        ξ.restrict s + (μ ⊓ ν).restrict s ≤ τ.restrict s := by
      refine (add_le_add_left (restrict_mono subset_rfl hξ) _).trans_eq ?_
      rw [restrict_sub_eq_restrict_sub_restrict hs,
        sub_add_cancel_of_le (restrict_mono subset_rfl hτ)]
    -- the infimum of the restrictions is carried by `s` and lies below `μ ⊓ ν`
    have h_inf : μ.restrict s ⊓ ν.restrict s ≤ (μ ⊓ ν).restrict s := by
      have h_eq : (μ.restrict s ⊓ ν.restrict s).restrict s = μ.restrict s ⊓ ν.restrict s :=
        restrict_eq_self_of_ae_mem
          (absolutelyContinuous_of_le inf_le_left (ae_restrict_mem hs))
      exact h_eq.symm.trans_le
        (restrict_mono subset_rfl (inf_le_inf restrict_le_self restrict_le_self))
    have h := (le_inf (h_le μ inf_le_left hξμ) (h_le ν inf_le_right hξν)).trans h_inf
    have h_zero : ξ.restrict s ≤ 0 :=
      Measure.le_of_add_le_add_left (μ := (μ ⊓ ν).restrict s) (ν₂ := 0)
        (by rwa [add_zero, add_comm])
    simpa using h_zero s
  have h_univ : ξ univ = 0 := by
    rw [← iUnion_spanningSets (μ ⊓ ν)]
    exact measure_iUnion_null h_null
  exact (measure_univ_eq_zero.1 h_univ).le

/-- The total mass of `μ ⊓ ν` is `μ E + ν Eᶜ` for some event `E`. If the mass is finite, `E`
separates the remainders `μ - μ ⊓ ν` and `ν - μ ⊓ ν`. -/
theorem exists_measurableSet_add_compl_eq_inf_apply_univ (μ ν : Measure X) :
    ∃ E, MeasurableSet E ∧ μ E + ν Eᶜ = (μ ⊓ ν) univ := by
  by_cases h_top : (μ ⊓ ν) univ = ∞
  · exact ⟨univ, .univ, by
      simp [h_top, top_le_iff.1 (h_top.symm.trans_le ((inf_le_left : μ ⊓ ν ≤ μ) univ))]⟩
  have : IsFiniteMeasure (μ ⊓ ν) := ⟨lt_top_iff_ne_top.2 h_top⟩
  obtain ⟨E, hE, hμE, hνE⟩ := mutuallySingular_sub_inf μ ν
  refine ⟨E, hE, ?_⟩
  have hμ : μ - μ ⊓ ν + μ ⊓ ν = μ := sub_add_cancel_of_le inf_le_left
  have hν : ν - μ ⊓ ν + μ ⊓ ν = ν := sub_add_cancel_of_le inf_le_right
  conv_lhs => enter [1, 1]; rw [← hμ]
  conv_lhs => enter [2, 1]; rw [← hν]
  rw [← measure_add_measure_compl (μ := μ ⊓ ν) hE, add_apply, add_apply, hμE, hνE, zero_add,
    zero_add]

/-- A part `ρ` which is singular with respect to `μ` does not contribute to the infimum of `μ` with
another measure. -/
theorem MutuallySingular.inf_add_eq_inf {ρ μ : Measure X} (h : ρ ⟂ₘ μ) (ν : Measure X) :
    μ ⊓ (ρ + ν) = μ ⊓ ν := by
  refine le_antisymm (le_inf inf_le_left (Measure.le_iff.2 fun A _ ↦ ?_))
    (inf_le_inf_left μ (Measure.le_add_left le_rfl))
  -- the infimum is at most `μ`, so it does not charge the `μ`-null set which carries `ρ`
  have hnull : (μ ⊓ (ρ + ν)) h.nullSetᶜ = 0 :=
    Measure.absolutelyContinuous_of_le inf_le_left h.measure_compl_nullSet
  calc (μ ⊓ (ρ + ν)) A = (μ ⊓ (ρ + ν)) (A ∩ h.nullSet) := (measure_inter_conull hnull).symm
    _ ≤ (ρ + ν) (A ∩ h.nullSet) := Measure.le_iff'.1 inf_le_right _
    _ = ν (A ∩ h.nullSet) := by
      rw [add_apply, measure_mono_null inter_subset_right h.measure_nullSet, zero_add]
    _ ≤ ν A := measure_mono inter_subset_left

end MeasureTheory.Measure
