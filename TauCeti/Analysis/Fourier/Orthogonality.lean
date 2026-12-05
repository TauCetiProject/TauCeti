/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Fourier coefficients of absolutely convergent character series

Integration against the inverse of a circle-valued character selects precisely the terms
with that character. The indexing of the series need not be injective: several terms
with the same frequency contribute to the same coefficient.
-/

public section

open Filter MeasureTheory

namespace AddChar

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]
  {μ : Measure G} [μ.IsAddLeftInvariant]

/-- The integral of a nontrivial circle-valued character against a translation-invariant
measure is zero. No continuity is required for this identity of total Bochner integrals. -/
theorem integral_coe_circle_eq_zero_of_ne_zero {χ : AddChar G Circle} (hχ : χ ≠ 0) :
    ∫ x, (χ x : ℂ) ∂μ = 0 := by
  obtain ⟨g, hg⟩ := AddChar.ne_one_iff.mp hχ
  have h := integral_add_left_eq_self (μ := μ) (fun x ↦ (χ x : ℂ)) g
  simp only [AddChar.map_add_eq_mul, Circle.coe_mul, integral_const_mul] at h
  exact eq_zero_of_mul_eq_self_left (hg ∘ Circle.coe_eq_one.mp) h

/-- Against an invariant probability measure, the inverse-character pairing is one for two
identical characters and zero for distinct characters. -/
theorem integral_coe_circle_sub (χ ψ : AddChar G Circle) [IsProbabilityMeasure μ]
    [Decidable (χ = ψ)] :
    ∫ x, ((χ - ψ) x : ℂ) ∂μ = if χ = ψ then 1 else 0 := by
  split_ifs with h
  · simp [h]
  · exact integral_coe_circle_eq_zero_of_ne_zero (sub_ne_zero.mpr h)

/-- A Fourier coefficient of an absolutely summable character series is the sum of the
coefficients with the tested character. -/
theorem integral_inv_mul_tsum_coe_circle_mul {ι : Type*} [IsProbabilityMeasure μ]
    (χ : ι → AddChar G Circle) (ψ : AddChar G Circle) (c : ι → ℂ)
    (hχ : ∀ i, Measurable (χ i - ψ : AddChar G Circle)) (hc : Summable fun i ↦ ‖c i‖) :
    ∫ x, (ψ x : ℂ)⁻¹ * (∑' i, (χ i x : ℂ) * c i) ∂μ =
      ∑' i : ↑({i | χ i = ψ} : Set ι), c i := by
  classical
  let f (i : ι) (x : G) : ℂ := ((χ i - ψ) x : ℂ) * c i
  let s := Function.support fun i ↦ ‖c i‖
  let : Countable s := hc.countable_support.to_subtype
  have hz (i : ι) (hi : i ∉ s) : c i = 0 := by
    simpa [s] using hi
  have hsum (x : G) : (ψ x : ℂ)⁻¹ * (∑' i, (χ i x : ℂ) * c i) = ∑' i : s, f i x := by
    rw [tsum_subtype_eq_of_support_subset (s := s) (f := fun i ↦ f i x) (by
      intro i hi
      by_contra hi'
      exact hi (by simp [f, hz i hi']))]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro i
    simp only [f, AddChar.sub_apply, AddChar.map_neg_eq_inv, Circle.coe_mul, Circle.coe_inv]
    ac_rfl
  simp_rw [hsum]
  have hnorm (i : ι) (x : G) : ‖f i x‖ = ‖c i‖ := by simp [f]
  have hint (i : ι) : Integrable (f i) μ :=
    Integrable.of_bound ((Circle.measurable_coe.comp (hχ i)).mul_const _
      |>.aestronglyMeasurable) ‖c i‖ (Eventually.of_forall fun x ↦ (hnorm i x).le)
  have hg (i : ι) : ∫ x, f i x ∂μ = Set.indicator {i | χ i = ψ} c i := by
    dsimp only [f]
    rw [integral_mul_const, integral_coe_circle_sub]
    by_cases hi : χ i = ψ <;> simp [hi]
  calc
    _ = ∑' i : s, ∫ x, f i x ∂μ := (integral_tsum_of_summable_integral_norm
      (fun i : s ↦ hint i) (by simpa [hnorm, Function.comp_def] using hc.subtype (· ∈ s))).symm
    _ = ∑' i, ∫ x, f i x ∂μ :=
      tsum_subtype_eq_of_support_subset (s := s) (f := fun i ↦ ∫ x, f i x ∂μ) (by
        intro i hi
        by_contra hi'
        exact hi (by simp [f, hz i hi']))
    _ = _ := by simp only [hg, ← tsum_subtype ({i | χ i = ψ} : Set ι)]

end AddChar
