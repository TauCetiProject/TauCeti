/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Analysis.Normed.Module.RademacherSum.ComplexSignHull

/-!
# From real signs to complex coefficients in Lᵖ

A common bound for all real sign sums of a finite family of complex-valued or
complex-vector-valued functions bounds every complex unit-disk multiplier, at cost `π / 2`,
for `1 ≤ p ≤ ∞`.
The functions need not be independent, symmetric, or measurable. This deterministic
comparison applies in particular to Paley–Walsh differences, whose amplitudes can depend on
earlier signs and therefore need not have a jointly sign-invariant law.

The coefficient decomposition is supplied by
`TauCeti.exists_sum_norm_le_and_sum_units_smul_eq_of_norm_le_one`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§3.2 and 4.2 (complex contraction and real-sign UMD bounds).
-/

public section

open MeasureTheory
open scoped Real ENNReal

namespace TauCeti

/-- A bound for every real sign sum gives a complex unit-disk multiplier bound with
factor `π / 2`, for every `1 ≤ p ≤ ∞` and every measure. -/
theorem eLpNorm_sum_smul_le_pi_div_two_mul_of_forall_units_smul_le
    {Ω ι E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {μ : Measure Ω} {p M : ℝ≥0∞} {s : Finset ι} (hp : 1 ≤ p) (f : ι → Ω → E)
    (hM : ∀ ε : ι → ℤˣ, eLpNorm (∑ i ∈ s, ε i • f i) p μ ≤ M)
    {c : ι → ℂ} (hc : ∀ i ∈ s, ‖c i‖ ≤ 1) :
    eLpNorm (∑ i ∈ s, c i • f i) p μ ≤ ENNReal.ofReal (π / 2) * M := by
  classical
  obtain ⟨w, hw, hwc⟩ := exists_sum_norm_le_and_sum_units_smul_eq_of_norm_le_one
    (fun i : s ↦ c i) (fun i ↦ hc i i.property)
  have hsign (ε : s → ℤˣ) : eLpNorm (∑ i : s, ε i • f i) p μ ≤ M := by
    have h := hM (fun i ↦ if h : i ∈ s then ε ⟨i, h⟩ else 1)
    rw [← Finset.sum_coe_sort s] at h
    convert h using 2
    apply Finset.sum_congr rfl
    intro i _
    rw [dite_eq_left i.property]
  rw [← Finset.sum_coe_sort s (fun i ↦ c i • f i),
    sum_smul_eq_sum_smul_sum_units_smul _ w hwc (fun i : s ↦ f i)]
  have hw' : ∑ ε, ‖w ε‖ₑ ≤ ENNReal.ofReal (π / 2) := by
    simp_rw [← ofReal_norm]
    rw [← ENNReal.ofReal_sum_of_nonneg fun ε _ ↦ norm_nonneg (w ε)]
    exact ENNReal.ofReal_le_ofReal hw
  calc
    _ ≤ ∑ ε, eLpNorm (w ε • ∑ i : s, ε i • f i) p μ := eLpNorm_sum_le hp
    _ ≤ ∑ ε, ‖w ε‖ₑ * eLpNorm (∑ i : s, ε i • f i) p μ :=
      Finset.sum_le_sum fun ε _ ↦
        eLpNorm_const_smul_le' (c := w ε) (f := ∑ i : s, ε i • f i)
    _ ≤ ∑ ε, ‖w ε‖ₑ * M :=
      Finset.sum_le_sum fun ε _ ↦ mul_le_mul' le_rfl (hsign ε)
    _ = (∑ ε, ‖w ε‖ₑ) * M := (Finset.sum_mul ..).symm
    _ ≤ ENNReal.ofReal (π / 2) * M := mul_le_mul' hw' le_rfl

end TauCeti
