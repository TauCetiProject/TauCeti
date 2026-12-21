/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.ModEq

import Mathlib.Combinatorics.Pigeonhole

/-!
# Selecting separated frequencies from a lacunary sequence

For a nonnegative sequence with successive ratio at least `A ≥ 1`, indices in one
residue class modulo `r` have frequency ratio at least `A ^ r`. A finite weighted
set of indices has a residue class containing at least `1 / r` of its total weight.
The weights may have either sign.

For `A > 1`, the open interval `(k i / A, A * k i)` contains no other frequency
of the original sequence. Together these results supply the frequency selection
and spectral isolation used to interpolate lacunary Fourier coefficients by
Riesz products: pass to a sufficiently separated residue class, retaining a
controlled share of the coefficient mass, while the strict spectral windows
exclude the frequencies outside that class.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, proof of Theorem 6.5.4, pp. 44–45.
-/

public section

namespace TauCeti

variable {k : ℕ → ℝ} {A : ℝ}

/-- Two increasing congruent indices in an `A`-lacunary nonnegative sequence have
frequency ratio at least `A ^ r`. The modulus may be zero: in that case the
congruence and strict index inequality cannot both hold. -/
theorem pow_mul_le_of_lacunary_modEq (hA : 1 ≤ A)
    (hstep : ∀ i, A * k i ≤ k (i + 1)) {r i j : ℕ} (hi : 0 ≤ k i) (hij : i < j)
    (hmod : i ≡ j [MOD r]) : A ^ r * k i ≤ k j := by
  have hr : r ≤ j - i := Nat.le_of_dvd (Nat.sub_pos_of_lt hij) hmod.dvd'
  have hgeom := geom_le (u := fun n ↦ k (i + n)) (zero_le_one.trans hA)
    (j - i) (fun n _ ↦ by simpa [Nat.add_assoc] using hstep (i + n))
  simp only [Nat.add_zero, Nat.add_sub_of_le hij.le] at hgeom
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA hr) hi).trans hgeom

/-- A strict lacunary spectral window contains no frequency other than its center.
No sign assumption on the sequence is needed: membership in the strict window
forces the center and the member to be positive. -/
theorem eq_of_mem_lacunary_window (hA : 1 ≤ A)
    (hstep : ∀ i, A * k i ≤ k (i + 1)) {i j : ℕ}
    (hlo : k i / A < k j) (hhi : k j < A * k i) : j = i := by
  have hlo' : k i < A * k j := by
    simpa only [mul_comm] using (div_lt_iff₀ (zero_lt_one.trans_le hA)).1 hlo
  have hi : 0 ≤ k i := by
    by_contra! hneg
    have hki := mul_le_of_one_le_left hneg.le hA
    have hj := hhi.trans_le hki
    have hkj := mul_le_of_one_le_left (hj.trans hneg).le hA
    linarith
  have hj : 0 ≤ k j := (div_nonneg hi (zero_le_one.trans hA)).trans hlo.le
  rcases lt_trichotomy j i with hji | rfl | hij
  · have hle : A * k j ≤ k i := by
      simpa using pow_mul_le_of_lacunary_modEq hA hstep hj hji Nat.modEq_one
    exact (not_lt_of_ge hle hlo').elim
  · rfl
  · have hle : A * k i ≤ k j := by
      simpa using pow_mul_le_of_lacunary_modEq hA hstep hi hij Nat.modEq_one
    exact (not_lt_of_ge hle hhi).elim

/-- Every finite weighted portion of an `A`-lacunary sequence, nonnegative on the given set, has a
subset retaining at least `1 / r` of the total weight, with frequency ratio at
least `A ^ r` between any two increasing selected indices.

The input may be any finite index set, not necessarily an initial segment. -/
theorem exists_lacunary_subset (hA : 1 ≤ A) (s : Finset ℕ) (hk : ∀ i ∈ s, 0 ≤ k i)
    (hstep : ∀ i, A * k i ≤ k (i + 1)) {r : ℕ} (hr : 0 < r)
    (w : ℕ → ℝ) :
    ∃ t ⊆ s, (∑ i ∈ s, w i) ≤ r * ∑ i ∈ t, w i ∧
      ∀ i ∈ t, ∀ j ∈ t, i < j → A ^ r * k i ≤ k j := by
  classical
  have hr' : (r : ℝ) ≠ 0 := by positivity
  obtain ⟨c, -, hweight⟩ :=
    Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum
      (s := s) (t := Finset.range r) (f := fun i ↦ i % r) (w := w)
      (b := (∑ i ∈ s, w i) / r)
      (fun i _ ↦ Finset.mem_range.2 (Nat.mod_lt i hr))
      (Finset.nonempty_range_iff.2 hr.ne') (by simp [nsmul_eq_mul, mul_div_cancel₀ _ hr'])
  refine ⟨s.filter (fun i ↦ i % r = c), Finset.filter_subset _ _, ?_, ?_⟩
  · exact (div_le_iff₀ (by positivity : (0 : ℝ) < r)).1 hweight |>.trans_eq (mul_comm _ _)
  · intro i hi j hj hij
    exact pow_mul_le_of_lacunary_modEq hA hstep (hk i (Finset.mem_filter.1 hi).1) hij
      ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)

end TauCeti
