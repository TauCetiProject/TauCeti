/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import TauCeti.Algebra.TemperleyLieb.Trace.Radical
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Algebra.TemperleyLieb.Category.Presentation
import TauCeti.QuantumGroups.QuantumInteger.Real

/-!
# The first trace radical in the discrete Jones tower

At loop value `δ = 2 cos (π / m)`, the trace radical vanishes on fewer than `m - 1` strands.
On `m - 1` strands the general trace-radical criterion applies because the quantum integers
`[1], …, [m - 1]` are units and `[m] = 0`. The radical is the line spanned by the Jones–Wenzl
projection `f_(m-1)`, so passing to the quotient lowers the Catalan dimension by one.

## References

* D. Penneys, *Unitary Quantum Symmetries Lite*, Chapter 4, Facts 4.4.14 (TB7).
-/

public section

open Real

namespace TauCeti.TemperleyLieb.IsMarkovTrace

/-- Over a field, if the quantum integers through `[n]` are units and `[n + 1]` vanishes,
the trace-radical quotient on `n` strands has dimension `catalan n - 1`. -/
theorem finrank_quotient_eq_catalan_sub_one_of_qInt_eq_zero {K : Type*} [Field K] {δ : K}
    {tr : ∀ n : ℕ, TemperleyLieb K δ n →ₗ[K] K} (htr : IsMarkovTrace K δ tr) {n : ℕ}
    (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt K δ k)) (hz : qInt K δ (n + 1) = 0) :
    Module.finrank K (htr.Quotient n) = catalan n - 1 := by
  have hne : jonesWenzl δ n ≠ 0 := by
    intro heq
    simpa [heq] using aug_jonesWenzl (δ := δ) n
  calc
    Module.finrank K (htr.Quotient n) =
        Module.finrank K (TemperleyLieb K δ n) -
          Module.finrank K ((htr.traceRadical n).restrictScalars K) :=
      Submodule.finrank_quotient (htr.traceRadical n)
    _ = catalan n - 1 := by
      rw [finrank_eq_catalan,
        htr.restrictScalars_traceRadical_eq_span_jonesWenzl_of_qInt_eq_zero h hz,
        finrank_span_singleton hne]

variable {m : ℕ} {δ : ℝ}
  {tr : ∀ n : ℕ, TemperleyLieb ℂ (δ : ℂ) n →ₗ[ℂ] ℂ}
  (htr : IsMarkovTrace ℂ (δ : ℂ) tr)

/-- At the discrete loop value `2 cos (π / m)`, the trace radical vanishes before level `m - 1`. -/
theorem traceRadical_eq_bot_of_eq_two_mul_cos_of_add_one_lt
    (hδ : δ = 2 * cos (π / m)) {n : ℕ} (hn : n + 1 < m) :
    (tr n).traceRadical (htr.map_mul_comm n) = ⊥ :=
  htr.traceRadical_eq_bot_of_qInt_pos fun _ hj ↦ by
    rw [hδ]
    exact qInt_two_mul_cos_pi_div_pos (Finset.mem_Icc.mp hj).1
      ((Finset.mem_Icc.mp hj).2.trans_lt hn)

private theorem isUnit_qInt_of_mem_Icc_sub_one_of_eq_two_mul_cos
    (hδ : δ = 2 * cos (π / m)) (j : ℕ) (hj : j ∈ Finset.Icc 1 (m - 1)) :
    IsUnit (qInt ℂ (δ : ℂ) j) := by
  obtain ⟨hjpos, hjle⟩ := Finset.mem_Icc.mp hj
  have hmap : qInt ℂ (δ : ℂ) j = ((qInt ℝ δ j : ℝ) : ℂ) :=
    (Complex.ofRealHom.map_qInt δ j).symm
  rw [hmap, hδ]
  exact (Complex.ofReal_ne_zero.mpr (qInt_two_mul_cos_pi_div_pos hjpos (by omega)).ne').isUnit

private theorem qInt_sub_one_add_one_eq_zero_of_eq_two_mul_cos
    (hm : 2 ≤ m) (hδ : δ = 2 * cos (π / m)) :
    qInt ℂ (δ : ℂ) (m - 1 + 1) = 0 := by
  have hindex : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
  have hmap : qInt ℂ (δ : ℂ) m = ((qInt ℝ δ m : ℝ) : ℂ) :=
    (Complex.ofRealHom.map_qInt δ m).symm
  rw [hindex, hmap, hδ, qInt_two_mul_cos_pi_div_eq_zero hm, Complex.ofReal_zero]

/-- At the discrete loop value `2 cos (π / m)`, the Jones quotient on `m - 1` strands has
complex dimension `catalan (m - 1) - 1`. -/
theorem finrank_quotient_eq_catalan_sub_one_of_two_le_of_eq_two_mul_cos
    (hm : 2 ≤ m) (hδ : δ = 2 * cos (π / m)) :
    Module.finrank ℂ (htr.Quotient (m - 1)) = catalan (m - 1) - 1 :=
  htr.finrank_quotient_eq_catalan_sub_one_of_qInt_eq_zero
    (isUnit_qInt_of_mem_Icc_sub_one_of_eq_two_mul_cos hδ)
    (qInt_sub_one_add_one_eq_zero_of_eq_two_mul_cos hm hδ)

/-- At `δ = 2 cos (π / m)`, the level `m - 1` trace radical is the complex line spanned by the
Jones–Wenzl projection `f_(m-1)`. -/
theorem restrictScalars_traceRadical_sub_one_eq_span_jonesWenzl_of_eq_two_mul_cos (hm : 2 ≤ m)
    (hδ : δ = 2 * cos (π / m)) :
    (htr.traceRadical (m - 1)).restrictScalars ℂ = ℂ ∙ jonesWenzl (δ : ℂ) (m - 1) :=
  htr.restrictScalars_traceRadical_eq_span_jonesWenzl_of_qInt_eq_zero
    (isUnit_qInt_of_mem_Icc_sub_one_of_eq_two_mul_cos hδ)
    (qInt_sub_one_add_one_eq_zero_of_eq_two_mul_cos hm hδ)

end TauCeti.TemperleyLieb.IsMarkovTrace
