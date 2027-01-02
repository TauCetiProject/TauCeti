/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import TauCeti.Algebra.TemperleyLieb.Trace.Radical
import Mathlib.LinearAlgebra.Dimension.Localization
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

/-- Over an integral domain, if the quantum integers through `[n]` are units and `[n + 1]`
vanishes, the trace-radical quotient on `n` strands has rank `catalan n - 1`. -/
theorem finrank_quotient_eq_catalan_sub_one_of_qInt_eq_zero {K : Type*} [CommRing K] [IsDomain K]
    {δ : K}
    {tr : ∀ n : ℕ, TemperleyLieb K δ n →ₗ[K] K} (htr : IsMarkovTrace K δ tr) {n : ℕ}
    (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt K δ k)) (hz : qInt K δ (n + 1) = 0) :
    Module.finrank K (htr.Quotient n) = catalan n - 1 := by
  have hspan : Module.finrank K (K ∙ jonesWenzl δ n) = 1 :=
    (LinearEquiv.toSpanNonzeroSingleton K _ _ (jonesWenzl_ne_zero n)).finrank_eq.symm.trans
      (Module.finrank_self K)
  calc
    Module.finrank K (htr.Quotient n) =
        Module.finrank K (TemperleyLieb K δ n) - Module.finrank K (htr.traceRadical n) :=
      Submodule.finrank_quotient (htr.traceRadical n)
    _ = Module.finrank K (TemperleyLieb K δ n) -
        Module.finrank K ((htr.traceRadical n).restrictScalars K) :=
      congrArg (Module.finrank K (TemperleyLieb K δ n) - ·)
        ((Submodule.restrictScalarsEquiv K (TemperleyLieb K δ n) _
          (htr.traceRadical n)).restrictScalars K).finrank_eq.symm
    _ = catalan n - 1 := by
      rw [finrank_eq_catalan,
        htr.restrictScalars_traceRadical_eq_span_jonesWenzl_of_qInt_eq_zero h hz,
        hspan]

variable {m : ℕ} {δ : ℝ}
  {tr : ∀ n : ℕ, TemperleyLieb ℂ (δ : ℂ) n →ₗ[ℂ] ℂ}
  (htr : IsMarkovTrace ℂ (δ : ℂ) tr)

/-- At the discrete loop value `2 cos (π / m)`, the trace radical vanishes before level `m - 1`. -/
theorem traceRadical_eq_bot_of_eq_two_mul_cos_of_add_one_lt
    (hδ : δ = 2 * cos (π / m)) {n : ℕ} (hn : n + 1 < m) : htr.traceRadical n = ⊥ :=
  htr.traceRadical_eq_bot_of_qInt_pos fun _ hj ↦ by
    rw [hδ]
    exact qInt_two_mul_cos_pi_div_pos (Finset.mem_Icc.mp hj).1
      ((Finset.mem_Icc.mp hj).2.trans_lt hn)

/-- At the discrete loop value `2 cos (π / m)`, the Jones quotient on `m - 1` strands has
complex dimension `catalan (m - 1) - 1`. -/
theorem finrank_quotient_eq_catalan_sub_one_of_two_le_of_eq_two_mul_cos
    (hm : 2 ≤ m) (hδ : δ = 2 * cos (π / m)) :
    Module.finrank ℂ (htr.Quotient (m - 1)) = catalan (m - 1) - 1 := by
  subst δ
  apply htr.finrank_quotient_eq_catalan_sub_one_of_qInt_eq_zero
  · intro j hj
    obtain ⟨hjpos, hjle⟩ := Finset.mem_Icc.mp hj
    exact isUnit_qInt_ofReal_two_mul_cos_pi_div hjpos (by omega)
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
    exact qInt_ofReal_two_mul_cos_pi_div_eq_zero hm

/-- At `δ = 2 cos (π / m)`, the level `m - 1` trace radical is the complex line spanned by the
Jones–Wenzl projection `f_(m-1)`. -/
theorem restrictScalars_traceRadical_sub_one_eq_span_jonesWenzl_of_eq_two_mul_cos (hm : 2 ≤ m)
    (hδ : δ = 2 * cos (π / m)) :
    (htr.traceRadical (m - 1)).restrictScalars ℂ = ℂ ∙ jonesWenzl (δ : ℂ) (m - 1) := by
  subst δ
  apply htr.restrictScalars_traceRadical_eq_span_jonesWenzl_of_qInt_eq_zero
  · intro j hj
    obtain ⟨hjpos, hjle⟩ := Finset.mem_Icc.mp hj
    exact isUnit_qInt_ofReal_two_mul_cos_pi_div hjpos (by omega)
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
    exact qInt_ofReal_two_mul_cos_pi_div_eq_zero hm

end TauCeti.TemperleyLieb.IsMarkovTrace
