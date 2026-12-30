/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import TauCeti.Algebra.TemperleyLieb.Trace.Radical
import TauCeti.Algebra.TemperleyLieb.Category.Presentation
import TauCeti.Algebra.TemperleyLieb.Quotient.Positivity
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Counting

/-!
# The first trace radical in the discrete Jones tower

At loop value `δ = 2 cos (π / m)`, the trace radical vanishes on fewer than `m - 1` strands.
On `m - 1` strands the Jones quotient loses the single block corresponding to the strictly
increasing path on the half-line, as seen from `IsMarkovTrace.discreteQuotientEquiv`. The general
trace-radical criterion applies because `[1], …, [m - 1]` are units and `[m] = 0`. The kernel of the
quotient map is therefore spanned by the Jones–Wenzl projection `f_(m-1)`.

## References

* D. Penneys, *Unitary Quantum Symmetries Lite*, Chapter 4, Facts 4.4.14 (TB7).
-/

public section

open Real SimpleGraph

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

/-- At the discrete loop value `2 cos (π / m)`, the Jones quotient on `m - 1` strands has
complex dimension `catalan (m - 1) - 1`. -/
theorem finrank_quotient_eq_catalan_sub_one_of_two_le_of_eq_two_mul_cos
    (hm : 2 ≤ m) (hδ : δ = 2 * cos (π / m)) :
    Module.finrank ℂ (htr.Quotient (m - 1)) = catalan (m - 1) - 1 := by
  let _ : Fact (IsSelfAdjoint (δ : ℂ)) := ⟨Complex.conj_ofReal δ⟩
  rw [(htr.discreteQuotientEquiv hm hδ (m - 1)).toLinearEquiv.finrank_eq,
    finrank_pathAlgebra_of_fintype]
  obtain ⟨N, rfl⟩ : ∃ N, m = N + 2 := ⟨m - 2, by omega⟩
  -- The ballot counts still apply to every endpoint on the finite graph. The extra endpoint
  -- `N + 1` of the half-line contributes exactly one to the Catalan sum.
  -- Normalize the vertex type and its zero together because the base vertex depends on the bound.
  change (∑ v : Fin (N + 1), Fintype.card ((pathGraph (N + 1)).EndpointWalk 0 (N + 1) v) ^ 2) =
    catalan (N + 1) - 1
  calc
    _ = ∑ v : Fin (N + 1), halfCount (N + 1) v ^ 2 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      exact congrArg (· ^ 2) (card_endpointWalk_pathGraph_eq_halfCount v (by omega))
    _ = ∑ j ∈ Finset.range (N + 1), halfCount (N + 1) j ^ 2 :=
      Fin.sum_univ_eq_sum_range (fun j ↦ halfCount (N + 1) j ^ 2) (N + 1)
    _ = catalan (N + 1) - 1 := by
      have hsum : (∑ j ∈ Finset.range (N + 1), halfCount (N + 1) j ^ 2) + 1 =
          catalan (N + 1) := by
        simpa only [Finset.sum_range_succ (n := N + 1), halfCount_self, one_pow] using
          sum_halfCount_sq (N + 1)
      omega

/-- At `δ = 2 cos (π / m)`, the level `m - 1` trace radical is the complex line spanned by the
Jones–Wenzl projection `f_(m-1)`. -/
theorem restrictScalars_traceRadical_sub_one_eq_span_jonesWenzl_of_eq_two_mul_cos (hm : 2 ≤ m)
    (hδ : δ = 2 * cos (π / m)) :
    (htr.traceRadical (m - 1)).restrictScalars ℂ = ℂ ∙ jonesWenzl (δ : ℂ) (m - 1) := by
  have hq (j : ℕ) : qInt ℂ (δ : ℂ) j = ((qInt ℝ δ j : ℝ) : ℂ) :=
    (Complex.ofRealHom.map_qInt δ j).symm
  refine htr.restrictScalars_traceRadical_eq_span_jonesWenzl_of_qInt_eq_zero ?_ ?_
  · intro j hj
    rw [hq, hδ]
    have hpos := qInt_two_mul_cos_pi_div_pos (Finset.mem_Icc.mp hj).1
      ((Finset.mem_Icc.mp hj).2.trans_lt (by omega : m - 1 < m))
    exact (Complex.ofReal_ne_zero.mpr hpos.ne').isUnit
  · have hindex : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
    rw [hindex, hq, hδ, qInt_two_mul_cos_pi_div_eq_zero hm, Complex.ofReal_zero]

end TauCeti.TemperleyLieb.IsMarkovTrace
