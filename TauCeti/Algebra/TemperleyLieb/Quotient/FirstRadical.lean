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
import TauCeti.Combinatorics.Enumerative.Catalan.Basic
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Counting

/-!
# The first trace radical in the discrete Jones tower

At loop value `δ = 2 cos (π / m)`, the trace radical vanishes on fewer than `m - 1` strands.
On `m - 1` strands the Jones quotient loses the single block corresponding to the strictly
increasing path on the half-line, as seen from `IsMarkovTrace.discreteQuotientEquiv`. The kernel
of the quotient map is spanned by the Jones–Wenzl projection `f_(m-1)`, whose trace vanishes
because `[m] = 0`.

## References

* D. Penneys, *Unitary Quantum Symmetries Lite*, Chapter 4, Facts 4.4.14 (TB7).
-/

public section

open Real SimpleGraph

namespace TauCeti.TemperleyLieb.IsMarkovTrace

variable {m : ℕ} {δ : ℝ}
  {tr : ∀ n : ℕ, TemperleyLieb ℂ (δ : ℂ) n →ₗ[ℂ] ℂ}
  (htr : IsMarkovTrace ℂ (δ : ℂ) tr)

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
  have hf : jonesWenzl (δ : ℂ) (m - 1) ∈ htr.traceRadical (m - 1) := by
    have hu (j : ℕ) (hj : j ∈ Finset.Icc 1 (m - 1)) : IsUnit (qInt ℂ (δ : ℂ) j) := by
      rw [hq, hδ]
      have hpos := qInt_two_mul_cos_pi_div_pos (Finset.mem_Icc.mp hj).1
        ((Finset.mem_Icc.mp hj).2.trans_lt (by omega : m - 1 < m))
      exact (Complex.ofReal_ne_zero.mpr hpos.ne').isUnit
    have hindex : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
    have hzero : qInt ℝ δ m = 0 := by
      rw [hδ]
      exact qInt_two_mul_cos_pi_div_eq_zero hm
    apply (htr.jonesWenzl_mem_traceRadical_iff hu).2
    simp only [hindex, hq, hzero, Complex.ofReal_zero]
  have hne : jonesWenzl (δ : ℂ) (m - 1) ≠ 0 := by
    intro h
    have := congrArg aug h
    simp at this
  have hdim := ((htr.traceRadical (m - 1)).restrictScalars ℂ).finrank_quotient_add_finrank
  rw [finrank_eq_catalan] at hdim
  rw [(Submodule.Quotient.restrictScalarsEquiv ℂ (htr.traceRadical (m - 1))).finrank_eq,
    htr.finrank_quotient_eq_catalan_sub_one_of_two_le_of_eq_two_mul_cos hm hδ] at hdim
  have hpos := Nat.catalan_pos (m - 1)
  exact eq_span_singleton_of_mem_of_finrank_eq_one (by omega) hf hne

end TauCeti.TemperleyLieb.IsMarkovTrace
