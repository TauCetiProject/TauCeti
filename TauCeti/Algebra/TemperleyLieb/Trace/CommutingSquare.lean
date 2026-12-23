/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Trace.Expectation
public import TauCeti.RingTheory.TraceFunctional.CommutingSquare

/-!
# Commuting squares in the algebraic trace quotient tower

Over a field with `δ ≠ 0`, the quotient expectation is last-strand closure scaled by
`δ⁻¹`. It commutes with adding a first strand, so the shifted and ordinary rows form
commuting squares for the normalized trace `δ⁻ⁿ tr` at every level.

## References

* V. F. R. Jones, *Index for subfactors*, Invent. Math. 72 (1983), 1–25, §§4–5.
* V. F. R. Jones and V. S. Sunder, *Introduction to subfactors*, LMS Lecture Note Series 234,
  Cambridge University Press, 1997, §5.1.
-/

public section

namespace TauCeti.TemperleyLieb.IsMarkovTrace

/-- The ordinary and shifted rows form a commuting square over their common shifted
corner for the algebraic normalized quotient trace. -/
theorem isCommutingSquare_quotientShift_of_ne_zero {K : Type*} [Field K] {δ : K}
    {tr : ∀ n : ℕ, TemperleyLieb K δ n →ₗ[K] K} (htr : IsMarkovTrace K δ tr)
    (hδ : δ ≠ 0) (n : ℕ) :
    Subalgebra.IsCommutingSquare
      ((htr.quotientStrandIncl (n + 1)).comp (htr.quotientShift n)).range
      (htr.quotientShift (n + 1)).range (htr.quotientStrandIncl (n + 1)).range
      ((δ ^ (n + 2))⁻¹ • (tr (n + 2)).quotientTrace (htr.map_mul_comm (n + 2))) := by
  let τ := (δ ^ (n + 2))⁻¹ • (tr (n + 2)).quotientTrace (htr.map_mul_comm (n + 2))
  let f := (htr.quotientStrandIncl (n + 1)).comp (htr.quotientShift n)
  have hA : f.range ≤ (htr.quotientStrandIncl (n + 1)).range := AlgHom.range_comp_le_range _ _
  have hS := htr.range_quotientStrandIncl_comp_quotientShift_le n
  have hu := isUnit_iff_ne_zero.mpr hδ
  have h₀ := htr.smul_quotientTrace_nondegenerate_range_quotientStrandIncl_comp_quotientShift hu n
  have h₁ := htr.smul_quotientTrace_nondegenerate_range_quotientStrandIncl hu (n + 1)
  have h₂ := htr.smul_quotientTrace_nondegenerate_range_quotientShift hu (n + 1)
  simp only [Ring.inverse_eq_inv] at h₀ h₁ h₂
  have hτ (a b) : τ (a * b) = τ (b * a) := by
    simp only [τ, LinearMap.smul_apply, LinearMap.quotientTrace_mul_comm _ _ a b]
  refine Subalgebra.IsCommutingSquare.symm h₀ h₁ h₂ hτ hS ?_
  refine (Subalgebra.isCommutingSquare_iff_forall_mem h₀ h₂ hS).mpr ?_
  intro z hz
  rw [← Subalgebra.traceExpectation_traceExpectation_of_le h₀ h₁ hA z]
  refine (Subalgebra.traceExpectation_of_mem h₀ ?_).symm
  obtain ⟨x, rfl⟩ := (htr.quotientShift (n + 1)).mem_range.mp hz
  rw [htr.traceExpectation_range_quotientStrandIncl_of_ne_zero hδ,
    quotientExpectation_quotientShift, ← AlgHom.comp_apply]
  exact f.mem_range_self _

end TauCeti.TemperleyLieb.IsMarkovTrace
