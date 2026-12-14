/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Quotient.Shift
public import TauCeti.RingTheory.TraceFunctional.CommutingSquare

/-!
# Commuting squares in the Jones quotient tower

Adding a first strand commutes with closing the last one. Hence the shifted and ordinary
copies of consecutive stages form commuting squares for the normalized trace. The result
holds over a field at any nonzero loop parameter and in particular for the positive Jones
quotients, even before their inclusion graph stabilizes.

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
  have h₀ := (tr n).quotientTrace_nondegenerate_range (htr.map_mul_comm n) f (σ := τ)
    (fun a ha ↦ by simpa [τ, f, hδ] using ha)
  have h₁ := htr.smul_quotientTrace_nondegenerate_range_quotientStrandIncl hδ (n + 1)
  have h₂ := (tr (n + 1)).quotientTrace_nondegenerate_range (htr.map_mul_comm (n + 1))
    (htr.quotientShift (n + 1)) (σ := τ) (fun a ha ↦ by simpa [τ, hδ] using ha)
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

variable {δ : ℝ}
  {tr : ∀ n : ℕ, TemperleyLieb ℂ (δ : ℂ) n →ₗ[ℂ] ℂ} (htr : IsMarkovTrace ℂ (δ : ℂ) tr)
  [hδ : Fact (δ ∈ jonesLoopParameters)]

/-- **The two-row Jones quotient tower commutes.** Inside `Q_(n+2)` the shifted copy of
`Q_(n+1)` and the ordinary copy of `Q_(n+1)` form a commuting square over their common
shifted copy of `Q_n`, for the normalized Markov trace. This holds even before the
inclusion graph stabilizes. -/
theorem isCommutingSquare_quotientShift (n : ℕ) :
    Subalgebra.IsCommutingSquare
      ((htr.quotientStrandIncl (n + 1)).comp (htr.quotientShift n)).range
      (htr.quotientShift (n + 1)).range (htr.quotientStrandIncl (n + 1)).range
      (htr.normalizedQuotientTrace hδ.out (n + 2)).toLinearMap := by
  rw [toLinearMap_normalizedQuotientTrace]
  exact htr.isCommutingSquare_quotientShift_of_ne_zero
    (isUnit_of_mem_jonesLoopParameters hδ.out).ne_zero n

end TauCeti.TemperleyLieb.IsMarkovTrace
