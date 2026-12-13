/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.AddChar.WeilIndex.Norm
public import TauCeti.NumberTheory.LocalField.AddChar.WeilIndex.OrthogonalSum

/-!
# The Weil index of the negative of a form is the inverse

Let `K` be a nonarchimedean local field, `ψ` a nontrivial continuous additive character of `K` and
`Q` a quadratic form on `K^ι`. The Weil index of `-Q` is the complex conjugate of that of `Q`
(`AddChar.weilIndex_neg`), and a Weil index of a form with nondegenerate polar form has absolute
value one (`AddChar.norm_weilIndex`), so `γ_ψ(-Q) = γ_ψ(Q)⁻¹` (`AddChar.weilIndex_neg_eq_inv`).
For a degenerate polar form both sides are the junk value `0`, so this holds for every `Q`.

Combined with multiplicativity under orthogonal sums (`AddChar.weilIndex_orthogonalSum`), the
orthogonal sum `Q ⊕ -Q` of a form with nondegenerate polar form and its negative has Weil index
`1` (`AddChar.weilIndex_orthogonalSum_neg`).

## Main results

* `AddChar.weilIndex_neg_eq_inv`: `γ_ψ(-Q) = γ_ψ(Q)⁻¹`.
* `AddChar.weilIndex_mul_weilIndex_neg`: `γ_ψ(Q) γ_ψ(-Q) = 1` for nondegenerate `B_Q`.
* `AddChar.weilIndex_orthogonalSum_neg`: `γ_ψ(Q ⊕ -Q) = 1` for nondegenerate `B_Q`.

## References

* S. Kudla, *Notes on the local theta correspondence* (1996), I.4, pp. 17–18.
-/

public section

namespace AddChar

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace K] [BorelSpace K] {ψ : AddChar K Circle}

/-- **The Weil index of the negative form is the inverse**: `γ_ψ(-Q) = γ_ψ(Q)⁻¹`. When the polar
form of `Q` is degenerate, both sides are the junk value `0`. -/
theorem weilIndex_neg_eq_inv (hψ : Continuous ψ) (h1 : ψ ≠ 1) (Q : QuadraticForm K (ι → K)) :
    ψ.weilIndex (-Q) = (ψ.weilIndex Q)⁻¹ := by
  rw [weilIndex_neg hψ h1]
  by_cases hQ : (QuadraticMap.polarBilin Q).Nondegenerate
  · exact (Complex.inv_eq_conj (norm_weilIndex hψ h1 hQ)).symm
  · simp [weilIndex_eq_zero_of_not_nondegenerate hQ]

/-- For a form with nondegenerate polar form, `γ_ψ(Q) γ_ψ(-Q) = 1`. -/
theorem weilIndex_mul_weilIndex_neg (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    {Q : QuadraticForm K (ι → K)} (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) :
    ψ.weilIndex Q * ψ.weilIndex (-Q) = 1 := by
  have h0 : ψ.weilIndex Q ≠ 0 := by
    intro h
    simpa [h] using norm_weilIndex hψ h1 hQ
  rw [weilIndex_neg_eq_inv hψ h1, mul_inv_cancel₀ h0]

/-- The orthogonal sum `Q ⊕ -Q` of a form with nondegenerate polar form and its negative has Weil
index `1`. -/
theorem weilIndex_orthogonalSum_neg (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    {Q : QuadraticForm K (ι → K)} (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) :
    ψ.weilIndex (Q.orthogonalSum (-Q)) = 1 := by
  rw [weilIndex_orthogonalSum hψ h1, weilIndex_mul_weilIndex_neg hψ h1 hQ]

end AddChar
