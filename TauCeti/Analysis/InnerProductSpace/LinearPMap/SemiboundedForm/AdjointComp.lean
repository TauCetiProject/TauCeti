/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm.OfLinearPMap
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm.Representation

/-!
# Closed forms from a factorization `A - γ = S†S`

Let `S` be a closed densely defined operator between Hilbert spaces over `ℝ` or `ℂ` with
`S†S = A - γ`. Then the closed form `⟪S u, S v⟫ + γ * ⟪u, v⟫` on the domain of `S` represents `A`.
Since a closed form is determined by its operator, it is the only closed form that represents `A`.

With `S` the square root of `A - γ` this is the second representation theorem, over `ℂ` in
`TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm.SquareRoot` and over `ℝ` in
`TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm.SquareRoot.Real`.

## Main results

* `TauCeti.SemiboundedForm.operator_ofLinearPMap_of_adjointComp_eq`: the form of `S` represents `A`.
* `TauCeti.SemiboundedForm.eq_ofLinearPMap_of_adjointComp_eq`: a closed form that represents `A` is
  the form of `S`.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Springer (1995), Chapter VI, §2.6.
-/

public section

namespace TauCeti.SemiboundedForm

variable {𝕜 H F : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] {S : H →ₗ.[𝕜] F} {γ : ℝ}

/-- If `S†S = A - γ`, then the form `⟪S u, S v⟫ + γ * ⟪u, v⟫` represents `A`. -/
theorem operator_ofLinearPMap_of_adjointComp_eq {A : H →ₗ.[𝕜] H}
    (hd : Dense ((ofLinearPMap S γ).domain : Set H))
    (h : S.adjointComp = A.subScalar (γ : 𝕜)) : (ofLinearPMap S γ).operator hd = A := by
  rw [operator_ofLinearPMap S γ (by rwa [ofLinearPMap_domain] at hd), h,
    LinearPMap.subScalar_subScalar, add_neg_cancel, LinearPMap.subScalar_zero]

/-- **A closed form from a factorization of its operator**: if a closed form `q` represents `A` and
`S†S = A - γ` for a closed `S`, then `q` is the form `⟪S u, S v⟫ + γ * ⟪u, v⟫` on the domain of
`S`. The domain of `S` is dense because it contains that of `A`. -/
theorem eq_ofLinearPMap_of_adjointComp_eq [CompleteSpace F] {q : SemiboundedForm 𝕜 H}
    (hq : q.IsClosed) (hd : Dense (q.domain : Set H)) (hS : S.IsClosed)
    (h : S.adjointComp = (q.operator hd).subScalar (γ : 𝕜)) : q = ofLinearPMap S γ :=
  have hle : (q.operator hd).domain ≤ S.domain := by
    simpa [h] using S.adjointComp_domain_le
  have hd' : Dense ((ofLinearPMap S γ).domain : Set H) := by
    rw [ofLinearPMap_domain]
    exact (q.isSelfAdjoint_operator hd hq).dense_domain.mono hle
  eq_of_operator_eq hq ((isClosed_ofLinearPMap_iff S γ).2 hS) hd hd'
    (operator_ofLinearPMap_of_adjointComp_eq hd' h).symm

end TauCeti.SemiboundedForm
