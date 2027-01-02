/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
import TauCeti.RingTheory.DiscreteValuationRing.DifferenceEquation

/-!
# Difference equations over the completed maximal unramified extension

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension, and `σ` the arithmetic Frobenius of `Breve E`. Every difference polynomial
`x ↦ ∑ᵢ aᵢ σⁱ(x)` over `Breve E` with a nonzero coefficient is surjective on `Breve E`. This holds
in both characteristics.

## Main results

* `Finset.surjective_sum_mul_iterate_frobenius_breve`: surjectivity of
  `x ↦ ∑ᵢ aᵢ σⁱ(x)` when a coefficient is nonzero.

## References

* K. S. Kedlaya, *A p-adic local monodromy theorem*, Ann. of Math. 160 (2004),
  Proposition 3.17.
-/

public section

open Function ValuativeRel

namespace Finset

open TauCeti TauCeti.MaxUnramifiedCompletion

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-- **Difference polynomials are surjective on `Breve E`.** Let `σ` be the arithmetic Frobenius of
`Breve E`. If some `aᵢ` with `i ∈ s` is nonzero, then `x ↦ ∑ i ∈ s, aᵢ σⁱ(x)` is surjective. -/
theorem surjective_sum_mul_iterate_frobenius_breve (s : Finset ℕ) (a : ℕ → Breve E)
    (ha : ∃ i ∈ s, a i ≠ 0) :
    Surjective fun x : Breve E ↦ ∑ i ∈ s, a i * (MaxUnramifiedCompletion.frobenius E)^[i] x :=
  of_integer_breve (E := E) fun hσ hf hφ h ↦ by
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
    obtain ⟨ϖ, hϖ, hφϖ, -⟩ := h hπ
    exact IsDiscreteValuationRing.surjective_sum_mul_iterate hσ hf hφ hϖ hφϖ s a ha

end Finset
