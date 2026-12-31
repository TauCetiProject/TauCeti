/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Star.CuntzFamily
public import TauCeti.Analysis.CStarAlgebra.Multiplier.CompactOperator.Basic
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Multiplier
import TauCeti.Analysis.CStarAlgebra.Module.HilbertSum.CuntzFamily
import TauCeti.Analysis.CStarAlgebra.Multiplier.CompactOperator.Nondegenerate

/-!
# Cuntz families in stable multiplier algebras

Let `H` be an infinite-dimensional complex Hilbert space and `B` a C⋆-algebra on which the compact
operators `K(H)` act nondegenerately by multipliers, for instance `B = A ⊗min K(H)` for a
C⋆-algebra `A`, unital or not. Then `𝓜(ℂ, B)` contains Cuntz families of every finite nonzero size;
in particular it contains complete pairs of isometries.

Indeed `𝓜(ℂ, B)` is the algebra of adjointable operators on `B` as a right Hilbert module over
itself, and this module is the Hilbert direct sum of countably many copies of itself, on which
bijections `ι × ℕ ≃ ℕ` define Cuntz families (`TauCeti.hilbertSum.isCuntzFamily_extendByZero`).

## Main declarations

* `NonUnitalStarAlgHom.IsMultiplierNondegenerate.exists_isCuntzFamily`: Cuntz families in `𝓜(ℂ, B)`.
* `TauCeti.MinTensorProduct.exists_isCuntzFamily_multiplier`: Cuntz families in `𝓜(A ⊗ K(H))`.
* `TauCeti.hasCompletePair_multiplier_compactOperatorIdeal`,
  `TauCeti.MinTensorProduct.hasCompletePair_multiplier`: `𝓜(K(H))` and `𝓜(A ⊗ K(H))` contain a
  complete pair of isometries.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Cambridge University Press
  (1998), Sections 12.2 and 15.6.
-/

public section

open TauCeti
open scoped MultiplierAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (ι : Type*) [Fintype ι] [Nonempty ι]

/-- If the compact operators on a zero or infinite-dimensional Hilbert space act nondegenerately on
`B` by multipliers, then `𝓜(ℂ, B)` contains a Cuntz family indexed by any nonempty finite type. -/
theorem NonUnitalStarAlgHom.IsMultiplierNondegenerate.exists_isCuntzFamily
    {B : Type*} [NonUnitalCStarAlgebra B] {ρ : compactOperatorIdeal ℂ H →⋆ₙₐ[ℂ] 𝓜(ℂ, B)}
    (hρ : ρ.IsMultiplierNondegenerate) (hH : Subsingleton H ∨ ¬ FiniteDimensional ℂ H) :
    ∃ s : ι → 𝓜(ℂ, B), IsCuntzFamily s := by
  let := CStarAlgebra.spectralOrder B
  have := CStarAlgebra.spectralOrderedRing B
  obtain ⟨U⟩ := hρ.nonempty_unitary_hilbertSum hH
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ι × ℕ) (β := ℕ)
  exact ⟨_, (hilbertSum.isCuntzFamily_extendByZero e).map
    (U.conjStarAlgEquiv.trans (AdjointableMap.multiplierMulOppositeStarAlgEquiv B))⟩

/-- For every C⋆-algebra `A` and every zero or infinite-dimensional Hilbert space `H`, the
multiplier algebra of `A ⊗min K(H)` contains a Cuntz family indexed by any nonempty finite type.
For `Fin 2` this is a complete pair of isometries. -/
theorem TauCeti.MinTensorProduct.exists_isCuntzFamily_multiplier (A : Type*)
    [NonUnitalCStarAlgebra A] (hH : Subsingleton H ∨ ¬ FiniteDimensional ℂ H) :
    ∃ s : ι → 𝓜(ℂ, MinTensorProduct A (compactOperatorIdeal ℂ H)), IsCuntzFamily s :=
  (isMultiplierNondegenerate_includeRightMultiplier A _).exists_isCuntzFamily ι hH

section HasCompletePair

omit [Fintype ι] [Nonempty ι]

namespace TauCeti

/-- For a zero or infinite-dimensional Hilbert space `H`, the multiplier algebra of `K(H)` contains
a complete pair of isometries. -/
theorem hasCompletePair_multiplier_compactOperatorIdeal
    (hH : Subsingleton H ∨ ¬ FiniteDimensional ℂ H) :
    HasCompletePair 𝓜(ℂ, compactOperatorIdeal ℂ H) :=
  ⟨NonUnitalStarAlgHom.isMultiplierNondegenerate_coeHom.exists_isCuntzFamily (Fin 2) hH⟩

/-- For every C⋆-algebra `A` and every zero or infinite-dimensional Hilbert space `H`, the
multiplier algebra of `A ⊗min K(H)` contains a complete pair of isometries. -/
theorem MinTensorProduct.hasCompletePair_multiplier (A : Type*) [NonUnitalCStarAlgebra A]
    (hH : Subsingleton H ∨ ¬ FiniteDimensional ℂ H) :
    HasCompletePair 𝓜(ℂ, MinTensorProduct A (compactOperatorIdeal ℂ H)) :=
  ⟨exists_isCuntzFamily_multiplier (Fin 2) A hH⟩

end TauCeti

end HasCompletePair
