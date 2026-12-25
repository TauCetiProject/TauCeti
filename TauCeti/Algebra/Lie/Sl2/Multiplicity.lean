/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.Character
public import TauCeti.Algebra.Lie.Sl2.HighestWeight
import TauCeti.Algebra.Lie.Sl2.TripleOrZero.EigenspaceMap

/-!
# The multiplicity of `V(n)` from the eigenspaces of `h`

Let `M` be a finite-dimensional module over `sl (Fin 2) K`, for `K` algebraically closed of
characteristic zero, and write `d_j` for the dimension of the eigenspace of
`h = E₀₀ - E₁₁` at `j`. This file computes the multiplicity `m_n` of the standard module
`V(n) = TauCeti.Sl2Std K n` in `M` (the finrank of the morphisms `V(n) → M`,
`LieModule.isotypicMultiplicity`) from these dimensions, and conversely:

* `m_n + d_(n+2) = d_n` for every `n : ℕ`, that is, `m_n = d_n - d_(n+2) ≥ 0`;
* `d_i = ∑_k m_(|i| + 2k)` for every `i : ℤ`.

Each `V(n)` has the weights `n, n - 2, …, -n`, each once, so the first formula says that the
summands with a weight `n` are those `V(n + 2k)`, and those with a weight `n + 2` are those with
`k ≥ 1`. The proof reads it off the formal character: multiplying it by the Weyl denominator
`1 - e^{-2}` of `sl₂` gives the coefficient `d_n - d_(n+2)` at the dominant weight `n`, which
Weyl-alternating inversion
(`TauCeti.coeff_formalCharacter_mul_weylDenominator_eq_isotypicMultiplicity`) identifies with
the multiplicity of `L(n) ≅ V(n)`. The space of vectors of weight `n` killed by `E₀₁` also has
dimension `d_n - d_(n+2)`, so the second formula follows from the first and
`TauCeti.IsSl2TripleOrZero.finrank_eigenspace_intCast_eq_finsum`, which expresses `d_i` through the
dimensions of these spaces.

These are the graded multiplicities of a module restricted to `sl₂` along a triple, in which the
dimensions `d_j` are the jumps of the weight filtration.

## Main results

* `TauCeti.Sl2Std.isotypicMultiplicity_add_finrank_eigenspace`: `m_n + d_(n+2) = d_n`.
* `TauCeti.Sl2Std.finrank_eigenspace_eq_finsum_isotypicMultiplicity`: `d_i = ∑_k m_(|i| + 2k)`.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §7.2.
* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §2.2.
-/

public section

open LieAlgebra LieModule Module

namespace TauCeti

namespace Sl2Std

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule (SpecialLinear.sl (Fin 2) K) M]
  [LieModule K (SpecialLinear.sl (Fin 2) K) M] [FiniteDimensional K M]

/-- **The multiplicity of `V(n)` is `d_n - d_(n+2)`.** In a finite-dimensional
`sl (Fin 2) K`-module, the multiplicity of `V(n)` plus the dimension of the eigenspace of
`h = E₀₀ - E₁₁` at `n + 2` is the dimension of its eigenspace at `n`. -/
theorem isotypicMultiplicity_add_finrank_eigenspace (n : ℕ) :
    isotypicMultiplicity K (SpecialLinear.sl (Fin 2) K) M (Sl2Std K n) +
        finrank K ((toEnd K (SpecialLinear.sl (Fin 2) K) M
          (SpecialLinear.singleSubSingle (0 : Fin 2) 1 1)).eigenspace ((n : K) + 2)) =
      finrank K ((toEnd K (SpecialLinear.sl (Fin 2) K) M
        (SpecialLinear.singleSubSingle (0 : Fin 2) 1 1)).eigenspace (n : K)) := by
  obtain ⟨φ⟩ := nonempty_lieModuleEquiv_irreducibleQuotient (K := K) (n := n)
  have key := coeff_formalCharacter_mul_weylDenominator_eq_isotypicMultiplicity (M := M)
    (slTwoPositiveBase K) (isDominantIntegral_slTwoWeight_natCast n)
  rw [← isotypicMultiplicity_eq_of_lieModuleEquiv_type φ,
    coeff_formalCharacter_mul_weylDenominator_slTwoWeight] at key
  omega

/-- **The eigenspace dimensions from the multiplicities.** In a finite-dimensional
`sl (Fin 2) K`-module, the dimension of the eigenspace of `h = E₀₀ - E₁₁` at an integer `i` is the
sum of the multiplicities of the standard modules `V(|i| + 2k)`, `k : ℕ`, the only ones having
`i` as a weight. -/
theorem finrank_eigenspace_eq_finsum_isotypicMultiplicity (i : ℤ) :
    finrank K ((toEnd K (SpecialLinear.sl (Fin 2) K) M
        (SpecialLinear.singleSubSingle (0 : Fin 2) 1 1)).eigenspace (i : K)) =
      ∑ᶠ k : ℕ, isotypicMultiplicity K (SpecialLinear.sl (Fin 2) K) M
        (Sl2Std K (i.natAbs + 2 * k)) := by
  have t := (isSl2Triple_single (R := K) (zero_ne_one' (Fin 2))).isSl2TripleOrZero
  rw [t.finrank_eigenspace_intCast_eq_finsum (K := K) (M := M) i]
  -- Both `m_n` and the dimension of the primitive vectors of weight `n` are `d_n - d_(n+2)`.
  refine finsum_congr fun k ↦ Nat.add_right_cancel
    ((t.finrank_ker_toEnd_e_inf_eigenspace_add_finrank_eigenspace_add_two_natCast _).trans
      (isotypicMultiplicity_add_finrank_eigenspace _).symm)

end Sl2Std

end TauCeti
