/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.Character
public import TauCeti.Algebra.Lie.Sl2.HighestWeight
import TauCeti.Algebra.Lie.Sl2.WeightMultiplicity
import TauCeti.LinearAlgebra.Eigenspace.Finite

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
the multiplicity of `L(n) ≅ V(n)`. The second formula follows by summing the first along
`n, n + 2, n + 4, …`, together with the symmetry `d_(-i) = d_i`
(`TauCeti.finrank_eigenspace_toEnd_neg`).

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
  have hdom : IsDominantIntegral (slTwoPositiveBase K) (slTwoWeight (n : K)) := by
    rw [isDominantIntegral_iff_forall_coroot', slTwoPositiveBase_support]
    rintro i hi
    rw [Finset.mem_singleton.mp hi, coroot'_slTwoRootIndex, slTwoWeight_slTwoCartanGenerator]
    exact ⟨n, rfl⟩
  obtain ⟨φ⟩ := nonempty_lieModuleEquiv_irreducibleQuotient (K := K) (n := n)
  have key := coeff_formalCharacter_mul_weylDenominator_eq_isotypicMultiplicity (M := M)
    (slTwoPositiveBase K) hdom
  rw [← isotypicMultiplicity_eq_of_lieModuleEquiv_type φ, weylDenominator_slTwoPositiveBase,
    mul_sub, mul_one, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    AddMonoidAlgebra.coeff_mul_single_apply, ← sub_eq_add_neg, ← slTwoWeight_sub, sub_neg_eq_add,
    formalCharacter_coeff_slTwoWeight, formalCharacter_coeff_slTwoWeight, mul_one] at key
  omega

/-- Summing `TauCeti.Sl2Std.isotypicMultiplicity_add_finrank_eigenspace` along
`n, n + 2, …, n + 2(N - 1)`: `d_n = ∑_(k < N) m_(n+2k) + d_(n+2N)`. -/
private theorem finrank_eigenspace_eq_sum_add_finrank_eigenspace (n N : ℕ) :
    finrank K ((toEnd K (SpecialLinear.sl (Fin 2) K) M
        (SpecialLinear.singleSubSingle (0 : Fin 2) 1 1)).eigenspace (n : K)) =
      ∑ k ∈ Finset.range N,
          isotypicMultiplicity K (SpecialLinear.sl (Fin 2) K) M (Sl2Std K (n + 2 * k)) +
        finrank K ((toEnd K (SpecialLinear.sl (Fin 2) K) M
          (SpecialLinear.singleSubSingle (0 : Fin 2) 1 1)).eigenspace ((n + 2 * N : ℕ) : K)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hcast : ((n + 2 * N : ℕ) : K) + 2 = ((n + 2 * (N + 1) : ℕ) : K) := by push_cast; ring
    rw [ih, Finset.sum_range_succ, add_assoc,
      ← isotypicMultiplicity_add_finrank_eigenspace (n + 2 * N), hcast]

/-- **The eigenspace dimensions from the multiplicities.** In a finite-dimensional
`sl (Fin 2) K`-module, the dimension of the eigenspace of `h = E₀₀ - E₁₁` at an integer `i` is the
sum of the multiplicities of the standard modules `V(|i| + 2k)`, `k : ℕ`, the only ones having
`i` as a weight. -/
theorem finrank_eigenspace_eq_finsum_isotypicMultiplicity (i : ℤ) :
    finrank K ((toEnd K (SpecialLinear.sl (Fin 2) K) M
        (SpecialLinear.singleSubSingle (0 : Fin 2) 1 1)).eigenspace (i : K)) =
      ∑ᶠ k : ℕ, isotypicMultiplicity K (SpecialLinear.sl (Fin 2) K) M
        (Sl2Std K (i.natAbs + 2 * k)) := by
  -- By the symmetry `d_(-i) = d_i`, it suffices to treat `n = |i|`.
  have hi : finrank K ((toEnd K (SpecialLinear.sl (Fin 2) K) M
      (SpecialLinear.singleSubSingle (0 : Fin 2) 1 1)).eigenspace (i : K)) =
        finrank K ((toEnd K (SpecialLinear.sl (Fin 2) K) M
          (SpecialLinear.singleSubSingle (0 : Fin 2) 1 1)).eigenspace (i.natAbs : K)) := by
    rcases Int.natAbs_eq i with h | h
    · have hK : (i : K) = (i.natAbs : K) := by
        rw [congrArg (Int.cast : ℤ → K) h, Int.cast_natCast]
      rw [hK]
    · have hK : (i : K) = -(i.natAbs : K) := by
        rw [congrArg (Int.cast : ℤ → K) h, Int.cast_neg, Int.cast_natCast]
      rw [hK,
        ← finrank_eigenspace_toEnd_neg (isSl2Triple_single (R := K) (zero_ne_one' (Fin 2)))]
  rw [hi]
  -- `h` has finitely many eigenvalues, so `d_j = 0` for all large natural numbers `j`.
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp <| Nat.cofinite_eq_atTop ▸
    (toEnd K (SpecialLinear.sl (Fin 2) K) M
      (SpecialLinear.singleSubSingle (0 : Fin 2) 1 1)).eventually_cofinite_eigenspace_eq_bot
        (Nat.cast_injective (R := K))
  replace hB (j : ℕ) (hj : B ≤ j) : finrank K ((toEnd K (SpecialLinear.sl (Fin 2) K) M
      (SpecialLinear.singleSubSingle (0 : Fin 2) 1 1)).eigenspace (j : K)) = 0 := by
    rw [hB j hj, finrank_bot]
  -- Telescope `m_n + d_(n+2) = d_n` along `n, n + 2, …` until `d` vanishes.
  rw [finsum_eq_sum_of_support_subset (s := Finset.range B),
    finrank_eigenspace_eq_sum_add_finrank_eigenspace i.natAbs B, hB _ (by omega), add_zero]
  intro k hk
  rw [Function.mem_support] at hk
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra hkB
  have := isotypicMultiplicity_add_finrank_eigenspace (K := K) (M := M) (i.natAbs + 2 * k)
  rw [hB _ (by omega)] at this
  omega

end Sl2Std

end TauCeti
