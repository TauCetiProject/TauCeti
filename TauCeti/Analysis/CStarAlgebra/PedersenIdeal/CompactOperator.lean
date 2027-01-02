/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.FiniteRange
public import TauCeti.Analysis.CStarAlgebra.Ideal.Basic
public import TauCeti.Analysis.CStarAlgebra.PedersenIdeal
public import TauCeti.Analysis.Normed.Operator.Compact.Calkin
import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.RangeProjection
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Analysis.Normed.Operator.Compact.OrthogonalProjection

/-!
# The Pedersen ideal of the compact operators

For a complex Hilbert space `H`, the Pedersen ideal of the C⋆-algebra
`K(H) = ↥(TauCeti.compactOperatorIdeal ℂ H)` of compact operators consists exactly of the
finite-rank operators (`TauCeti.mem_pedersenIdeal_compactOperatorIdeal_iff`). A finite-rank
operator `T` is `P * T` for the orthogonal projection `P` onto its finite-dimensional range, and
`P` lies in the Pedersen ideal as every projection does. Conversely, the finite-rank operators form
a two-sided ideal of `K(H)` which is dense, because every compact operator is a norm limit of
finite-rank operators; so it contains the Pedersen ideal, the smallest dense two-sided ideal.

Since the Pedersen ideal is dense, its norm closure is all of `K(H)`. So the algebraic ideal
`Ped(K(H))` is strictly smaller than its closure as soon as some compact operator on `H` has
infinite rank.

## Main declarations

* `TauCeti.mem_pedersenIdeal_compactOperatorIdeal_iff` and
  `TauCeti.coe_pedersenIdeal_compactOperatorIdeal`: `Ped(K(H))` is the set of finite-rank
  operators.

## References

* B. Blackadar, *Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras*, II.5.2.5.
* G. K. Pedersen, *C⋆-Algebras and their Automorphism Groups*, 5.6.
-/

public section

namespace TauCeti

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The Pedersen ideal of `K(H)`.** A compact operator on a complex Hilbert space lies in the
Pedersen ideal of `K(H)` exactly when it has finite rank. -/
@[simp]
theorem mem_pedersenIdeal_compactOperatorIdeal_iff {T : compactOperatorIdeal ℂ H} :
    T ∈ pedersenIdeal (compactOperatorIdeal ℂ H) ↔
      ((T : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange := by
  constructor
  · intro hT
    -- The finite-rank compact operators form a two-sided ideal of `K(H)`.
    let J : TwoSidedIdeal (compactOperatorIdeal ℂ H) := TwoSidedIdeal.mk'
      {T | ((T : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange} (by simp)
      (fun hS hT ↦ by simpa using hS.add hT) (fun hT ↦ by simpa using hT.neg)
      (fun {S _} hT ↦ by
        simpa [Module.End.mul_eq_comp] using hT.comp_left ((S : H →L[ℂ] H) : H →ₗ[ℂ] H))
      (fun {_ T} hS ↦ by
        simpa [Module.End.mul_eq_comp] using hS.comp_right ((T : H →L[ℂ] H) : H →ₗ[ℂ] H))
    -- It is dense, since every compact operator is a limit of finite-rank operators.
    have hJ : Dense (J : Set (compactOperatorIdeal ℂ H)) := by
      intro S
      refine closure_subtype.mpr (closure_mono ?_
        (mem_compactOperatorIdeal.mp S.property).mem_closure_setOf_hasFiniteRange)
      intro R hR
      exact ⟨⟨R, mem_compactOperatorIdeal.mpr hR.isCompactOperator⟩,
        (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr hR, rfl⟩
    exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp (pedersenIdeal_le_of_dense hJ hT)
  · intro hT
    -- `T = P * T` for the orthogonal projection `P` onto the finite-dimensional range of `T`.
    set U := LinearMap.range ((T : H →L[ℂ] H) : H →ₗ[ℂ] H)
    have : FiniteDimensional ℂ U := .of_fg hT
    let P : compactOperatorIdeal ℂ H :=
      ⟨U.starProjection, mem_compactOperatorIdeal.mpr U.isCompactOperator_starProjection⟩
    have hPproj : IsStarProjection P :=
      ⟨Subtype.ext isStarProjection_starProjection.isIdempotentElem,
        Subtype.ext isStarProjection_starProjection.isSelfAdjoint⟩
    have hPT : P * T = T := Subtype.ext (ContinuousLinearMap.starProjection_range_comp _)
    exact hPT ▸ (pedersenIdeal _).mul_mem_right _ _ hPproj.mem_pedersenIdeal

/-- The Pedersen ideal of `K(H)` is the set of finite-rank compact operators. -/
@[simp]
theorem coe_pedersenIdeal_compactOperatorIdeal :
    (pedersenIdeal (compactOperatorIdeal ℂ H) : Set (compactOperatorIdeal ℂ H)) =
      {T : compactOperatorIdeal ℂ H | ((T : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange} :=
  Set.ext fun _ ↦ mem_pedersenIdeal_compactOperatorIdeal_iff

end TauCeti
