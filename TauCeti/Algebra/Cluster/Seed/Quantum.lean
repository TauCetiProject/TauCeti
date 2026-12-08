/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.Compatibility
public import TauCeti.Algebra.Cluster.Seed.Exchange
public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import Mathlib.Data.Rat.Cast.CharZero

/-!
# Ordinary quantum seeds

Inside the scalar system over the integral Laurent ring, ordinary quantum seeds
have binary exchange polynomials and compatibility weights equal to the chosen
positive symmetrizer. They have full column rank and retain both defining
conditions under the same seed mutation used for polynomial exchanges.

## References

* A. Berenstein and A. Zelevinsky, *Quantum cluster algebras*, Advances in Mathematics
  195 (2005), Definitions 3.1 and 4.5, Propositions 3.3 and 4.7.
-/

public section

namespace TauCeti.Seed

variable {I K D : Type*} [Fintype I] [DecidableEq I] [DivisionRing D]
  [Algebra (LaurentPolynomial ℤ) D] {row : K ↪ I}

variable {s t : Seed (CoefficientSystem.trivial (LaurentPolynomial ℤ)) row
  (LaurentPolynomial.genericUnit ℤ) D}

/-- An ordinary quantum seed has binary exchanges and the chosen symmetrizer
as its compatibility weights. Its scalar parameter is the generic Laurent unit. -/
def IsOrdinaryQuantum (s : Seed (CoefficientSystem.trivial (LaurentPolynomial ℤ)) row
    (LaurentPolynomial.genericUnit ℤ) D) : Prop :=
  s.state.IsBinary ∧ s.weights = s.state.exchange.symmetrizer

/-- The two conditions for belonging to the ordinary quantum sector. -/
theorem isOrdinaryQuantum_iff :
    s.IsOrdinaryQuantum ↔ s.state.IsBinary ∧ s.weights = s.state.exchange.symmetrizer :=
  (Iff.rfl)

/-- Ordinary quantum seeds are admissible by positive compatibility. -/
theorem IsOrdinaryQuantum.admissible (hs : s.IsOrdinaryQuantum) : s.Admissible :=
  s.admissible_of_weights_eq_symmetrizer (isOrdinaryQuantum_iff.mp hs).2

/-- The extended columns of an ordinary quantum seed are rationally independent. -/
theorem IsOrdinaryQuantum.linearIndependent_col (hs : s.IsOrdinaryQuantum) :
    LinearIndependent ℚ (s.state.exchange.matrix.map (Int.castRingHom ℚ)).col := by
  apply (s.compatibility.map (Int.castRingHom ℚ)).linearIndependent
  rw [(isOrdinaryQuantum_iff.mp hs).2]
  exact fun k ↦ Int.cast_ne_zero.mpr (s.state.exchange.symmetrizer_pos k).ne'

/-- If the source seed is ordinary quantum, its mutation remains ordinary quantum. -/
theorem IsOrdinaryQuantum.mutation [DecidableEq K] (hs : s.IsOrdinaryQuantum)
    {k : K} (h : s.IsMutation k t) : t.IsOrdinaryQuantum := by
  obtain ⟨hb, hw⟩ := isOrdinaryQuantum_iff.mp hs
  refine isOrdinaryQuantum_iff.mpr ⟨?_, h.weights_eq_symmetrizer_iff.mpr hw⟩
  rw [h.state_eq]
  exact hb.mutation ((CoefficientSystem.trivial (LaurentPolynomial ℤ)).isNormalized_iff.mpr
    (CoefficientSystem.trivial_normalizer _)) k

/-- Mutation preserves and reflects the ordinary quantum conditions. -/
theorem IsMutation.isOrdinaryQuantum_iff [DecidableEq K] {k : K} (h : s.IsMutation k t) :
    t.IsOrdinaryQuantum ↔ s.IsOrdinaryQuantum :=
  ⟨fun ht ↦ ht.mutation h.symm, fun hs ↦ hs.mutation h⟩

end TauCeti.Seed
