/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Weighted.Basic
import TauCeti.LinearAlgebra.Basis.QuotientSpan
import TauCeti.LinearAlgebra.Submodule.Quotient

/-!
# Coordinates on weighted PBW quotients

The ordered PBW monomials of weight below the cutoff form a basis of the weighted
truncation quotient. Its coordinates are exactly the surviving PBW coefficients.
This makes dimensions and explicit quotient calculations accessible without choosing
an arbitrary basis of the finite target.

The basis is `Module.Basis.quotientSpanImage` for `Module.Basis.pbwBasis` and the monomials of
weight at least the cutoff.

## References

* N. Jacobson, *Lie Algebras*, Interscience (1962), Chapter V.
-/

public section

namespace Module.Basis

variable {R L ι : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LinearOrder ι]
  (b : Basis ι R L) (w : ι → ℕ)
  (hbracket : ∀ i j k, w k < w i + w j → b.repr ⁅b i, b j⁆ k = 0) (N : ℕ)

local notation "U" => _root_.UniversalEnvelopingAlgebra R L
local notation "Q" => U ⧸ b.weightedPBWIdeal w hbracket N

/-- The PBW monomials below the cutoff form a basis of the weighted quotient. -/
noncomputable def weightedPBWQuotientBasis :
    Basis {n : ι →₀ ℕ // Finsupp.weight w n < N} R Q :=
  ((b.pbwBasis.quotientSpanImage {n | N ≤ Finsupp.weight w n}).map
    (Submodule.quotEquivOfEqRestrictScalars _ (b.weightedPBWIdeal w hbracket N)
      (Submodule.ext fun a ↦ by
        rw [Submodule.restrictScalars_mem, mem_weightedPBWIdeal_iff, weightedPBWFiltration_def]))
    ).reindex (Equiv.subtypeEquivRight fun _ ↦ Nat.not_le)

/-- Each quotient basis vector is the class of the corresponding ordered PBW monomial. -/
@[simp]
theorem weightedPBWQuotientBasis_apply (n : {n : ι →₀ ℕ // Finsupp.weight w n < N}) :
    b.weightedPBWQuotientBasis w hbracket N n =
      Ideal.Quotient.mk (b.weightedPBWIdeal w hbracket N) (b.pbwBasis n) := by
  rw [weightedPBWQuotientBasis, reindex_apply, map_apply, quotientSpanImage_apply,
    Submodule.quotEquivOfEqRestrictScalars_mk, Ideal.Quotient.mk_eq_mk,
    Equiv.subtypeEquivRight_symm_apply_coe]

/-- Passing to the weighted quotient keeps precisely the PBW coefficients below the cutoff. -/
@[simp]
theorem weightedPBWQuotientBasis_repr_mk (a : U)
    (n : {n : ι →₀ ℕ // Finsupp.weight w n < N}) :
    (b.weightedPBWQuotientBasis w hbracket N).repr
      (Ideal.Quotient.mk (b.weightedPBWIdeal w hbracket N) a) n = b.pbwBasis.repr a n := by
  rw [← Ideal.Quotient.mk_eq_mk, weightedPBWQuotientBasis, repr_reindex_apply, map_repr,
    LinearEquiv.trans_apply, Submodule.quotEquivOfEqRestrictScalars_symm_mk,
    quotientSpanImage_repr_mk, Equiv.subtypeEquivRight_symm_apply_coe]

end Module.Basis
