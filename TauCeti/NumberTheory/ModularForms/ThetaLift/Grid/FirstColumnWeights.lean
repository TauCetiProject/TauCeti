/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.AuxiliaryModulus
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.QuotientCard

/-!
# Change of modulus for the first-column lift weights

The first column of the twisted grid uses the modulus with auxiliary exponent one,
whereas its point data for the period comparison are read at the common deep modulus.
The ratio of the two products of general linear group orders depends only on the
auxiliary ideal, depth and node ranks, not on the twist.

## Provenance

* The weight comparison in `New.Data.exists_diagonalPeriodForm_transposedChain_eq`, via
  `New.Data.exists_triangleGLCard_eq_mul_levelIndex`, in
  `grh/src/New/Determinant/AuxiliaryForms/GridFirstColumns.lean` of `grh-lean`
  (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0).
* Ports the approach of @sqrt-of-2,
  [Tau Ceti PR #51682](https://github.com/TauCetiProject/TauCeti/pull/51682).
-/

public section

open Matrix NumberField NumberField.IsCMField TauCeti.GlobalNumberFields
open scoped NNReal NumberField

namespace TauCeti.OneSidedBound.AdmissibleData

/-- The product of the full residue group orders at the deep grid modulus is the
product at the first-column modulus times a single power of the auxiliary ideal norm.
Here `V i` indexes the basis at node `i`, for the weight of the `i`-th transposed lift; the nodes
form any finite type `ι`. -/
theorem prod_natCard_GL_gridModulus_eq {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}
    (D : AdmissibleData P vacuumBound x)
    (ξ : MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
    {ι : Type*} [Fintype ι] (V : ι → Type*) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] :
    (∏ i, Nat.card (GL (V i) ((𝓞 (P.hostField (22 * D.e))) ⧸ D.gridModulus ξ D.b))) =
      D.auxiliaryIdeal.absNorm ^ ((D.b - 1) * ∑ i, Fintype.card (V i) ^ 2) *
        ∏ i, Nat.card (GL (V i) ((𝓞 (P.hostField (22 * D.e))) ⧸ D.gridModulus ξ 1)) := by
  have hb : 1 + (D.b - 1) = D.b := Nat.add_sub_cancel' D.b_pos
  have h : (D.auxiliaryIdeal ^ 1 * ξ.modulusIdeal).absNorm ≠ 0 := by
    apply mt Ideal.absNorm_eq_zero_iff.mp
    simpa only [D.gridModulus_eq_mul] using D.gridModulus_ne_bot ξ 1
  have horder (i : ι) := Matrix.natCard_GL_quotient_pow_add_mul one_pos h (D.b - 1) (V i)
  rw [hb] at horder
  rw [D.gridModulus_eq_mul ξ D.b, D.gridModulus_eq_mul ξ 1]
  simp_rw [horder]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.mul_sum]

end TauCeti.OneSidedBound.AdmissibleData
