/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.FunctionField
public import TauCeti.NumberTheory.ModularForms.QExpansion.LinearDisjoint

/-!
# Modular functions integral over the coefficients and the modular invariant

Let `H` be a finite-index subgroup of `SL(2, ℤ)`, let `K` be a subfield of the complex numbers and
take a cusp datum of the compactified modular curve `X_H` at which `j` has Laurent coefficients in
`K`. A function on `X_H` with coefficients in `K` there is integral over `K[j]` exactly when it has
no pole on the upper half-plane. Every cusp datum with the scaling of the level-one cusp datum at
infinity is of this kind, by `compactifiedQuotientComap_mem_coeffSubfield_iff` and
`jMeromorphicFunction_mem_coeffSubfield`.

The statement over `ℂ` descends to `K` by
`Subgroup.CompactifiedQuotient.isIntegral_adjoin_singleton_iff_of_mem_coeffSubfield`.

## Main results

* `Subgroup.isIntegral_adjoin_jMeromorphicFunction_iff_of_mem_coeffSubfield`: at a cusp datum where
  `j` has coefficients in `K`, a function on `X_H` with coefficients in `K` is integral over `K[j]`
  exactly when it has no pole on the upper half-plane.
-/

public noncomputable section

open OnePoint TauCeti.ModularGroup TauCeti.RiemannSurface
open scoped MatrixGroups

/-- Let `H` be a finite-index subgroup of `SL(2, ℤ)` and `D` a cusp datum of `X_H` at which `j` has
Laurent coefficients in `K`. A meromorphic function on `X_H` whose Laurent coefficients at `D` lie
in `K` is integral over `K[j]` exactly when it has no pole on the upper half-plane. -/
theorem Subgroup.isIntegral_adjoin_jMeromorphicFunction_iff_of_mem_coeffSubfield
    (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] {D : (H.map sl2zToPSL2R).CuspDatum} {K : Subfield ℂ}
    (hj : Subgroup.compactifiedQuotientComap H.map_sl2zToPSL2R_le_range_psl2zToPSL2R
      jMeromorphicFunction ∈ Subgroup.CompactifiedQuotient.coeffSubfield D K)
    {f : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient}
    (hf : f ∈ Subgroup.CompactifiedQuotient.coeffSubfield D K) :
    IsIntegral (Algebra.adjoin K {(Subgroup.compactifiedQuotientComap
      H.map_sl2zToPSL2R_le_range_psl2zToPSL2R jMeromorphicFunction)}) f ↔
      ∀ τ : UpperHalfPlane,
        f (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ)) ≠ ∞ :=
  (Subgroup.CompactifiedQuotient.isIntegral_adjoin_singleton_iff_of_mem_coeffSubfield hj hf).trans
    (H.isIntegral_adjoin_jMeromorphicFunction_iff f)
