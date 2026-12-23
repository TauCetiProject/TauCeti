/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.CoarseQuotient
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Elliptic.Gamma.Basic

/-!
# The effective level-two action and its quotient covering

The image of `Γ(2)` in `PSL(2, ℝ)` acts freely on the upper half-plane because level two has no
elliptic stabilizers. The resulting orbit projection onto `YTwo` is a quotient covering by
`isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul`, which supplies the covering
for observable-component monodromy.
-/

public section

open MulAction UpperHalfPlane
open scoped MatrixGroups

namespace TauCeti.UpperHalfPlane

/-- The effective level-two modular group `Γ(2) / {±I}`, realized inside `PSL(2, ℝ)`. -/
abbrev GammaTwoPSL : Subgroup PSL(2, ℝ) :=
  (CongruenceSubgroup.Gamma 2).map sl2zToPSL2R

/-- The intrinsic open modular curve `Y₂ = (Γ(2) / {±I}) ∖ ℍ`. -/
abbrev YTwo := orbitRel.Quotient GammaTwoPSL ℍ

/-- The effective level-two action is free, as needed for the quotient covering. -/
instance isCancelSMul_gammaTwoPSL : IsCancelSMul GammaTwoPSL ℍ :=
  CongruenceSubgroup.isCancelSMul_Gamma_map (by decide)

end TauCeti.UpperHalfPlane
