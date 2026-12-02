/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Nonarchimedean.TotallyDisconnected
public import TauCeti.NumberTheory.LocalField.UnitFiltration.ProP
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicPow
public import TauCeti.Topology.Algebra.Nonarchimedean.Basic

/-!
# The p-adic module of principal units

Written additively, the positive-depth filtration subgroups are `ℤ_[p]`-modules.
Scalar multiplication is given by p-adic powers and is continuous for the subspace topology.
The theorem `TauCeti.toMul_smul_unitFiltration` gives the scalar action in multiplicative notation.

The construction uses the compactness and open-subgroup basis from `UnitFiltration.Basic`
and the pro-`p` property from `UnitFiltration.ProP`.
-/

public section

open ValuativeRel IsLocalRing IsNonarchimedeanLocalField

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

variable {p : ℕ} [Fact p.Prime] [CharP 𝓀[K] p]

/-- Scalar multiplication on a positive-depth unit filtration subgroup is p-adic exponentiation
in the multiplicative group. -/
noncomputable instance instModulePadicIntUnitFiltration (i : ℕ) :
    Module ℤ_[p] (Additive (unitFiltration K (i + 1))) :=
  (isProP_unitFiltration_succ p i).module

/-- The p-adic scalar action on a positive-depth unit filtration subgroup is continuous
for its subspace topology. -/
instance instContinuousSMulPadicIntUnitFiltration (i : ℕ) :
    ContinuousSMul ℤ_[p] (Additive (unitFiltration K (i + 1))) :=
  (isProP_unitFiltration_succ p i).continuousSMul_module

/-- Returning to multiplicative notation turns multiplication by a p-adic integer into a power. -/
theorem toMul_smul_unitFiltration (i : ℕ) (a : ℤ_[p])
    (x : Additive (unitFiltration K (i + 1))) :
    (a • x).toMul = (isProP_unitFiltration_succ p i).padicPow x.toMul a :=
  congrArg Additive.toMul ((isProP_unitFiltration_succ p i).module_smul a x)

end TauCeti
