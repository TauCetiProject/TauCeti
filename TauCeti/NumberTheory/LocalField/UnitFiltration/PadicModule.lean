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

The unit filtration gives the multiplicative group of a local field a basis of open subgroups.
The positive-depth steps are compact abelian pro-`p` groups. Written additively, they carry
the continuous `ℤ_[p]`-action given by p-adic powers.
-/

public section

open Filter Topology ValuativeRel IsLocalRing IsNonarchimedeanLocalField

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The multiplicative group of a local field has a basis of open subgroups at one. -/
instance instNonarchimedeanGroupLocalFieldUnits : NonarchimedeanGroup Kˣ where
  is_nonarchimedean s hs := by
    obtain ⟨i, -, hi⟩ := hasBasis_nhds_one_unitFiltration.mem_iff.mp hs
    exact ⟨⟨unitFiltration K i, isOpen_unitFiltration i⟩, hi⟩

/-- Each step of the unit filtration is compact with its subgroup topology. -/
instance instCompactSpaceUnitFiltration (i : ℕ) : CompactSpace (unitFiltration K i) :=
  isCompact_iff_compactSpace.mp (isCompact_unitFiltration i)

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
