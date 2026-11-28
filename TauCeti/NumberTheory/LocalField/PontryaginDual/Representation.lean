/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.PontryaginDual.Basic
public import TauCeti.RepresentationTheory.Continuous.Pontryagin.ModuleDual
public import TauCeti.RepresentationTheory.Continuous.RestrictScalars

/-!
# Equivariance of local-field trace comparisons for contragredient representations

Compatibility of `TauCeti.traceDualPontryaginEquiv`, `TauCeti.traceDualPontryaginPrecompEquiv`,
`TauCeti.pontryaginDualEquivOfUniformizer`, and `TauCeti.pontryaginDualPrecompEquivOfUniformizer`
with contragredient continuous group representations.
-/

public section
noncomputable section

open ValuativeRel IsLocalRing TauCeti.ModulePontryaginDual

namespace TauCeti

section Extension

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Algebra.IsSeparable K L]

local instance : Module.Finite K L := finite_of_valuativeExtension K L
local instance : IsIntegralClosure 𝒪[L] 𝒪[K] L := isIntegralClosure_integerRing K L

variable (K L)

/-- Compatibility of `traceDualPontryaginEquiv` with contragredient group representations. -/
theorem traceDualPontryaginEquiv_contragredient {G M : Type*} [Group G]
    [AddCommGroup M] [Module 𝒪[L] M] [Module 𝒪[K] M] [IsScalarTower 𝒪[K] 𝒪[L] M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul 𝒪[L] M]
    (ρ : ContRepresentation 𝒪[L] G M) (g : G)
    (φ : ModulePontryaginDual 𝒪[L] (L ⧸ Submodule.traceDual 𝒪[K] K (1 : Submodule 𝒪[L] L)) M) :
    traceDualPontryaginEquiv K L M
        (ρ.contragredient (L ⧸ Submodule.traceDual 𝒪[K] K (1 : Submodule 𝒪[L] L)) g φ) =
      (ρ.restrictScalars 𝒪[K]).contragredient (K ⧸ (1 : Submodule 𝒪[K] K)) g
        (traceDualPontryaginEquiv K L M φ) := by
  ext m
  simp [traceDualPontryaginEquiv_apply, ContRepresentation.restrictScalars_apply]

/-- Compatibility of `traceDualPontryaginPrecompEquiv` with contragredient group
representations. -/
theorem traceDualPontryaginPrecompEquiv_contragredient {G M : Type*} [Group G]
    [AddCommGroup M] [Module 𝒪[L] M] [Module 𝒪[K] M] [IsScalarTower 𝒪[K] 𝒪[L] M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul 𝒪[L] M]
    (ρ : ContRepresentation 𝒪[L] G M) (g : G)
    (φ : ModulePontryaginDual 𝒪[L] (L ⧸ Submodule.traceDual 𝒪[K] K (1 : Submodule 𝒪[L] L)) M) :
    traceDualPontryaginPrecompEquiv K L M
        (ρ.contragredient (L ⧸ Submodule.traceDual 𝒪[K] K (1 : Submodule 𝒪[L] L)) g φ) =
      ρ.contragredientPrecomp 𝒪[K] (K ⧸ (1 : Submodule 𝒪[K] K)) g
        (traceDualPontryaginPrecompEquiv K L M φ) := by
  ext m
  simp [traceDualPontryaginPrecompEquiv_apply]

section Uniformizer

variable {ϖ : 𝒪[L]} (hϖ : Irreducible ϖ)
include hϖ

/-- Compatibility of `pontryaginDualEquivOfUniformizer` with contragredient group
representations. -/
theorem pontryaginDualEquivOfUniformizer_contragredient {G M : Type*} [Group G] [AddCommGroup M]
    [Module 𝒪[L] M] [Module 𝒪[K] M] [IsScalarTower 𝒪[K] 𝒪[L] M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousConstSMul 𝒪[L] M] (ρ : ContRepresentation 𝒪[L] G M)
    (g : G) (φ : ModulePontryaginDual 𝒪[L] (L ⧸ (1 : Submodule 𝒪[L] L)) M) :
    pontryaginDualEquivOfUniformizer K L hϖ M
        (ρ.contragredient (L ⧸ (1 : Submodule 𝒪[L] L)) g φ) =
      (ρ.restrictScalars 𝒪[K]).contragredient (K ⧸ (1 : Submodule 𝒪[K] K)) g
        (pontryaginDualEquivOfUniformizer K L hϖ M φ) := by
  ext m
  simp [pontryaginDualEquivOfUniformizer_apply, ContRepresentation.restrictScalars_apply]

/-- Compatibility of `pontryaginDualPrecompEquivOfUniformizer` with contragredient group
representations. -/
theorem pontryaginDualPrecompEquivOfUniformizer_contragredient {G M : Type*} [Group G]
    [AddCommGroup M] [Module 𝒪[L] M] [Module 𝒪[K] M] [IsScalarTower 𝒪[K] 𝒪[L] M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul 𝒪[L] M]
    (ρ : ContRepresentation 𝒪[L] G M) (g : G)
    (φ : ModulePontryaginDual 𝒪[L] (L ⧸ (1 : Submodule 𝒪[L] L)) M) :
    pontryaginDualPrecompEquivOfUniformizer K L hϖ M
        (ρ.contragredient (L ⧸ (1 : Submodule 𝒪[L] L)) g φ) =
      ρ.contragredientPrecomp 𝒪[K] (K ⧸ (1 : Submodule 𝒪[K] K)) g
        (pontryaginDualPrecompEquivOfUniformizer K L hϖ M φ) := by
  ext m
  simp [pontryaginDualPrecompEquivOfUniformizer_apply]

end Uniformizer

end Extension

end TauCeti
