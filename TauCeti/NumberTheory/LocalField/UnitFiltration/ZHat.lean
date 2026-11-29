/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.Topology
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Basic
import TauCeti.NumberTheory.LocalField.Units.Decomposition
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom

/-!
# Lifting `ℤ̂` into the depth-zero unit filtration of a local field

In a nonarchimedean local field `L`, the depth-zero unit filtration `U(L, 0) = 𝒪[L]ˣ` is compact
(`compactSpace_unitFiltration 0`) and totally disconnected (as a subgroup of `Lˣ`, since `L` is
totally disconnected). Hence a unit `u : Lˣ` is the image of `zHat.gen` under a continuous
homomorphism `ℤ̂ →ₜ* Lˣ` if and only if `valuation L (u : L) = 1`
(`TauCeti.exists_zHat_continuousMonoidHom_gen_eq_iff`), with the lift constructed by
`TauCeti.zHatLiftUnitFiltration`. In particular, when `L` has a continuous `ℚ_[p]`-algebra
structure, `p` has valuation `< 1`, so `n ↦ (p : L) ^ n` does not extend continuously to `ℤ̂ →ₜ* Lˣ`
(`TauCeti.not_exists_zHat_padicPrimeUnit`).

## Main definitions

* `TauCeti.zHatLiftUnitFiltration`: the continuous homomorphism `ℤ̂ →ₜ* Lˣ` sending `zHat.gen` to
  a unit of valuation `1`.

## Main results

* `TauCeti.zHatLiftUnitFiltration_gen`: `zHatLiftUnitFiltration u hu` sends `zHat.gen` to `u`.
* `TauCeti.exists_zHat_continuousMonoidHom_gen_eq_iff`: a unit `u : Lˣ` extends to a continuous
  homomorphism `ℤ̂ →ₜ* Lˣ` iff `valuation L (u : L) = 1`.
* `TauCeti.not_exists_zHat_padicPrimeUnit`: `n ↦ (p : L) ^ n` does not extend to a continuous
  homomorphism `ℤ̂ →ₜ* Lˣ` when `L` has a continuous `ℚ_[p]`-algebra structure.
-/

public section

noncomputable section

open ValuativeRel

namespace TauCeti

universe u

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]

/-- Lift a unit of valuation `1` in a nonarchimedean local field `L` to a continuous homomorphism
`ℤ̂ →ₜ* Lˣ` via the profinite unit group `U(L, 0)`. -/
def zHatLiftUnitFiltration (u : Lˣ) (hu : valuation L (u : L) = 1) : zHat.{u} →ₜ* Lˣ :=
  (TauCeti.ContinuousMonoidHom.subgroupSubtype (unitFiltration L 0)).comp
    (zHat.lift ⟨u, (mem_unitFiltration_zero _).mpr hu⟩)

/-- The lift `zHatLiftUnitFiltration u hu` sends `zHat.gen` to `u`. -/
@[simp]
theorem zHatLiftUnitFiltration_gen (u : Lˣ) (hu : valuation L (u : L) = 1) :
    zHatLiftUnitFiltration.{u} u hu zHat.gen = u := by
  simp only [zHatLiftUnitFiltration, ContinuousMonoidHom.coe_comp, Function.comp_apply,
    zHat.lift_gen, TauCeti.ContinuousMonoidHom.subgroupSubtype_apply]

/-- **Universal `ℤ̂`-lift criterion in a nonarchimedean local field.** A unit `u : Lˣ` is the
image of `zHat.gen` under some continuous homomorphism `ℤ̂ →ₜ* Lˣ` if and only if
`valuation L (u : L) = 1`. -/
theorem exists_zHat_continuousMonoidHom_gen_eq_iff (u : Lˣ) :
    (∃ φ : zHat.{u} →ₜ* Lˣ, φ zHat.gen = u) ↔ valuation L (u : L) = 1 :=
  ⟨fun ⟨φ, hφ⟩ ↦ hφ ▸ φ.valuation_apply_eq_one zHat.gen,
    fun hu ↦ ⟨zHatLiftUnitFiltration.{u} u hu, zHatLiftUnitFiltration_gen u hu⟩⟩

/-- When `L` has a continuous `ℚ_[p]`-algebra structure, `n ↦ (p : L) ^ n` does not extend to a
continuous homomorphism `ℤ̂ →ₜ* Lˣ`, because `valuation L (p : L) < 1`. -/
theorem not_exists_zHat_padicPrimeUnit (p : ℕ) [Fact p.Prime] (L : Type*) [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra ℚ_[p] L]
    (h : Continuous (algebraMap ℚ_[p] L)) :
    ¬ ∃ φ : zHat.{u} →ₜ* Lˣ,
      φ zHat.gen = Units.map (algebraMap ℚ_[p] L).toMonoidHom (padicPrimeUnit p) := by
  rw [exists_zHat_continuousMonoidHom_gen_eq_iff]
  have : ValuativeExtension ℚ_[p] L := ValuativeExtension.of_continuous_algebraMap h
  have hlt :
      valuation L ((Units.map (algebraMap ℚ_[p] L).toMonoidHom (padicPrimeUnit p) : Lˣ) : L) <
        1 := by
    rw [Units.coe_map]
    change valuation L (algebraMap ℚ_[p] L (padicPrimeUnit p)) < 1
    rw [coe_padicPrimeUnit, ValuativeExtension.valuation_algebraMap_lt_one_iff]
    exact _root_.Padic.valuation_p_lt_one _
  exact hlt.ne

end TauCeti
