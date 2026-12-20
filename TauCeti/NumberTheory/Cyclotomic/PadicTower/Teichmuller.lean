/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.PadicTower.UnitNormLimit
public import TauCeti.NumberTheory.Padics.PadicInt.Basic
public import TauCeti.NumberTheory.Padics.RingHoms
public import TauCeti.RingTheory.Henselian.Basic
public import TauCeti.RingTheory.Henselian.Teichmuller.Basic
public import TauCeti.RingTheory.Henselian.Integral
import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv
import Mathlib.Topology.Algebra.Group.Units

/-!
# Teichmüller splitting of norm-compatible cyclotomic units

The relative norm raises scalars to the power `p`, so it fixes Teichmüller representatives
of nonzero residues in `ZMod p`. Their stationary systems give a section `teichTower` of
the common residue map. The equivalence `unitSplit` separates this finite factor from the
principal units on which one studies the Iwasawa action. At `p = 2` the finite factor is trivial.

See J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*,
Essential Number Theory 4 (2025), §9 and Lemmas 12.2–12.3 for the odd-prime setting.
-/

public section

open IsLocalRing

namespace TauCeti.padicCyclotomicField

noncomputable section

variable (p : ℕ) [Fact p.Prime] (Ω : Type*)

section Algebraic

variable [Field Ω] [Algebra ℚ_[p] Ω] [IsAlgClosed Ω] [Algebra ℤ_[p] Ω]
  [IsScalarTower ℤ_[p] ℚ_[p] Ω]

local notation "O" n => integralClosure ℤ_[p] (padicCyclotomicField p Ω n)

/-- Reduction identifies the residue field of each level with the prime field. -/
instance finite_residueField (n : ℕ) : Finite (ResidueField (O n)) :=
  Finite.of_equiv _ (residueFieldEquiv p Ω n).symm.toEquiv

/-- The Teichmüller representative at each level is the image of the same p-adic unit. -/
theorem teichmuller_eq_map (n : ℕ) (r : (ZMod p)ˣ) :
    teichmuller (O n)
        (Units.map ((residueFieldEquiv p Ω n).symm : ZMod p →+* ResidueField (O n)) r) =
      Units.map (algebraMap ℤ_[p] (O n)).toMonoidHom
        (teichmuller ℤ_[p] (Units.map PadicInt.residueField.symm.toMonoidHom r)) := by
  rw [RingHom.toMonoidHom_eq_coe, unitsMap_teichmuller]
  congr 1
  apply Units.ext
  have h : (ResidueField.map (algebraMap ℤ_[p] (O n))).comp
      PadicInt.residueField.symm.toRingHom = (residueFieldEquiv p Ω n).symm.toRingHom :=
    Subsingleton.elim _ _
  simpa using DFunLike.congr_fun h.symm (r : ZMod p)

/-- The native Teichmüller sections, indexed by the common residue units, commute with norm. -/
@[simp]
theorem unitNormTower_teichmuller (n : ℕ) (r : (ZMod p)ˣ) :
    unitNormTower p Ω n (teichmuller (O (n + 1))
      (Units.map ((residueFieldEquiv p Ω (n + 1)).symm : ZMod p →+* ResidueField (O (n + 1))) r)) =
      teichmuller (O n)
        (Units.map ((residueFieldEquiv p Ω n).symm : ZMod p →+* ResidueField (O n)) r) := by
  apply Units.ext
  rw [teichmuller_eq_map, teichmuller_eq_map]
  simp only [coe_unitNormTower_apply, Units.coe_map, RingHom.coe_toMonoidHom,
    integralNorm_algebraMap, ← map_pow]
  simpa only [PadicInt.card_residueField] using congrArg (algebraMap ℤ_[p] (O n))
    (teichmuller_pow_card ℤ_[p] (Units.map PadicInt.residueField.symm.toMonoidHom r))

/-- The norm-compatible Teichmüller section of the common residue map. -/
def teichTower : (ZMod p)ˣ →* unitNormLimit p Ω :=
  (unitNormTower p Ω).lift (fun n ↦ (teichmuller (O n)).comp
    (Units.map ((residueFieldEquiv p Ω n).symm : ZMod p →+* ResidueField (O n))))
    (unitNormTower_teichmuller p Ω)

@[simp]
theorem teichTower_apply (r : (ZMod p)ˣ) (n : ℕ) :
    (teichTower p Ω r).val n =
      teichmuller (O n)
        (Units.map ((residueFieldEquiv p Ω n).symm : ZMod p →+* ResidueField (O n)) r) := by
  simp [teichTower]

@[simp]
theorem unitNormLimitResidue_teichTower (r : (ZMod p)ˣ) :
    unitNormLimitResidue p Ω (teichTower p Ω r) = r := by
  apply Units.ext
  rw [coe_unitNormLimitResidue, teichTower_apply, ← residueFieldEquiv_residue]
  simp

@[simp]
theorem teichTower_pow_sub_one (r : (ZMod p)ˣ) : teichTower p Ω r ^ (p - 1) = 1 := by
  rw [← map_pow, ZMod.units_pow_card_sub_one_eq_one, map_one]

/-- The common residue determines a system of order dividing `p - 1` uniquely. -/
theorem teichTower_eq_iff {r : (ZMod p)ˣ} {u : unitNormLimit p Ω} :
    teichTower p Ω r = u ↔ u ^ (p - 1) = 1 ∧ unitNormLimitResidue p Ω u = r := by
  refine ⟨by rintro rfl; simp, ?_⟩
  rintro ⟨hu, rfl⟩
  apply Subtype.ext
  funext n
  rw [teichTower_apply, teichmuller_eq_iff]
  constructor
  · rw [Nat.card_congr (residueFieldEquiv p Ω n).toEquiv, Nat.card_zmod]
    simpa using congrArg (fun v : unitNormLimit p Ω ↦ v.val n) hu
  · rw [unitNormLimitResidue_eq_unitsMap p Ω u n]
    simp

/-- The residue section is continuous since the residue units are discrete. -/
@[fun_prop]
theorem continuous_teichTower [TopologicalSpace Ω] : Continuous (teichTower p Ω) :=
  continuous_of_discreteTopology

end Algebraic

section Topology

variable [NormedField Ω] [NormedAlgebra ℚ_[p] Ω] [IsAlgClosed Ω] [Algebra ℤ_[p] Ω]
  [IsScalarTower ℤ_[p] ℚ_[p] Ω]

private def principalProdResidue :
    unitNormLimit p Ω ≃ₜ* principalNormCompatibleUnits p Ω × (ZMod p)ˣ :=
  ContinuousMulEquiv.kerProdOfRightInverse (continuousUnitNormLimitResidue p Ω)
    ⟨teichTower p Ω, continuous_teichTower p Ω⟩ (by
      intro r
      rw [coe_continuousUnitNormLimitResidue]
      exact unitNormLimitResidue_teichTower p Ω r)
    (N := principalNormCompatibleUnits p Ω) (fun u ↦ by
      rw [principalNormCompatibleUnits_def, MonoidHom.mem_ker, coe_continuousUnitNormLimitResidue])

/-- Split a norm-compatible unit into its residue and its principal part. -/
def unitSplit : unitNormLimit p Ω ≃ₜ* (ZMod p)ˣ × principalNormCompatibleUnits p Ω :=
  (principalProdResidue p Ω).trans ⟨MulEquiv.prodComm, continuous_swap, continuous_swap⟩

@[simp]
theorem unitSplit_apply_fst (u : unitNormLimit p Ω) :
    (unitSplit p Ω u).1 = unitNormLimitResidue p Ω u := by
  -- The product exchange in the composite projects to the second factor.
  change (principalProdResidue p Ω u).2 = _
  simp [principalProdResidue]

@[simp]
theorem coe_unitSplit_apply_snd (u : unitNormLimit p Ω) :
    ((unitSplit p Ω u).2 : unitNormLimit p Ω) =
      u / teichTower p Ω (unitNormLimitResidue p Ω u) := by
  -- The product exchange in the composite projects to the kernel factor.
  change ((principalProdResidue p Ω u).1 : unitNormLimit p Ω) = _
  simp [principalProdResidue, div_eq_mul_inv]
  -- Project the monoid homomorphism from its continuous bundle.
  rfl

@[simp]
theorem unitSplit_symm_apply (x : (ZMod p)ˣ × principalNormCompatibleUnits p Ω) :
    (unitSplit p Ω).symm x = teichTower p Ω x.1 * x.2 := by
  rw [unitSplit, ContinuousMulEquiv.symm_trans_apply, principalProdResidue,
    ContinuousMulEquiv.kerProdOfRightInverse_symm_apply, mul_comm]
  -- The inverse product exchange swaps the projections and the bundled section projects to
  -- the original monoid homomorphism.
  rfl

end Topology

end

end TauCeti.padicCyclotomicField
