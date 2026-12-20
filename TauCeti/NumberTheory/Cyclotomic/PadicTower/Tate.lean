/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.PadicTower.UnitNormLimit
import TauCeti.Data.ZMod.MonoidHomEquiv
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Basic

/-!
# The Tate line in the local cyclotomic unit tower

The homomorphism `signedTateTower` raises the norm-compatible system `signedRoot` to
a p-adic exponent. Its image lies in the principal units. For odd primes this is the
usual Tate inclusion of Rodrigues Jacinto and Williams, *An introduction to p-adic
L-functions*, Definition 12.16 and Theorem 12.17. At two the norm sign kills the
zeroth coordinate, but every higher coordinate still has full order, so the resulting
continuous homomorphism remains injective.
-/

public section

namespace TauCeti.padicCyclotomicField

open PadicInt

section Algebraic

variable (p : ℕ) [Fact p.Prime] (Ω : Type*) [Field Ω] [Algebra ℚ_[p] Ω] [IsAlgClosed Ω]
  [Algebra ℤ_[p] Ω] [IsScalarTower ℤ_[p] ℚ_[p] Ω]

private noncomputable def signedTateCoord (n : ℕ) :
    Multiplicative ℤ_[p] →* (integralClosure ℤ_[p] (padicCyclotomicField p Ω n))ˣ :=
  ((zmodMonoidHomEquiv (p ^ (n + 1)) _).symm
    ⟨(signedRoot p Ω).val n, signedRoot_apply_pow p Ω n⟩).comp
      (toZModPow (n + 1)).toAddMonoidHom.toMultiplicative

private theorem signedTateCoord_apply (n : ℕ) (a : Multiplicative ℤ_[p]) :
    signedTateCoord p Ω n a =
      (signedRoot p Ω).val n ^ (toZModPow (n + 1) a.toAdd).val :=
  zmodMonoidHomEquiv_symm_apply _ _

/-- The Tate inclusion into norm-compatible units, with the norm sign at two. -/
noncomputable def signedTateTower : Multiplicative ℤ_[p] →* unitNormLimit p Ω :=
  (unitNormTower p Ω).lift (signedTateCoord p Ω) fun n a ↦ by
    rw [signedTateCoord_apply, signedTateCoord_apply, map_pow,
      (unitNormTower p Ω).map_coe_succ n (signedRoot p Ω),
      val_toZModPow_eq_appr, val_toZModPow_eq_appr]
    exact pow_appr_eq_pow_appr _ (signedRoot_apply_pow p Ω n) (Nat.le_succ _)

/-- The coordinate is the signed root raised to the least residue of the exponent. -/
@[simp]
theorem signedTateTower_apply (a : Multiplicative ℤ_[p]) (n : ℕ) :
    (signedTateTower p Ω a).val n =
      (signedRoot p Ω).val n ^ (toZModPow (n + 1) a.toAdd).val := by
  rw [signedTateTower, GroupTower.coe_lift_apply, signedTateCoord_apply]

/-- At odd primes, the field coordinate is the usual unsigned Tate power. -/
theorem coe_signedTateTower_apply_of_odd (hp : Odd p) (a : Multiplicative ℤ_[p]) (n : ℕ) :
    (((signedTateTower p Ω a).val n).val : padicCyclotomicField p Ω n) =
      root p Ω n ^ (toZModPow (n + 1) a.toAdd).val := by
  rw [signedTateTower_apply, Units.val_pow_eq_pow_val, coe_signedRoot_apply_of_odd p Ω hp,
    Subalgebra.coe_pow, coe_integralRoot]

/-- Exponent one recovers the chosen generator. -/
@[simp]
theorem signedTateTower_ofAdd_one :
    signedTateTower p Ω (Multiplicative.ofAdd 1) = signedRoot p Ω := by
  apply Subtype.ext
  funext n
  have : Fact (1 < p ^ (n + 1)) := ⟨one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega)⟩
  simp [ZMod.val_one]

/-- Every Tate coordinate has residue one. -/
@[simp]
theorem signedTateTower_mem_principalNormCompatibleUnits (a : Multiplicative ℤ_[p]) :
    signedTateTower p Ω a ∈ principalNormCompatibleUnits p Ω := by
  refine (mem_principalNormCompatibleUnits p Ω).mpr fun n ↦ ?_
  have h := (mem_principalNormCompatibleUnits p Ω).mp
    (signedRoot_mem_principalNormCompatibleUnits p Ω) n
  rw [signedTateTower_apply, Units.val_pow_eq_pow_val, map_pow, h, one_pow]

/-- The positive levels alone detect the p-adic exponent, even at two. -/
theorem signedTateTower_injective : Function.Injective (signedTateTower p Ω) := by
  intro a b hab
  apply Multiplicative.toAdd.injective
  refine ext_of_toZModPow.mp fun n ↦ ?_
  have h := congrArg (fun u : unitNormLimit p Ω ↦ u.val (n + 1)) hab
  rw [signedTateTower_apply, signedTateTower_apply] at h
  have he := (isPrimitiveRoot_signedRoot p Ω (n + 1) (Or.inr (Nat.succ_pos _))).pow_inj
    (ZMod.val_lt _) (ZMod.val_lt _) h
  rw [← cast_toZModPow n (n + 1 + 1) (by omega) a.toAdd,
    ← cast_toZModPow n (n + 1 + 1) (by omega) b.toAdd, ZMod.val_injective _ he]

/-- The Tate inclusion into the norm-compatible unit group is continuous. -/
@[continuity, fun_prop]
theorem continuous_signedTateTower [TopologicalSpace Ω] : Continuous (signedTateTower p Ω) := by
  unfold signedTateTower
  refine (unitNormTower p Ω).continuous_lift _ _ fun n ↦ ?_
  unfold signedTateCoord
  rw [MonoidHom.coe_comp]
  exact continuous_of_discreteTopology.comp (continuous_toMultiplicative_toZModPow p (n + 1))

end Algebraic

end TauCeti.padicCyclotomicField
