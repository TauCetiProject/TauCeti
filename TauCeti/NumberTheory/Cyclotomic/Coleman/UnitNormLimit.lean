/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Tower
public import TauCeti.NumberTheory.Cyclotomic.Coleman.Tower
import TauCeti.RingTheory.Norm.Units
import TauCeti.RingTheory.Norm.Basic

/-!
# Norm-compatible units in the integral cyclotomic tower

For nonzero p the transition maps are relative norms on units of the integral levels.
If a rational prime p stays prime in the integrally closed base embedded in the ambient
field, the signed roots give a compatible family even at 2.
See Sharifi, *Iwasawa Theory*, Theorem 5.4.9.
-/

public section

namespace TauCeti.Coleman
variable (p : ℕ) (R Ω : Type*) [CommRing R] [Field Ω] [Algebra R Ω] [IsAlgClosed Ω]

section
variable [NeZero p]

/-- The transitions on units are the relative integral norms. -/
noncomputable def unitNormTower : GroupTower fun n ↦ (level p R Ω n)ˣ :=
  fun n ↦ TauCeti.Algebra.normUnits (level p R Ω n)

/-- The underlying element of the transition on units is the relative norm. -/
@[simp] theorem coe_unitNormTower_apply (n : ℕ) (u : (level p R Ω (n + 1))ˣ) :
    (unitNormTower p R Ω n u : level p R Ω n) = Algebra.norm (level p R Ω n) u.val := by
  rw [unitNormTower, TauCeti.Algebra.coe_normUnits]

/-- Norm-compatible units of the integral levels, with the subgroup topology from the product.
Under the hypotheses of `isDiscreteValuationRing_level`, these are local units. -/
noncomputable abbrev unitNormLimit : Subgroup (∀ n, (level p R Ω n)ˣ) :=
  (unitNormTower p R Ω).lim

/-- A family of units belongs to the limit exactly when successive norms agree. -/
theorem mem_unitNormLimit {u : ∀ n, (level p R Ω n)ˣ} :
    u ∈ unitNormLimit p R Ω ↔
      ∀ n, Algebra.norm (level p R Ω n) (u (n + 1)).val = (u n).val := by
  simp [Units.ext_iff]

/-- The relative norm of a successor coordinate recovers the preceding coordinate. -/
@[simp] theorem norm_coe_unitNormLimit (u : unitNormLimit p R Ω) (n : ℕ) :
    Algebra.norm (level p R Ω n) (u.val (n + 1)).val = (u.val n).val :=
  (mem_unitNormLimit p R Ω).mp u.property n

end

variable [Fact p.Prime] [FaithfulSMul R Ω] [IsIntegrallyClosed R] (hp : Prime (p : R))
include hp

open Polynomial in
/-- The relative norm of a chosen root is the preceding root with a sign at 2. -/
@[simp] theorem norm_root_succ (n : ℕ) :
    Algebra.norm (level p R Ω n) (root p R Ω (n + 1)) = (-1) ^ (p + 1) * root p R Ω n := by
  have hm : minpoly (level p R Ω n) (root p R Ω (n + 1)) = X ^ p - C (root p R Ω n) := by
    refine minpoly.eq_of_linearIndependent _ _ (monic_X_pow_sub_C _ (NeZero.ne p))
      (by simp) (relativePowerBasis p R Ω hp n).dim
      (by rw [degree_X_pow_sub_C (NeZero.pos p), relativePowerBasis_dim]) ?_
    simpa only [PowerBasis.coe_basis, relativePowerBasis_gen] using
      (relativePowerBasis p R Ω hp n).basis.linearIndependent
  rw [← relativePowerBasis_gen p R Ω hp n, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,
    relativePowerBasis_gen, hm, relativePowerBasis_dim]
  simp [coeff_X_pow, (NeZero.ne p).symm, pow_succ]

/-- The signed roots form a norm-compatible system, with sign `-1` at 2 and `1` otherwise. -/
noncomputable def signedRoot (hp : Prime (p : R)) : unitNormLimit p R Ω :=
  haveI : NeZero (p : R) := ⟨hp.ne_zero⟩
  haveI := NeZero.of_faithfulSMul R Ω p
  ⟨fun n ↦ (-1) ^ (p + 1) * ((isPrimitiveRoot_root p R Ω n).isUnit (NeZero.ne _)).unit,
    (mem_unitNormLimit p R Ω).mpr fun n ↦ by
      have := Module.Free.of_basis (relativePowerBasis p R Ω hp n).basis
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
        IsUnit.unit_spec, map_mul, map_pow, Algebra.norm_neg_one,
        (relativePowerBasis p R Ω hp n).finrank, relativePowerBasis_dim, ← pow_mul,
        (Nat.even_mul_succ_self p).neg_one_pow, one_mul, norm_root_succ p R Ω hp]⟩

@[simp] theorem coe_signedRoot_apply (n : ℕ) :
    ((signedRoot p R Ω hp).val n).val = (-1) ^ (p + 1) * root p R Ω n := by
  simp [signedRoot]

end TauCeti.Coleman
