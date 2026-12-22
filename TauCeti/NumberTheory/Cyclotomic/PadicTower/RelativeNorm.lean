/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.PadicTower.Norm
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.Topology.Algebra.Algebra.Norm

/-!
# Relative norms between consecutive integer rings of the local cyclotomic tower

Let `K n = ℚ_p(ρ n)` be the levels of the local cyclotomic tower inside an algebraically closed
normed field `Ω`, and `O n = integralClosure ℤ_p (K n)` their rings of integers, with the norm
inherited from `Ω`. A norm-compatible system of units is a sequence `u n ∈ (O n)ˣ` with
`N(u (n + 1)) = u n`, where `N` is the relative norm from level `n + 1` to level `n`. This file
constructs these transition maps on the rings of integers and their unit groups and proves that
they are continuous, which is what closedness, and hence compactness, of the group of
norm-compatible units in `∏ n, (O n)ˣ` rests on.

The transition `integralNorm p Ω n : O (n + 1) →* O n` is the field norm of `K (n + 1) / K n`,
which carries integers to integers; on units it is `Units.map (integralNorm p Ω n)`. The relative
norms of the chosen roots computed on fields hold for the integral roots:
`N(ζ (n + 1)) = (-1) ^ (p + 1) ζ n` and `N(ζ (n + 1) - 1) = (-1) ^ (p + 1) (ζ n - 1)`, while a
`p`-adic integer `a` has norm `a ^ p`. For `p = 2` the signs matter: the norm of the unit `-1` is
`+1`, and the norm of `ζ 1 - 1` is `2` while `ζ 0 - 1 = -2`.

The transition preserves reduction to `ZMod p`: since `K (n + 1) / K n` is Galois of degree `p`,
the norm of `x` is the product of the `p` conjugates of `x`, which all reduce to the residue `r`
of `x`, and `r ^ p = r`. In particular the norm carries principal units to principal units.

The field norm of `K (n + 1) / K n` is continuous, because `K (n + 1)` is a finite-dimensional
Hausdorff vector space over the complete field `ℚ_p`. Hence the integral norm and the norm on
units are continuous for the inherited topologies. This holds for every prime, including `p = 2`.

## Main definitions

* `TauCeti.padicCyclotomicField.integralNorm p Ω n`: the relative norm `O (n + 1) →* O n`.

## Main results

* `TauCeti.padicCyclotomicField.continuous_norm_succ`: the field norm
  `Algebra.norm (K n) : K (n + 1) → K n` is continuous.
* `TauCeti.padicCyclotomicField.coe_integralNorm`: the integral norm, read in `K n`, is the field
  norm.
* `TauCeti.padicCyclotomicField.integralNorm_algebraMap`,
  `TauCeti.padicCyclotomicField.integralNorm_integralRoot` and
  `TauCeti.padicCyclotomicField.integralNorm_integralRoot_sub_one`: the integral norms of `p`-adic
  integers, of `ζ (n + 1)` and of `ζ (n + 1) - 1`.
* `TauCeti.padicCyclotomicField.integralNorm_integralRoot_ne_of_two` shows that the
  unsigned dyadic roots fail every norm condition.
* `TauCeti.padicCyclotomicField.reduction_integralNorm`: an integer of `K (n + 1)` and its norm
  have the same reduction in `ZMod p`.
* `TauCeti.padicCyclotomicField.continuous_integralNorm` and
  `TauCeti.padicCyclotomicField.continuous_unitsMap_integralNorm`: the integral norm and the norm
  on units are continuous.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*, Essential Number
  Theory 4 (2025), §9 and Lemma 10.9.
* R. Coleman, *Division values in local fields*, Invent. Math. 53 (1979), 91–116.
-/

public section

namespace TauCeti.padicCyclotomicField

section Algebraic

variable (p : ℕ) [Fact p.Prime] (Ω : Type*) [Field Ω] [Algebra ℚ_[p] Ω] [IsAlgClosed Ω]
  [Algebra ℤ_[p] Ω] [IsScalarTower ℤ_[p] ℚ_[p] Ω]

-- The transition is the field norm restricted to integers rather than `Algebra.norm` over an
-- algebra instance between the integer rings: with such an instance, the `Module` and `SMul`
-- searches between these integral closures exhaust the instance-search heartbeat budget.
/-- The relative norm from the integers of `K (n + 1)` to those of `K n`: the field norm of
`K (n + 1) / K n`, which carries integers to integers. -/
noncomputable def integralNorm (n : ℕ) :
    integralClosure ℤ_[p] (padicCyclotomicField p Ω (n + 1)) →*
      integralClosure ℤ_[p] (padicCyclotomicField p Ω n) :=
  ((Algebra.norm (padicCyclotomicField p Ω n)).comp
    (integralClosure ℤ_[p] (padicCyclotomicField p Ω (n + 1))).val.toMonoidHom).codRestrict
    (integralClosure ℤ_[p] (padicCyclotomicField p Ω n)).toSubmonoid
    fun x ↦ Algebra.isIntegral_norm _ x.property

/-- The relative norm of integers, read in `K n`, is the field norm of `K (n + 1) / K n`. -/
@[simp]
theorem coe_integralNorm (n : ℕ) (x : integralClosure ℤ_[p] (padicCyclotomicField p Ω (n + 1))) :
    (integralNorm p Ω n x : padicCyclotomicField p Ω n) =
      Algebra.norm (padicCyclotomicField p Ω n) (x : padicCyclotomicField p Ω (n + 1)) :=
  (rfl)

/-- A `p`-adic integer `a` has relative norm `a ^ p`, the relative degree being `p`. In particular
the norm of the unit `-1` is `(-1) ^ p`, which is `1` for `p = 2`. -/
@[simp]
theorem integralNorm_algebraMap (n : ℕ) (a : ℤ_[p]) :
    integralNorm p Ω n (algebraMap ℤ_[p] _ a) = algebraMap ℤ_[p] _ a ^ p := by
  ext1
  simp [IsScalarTower.algebraMap_apply ℤ_[p] (padicCyclotomicField p Ω n)
    (padicCyclotomicField p Ω (n + 1)), Algebra.norm_algebraMap, finrank_succ]

/-- The relative norm of `-1` is `(-1) ^ p`, which is `1` for `p = 2`. -/
@[simp]
theorem integralNorm_neg_one (n : ℕ) : integralNorm p Ω n (-1) = (-1) ^ p := by
  simpa using integralNorm_algebraMap p Ω n (-1)

/-- The relative norm `N(ζ (n + 1)) = (-1) ^ (p + 1) * ζ n` on the integers of the tower. -/
theorem integralNorm_integralRoot (n : ℕ) :
    integralNorm p Ω n (integralRoot p Ω (n + 1)) = (-1) ^ (p + 1) * integralRoot p Ω n := by
  ext1
  simp [coe_integralRoot, norm_root_succ]

section Dyadic

variable (Ω : Type*) [Field Ω] [Algebra ℚ_[2] Ω]
  [IsAlgClosed Ω] [Algebra ℤ_[2] Ω] [IsScalarTower ℤ_[2] ℚ_[2] Ω]

/-- At `p = 2` the unsigned roots fail the norm condition at every transition. -/
theorem integralNorm_integralRoot_ne_of_two (n : ℕ) :
    integralNorm 2 Ω n (integralRoot 2 Ω (n + 1)) ≠ integralRoot 2 Ω n := by
  rw [integralNorm_integralRoot]
  norm_num [CharZero.neg_eq_self_iff, (isPrimitiveRoot_integralRoot 2 Ω n).ne_zero (NeZero.ne _)]

end Dyadic

/-- The relative norm `N(ζ (n + 1) - 1) = (-1) ^ (p + 1) * (ζ n - 1)` on the integers of the tower.
For `p = 2` and `n = 0` it is `2`, while `ζ 0 - 1 = -2`. -/
theorem integralNorm_integralRoot_sub_one (n : ℕ) :
    integralNorm p Ω n (integralRoot p Ω (n + 1) - 1) =
      (-1) ^ (p + 1) * (integralRoot p Ω n - 1) := by
  ext1
  simp [coe_integralRoot, norm_root_succ_sub_one]

/-- The relative norm preserves reduction modulo the uniformizer: an integer of `K (n + 1)` and its
norm have the same image in `ZMod p`. In particular the norm of a principal unit is a principal
unit. -/
@[simp]
theorem reduction_integralNorm (n : ℕ)
    (x : integralClosure ℤ_[p] (padicCyclotomicField p Ω (n + 1))) :
    reduction p Ω n (integralNorm p Ω n x) = reduction p Ω (n + 1) x := by
  -- Read in `K (n + 1)`, the norm is the product of the conjugates of `x`, all of which have the
  -- same reduction as `x`.
  let ι := (IsScalarTower.toAlgHom ℤ_[p] (padicCyclotomicField p Ω n)
    (padicCyclotomicField p Ω (n + 1))).mapIntegralClosure
  let c (σ : Gal(padicCyclotomicField p Ω (n + 1) / padicCyclotomicField p Ω n)) :=
    (σ.toAlgHom.restrictScalars ℤ_[p]).mapIntegralClosure
  have hprod : ι (integralNorm p Ω n x) = ∏ σ, c σ x := by
    ext1
    simp [ι, c, Algebra.norm_eq_prod_automorphisms]
  rw [← reduction_ringHom_apply p Ω ι, hprod, map_prod]
  simp [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, finrank_succ, ZMod.pow_card]

end Algebraic

section Topology

variable (p : ℕ) [Fact p.Prime] (Ω : Type*) [NormedField Ω] [NormedAlgebra ℚ_[p] Ω]
  [IsAlgClosed Ω]

/-- The relative norm `K (n + 1) → K n` between consecutive levels of the local cyclotomic tower is
continuous. -/
@[continuity, fun_prop]
theorem continuous_norm_succ (n : ℕ) :
    Continuous (Algebra.norm (padicCyclotomicField p Ω n) :
      padicCyclotomicField p Ω (n + 1) → padicCyclotomicField p Ω n) :=
  continuous_algebraNorm_of_isScalarTower ℚ_[p] _ _

variable [Algebra ℤ_[p] Ω] [IsScalarTower ℤ_[p] ℚ_[p] Ω]

/-- The relative norm from the integers of `K (n + 1)` to those of `K n` is continuous. -/
@[continuity, fun_prop]
theorem continuous_integralNorm (n : ℕ) : Continuous (integralNorm p Ω n) :=
  (continuous_norm_succ p Ω n).comp continuous_subtypeVal |>.subtype_mk _

/-- The relative norm from the units of the integers of `K (n + 1)` to those of `K n` is
continuous. -/
@[continuity, fun_prop]
theorem continuous_unitsMap_integralNorm (n : ℕ) :
    Continuous (Units.map (integralNorm p Ω n)) :=
  (continuous_integralNorm p Ω n).units_map _

end Topology

end TauCeti.padicCyclotomicField
