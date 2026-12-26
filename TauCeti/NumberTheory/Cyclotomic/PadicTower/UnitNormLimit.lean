/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.PadicTower.RelativeNorm
public import TauCeti.Topology.Algebra.Group.Tower
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Units

/-!
# Norm-compatible units of the local cyclotomic tower

Let `K n = ℚ_p(ρ n)` be the levels of the local cyclotomic tower inside an algebraically closed
field `Ω`, and `O n = integralClosure ℤ_p (K n)` their rings of integers. A norm-compatible system
of units is a family `u n ∈ (O n)ˣ` with `N(u (n + 1)) = u n` for every `n`, where `N` is the
relative norm from level `n + 1` to level `n`. These families form the subgroup
`unitNormLimit p Ω` of `∏ n, (O n)ˣ`, the limit of the tower of unit groups with the relative
norms as transitions. It is the group of local units whose elements Coleman's theorem identifies
with the values of norm-fixed power series.

The group is not trivial: since `N(ζ (n + 1)) = (-1) ^ (p + 1) ζ n`, the signed roots
`(-1) ^ (p + 1) ζ n` form a norm-compatible system `signedRoot p Ω`, other than `1`. For odd `p`
these are the roots `ζ n` themselves. For `p = 2` the signs matter: the constant family `-1` is
norm-compatible exactly when `p` is odd, the norm of `-1` being `(-1) ^ p`.

The relative norm preserves reduction to `ZMod p`, so all coordinates of a norm-compatible system
have the same reduction. Its reduction is the residue map `unitNormLimitResidue p Ω` to
`(ZMod p)ˣ`, whose kernel is the subgroup `principalNormCompatibleUnits p Ω` of norm-compatible
principal units, those whose coordinates all reduce to `1`. For `p = 2` every norm-compatible
system is principal, while for odd `p` the constant family `-1` is not.

When `Ω` is a normed field over `ℚ_p`, for instance `ℂ_p`, each `O n` carries the norm topology
inherited from `Ω`, and `∏ n, (O n)ˣ` the product of the unit-group topologies. The relative norms
and the reductions are continuous, so `unitNormLimit p Ω` is closed in the product, and is compact
because each `O n` is compact. The residue map is continuous and the principal subgroup is closed,
hence compact as well. Everything here holds for every prime `p`, including `p = 2`.

## Main definitions

* `TauCeti.padicCyclotomicField.unitNormLimit p Ω`: the norm-compatible systems of units.
* `TauCeti.padicCyclotomicField.signedRoot p Ω`: the norm-compatible system `(-1) ^ (p + 1) ζ n`.
  Its coordinates are primitive except at level zero for `p = 2`
  (`TauCeti.padicCyclotomicField.isPrimitiveRoot_signedRoot`).
* `TauCeti.padicCyclotomicField.unitNormLimitResidue p Ω`: the common residue in `(ZMod p)ˣ` of the
  coordinates of a norm-compatible system, and its bundled continuous version
  `TauCeti.padicCyclotomicField.continuousUnitNormLimitResidue p Ω`.
* `TauCeti.padicCyclotomicField.principalNormCompatibleUnits p Ω`: the norm-compatible systems of
  principal units.

## Main results

* `TauCeti.padicCyclotomicField.reduction_coe_unitNormLimit`: all coordinates of a norm-compatible
  system have the same reduction.
* `TauCeti.padicCyclotomicField.mem_principalNormCompatibleUnits`: a norm-compatible system is
  principal exactly when every coordinate reduces to `1`.
* `TauCeti.padicCyclotomicField.principalNormCompatibleUnits_eq_top_iff`: every norm-compatible
  system is principal exactly when `p = 2`.
* The instances `CompactSpace (unitNormLimit p Ω)` and
  `CompactSpace (principalNormCompatibleUnits p Ω)`.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*, Essential Number
  Theory 4 (2025), §9, equations (9-2) and (9-3), and Theorem 10.2.
* R. Coleman, *Division values in local fields*, Invent. Math. 53 (1979), 91–116.
-/

public section

namespace TauCeti.padicCyclotomicField

section Algebraic

variable (p : ℕ) [Fact p.Prime] (Ω : Type*) [Field Ω] [Algebra ℚ_[p] Ω] [IsAlgClosed Ω]
  [Algebra ℤ_[p] Ω] [IsScalarTower ℤ_[p] ℚ_[p] Ω]

/-- The tower of unit groups of the integers of the local cyclotomic tower, with the relative
norms as transition maps. -/
noncomputable def unitNormTower :
    GroupTower fun n ↦ (integralClosure ℤ_[p] (padicCyclotomicField p Ω n))ˣ :=
  fun n ↦ Units.map (integralNorm p Ω n)

@[simp]
theorem coe_unitNormTower_apply (n : ℕ)
    (u : (integralClosure ℤ_[p] (padicCyclotomicField p Ω (n + 1)))ˣ) :
    (unitNormTower p Ω n u : integralClosure ℤ_[p] (padicCyclotomicField p Ω n)) =
      integralNorm p Ω n u :=
  (rfl)

/-- The group of norm-compatible systems of units of the local cyclotomic tower: the families
`u n ∈ (O n)ˣ` with `N(u (n + 1)) = u n` for every `n`. -/
noncomputable abbrev unitNormLimit :
    Subgroup (∀ n, (integralClosure ℤ_[p] (padicCyclotomicField p Ω n))ˣ) :=
  (unitNormTower p Ω).lim

/-- A family of units is norm-compatible exactly when the relative norm of each coordinate is the
preceding coordinate. -/
theorem mem_unitNormLimit {u : ∀ n, (integralClosure ℤ_[p] (padicCyclotomicField p Ω n))ˣ} :
    u ∈ unitNormLimit p Ω ↔
      ∀ n, integralNorm p Ω n (u (n + 1)) =
        (u n : integralClosure ℤ_[p] (padicCyclotomicField p Ω n)) := by
  simp [Units.ext_iff]

/-- The relative norm of the coordinate at level `n + 1` of a norm-compatible system is its
coordinate at level `n`. -/
@[simp]
theorem integralNorm_coe_unitNormLimit (u : unitNormLimit p Ω) (n : ℕ) :
    integralNorm p Ω n ((u : ∀ n, (integralClosure ℤ_[p] (padicCyclotomicField p Ω n))ˣ) (n + 1)) =
      ((u : ∀ n, (integralClosure ℤ_[p] (padicCyclotomicField p Ω n))ˣ) n :
        integralClosure ℤ_[p] (padicCyclotomicField p Ω n)) :=
  (mem_unitNormLimit p Ω).mp u.property n

omit [IsAlgClosed Ω] in
/-- The integers of a level of the cyclotomic tower have characteristic zero, so `-1 ≠ 1` in
them. -/
private theorem neg_one_ne_one (n : ℕ) :
    (-1 : integralClosure ℤ_[p] (padicCyclotomicField p Ω n)) ≠ 1 := by
  norm_num

/-- The constant family `-1` is norm-compatible exactly when `p` is odd: the norm of `-1` is
`(-1) ^ p`, which is `1` for `p = 2`. -/
theorem neg_one_mem_unitNormLimit_iff : -1 ∈ unitNormLimit p Ω ↔ Odd p := by
  simp only [mem_unitNormLimit, Pi.neg_apply, Pi.one_apply, Units.val_neg, Units.val_one,
    integralNorm_neg_one]
  exact ⟨fun h ↦ (neg_one_pow_eq_neg_one_iff_odd
      (R := integralClosure ℤ_[p] (padicCyclotomicField p Ω 0)) (neg_one_ne_one p Ω 0)).mp (h 0),
    fun hp n ↦ (neg_one_pow_eq_neg_one_iff_odd
      (R := integralClosure ℤ_[p] (padicCyclotomicField p Ω n)) (neg_one_ne_one p Ω n)).mpr hp⟩

/-- The signed roots `(-1) ^ (p + 1) ζ n` are norm compatible. -/
theorem integralNorm_neg_one_pow_mul_integralRoot (n : ℕ) :
    integralNorm p Ω n ((-1) ^ (p + 1) * integralRoot p Ω (n + 1)) =
      (-1) ^ (p + 1) * integralRoot p Ω n := by
  -- The sign `(-1) ^ (p + 1)` has norm `(-1) ^ (p * (p + 1)) = 1`.
  rw [map_mul, map_pow, integralNorm_neg_one, integralNorm_integralRoot, ← pow_mul,
    (neg_one_pow_eq_one_iff_even (R := integralClosure ℤ_[p] (padicCyclotomicField p Ω n))
      (neg_one_ne_one p Ω n)).mpr (Nat.even_mul_succ_self p), one_mul]

/-- The norm-compatible system of signed roots `(-1) ^ (p + 1) ζ n`. For odd `p` these are the
chosen roots `ζ n`; for `p = 2` they are `-ζ n`. -/
noncomputable def signedRoot : unitNormLimit p Ω :=
  ⟨fun n ↦ (-1) ^ (p + 1) * ((isPrimitiveRoot_integralRoot p Ω n).isUnit (NeZero.ne _)).unit,
    (mem_unitNormLimit p Ω).mpr fun n ↦ by
      simpa using integralNorm_neg_one_pow_mul_integralRoot p Ω n⟩

@[simp]
theorem coe_signedRoot_apply (n : ℕ) :
    (((signedRoot p Ω : ∀ n, (integralClosure ℤ_[p] (padicCyclotomicField p Ω n))ˣ) n :
      integralClosure ℤ_[p] (padicCyclotomicField p Ω n))) =
        (-1) ^ (p + 1) * integralRoot p Ω n := by
  simp [signedRoot]

/-- At odd primes the signed coordinate is the chosen integral root. -/
theorem coe_signedRoot_apply_of_odd (hp : Odd p) (n : ℕ) :
    ((signedRoot p Ω).val n).val = integralRoot p Ω n := by
  have hs : (-1 : integralClosure ℤ_[p] (padicCyclotomicField p Ω n)) ^ (p + 1) = 1 :=
    hp.add_one.neg_one_pow (α := integralClosure ℤ_[p] (padicCyclotomicField p Ω n))
  rw [coe_signedRoot_apply, hs, one_mul]

/-- The initial dyadic signed coordinate is trivial. -/
@[simp]
theorem signedRoot_two_zero (hp : p = 2) : (signedRoot p Ω).val 0 = 1 := by
  subst p
  have h : IsPrimitiveRoot (integralRoot 2 Ω 0) 2 := by
    simpa using isPrimitiveRoot_integralRoot 2 Ω 0
  apply Units.ext
  rw [coe_signedRoot_apply, h.eq_neg_one_of_two_right, ← pow_succ, Units.val_one]
  exact (even_two.mul_right 2).neg_one_pow
    (α := integralClosure ℤ_[2] (padicCyclotomicField 2 Ω 0))

/-- The sign does not change the order except at the initial dyadic level. -/
theorem isPrimitiveRoot_signedRoot (n : ℕ) (hn : Odd p ∨ 0 < n) :
    IsPrimitiveRoot ((signedRoot p Ω).val n) (p ^ (n + 1)) := by
  rw [← IsPrimitiveRoot.coe_units_iff]
  have h := isPrimitiveRoot_integralRoot p Ω n
  by_cases hp : Odd p
  · rwa [coe_signedRoot_apply_of_odd p Ω hp]
  have hp2 := (Fact.out : p.Prime).eq_two_or_odd.resolve_right (mt Nat.odd_iff.mpr hp)
  have he : Even (p ^ n) := (Nat.even_iff.mpr (by omega : p % 2 = 0)).pow_of_ne_zero
    (hn.resolve_left hp).ne'
  have hs : (-1 : integralClosure ℤ_[p] (padicCyclotomicField p Ω n)) ^ p ^ n = 1 :=
    he.neg_one_pow (α := integralClosure ℤ_[p] (padicCyclotomicField p Ω n))
  rw [coe_signedRoot_apply, IsPrimitiveRoot.iff_orderOf]
  apply orderOf_eq_prime_pow
  · rw [mul_pow, pow_right_comm, hs, one_pow, one_mul]
    exact h.pow_ne_one_of_pos_of_lt (by positivity)
      (pow_lt_pow_right₀ (Fact.out : p.Prime).one_lt (Nat.lt_succ_self n))
  · have hs' := congrArg (fun x ↦ x ^ p) hs
    simp only [← pow_mul, ← pow_succ, one_pow] at hs'
    rw [mul_pow, pow_right_comm, hs', one_pow, one_mul, h.pow_eq_one]

/-- The residue exponent modulo `p ^ (n + 1)` suffices at every level. -/
@[simp]
theorem signedRoot_apply_pow (n : ℕ) :
    (signedRoot p Ω).val n ^ p ^ (n + 1) = 1 := by
  by_cases hn : Odd p ∨ 0 < n
  · exact (isPrimitiveRoot_signedRoot p Ω n hn).pow_eq_one
  obtain ⟨hp, hn0⟩ := not_or.mp hn
  have hp2 := (Fact.out : p.Prime).eq_two_or_odd.resolve_right (mt Nat.odd_iff.mpr hp)
  subst p
  rw [Nat.eq_zero_of_not_pos hn0, signedRoot_two_zero 2 Ω rfl, one_pow]

/-- The system of signed roots is not the identity: its coordinate at level `1` is
`(-1) ^ (p + 1) ζ 1`, which is not `1` because `ζ 1` has order `p ^ 2 > 2`. -/
theorem signedRoot_ne_one : signedRoot p Ω ≠ 1 := by
  intro h
  have h1 := congrArg (fun u : unitNormLimit p Ω ↦
    (((u : ∀ n, (integralClosure ℤ_[p] (padicCyclotomicField p Ω n))ˣ) 1 :
      integralClosure ℤ_[p] (padicCyclotomicField p Ω 1)))) h
  simp only [coe_signedRoot_apply, OneMemClass.coe_one, Pi.one_apply, Units.val_one] at h1
  have hs : ((-1 : integralClosure ℤ_[p] (padicCyclotomicField p Ω 1)) ^ (p + 1)) ^ 2 = 1 := by
    rw [← pow_mul]
    exact (neg_one_pow_eq_one_iff_even (R := integralClosure ℤ_[p] (padicCyclotomicField p Ω 1))
      (neg_one_ne_one p Ω 1)).mpr (even_two.mul_left _)
  -- `ζ 1` is the sign `(-1) ^ (p + 1)`, so its square is `1`.
  have hζ : integralRoot p Ω 1 ^ 2 = 1 := by
    rw [← hs]
    congr 1
    linear_combination (-1 : integralClosure ℤ_[p] (padicCyclotomicField p Ω 1)) ^ (p + 1) * h1 -
      integralRoot p Ω 1 * hs
  have hdvd := ((isPrimitiveRoot_integralRoot p Ω 1).pow_eq_one_iff_dvd 2).mp hζ
  have hp := (Fact.out : p.Prime).two_le
  have := Nat.le_of_dvd two_pos hdvd
  rw [pow_two] at this
  nlinarith

/-- All coordinates of a norm-compatible system of units have the same reduction, since the
relative norm preserves reduction. -/
theorem reduction_coe_unitNormLimit (u : unitNormLimit p Ω) (n : ℕ) :
    reduction p Ω n ((u : ∀ n, (integralClosure ℤ_[p] (padicCyclotomicField p Ω n))ˣ) n) =
      reduction p Ω 0 ((u : ∀ n, (integralClosure ℤ_[p] (padicCyclotomicField p Ω n))ˣ) 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← reduction_integralNorm, integralNorm_coe_unitNormLimit, ih]

/-- The residue of a norm-compatible system of units: the common reduction in `(ZMod p)ˣ` of its
coordinates. -/
noncomputable def unitNormLimitResidue : unitNormLimit p Ω →* (ZMod p)ˣ :=
  (Units.map (reduction p Ω 0).toMonoidHom).comp ((unitNormTower p Ω).proj 0)

/-- The residue of a norm-compatible system is the reduction of its coordinate at level `0`. -/
@[simp]
theorem coe_unitNormLimitResidue (u : unitNormLimit p Ω) :
    (unitNormLimitResidue p Ω u : ZMod p) =
      reduction p Ω 0 ((u : ∀ n, (integralClosure ℤ_[p] (padicCyclotomicField p Ω n))ˣ) 0) := by
  simp [unitNormLimitResidue]

/-- The residue of a norm-compatible system is the reduction of its coordinate at any level. -/
theorem unitNormLimitResidue_eq_unitsMap (u : unitNormLimit p Ω) (n : ℕ) :
    unitNormLimitResidue p Ω u = Units.map (reduction p Ω n).toMonoidHom
      ((u : ∀ n, (integralClosure ℤ_[p] (padicCyclotomicField p Ω n))ˣ) n) := by
  ext
  simp [reduction_coe_unitNormLimit]

/-- The group of norm-compatible systems of principal units: the kernel of the residue map. -/
noncomputable def principalNormCompatibleUnits : Subgroup (unitNormLimit p Ω) :=
  (unitNormLimitResidue p Ω).ker

theorem principalNormCompatibleUnits_def :
    principalNormCompatibleUnits p Ω = (unitNormLimitResidue p Ω).ker :=
  (rfl)

/-- Two norm-compatible systems of principal units are equal when all their unit coordinates
agree. -/
@[ext]
theorem principalNormCompatibleUnits.ext {u v : principalNormCompatibleUnits p Ω}
    (h : ∀ n, ((u : unitNormLimit p Ω) :
        ∀ n, (integralClosure ℤ_[p] (padicCyclotomicField p Ω n))ˣ) n =
      ((v : unitNormLimit p Ω) : ∀ n, (integralClosure ℤ_[p] (padicCyclotomicField p Ω n))ˣ) n) :
    u = v :=
  Subtype.ext (Subtype.ext (funext h))

/-- A norm-compatible system of units is principal exactly when each of its coordinates reduces
to `1`. -/
theorem mem_principalNormCompatibleUnits {u : unitNormLimit p Ω} :
    u ∈ principalNormCompatibleUnits p Ω ↔
      ∀ n, reduction p Ω n ((u : ∀ n, (integralClosure ℤ_[p] (padicCyclotomicField p Ω n))ˣ) n) =
        1 := by
  simp [principalNormCompatibleUnits_def, Units.ext_iff, reduction_coe_unitNormLimit]

/-- The signed roots form a norm-compatible system of principal units. -/
theorem signedRoot_mem_principalNormCompatibleUnits :
    signedRoot p Ω ∈ principalNormCompatibleUnits p Ω := by
  refine (mem_principalNormCompatibleUnits p Ω).mpr fun n ↦ ?_
  simp only [coe_signedRoot_apply, map_mul, map_pow, map_neg, map_one, reduction_integralRoot,
    mul_one]
  obtain rfl | hp := (Fact.out : p.Prime).eq_two_or_odd'
  · rfl
  · exact hp.add_one.neg_one_pow

/-- Every norm-compatible system of units is principal exactly when `p = 2`. For odd `p` the
constant system `-1` is not principal. -/
theorem principalNormCompatibleUnits_eq_top_iff :
    principalNormCompatibleUnits p Ω = ⊤ ↔ p = 2 := by
  refine ⟨fun h ↦ by_contra fun hp2 ↦ ?_, fun hp ↦ ?_⟩
  · have hp := (Fact.out : p.Prime).odd_of_ne_two hp2
    have : Fact (2 < p) := ⟨(Fact.out : p.Prime).two_le.lt_of_ne' hp2⟩
    have hmem := (mem_principalNormCompatibleUnits p Ω).mp
      (h ▸ Subgroup.mem_top (⟨-1, (neg_one_mem_unitNormLimit_iff p Ω).mpr hp⟩ :
        unitNormLimit p Ω)) 0
    simp only [Pi.neg_apply, Pi.one_apply, Units.val_neg, Units.val_one, map_neg,
      map_one] at hmem
    exact ZMod.neg_one_ne_one hmem
  · subst hp
    -- The residue takes values in the trivial group `(ZMod 2)ˣ`.
    rw [principalNormCompatibleUnits_def, MonoidHom.ker_eq_top_iff]
    exact MonoidHom.ext fun _ ↦ Subsingleton.elim _ _

end Algebraic

section Topology

variable (p : ℕ) [Fact p.Prime] (Ω : Type*) [NormedField Ω] [NormedAlgebra ℚ_[p] Ω]
  [IsAlgClosed Ω] [Algebra ℤ_[p] Ω] [IsScalarTower ℤ_[p] ℚ_[p] Ω]

/-- The transition maps of the tower of unit groups are continuous. -/
@[continuity, fun_prop]
theorem continuous_unitNormTower (n : ℕ) : Continuous (unitNormTower p Ω n) :=
  continuous_unitsMap_integralNorm p Ω n

/-- The norm-compatible systems of units form a closed subset of `∏ n, (O n)ˣ`. -/
theorem isClosed_unitNormLimit :
    IsClosed (unitNormLimit p Ω :
      Set (∀ n, (integralClosure ℤ_[p] (padicCyclotomicField p Ω n))ˣ)) :=
  (unitNormTower p Ω).isClosed_lim (continuous_unitNormTower p Ω)

/-- The group of norm-compatible systems of units is compact. -/
instance compactSpace_unitNormLimit : CompactSpace (unitNormLimit p Ω) :=
  (unitNormTower p Ω).compactSpace_lim (continuous_unitNormTower p Ω)

/-- The residue map of norm-compatible systems of units is continuous. -/
@[continuity, fun_prop]
theorem continuous_unitNormLimitResidue : Continuous (unitNormLimitResidue p Ω) :=
  (Continuous.units_map (reduction p Ω 0).toMonoidHom (continuous_reduction p Ω 0)).comp
    ((unitNormTower p Ω).continuous_proj 0)

/-- The residue map of norm-compatible systems of units, as a continuous monoid homomorphism. -/
noncomputable def continuousUnitNormLimitResidue : unitNormLimit p Ω →ₜ* (ZMod p)ˣ :=
  ⟨unitNormLimitResidue p Ω, continuous_unitNormLimitResidue p Ω⟩

@[simp]
theorem coe_continuousUnitNormLimitResidue :
    ⇑(continuousUnitNormLimitResidue p Ω) = unitNormLimitResidue p Ω :=
  (rfl)

@[simp]
theorem toMonoidHom_continuousUnitNormLimitResidue :
    (continuousUnitNormLimitResidue p Ω : unitNormLimit p Ω →* (ZMod p)ˣ) =
      unitNormLimitResidue p Ω :=
  (rfl)

/-- The norm-compatible systems of principal units form a closed subgroup. -/
theorem isClosed_principalNormCompatibleUnits :
    IsClosed (principalNormCompatibleUnits p Ω : Set (unitNormLimit p Ω)) := by
  rw [principalNormCompatibleUnits_def, MonoidHom.coe_ker]
  exact isClosed_singleton.preimage (continuous_unitNormLimitResidue p Ω)

/-- The group of norm-compatible systems of principal units is compact. -/
instance compactSpace_principalNormCompatibleUnits :
    CompactSpace (principalNormCompatibleUnits p Ω) :=
  isCompact_iff_compactSpace.mp (isClosed_principalNormCompatibleUnits p Ω).isCompact

end Topology

end TauCeti.padicCyclotomicField
