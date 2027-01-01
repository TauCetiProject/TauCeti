/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.PowerRayTower.LocalUnits
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocalUnits.Rat
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Rat
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.Topology.Algebra.ContinuousMulEquiv
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.NumberTheory.NumberField.RingOfIntegers.IntCast

/-!
# The ray class tower of `ℚ`

Let `p` be a prime. This file computes the Galois group `Gal(ℚ(p^∞ 𝔣)/ℚ)` of the ray class tower of
`ℚ` for two moduli `𝔣` without real place, through the action `localUnitsToRayTower` of the local
units `ℤ_pˣ` above `p`. Its kernel is the closure of the image of the units of `ℤ` congruent to one
modulo `𝔣`, which for these moduli is finite.

* For `𝔣 = (m)` with `φ(m) = 2`, that is `m ∈ {3, 4, 6}`, and `p` prime to `m`, no unit of `ℤ`
  other than `1` is congruent to one modulo `m`, and the ray class group modulo `(m)` is trivial.
  The local units act faithfully and transitively, and `ℤ_pˣ ≃ₜ* Gal(ℚ(p^∞ m)/ℚ)`
  (`TauCeti.ClassFieldTheory.ratPadicUnitsRayTowerEquiv`). The case `m = 3`, `p = 5` is a check of
  the ray class tower of a modulus `f p^∞`: dividing by the closure of the full unit group `{±1}`
  would give the wrong kernel, since `-1` acts nontrivially
  (`TauCeti.ClassFieldTheory.localUnitsToRayTower_neg_one_ne_one_rat`).
* For `𝔣 = 1` every unit of `ℤ` is congruent to one, the ray class group is trivial, and the local
  units act through the quotient by `{±1}`:
  `ℤ_pˣ ⧸ {±1} ≃ₜ* Gal(ℚ(p^∞)/ℚ)`
  (`TauCeti.ClassFieldTheory.ratPadicUnitsQuotientRayTowerEquiv`).

In both cases the restriction of the image of `u` to `ℚ(pⁿ 𝔣)` is the inverse global Artin symbol
of the idele equal to `u` at `p` and to `1` elsewhere (`restrictNormalHom_localUnitsToRayTower`).

## References

* J. S. Milne, *Class Field Theory*, V, Theorem 1.7, p. 150.
-/

public noncomputable section

open IntermediateField NumberField TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.LocalUnitsAt

namespace TauCeti.ClassFieldTheory

variable (p : ℕ) {m : ℕ} [NeZero m]

private theorem isCoprime_span_spanNat_rat (hpm : p.Coprime m) :
    IsCoprime (Ideal.span {(p : 𝓞 ℚ)}) (Modulus.spanNat ℚ m).finitePart := by
  rw [Modulus.spanNat_finitePart, Ideal.isCoprime_span_singleton_iff,
    RingOfIntegers.isCoprime_natCast]
  exact hpm

/-! ### The local units acting trivially -/

section NeZero

variable [NeZero p]

/-- For `m > 2` and `p` prime to `m`, no local unit above `p` other than `1` acts trivially on the
ray class tower of `ℚ` of modulus `(m)`: only the unit `1` of `ℤ` is congruent to one modulo `m`. -/
theorem ker_localUnitsToRayTower_spanNat_rat (hm : 2 < m) (hpm : p.Coprime m) :
    (localUnitsToRayTower p (Modulus.spanNat ℚ m)).ker = ⊥ := by
  rw [(isCoprime_span_spanNat_rat p hpm).ker_localUnitsToRayTower,
    unitsCongruenceSubgroup_spanNat_rat_eq_bot hm, Subgroup.map_bot]
  refine le_bot_iff.mp (Subgroup.topologicalClosure_minimal _ le_rfl ?_)
  rw [Subgroup.coe_bot]
  exact isClosed_singleton

/-- For the trivial modulus, the local units above `p` acting trivially on the ray class tower of
`ℚ` are exactly `±1`. -/
theorem ker_localUnitsToRayTower_one_rat :
    (localUnitsToRayTower p (Modulus.one ℚ)).ker = Subgroup.zpowers (-1) := by
  have h := isCoprime_span_spanNat_rat p (Nat.coprime_one_right p)
  rw [Modulus.spanNat_one] at h
  rw [h.ker_localUnitsToRayTower, unitsCongruenceSubgroup_one, ← MonoidHom.range_eq_map,
    range_diagonal_rat]
  -- The subgroup `{±1}` is finite, hence closed.
  have : Finite (Subgroup.zpowers (-1 : LocalUnitsAt (𝓞 ℚ) ℚ p)) :=
    finite_zpowers.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, neg_one_sq⟩)
  refine IsClosed.subgroup_topologicalClosure_eq ?_
  exact (Set.toFinite _).isClosed

/-- For `m > 2` and `p ≠ 1` prime to `m`, the diagonal unit `-1` acts nontrivially on the ray class
tower of `ℚ` of modulus `(m)`, as it is not congruent to one modulo `m`. -/
theorem localUnitsToRayTower_neg_one_ne_one_rat (hp : p ≠ 1) (hm : 2 < m) (hpm : p.Coprime m) :
    localUnitsToRayTower p (Modulus.spanNat ℚ m) (-1) ≠ 1 := by
  have : Nonempty (PrimesDividingNat (𝓞 ℚ) p) := nonempty_primesDividingNat
    (RingOfIntegers.not_isField ℚ) (by rwa [RingOfIntegers.isUnit_natCast, Nat.isUnit_iff])
  rw [ne_eq, ← MonoidHom.mem_ker, ker_localUnitsToRayTower_spanNat_rat p hm hpm, Subgroup.mem_bot,
    ← diagonal_neg_one, ← map_one (diagonal (𝓞 ℚ) ℚ p), diagonal_injective.eq_iff]
  intro h
  have := congrArg (fun u : (𝓞 ℚ)ˣ ↦ ((u : 𝓞 ℚ) : ℚ)) h
  norm_num at this

end NeZero

variable [Fact p.Prime]

/-- The action of `ℤ_pˣ` on the ray class tower of `ℚ` of a base modulus `𝔣`, read through the
identification `ratLocalUnitsEquiv` of the local units above `p`. -/
private def ratPadicUnitsToRayTower (𝔣 : Modulus ℚ) : ℤ_[p]ˣ →ₜ* Gal(rayTowerField p 𝔣/ℚ) :=
  ⟨(localUnitsToRayTower p 𝔣).comp (ratLocalUnitsEquiv p).symm.toMonoidHom,
    (continuous_localUnitsToRayTower p 𝔣).comp (ratLocalUnitsEquiv p).symm.continuous⟩

private theorem ratPadicUnitsToRayTower_apply (𝔣 : Modulus ℚ) (u : ℤ_[p]ˣ) :
    ratPadicUnitsToRayTower p 𝔣 u = localUnitsToRayTower p 𝔣 ((ratLocalUnitsEquiv p).symm u) :=
  (rfl)

/-! ### The modulus `(m)` with `φ(m) = 2` -/

/-- For `φ(m) = 2` and `p` prime to `m`, the `p`-adic units act faithfully and transitively on the
ray class tower of `ℚ` of modulus `(m)`: `ℤ_pˣ ≃ₜ* Gal(ℚ(p^∞ m)/ℚ)`. -/
def ratPadicUnitsRayTowerEquiv (hm : m.totient = 2) (hpm : p.Coprime m) :
    ℤ_[p]ˣ ≃ₜ* Gal(rayTowerField p (Modulus.spanNat ℚ m)/ℚ) :=
  -- `φ(m) = 2` forces `m ∈ {3, 4, 6}`, since `φ(1) = φ(2) = 1`.
  have h2 : 2 < m := by
    by_contra h
    interval_cases m <;> simp_all
  have := subsingleton_rayClassGroup_spanNat_rat hm.le
  have : T2Space Gal(rayTowerField p (Modulus.spanNat ℚ m)/ℚ) := krullTopology_t2
  .ofBijectiveOfCompact (ratPadicUnitsToRayTower p _) (map_continuous _)
    ⟨((MonoidHom.ker_eq_bot_iff _).mp (ker_localUnitsToRayTower_spanNat_rat p h2 hpm)).comp
      (ratLocalUnitsEquiv p).symm.injective,
      (surjective_localUnitsToRayTower p _).comp (ratLocalUnitsEquiv p).symm.surjective⟩

/-- The isomorphism `ℤ_pˣ ≃ₜ* Gal(ℚ(p^∞ m)/ℚ)` is the action of the local units above `p`. -/
@[simp] theorem ratPadicUnitsRayTowerEquiv_apply (hm : m.totient = 2) (hpm : p.Coprime m)
    (u : ℤ_[p]ˣ) :
    ratPadicUnitsRayTowerEquiv p hm hpm u =
      localUnitsToRayTower p (Modulus.spanNat ℚ m) ((ratLocalUnitsEquiv p).symm u) := by
  have : T2Space Gal(rayTowerField p (Modulus.spanNat ℚ m)/ℚ) := krullTopology_t2
  exact congrFun (ContinuousMulEquiv.coe_ofBijectiveOfCompact _ _ _) u

/-! ### The trivial modulus -/

private theorem ratPadicUnitsToRayTower_one_eq_one_iff (u : ℤ_[p]ˣ) :
    ratPadicUnitsToRayTower p (Modulus.one ℚ) u = 1 ↔ u ∈ Subgroup.zpowers (-1) := by
  rw [ratPadicUnitsToRayTower_apply, ← MonoidHom.mem_ker, ker_localUnitsToRayTower_one_rat,
    Subgroup.mem_zpowers_iff_of_sq_eq_one neg_one_sq,
    Subgroup.mem_zpowers_iff_of_sq_eq_one neg_one_sq, ContinuousMulEquiv.symm_apply_eq,
    ContinuousMulEquiv.symm_apply_eq, map_one, ratLocalUnitsEquiv_neg_one]

/-- For the trivial modulus, the `p`-adic units modulo `±1` act faithfully and transitively on the
ray class tower of `ℚ`: `ℤ_pˣ ⧸ {±1} ≃ₜ* Gal(ℚ(p^∞)/ℚ)`. -/
def ratPadicUnitsQuotientRayTowerEquiv :
    (ℤ_[p]ˣ ⧸ Subgroup.zpowers (-1)) ≃ₜ* Gal(rayTowerField p (Modulus.one ℚ)/ℚ) :=
  have : Subsingleton (RayClassGroup (Modulus.one ℚ)) := Modulus.spanNat_one (K := ℚ) ▸
    subsingleton_rayClassGroup_spanNat_rat (n := 1) (by simp)
  have : T2Space Gal(rayTowerField p (Modulus.one ℚ)/ℚ) := krullTopology_t2
  have hker (u) := ratPadicUnitsToRayTower_one_eq_one_iff p u
  .ofBijectiveOfCompact (ContinuousMonoidHom.quotientLift (ratPadicUnitsToRayTower p _) _
      fun u hu ↦ MonoidHom.mem_ker.mpr ((hker u).mpr hu)) (map_continuous _)
    ⟨by
      rw [← MonoidHom.coe_ofClass (ContinuousMonoidHom.quotientLift _ _ _),
        ContinuousMonoidHom.coe_quotientLift, QuotientGroup.injective_lift_iff]
      exact Subgroup.ext fun u ↦ (hker u).symm,
    fun σ ↦
      have ⟨u, hu⟩ := (surjective_localUnitsToRayTower p _).comp
        (ratLocalUnitsEquiv p).symm.surjective σ
      ⟨u, by rw [ContinuousMonoidHom.quotientLift_mk, ratPadicUnitsToRayTower_apply]; exact hu⟩⟩

/-- The isomorphism `ℤ_pˣ ⧸ {±1} ≃ₜ* Gal(ℚ(p^∞)/ℚ)` sends the class of `u` to the action of the
local unit `u` above `p`. -/
@[simp] theorem ratPadicUnitsQuotientRayTowerEquiv_mk (u : ℤ_[p]ˣ) :
    ratPadicUnitsQuotientRayTowerEquiv p u =
      localUnitsToRayTower p (Modulus.one ℚ) ((ratLocalUnitsEquiv p).symm u) := by
  have : T2Space Gal(rayTowerField p (Modulus.one ℚ)/ℚ) := krullTopology_t2
  exact (congrFun (ContinuousMulEquiv.coe_ofBijectiveOfCompact
    (ContinuousMonoidHom.quotientLift (ratPadicUnitsToRayTower p (Modulus.one ℚ)) _ _) _ _)
      _).trans (ContinuousMonoidHom.quotientLift_mk _ _ _ u)

end TauCeti.ClassFieldTheory
