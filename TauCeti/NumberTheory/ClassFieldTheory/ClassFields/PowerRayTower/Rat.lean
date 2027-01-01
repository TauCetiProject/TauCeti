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
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
import TauCeti.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.NumberTheory.NumberField.RingOfIntegers.IntCast

/-!
# The ray class tower of `ℚ`

Let `p` be a prime. This file computes the Galois group `Gal(ℚ(p^∞ 𝔣)/ℚ)` of the ray class tower of
`ℚ` for two moduli `𝔣` without real place, through the action `localUnitsToRayTower` of the local
units `ℤ_pˣ` above `p`. Its kernel is the closure of the image of the units of `ℤ` congruent to one
modulo `𝔣`, which for these moduli is finite. Both moduli have trivial ray class group, so the
computation specialises `IsCoprime.localUnitsQuotientRayTowerEquiv`.

* For `𝔣 = (m)` with `φ(m) = 2`, that is `m ∈ {3, 4, 6}`, and `p` prime to `m`, no unit of `ℤ`
  other than `1` is congruent to one modulo `m`, and the ray class group modulo `(m)` is trivial.
  The action of the local units on the tower is faithful and gives every automorphism:
  `ℤ_pˣ ≃ₜ* Gal(ℚ(p^∞ m)/ℚ)` (`TauCeti.ClassFieldTheory.ratPadicUnitsRayTowerEquiv`), for example
  `ℤ_5ˣ ≃ₜ* Gal(ℚ(5^∞ · 3)/ℚ)`. Dividing by the closure of the full unit group `{±1}` instead
  would give the wrong kernel, since `-1` acts nontrivially
  (`TauCeti.ClassFieldTheory.localUnitsToRayTower_neg_one_ne_one_rat`).
* For `𝔣 = 1` every unit of `ℤ` is congruent to one, the ray class group is trivial, and the
  action of the local units factors through an isomorphism `ℤ_pˣ ⧸ {±1} ≃ₜ* Gal(ℚ(p^∞)/ℚ)`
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

/-! ### The local units acting trivially -/

/-- For `m > 2` the closure of the diagonal image of the units congruent to one modulo `(m)` is
trivial, as only the unit `1` of `ℤ` is congruent to one modulo `m`. -/
private theorem topologicalClosure_map_diagonal_spanNat_rat_eq_bot (hm : 2 < m) :
    ((unitsCongruenceSubgroup (Modulus.spanNat ℚ m)).map
      (diagonal (𝓞 ℚ) ℚ p)).topologicalClosure = ⊥ := by
  rw [unitsCongruenceSubgroup_spanNat_rat_eq_bot hm, Subgroup.map_bot]
  refine le_bot_iff.mp (Subgroup.topologicalClosure_minimal _ le_rfl ?_)
  rw [Subgroup.coe_bot]
  exact isClosed_singleton

/-- For the trivial modulus, the closure of the diagonal image of the units congruent to one is
`{±1}`. -/
private theorem topologicalClosure_map_diagonal_one_rat :
    ((unitsCongruenceSubgroup (Modulus.one ℚ)).map
      (diagonal (𝓞 ℚ) ℚ p)).topologicalClosure = Subgroup.zpowers (-1) := by
  rw [unitsCongruenceSubgroup_one, ← MonoidHom.range_eq_map, range_diagonal_rat]
  -- The subgroup `{±1}` is finite, hence closed.
  have : Finite (Subgroup.zpowers (-1 : LocalUnitsAt (𝓞 ℚ) ℚ p)) :=
    finite_zpowers.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, neg_one_sq⟩)
  refine IsClosed.subgroup_topologicalClosure_eq ?_
  exact (Set.toFinite _).isClosed

/-- The ideal `(p)` is coprime to the finite part of the trivial modulus of `ℚ`. -/
private theorem isCoprime_span_one_rat :
    IsCoprime (Ideal.span {(p : 𝓞 ℚ)}) (Modulus.one ℚ).finitePart := by
  rw [← Modulus.spanNat_one]
  exact Modulus.isCoprime_span_natCast_spanNat_finitePart_iff.mpr (Nat.coprime_one_right p)

section NeZero

variable [NeZero p]

/-- For `m > 2` and `p` prime to `m`, no local unit above `p` other than `1` acts trivially on the
ray class tower of `ℚ` of modulus `(m)`: only the unit `1` of `ℤ` is congruent to one modulo `m`. -/
theorem ker_localUnitsToRayTower_spanNat_rat (hm : 2 < m) (hpm : p.Coprime m) :
    (localUnitsToRayTower p (Modulus.spanNat ℚ m)).ker = ⊥ := by
  rw [(Modulus.isCoprime_span_natCast_spanNat_finitePart_iff.mpr hpm).ker_localUnitsToRayTower,
    topologicalClosure_map_diagonal_spanNat_rat_eq_bot p hm]

/-- For the trivial modulus, the local units above `p` acting trivially on the ray class tower of
`ℚ` are exactly `±1`. -/
theorem ker_localUnitsToRayTower_one_rat :
    (localUnitsToRayTower p (Modulus.one ℚ)).ker = Subgroup.zpowers (-1) := by
  rw [(isCoprime_span_one_rat p).ker_localUnitsToRayTower, topologicalClosure_map_diagonal_one_rat]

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

/-! ### The modulus `(m)` with `φ(m) = 2` -/

/-- `φ(m) = 2` forces `m > 2`, since `φ(1) = φ(2) = 1`. -/
private theorem two_lt_of_totient_eq_two (hm : m.totient = 2) : 2 < m := by
  by_contra h
  interval_cases m <;> simp_all

/-- For `φ(m) = 2` and `p` prime to `m`, the action of the `p`-adic units on the ray class tower of
`ℚ` of modulus `(m)` is faithful and gives every automorphism: `ℤ_pˣ ≃ₜ* Gal(ℚ(p^∞ m)/ℚ)`. It is
`IsCoprime.localUnitsQuotientRayTowerEquiv`, whose quotient is here by the trivial subgroup. -/
def ratPadicUnitsRayTowerEquiv (hm : m.totient = 2) (hpm : p.Coprime m) :
    ℤ_[p]ˣ ≃ₜ* Gal(rayTowerField p (Modulus.spanNat ℚ m)/ℚ) :=
  have := subsingleton_rayClassGroup_spanNat_rat hm.le
  (ratLocalUnitsEquiv p).symm.trans <|
    (ContinuousMulEquiv.quotientKerEquivOfRightInverse (.id _) id continuous_id
      (show Function.RightInverse id (ContinuousMonoidHom.id _) from fun _ ↦ rfl) (by
        rw [topologicalClosure_map_diagonal_spanNat_rat_eq_bot p (two_lt_of_totient_eq_two hm)]
        exact MonoidHom.ker_id.symm)).symm.trans
    (Modulus.isCoprime_span_natCast_spanNat_finitePart_iff.mpr hpm).localUnitsQuotientRayTowerEquiv

/-- The isomorphism `ℤ_pˣ ≃ₜ* Gal(ℚ(p^∞ m)/ℚ)` is the action of the local units above `p`. -/
@[simp] theorem ratPadicUnitsRayTowerEquiv_apply (hm : m.totient = 2) (hpm : p.Coprime m)
    (u : ℤ_[p]ˣ) :
    ratPadicUnitsRayTowerEquiv p hm hpm u =
      localUnitsToRayTower p (Modulus.spanNat ℚ m) ((ratLocalUnitsEquiv p).symm u) := by
  -- `simp` also removes the local instance in the body of the definition.
  simp only [ratPadicUnitsRayTowerEquiv, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.quotientKerEquivOfRightInverse_symm_apply, id_eq,
    IsCoprime.localUnitsQuotientRayTowerEquiv_mk]

/-! ### The trivial modulus -/

/-- For the trivial modulus, the action of the `p`-adic units on the ray class tower of `ℚ`
factors through an isomorphism `ℤ_pˣ ⧸ {±1} ≃ₜ* Gal(ℚ(p^∞)/ℚ)`. It is
`IsCoprime.localUnitsQuotientRayTowerEquiv`, whose quotient is here by `{±1}`. -/
def ratPadicUnitsQuotientRayTowerEquiv :
    (ℤ_[p]ˣ ⧸ Subgroup.zpowers (-1)) ≃ₜ* Gal(rayTowerField p (Modulus.one ℚ)/ℚ) :=
  have : Subsingleton (RayClassGroup (Modulus.one ℚ)) := Modulus.spanNat_one (K := ℚ) ▸
    subsingleton_rayClassGroup_spanNat_rat (n := 1) (by simp)
  ((ratLocalUnitsEquiv p).symm.quotientCongr _ _ <| by
      rw [MonoidHom.map_zpowers, topologicalClosure_map_diagonal_one_rat, MulEquiv.coe_toMonoidHom]
      -- The underlying multiplicative equivalence applies as `(ratLocalUnitsEquiv p).symm`.
      exact congrArg _ ((ratLocalUnitsEquiv p).symm_apply_eq.mpr
        (ratLocalUnitsEquiv_neg_one p).symm)).trans
    (isCoprime_span_one_rat p).localUnitsQuotientRayTowerEquiv

/-- The isomorphism `ℤ_pˣ ⧸ {±1} ≃ₜ* Gal(ℚ(p^∞)/ℚ)` sends the class of `u` to the action of the
local unit `u` above `p`. -/
@[simp] theorem ratPadicUnitsQuotientRayTowerEquiv_mk (u : ℤ_[p]ˣ) :
    ratPadicUnitsQuotientRayTowerEquiv p u =
      localUnitsToRayTower p (Modulus.one ℚ) ((ratLocalUnitsEquiv p).symm u) := by
  -- `simp` also removes the local instance in the body of the definition.
  simp only [ratPadicUnitsQuotientRayTowerEquiv, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.quotientCongr_mk, IsCoprime.localUnitsQuotientRayTowerEquiv_mk]

end TauCeti.ClassFieldTheory
