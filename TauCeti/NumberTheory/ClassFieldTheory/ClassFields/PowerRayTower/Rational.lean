/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.PowerRayTower.TrivialBase
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocalUnits.Reduction.Rat
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Rat
public import TauCeti.Data.Nat.Totient
import TauCeti.NumberTheory.NumberField.Ideal.DegreeOne
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Rational ray towers

For a prime `p` and any base modulus with finite part prime to `p`, projecting the finite
injection to `(pⁿ)` gives the residue modulo signs. At base one the Galois group is
`ℤ_[p]ˣ / {±1}`. At base `(n)` with `φ(n) = 2` and `p` coprime to `n`, the Galois group is
`ℤ_[p]ˣ`. This includes `n = 3` and `p = 5`.
-/

public noncomputable section

open NumberField TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.LocalUnitsAt

namespace TauCeti.ClassFieldTheory

variable (p : ℕ) [Fact p.Prime]

/-- For `φ(n) = 2` and `p` prime to `n`, the tower over `(n)` has Galois group `ℤ_[p]ˣ`. -/
theorem nonempty_gal_rayTowerField_spanNat_rat_equiv_padicInt_units
    (n : ℕ) (h : n.totient = 2) (hp : n.Coprime p) :
    letI : NeZero n := ⟨(zero_lt_two.trans (Nat.two_lt_of_totient_eq_two h)).ne'⟩
    Nonempty (Gal(rayTowerField p (Modulus.spanNat ℚ n)/ℚ) ≃ₜ* ℤ_[p]ˣ) := by
  let : NeZero n := ⟨(zero_lt_two.trans (Nat.two_lt_of_totient_eq_two h)).ne'⟩
  have hc : IsCoprime (Modulus.spanNat ℚ n).finitePart (Ideal.span {(p : 𝓞 ℚ)}) := by
    rw [Modulus.spanNat_finitePart, Ideal.isCoprime_span_singleton_iff]
    exact hp.cast
  exact ⟨(rayTowerUnitEquiv p hc (subsingleton_rayClassGroup_spanNat_rat h.le)
    (by rw [unitsCongruenceSubgroup_spanNat_rat (Nat.two_lt_of_totient_eq_two h),
      Subgroup.map_bot])).symm.trans (ratLocalUnitsEquiv p)⟩

/-- For any base prime to `p`, reduction followed by the finite injection and projection
to `(pⁿ)` gives the residue modulo signs. -/
theorem ratSpanNatEquivZMod_rayTowerUnitMap {𝔣 : Modulus ℚ}
    (hc : IsCoprime 𝔣.finitePart (Ideal.span {(p : 𝓞 ℚ)})) (n : ℕ) (u : ℤ_[p]ˣ) :
    ratSpanNatEquivZMod (p ^ n)
      (classMap (spanNat_dvd_rayTowerModulus p 𝔣 n)
        (rayTowerUnitMap p hc n (reduction ℚ p n ((ratLocalUnitsEquiv p).symm u)))) =
      ↑(PadicInt.unitsToZModPow n u) := by
  rw [classMap_rayTowerUnitMap_mk]
  -- Adding the modulus gives a nonzero representative even at level zero.
  let a := (PadicInt.toZModPow n u.val).val + p ^ n
  have ha : PadicInt.toZModPow n u.val = (a : ZMod (p ^ n)) := by simp [a]
  have hne : (a : 𝓞 ℚ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.add_pos_right _ (pow_pos (Fact.out : p.Prime).pos n)).ne'
  have hr := coe_reduction_ratLocalUnitsEquiv_symm_eq_mk p n u (a := (a : ℤ)) (by simpa using ha)
  rw [Int.cast_natCast] at hr
  have hI : Ideal.span {(a : 𝓞 ℚ)} ∈ integralIdealsPrimeTo (Modulus.spanNat ℚ (p ^ n)) := by
    rw [span_singleton_mem_integralIdealsPrimeTo_iff hne, ← hr]
    exact Units.isUnit _
  rw [← idealClass_eq_residueRayClass_of_infinitePart_eq_empty (J := ⟨_, hI⟩)
    (Modulus.spanNat_infinitePart _) rfl hr.symm]
  apply ratSpanNatEquivZMod_idealClass
  rw [Subtype.coe_mk, RingOfIntegers.absNorm_span_natCast_of_finrank_eq_one (Module.finrank_self ℚ),
    PadicInt.coe_unitsToZModPow_apply, ha]

/-- The rational tower map before dividing by the signs. -/
def ratRayTowerArtin : ℤ_[p]ˣ →* Gal(rayTowerField p (Modulus.one ℚ)/ℚ) :=
  (rayTowerUnitArtin p (Modulus.isCoprime_one_finitePart (K := ℚ) _)).comp
    (ratLocalUnitsEquiv p).symm.toMulEquiv.toMonoidHom

theorem ratRayTowerArtin_apply (u : ℤ_[p]ˣ) :
    ratRayTowerArtin p u = rayTowerUnitArtin p (Modulus.isCoprime_one_finitePart (K := ℚ) _)
      ((ratLocalUnitsEquiv p).symm u) := by
  simp [ratRayTowerArtin]

/-- The closure of the diagonal units at base one corresponds to the two signs. -/
theorem map_topologicalClosure_diagonal_ratLocalUnitsEquiv :
    ((unitsCongruenceSubgroup (Modulus.one ℚ)).map (diagonal ℚ p)).topologicalClosure.map
      (ratLocalUnitsEquiv p).toMulEquiv.toMonoidHom = Subgroup.zpowers (-1) := by
  let D := (unitsCongruenceSubgroup (Modulus.one ℚ)).map (diagonal ℚ p)
  have hd : IsClosed (D : Set (LocalUnitsAt ℚ p)) := by
    have : Finite (𝓞 ℚ)ˣ :=
      Finite.of_injective _ (Units.mapEquiv Rat.ringOfIntegersEquiv.toMulEquiv).injective
    rw [Subgroup.coe_map]
    exact ((Set.toFinite _).image _).isClosed
  rw [hd.subgroup_topologicalClosure_eq]
  simp only [D, unitsCongruenceSubgroup_one_rat, MonoidHom.map_zpowers]
  exact congrArg Subgroup.zpowers (by rw [diagonal_neg_one]; exact ratLocalUnitsEquiv_neg_one p)

/-- The kernel is exactly `{1, -1}`, also at two. -/
theorem ker_ratRayTowerArtin : (ratRayTowerArtin p).ker = Subgroup.zpowers (-1) := by
  rw [ratRayTowerArtin, MulEquiv.toMonoidHom_eq_coe, MonoidHom.ker_comp_mulEquiv,
    ker_rayTowerUnitArtin]
  -- The inverse of the underlying multiplicative equivalence of e.symm is e.toMulEquiv.
  exact map_topologicalClosure_diagonal_ratLocalUnitsEquiv p

@[simp] theorem ratRayTowerArtin_eq_one_iff (u : ℤ_[p]ˣ) :
    ratRayTowerArtin p u = 1 ↔ u = 1 ∨ u = -1 := by
  rw [← MonoidHom.mem_ker, ker_ratRayTowerArtin, Subgroup.mem_zpowers_neg_one_iff]

@[simp] theorem ratRayTowerArtin_neg_one : ratRayTowerArtin p (-1) = 1 :=
  (ratRayTowerArtin_eq_one_iff p _).mpr (.inr rfl)

/-- The rational tower map is continuous for the Krull topology. -/
@[fun_prop] theorem continuous_ratRayTowerArtin : Continuous (ratRayTowerArtin p) := by
  rw [funext (ratRayTowerArtin_apply p)]
  exact (continuous_rayTowerUnitArtin p (Modulus.isCoprime_one_finitePart (K := ℚ) _)).comp
    (ratLocalUnitsEquiv p).symm.continuous

/-- Every automorphism in the rational tower is represented by a local unit. -/
theorem ratRayTowerArtin_surjective : Function.Surjective (ratRayTowerArtin p) := by
  rw [funext (ratRayTowerArtin_apply p)]
  exact (rayTowerUnitArtin_surjective p (Modulus.isCoprime_one_finitePart (K := ℚ) _)
    subsingleton_rayClassGroup_one).comp (ratLocalUnitsEquiv p).symm.surjective

/-- At base one the rational Galois group is the `p`-adic units modulo signs. -/
theorem nonempty_gal_rayTowerField_one_equiv_padicInt_units_quotient :
    Nonempty (Gal(rayTowerField p (Modulus.one ℚ)/ℚ) ≃ₜ* ℤ_[p]ˣ ⧸ Subgroup.zpowers (-1)) := by
  exact ⟨(rayTowerUnitQuotientEquiv p (Modulus.isCoprime_one_finitePart (K := ℚ) _)
    subsingleton_rayClassGroup_one).symm.trans ((ratLocalUnitsEquiv p).quotientCongr _ _
      (map_topologicalClosure_diagonal_ratLocalUnitsEquiv p))⟩

end TauCeti.ClassFieldTheory
