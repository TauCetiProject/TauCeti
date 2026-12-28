/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.Torsion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import TauCeti.Data.Nat.Totient
import TauCeti.Data.ZMod.Units
import TauCeti.GroupTheory.OrderOfElement.Basic
import TauCeti.GroupTheory.Perm.FinFour.Alternating
import TauCeti.GroupTheory.Perm.FinThree.Alternating
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic

/-!
# Rational groups

A group `G` is **rational** (`TauCeti.IsRationalGroup G`) when every element `x : G` is conjugate
to every power `x ^ n` whose exponent `n : ℕ` is coprime to `orderOf x`. For finite groups this is
the class-theoretic form of rationality: every complex character of `G` takes rational values.

## Main definitions

* `TauCeti.IsRationalGroup G`: every element `x : G` is conjugate to `x ^ n` whenever
  `n.Coprime (orderOf x)`.

## Main results

* `MulEquiv.isRationalGroup_congr`: rationality is invariant under group isomorphism.
* `TauCeti.IsRationalGroup.isConj_inv_of_isOfFinOrder`, `TauCeti.IsRationalGroup.isConj_inv`:
  every finite-order element of a rational group is conjugate to its inverse.
* `TauCeti.isRationalGroup_iff_powers`, `TauCeti.isRationalGroup_iff_zpow`,
  `TauCeti.isRationalGroup_iff_zpowers`: submonoid-generator, integer-power, and cyclic-subgroup
  generator characterizations.
* `TauCeti.isRationalGroup_iff_isConj_inv_of_totient_orderOf_le_two`,
  `TauCeti.IsRationalGroup.totient_orderOf_le_two_of_isConj_pow`: totient-at-most-two criteria
  connecting rationality to ambivalence.
* `TauCeti.IsRationalGroup.of_surjective_of_isMulTorsion`, `TauCeti.IsRationalGroup.of_surjective`,
  `TauCeti.IsRationalGroup.quotient_of_isMulTorsion`, `TauCeti.IsRationalGroup.quotient`: closure
  under homomorphic images and quotients of torsion (in particular finite) groups.
* `TauCeti.isRationalGroup_prod_iff`, `TauCeti.isRationalGroup_pi_iff`: exact closure under binary
  and arbitrary direct products, with no finiteness assumptions.
* `TauCeti.isRationalGroup_of_pow_two_eq_one`, `TauCeti.isRationalGroup_iff_of_isMulCommutative`,
  `TauCeti.isRationalGroup_iff_pow_two_eq_one`, `TauCeti.isRationalGroup_multiplicative_zmod_iff`:
  abelian and exponent-2 characterizations.
* `TauCeti.isRationalGroup_perm`: `Equiv.Perm α` is rational for every type `α`.
* `TauCeti.isRationalGroup_dihedralGroup_iff`, `TauCeti.isRationalGroup_quaternionGroup_two`,
  `TauCeti.isRationalGroup_quaternionGroup_iff`: classification of rational dihedral and
  generalized quaternion groups.
* `TauCeti.not_isRationalGroup_multiplicative_zmod_three`,
  `TauCeti.not_isRationalGroup_alternatingGroup_fin_three`,
  `TauCeti.not_isRationalGroup_alternatingGroup_fin_four`,
  `TauCeti.exists_normal_subgroup_not_isRationalGroup`,
  `TauCeti.exists_extension_not_isRationalGroup`: non-rational witnesses (`C₃`, `A₃`, `A₄`) and
  non-closure under normal subgroups (and hence subgroups, via `A₃ ⊴ S₃`) and extensions
  (`C₂ → C₄ → C₂`).

## References

* D. Kletzing, *Structure and Representations of Q-Groups*, Lecture Notes in Mathematics 1084,
  Springer (1984), Chapter 1.
* I. M. Isaacs, *Character Theory of Finite Groups*, AMS Chelsea Publishing (2006), Chapter 2.
-/

public section

universe u v

namespace TauCeti

section Basic

variable {G : Type u} [Group G] {H : Type v} [Group H]

variable (G) in
/-- A group `G` is **rational** when every element is conjugate to each of its natural-number
powers of exponent coprime to its order. -/
def IsRationalGroup : Prop :=
  ∀ x : G, ∀ n : ℕ, n.Coprime (orderOf x) → IsConj x (x ^ n)

/-- Unfolding lemma for `TauCeti.IsRationalGroup`. -/
theorem isRationalGroup_def :
    IsRationalGroup G ↔ ∀ x : G, ∀ n : ℕ, n.Coprime (orderOf x) → IsConj x (x ^ n) :=
  Iff.rfl

/-- In a rational group, every element is conjugate to any power coprime to its order. -/
theorem IsRationalGroup.isConj_pow (h : IsRationalGroup G) {x : G} {n : ℕ}
    (hn : n.Coprime (orderOf x)) : IsConj x (x ^ n) :=
  h x n hn

/-- Rationality transfers along a group isomorphism. -/
theorem IsRationalGroup.of_mulEquiv (h : IsRationalGroup G) (e : G ≃* H) : IsRationalGroup H := by
  intro y n hn
  have hord : orderOf (e.symm y) = orderOf y := e.symm.orderOf_eq y
  have hconj : IsConj (e.symm y) (e.symm y ^ n) := h (e.symm y) n (hord ▸ hn)
  simpa [map_pow] using e.toMonoidHom.map_isConj hconj

/-- Rationality is invariant under group isomorphism. -/
theorem _root_.MulEquiv.isRationalGroup_congr (e : G ≃* H) :
    IsRationalGroup G ↔ IsRationalGroup H :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

/-- Every trivial (subsingleton) group is rational. -/
theorem isRationalGroup_of_subsingleton [Subsingleton G] : IsRationalGroup G :=
  fun x n _ ↦ by rw [Subsingleton.elim (x ^ n) x]

/-- The trivial group `PUnit` is rational. -/
@[simp]
theorem isRationalGroup_punit : IsRationalGroup PUnit :=
  isRationalGroup_of_subsingleton

/-- In a rational group, every element of finite order is conjugate to its inverse. -/
theorem IsRationalGroup.isConj_inv_of_isOfFinOrder (h : IsRationalGroup G) {x : G}
    (hx : IsOfFinOrder x) : IsConj x x⁻¹ := by
  have hpos : 0 < orderOf x := orderOf_pos_iff.mpr hx
  have hcop : (orderOf x - 1).Coprime (orderOf x) :=
    (Nat.coprime_self_sub_left hpos).mpr (Nat.coprime_one_left _)
  simpa [← inv_pow_eq_pow_orderOf_sub x hpos] using h x (orderOf x - 1) hcop

/-- In a torsion rational group, every element is conjugate to its inverse (ambivalence). -/
theorem IsRationalGroup.isConj_inv (h : IsRationalGroup G) (hG : IsMulTorsion G) (x : G) :
    IsConj x x⁻¹ :=
  h.isConj_inv_of_isOfFinOrder (hG x)

/-- In a rational group, every finite-order element is conjugate to `x ^ k` for every integer `k`
with `k.natAbs` coprime to `orderOf x`. -/
theorem IsRationalGroup.isConj_zpow_of_isOfFinOrder (h : IsRationalGroup G) {x : G}
    (hx : IsOfFinOrder x) {k : ℤ} (hk : k.natAbs.Coprime (orderOf x)) : IsConj x (x ^ k) := by
  cases k with
  | ofNat n => simpa using h x n hk
  | negSucc m =>
    have h1 : IsConj x (x ^ (m + 1)) := h x (m + 1) hk
    have h2 : IsConj (x ^ (m + 1)) (x ^ (m + 1))⁻¹ := h.isConj_inv_of_isOfFinOrder hx.pow
    simpa [zpow_negSucc] using h1.trans h2

/-- A torsion group is rational iff every element is conjugate to every integer power whose
exponent has absolute value coprime to its order. -/
theorem isRationalGroup_iff_zpow (hG : IsMulTorsion G) :
    IsRationalGroup G ↔
      ∀ x : G, ∀ k : ℤ, k.natAbs.Coprime (orderOf x) → IsConj x (x ^ k) := by
  refine ⟨fun h x k hk ↦ h.isConj_zpow_of_isOfFinOrder (hG x) hk, fun h x n hn ↦ ?_⟩
  simpa using h x (n : ℤ) hn

/-- A group is rational iff any two elements generating the same cyclic submonoid are conjugate.
This holds with no finiteness or torsion assumption. -/
theorem isRationalGroup_iff_powers :
    IsRationalGroup G ↔ ∀ x y : G, Submonoid.powers y = Submonoid.powers x → IsConj x y := by
  constructor
  · intro h x y hxy
    obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff y x).mp (hxy ▸ Submonoid.mem_powers y)
    obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff x y).mp (hxy.symm ▸ Submonoid.mem_powers x)
    have hmod : n * m ≡ 1 [MOD orderOf x] :=
      (pow_eq_pow_iff_modEq (x := x)).mp (by rw [pow_mul, hn, hm, pow_one])
    exact hn ▸ h x n (Nat.coprime_of_mul_modEq_one m hmod)
  · intro h x n hn
    refine h x (x ^ n) (le_antisymm
      (Submonoid.powers_le.mpr (Submonoid.pow_mem _ (Submonoid.mem_powers x) n))
      (Submonoid.powers_le.mpr ?_))
    rw [Submonoid.mem_powers_iff]
    exact exists_pow_eq_self_of_coprime hn

/-- A torsion group is rational iff any two generators of the same cyclic subgroup are conjugate. -/
theorem isRationalGroup_iff_zpowers (hG : IsMulTorsion G) :
    IsRationalGroup G ↔ ∀ x y : G, Subgroup.zpowers y = Subgroup.zpowers x → IsConj x y := by
  rw [isRationalGroup_iff_powers]
  refine forall₂_congr fun x y ↦ imp_congr_left ?_
  rw [← SetLike.coe_set_eq, (hG y).powers_eq_zpowers, (hG x).powers_eq_zpowers, SetLike.coe_set_eq]

/-- If every element of `G` has order of totient at most `2` (that is, order in
`{0, 1, 2, 3, 4, 6}`), then `G` is rational iff every finite-order element is conjugate to its
inverse. -/
theorem isRationalGroup_iff_isConj_inv_of_totient_orderOf_le_two
    (ht : ∀ x : G, (orderOf x).totient ≤ 2) :
    IsRationalGroup G ↔ ∀ x : G, IsOfFinOrder x → IsConj x x⁻¹ := by
  refine ⟨fun h _ hx ↦ h.isConj_inv_of_isOfFinOrder hx, fun hinv x n hn ↦ ?_⟩
  rcases TauCeti.Nat.totient_le_two_iff.mp (ht x) with h0 | h1 | hrest
  · rw [h0, Nat.coprime_zero_right] at hn
    rw [hn, pow_one]
  · rw [orderOf_eq_one_iff.mp h1, one_pow]
  · have hpos : 0 < orderOf x := by omega
    have hmod_cop : (n % orderOf x).Coprime (orderOf x) := by
      rwa [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
    have hlt : n % orderOf x < orderOf x := Nat.mod_lt n hpos
    have hcases : n % orderOf x = 1 ∨ n % orderOf x = orderOf x - 1 := by
      have h2le : 2 ≤ orderOf x := by omega
      have hle : orderOf x ≤ 6 := by omega
      have hne5 : orderOf x ≠ 5 := by omega
      have hcop := hmod_cop.gcd_eq_one
      generalize orderOf x = d at h2le hlt hle hne5 hcop
      generalize n % d = r at hlt hcop
      interval_cases d <;> interval_cases r <;> simp_all
    rw [← pow_mod_orderOf]
    rcases hcases with h1 | hsub
    · rw [h1, pow_one]
    · rw [hsub, ← inv_pow_eq_pow_orderOf_sub x hpos, pow_one]
      exact hinv x (orderOf_pos_iff.mp hpos)

/-- In a rational group, if an element `x` is only conjugate among its powers to `x` and `x⁻¹`,
then `(orderOf x).totient ≤ 2` (so `orderOf x ∈ {0, 1, 2, 3, 4, 6}`). -/
theorem IsRationalGroup.totient_orderOf_le_two_of_isConj_pow (h : IsRationalGroup G) {x : G}
    (hx : ∀ n : ℕ, IsConj x (x ^ n) → x ^ n = x ∨ x ^ n = x⁻¹) :
    (orderOf x).totient ≤ 2 := by
  by_contra hlt
  push Not at hlt
  have h0 : orderOf x ≠ 0 := by intro h0; simp [h0] at hlt
  have : NeZero (orderOf x) := ⟨h0⟩
  have hpos : 0 < orderOf x := Nat.pos_of_ne_zero h0
  have hcard : ({1, -1} : Finset (ZMod (orderOf x))ˣ).card <
      (Finset.univ : Finset (ZMod (orderOf x))ˣ).card := by
    calc ({1, -1} : Finset (ZMod (orderOf x))ˣ).card
      _ ≤ 2 := Finset.card_le_two
      _ < (orderOf x).totient := hlt
      _ = (Finset.univ : Finset (ZMod (orderOf x))ˣ).card := (ZMod.card_units_eq_totient _).symm
  obtain ⟨u, -, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
  obtain ⟨hu1, hun1⟩ := hu
  rcases hx u.val.val (h x u.val.val (ZMod.val_coe_unit_coprime u)) with h1 | hinv
  · have hmod : u.val.val ≡ 1 [MOD orderOf x] :=
      (pow_eq_pow_iff_modEq (x := x)).mp (by simpa using h1)
    have hcast : (u : ZMod (orderOf x)) = 1 := by
      simpa [ZMod.natCast_zmod_val] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    exact hu1 (Units.ext hcast)
  · have hmod : u.val.val ≡ orderOf x - 1 [MOD orderOf x] :=
      (pow_eq_pow_iff_modEq (x := x)).mp (by rwa [← inv_pow_eq_pow_orderOf_sub x hpos, pow_one])
    have hcast : (u : ZMod (orderOf x)) = -1 := by
      have hc := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
      rw [ZMod.natCast_zmod_val, Nat.cast_sub hpos, ZMod.natCast_self, Nat.cast_one, zero_sub] at hc
      exact hc
    exact hun1 (Units.ext hcast)

end Basic

section Closure

variable {G : Type u} [Group G] {H : Type v} [Group H]

/-- Every homomorphic image of a torsion rational group is rational. -/
theorem IsRationalGroup.of_surjective_of_isMulTorsion (hG : IsRationalGroup G)
    (htG : IsMulTorsion G) {f : G →* H} (hf : Function.Surjective f) : IsRationalGroup H := by
  intro y n hn
  obtain ⟨x, rfl⟩ := hf y
  have hx0 : orderOf x ≠ 0 := (orderOf_pos_iff.mpr (htG x)).ne'
  obtain ⟨m, hm, hmn⟩ := hn.exists_coprime_modEq hx0
  have hpow : f x ^ m = f x ^ n := pow_eq_pow_iff_modEq.mpr hmn
  simpa [map_pow, hpow] using f.map_isConj (hG x m hm)

/-- Every homomorphic image of a finite rational group is rational. -/
theorem IsRationalGroup.of_surjective [Finite G] (hG : IsRationalGroup G) {f : G →* H}
    (hf : Function.Surjective f) : IsRationalGroup H :=
  hG.of_surjective_of_isMulTorsion isMulTorsion_of_finite hf

/-- Every quotient of a torsion rational group is rational. -/
theorem IsRationalGroup.quotient_of_isMulTorsion (hG : IsRationalGroup G) (htG : IsMulTorsion G)
    (N : Subgroup G) [N.Normal] : IsRationalGroup (G ⧸ N) :=
  hG.of_surjective_of_isMulTorsion htG (QuotientGroup.mk'_surjective N)

/-- Every quotient of a finite rational group is rational. -/
theorem IsRationalGroup.quotient [Finite G] (hG : IsRationalGroup G)
    (N : Subgroup G) [N.Normal] : IsRationalGroup (G ⧸ N) :=
  hG.quotient_of_isMulTorsion isMulTorsion_of_finite N

/-- The direct product of two rational groups is rational, with no finiteness hypothesis. -/
theorem IsRationalGroup.prod (hG : IsRationalGroup G) (hH : IsRationalGroup H) :
    IsRationalGroup (G × H) := by
  rintro ⟨x, y⟩ n hn
  have hnx : n.Coprime (orderOf x) := hn.coprime_dvd_right (orderOf_map_dvd (MonoidHom.fst G H) _)
  have hny : n.Coprime (orderOf y) := hn.coprime_dvd_right (orderOf_map_dvd (MonoidHom.snd G H) _)
  obtain ⟨cx, hcx⟩ := isConj_iff.mp (hG x n hnx)
  obtain ⟨cy, hcy⟩ := isConj_iff.mp (hH y n hny)
  exact isConj_iff.mpr ⟨(cx, cy), Prod.ext hcx hcy⟩

/-- A binary product is rational iff both factors are rational. -/
@[simp]
theorem isRationalGroup_prod_iff :
    IsRationalGroup (G × H) ↔ IsRationalGroup G ∧ IsRationalGroup H := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hG, hH⟩ ↦ hG.prod hH⟩
  · intro x n hn
    have hord : orderOf (x, (1 : H)) = orderOf x := by
      rw [Prod.orderOf_mk, orderOf_one, Nat.lcm_one_right]
    simpa using (MonoidHom.fst G H).map_isConj (h (x, 1) n (hord ▸ hn))
  · intro y n hn
    have hord : orderOf ((1 : G), y) = orderOf y := by
      rw [Prod.orderOf_mk, orderOf_one, Nat.lcm_one_left]
    simpa using (MonoidHom.snd G H).map_isConj (h (1, y) n (hord ▸ hn))

/-- An arbitrary direct product of rational groups is rational, with no finiteness hypothesis on
the index type or the factors. -/
theorem IsRationalGroup.pi {ι : Type*} {F : ι → Type*} [∀ i, Group (F i)]
    (hF : ∀ i, IsRationalGroup (F i)) : IsRationalGroup (∀ i, F i) := by
  intro x n hn
  have hconj : ∀ i, ∃ c : F i, c * x i * c⁻¹ = x i ^ n := fun i ↦
    isConj_iff.mp (hF i (x i) n (hn.coprime_dvd_right (orderOf_map_dvd (Pi.evalMonoidHom F i) x)))
  choose c hc using hconj
  exact isConj_iff.mpr ⟨c, funext hc⟩

/-- An arbitrary direct product is rational iff every factor is rational. -/
@[simp]
theorem isRationalGroup_pi_iff {ι : Type*} {F : ι → Type*} [∀ i, Group (F i)] :
    IsRationalGroup (∀ i, F i) ↔ ∀ i, IsRationalGroup (F i) := by
  refine ⟨fun h i x n hn ↦ ?_, IsRationalGroup.pi⟩
  classical
  have hord : orderOf (Pi.mulSingle i x : ∀ j, F j) = orderOf x :=
    orderOf_injective (MonoidHom.mulSingle F i) (Pi.mulSingle_injective i) x
  have hc := (Pi.evalMonoidHom F i).map_isConj (h (Pi.mulSingle i x) n (hord ▸ hn))
  simpa using hc

end Closure

section Abelian

variable {G : Type u} [Group G]

/-- An abelian group is rational iff every element of finite order has square `1`. -/
theorem isRationalGroup_iff_of_isMulCommutative [IsMulCommutative G] :
    IsRationalGroup G ↔ ∀ x : G, IsOfFinOrder x → x ^ 2 = 1 := by
  constructor
  · intro h x hx
    obtain ⟨c, hc⟩ := isConj_iff.mp (h.isConj_inv_of_isOfFinOrder hx)
    have hinv : x = x⁻¹ := by
      rw [IsMulCommutative.is_comm.comm c x, mul_inv_cancel_right] at hc
      exact hc
    rw [sq, ← mul_inv_cancel x, ← hinv]
  · intro h x n hn
    by_cases hx : IsOfFinOrder x
    · rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one (h x hx)) with h1 | h2
      · rw [orderOf_eq_one_iff.mp h1, one_pow]
      · have hodd : n ≡ 1 [MOD 2] := Nat.odd_iff.mp (Nat.coprime_two_right.mp (h2 ▸ hn))
        rw [pow_eq_pow_of_modEq hodd (h x hx), pow_one]
    · rw [orderOf_eq_zero_iff.mpr hx, Nat.coprime_zero_right] at hn
      rw [hn, pow_one]

/-- Any group in which every element has square `1` is rational. -/
theorem isRationalGroup_of_pow_two_eq_one (h : ∀ x : G, x ^ 2 = 1) : IsRationalGroup G := by
  have hinv (x : G) : x⁻¹ = x := inv_eq_of_mul_eq_one_left (by simpa [sq] using h x)
  have : IsMulCommutative G := ⟨⟨fun x y ↦ by
    rw [← hinv (x * y), mul_inv_rev, hinv, hinv]⟩⟩
  exact isRationalGroup_iff_of_isMulCommutative.mpr fun x _ ↦ h x

/-- A torsion abelian group is rational iff every element has square `1`. -/
theorem isRationalGroup_iff_pow_two_eq_one [IsMulCommutative G] (hG : IsMulTorsion G) :
    IsRationalGroup G ↔ ∀ x : G, x ^ 2 = 1 :=
  isRationalGroup_iff_of_isMulCommutative.trans
    ⟨fun h x ↦ h x (hG x), fun h x _ ↦ h x⟩

/-- Every torsion-free group satisfies `TauCeti.IsRationalGroup` vacuously on nontrivial elements
(since every nontrivial element has order `0`, and `n.Coprime 0 ↔ n = 1`). -/
theorem isRationalGroup_of_isMulTorsionFree [IsMulTorsionFree G] : IsRationalGroup G := by
  intro x n hn
  rcases eq_or_ne x 1 with rfl | hx
  · rw [one_pow]
  · rw [orderOf_eq_zero_iff.mpr (not_isOfFinOrder_of_isMulTorsionFree hx),
      Nat.coprime_zero_right] at hn
    rw [hn, pow_one]

/-- The infinite cyclic group `Multiplicative ℤ` satisfies `TauCeti.IsRationalGroup`. -/
@[simp]
theorem isRationalGroup_multiplicative_int : IsRationalGroup (Multiplicative ℤ) :=
  isRationalGroup_of_isMulTorsionFree

/-- `Multiplicative (ZMod n)` is rational iff `n = 0`, `n = 1`, or `n = 2`. -/
theorem isRationalGroup_multiplicative_zmod_iff (n : ℕ) :
    IsRationalGroup (Multiplicative (ZMod n)) ↔ n = 0 ∨ n = 1 ∨ n = 2 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [true_or, iff_true]
    exact isRationalGroup_multiplicative_int
  have : NeZero n := ⟨hn0⟩
  rw [isRationalGroup_iff_pow_two_eq_one isMulTorsion_of_finite]
  constructor
  · intro h
    have h2 : (2 : ZMod n) = 0 := by
      have hsq := congrArg Multiplicative.toAdd (h (Multiplicative.ofAdd (1 : ZMod n)))
      simpa [sq, one_add_one_eq_two] using hsq
    have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by simpa using h2)
    have hle : n ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  · rintro (rfl | rfl | rfl)
    · exact absurd rfl hn0
    · exact fun x ↦ Subsingleton.elim _ _
    · intro x
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_one, two_nsmul]
      generalize Multiplicative.toAdd x = a
      fin_cases a <;> decide

/-- The cyclic group `C₃` is not rational. -/
theorem not_isRationalGroup_multiplicative_zmod_three :
    ¬ IsRationalGroup (Multiplicative (ZMod 3)) := by
  rw [isRationalGroup_multiplicative_zmod_iff]
  decide

end Abelian

section Symmetric

variable {α : Type u}

private noncomputable def permRep (σ : Equiv.Perm α) (x : α) : α :=
  Quotient.out (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x)

private theorem permRep_sameCycle (σ : Equiv.Perm α) (x : α) :
    σ.SameCycle (permRep σ x) x :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x))

private theorem permRep_eq_of_sameCycle {σ : Equiv.Perm α} {x y : α}
    (h : σ.SameCycle x y) : permRep σ x = permRep σ y :=
  congrArg Quotient.out (Quotient.sound h)

private noncomputable def permScale (σ : Equiv.Perm α) (r : ℕ) (x : α) : α :=
  (σ ^ ((permRep_sameCycle σ x).choose * r)) (permRep σ x)

private theorem permScale_zpow_rep (σ : Equiv.Perm α) (r : ℕ) (a : α) (k : ℤ)
    (ha : permRep σ a = a) : permScale σ r ((σ ^ k) a) = (σ ^ (k * r)) a := by
  have hrep : permRep σ ((σ ^ k) a) = a :=
    (permRep_eq_of_sameCycle (⟨k, rfl⟩ : σ.SameCycle a ((σ ^ k) a))).symm.trans ha
  let k₀ := (permRep_sameCycle σ ((σ ^ k) a)).choose
  have hk₀ : (σ ^ k₀) (permRep σ ((σ ^ k) a)) = (σ ^ k) a :=
    (permRep_sameCycle σ ((σ ^ k) a)).choose_spec
  rw [hrep] at hk₀
  have hfix : (σ ^ (k₀ - k)) a = a := by
    rw [sub_eq_neg_add, zpow_add, zpow_neg, Equiv.Perm.mul_apply, hk₀, ← Equiv.Perm.mul_apply,
      inv_mul_cancel, Equiv.Perm.one_apply]
  have heq : (σ ^ ((k₀ - k) * r)) a = a := by
    rw [zpow_mul, zpow_natCast]
    exact Function.IsFixedPt.perm_pow hfix r
  change (σ ^ (k₀ * r)) (permRep σ ((σ ^ k) a)) = (σ ^ (k * r)) a
  rw [hrep, show k₀ * r = k * r + (k₀ - k) * r by ring, zpow_add, Equiv.Perm.mul_apply, heq]

private theorem permScale_apply_eq (σ : Equiv.Perm α) (r : ℕ) (x : α) :
    permScale σ r (σ x) = (σ ^ r) (permScale σ r x) := by
  set a := permRep σ x
  have ha : permRep σ a = a := permRep_eq_of_sameCycle (permRep_sameCycle σ x)
  obtain ⟨k, hk⟩ := permRep_sameCycle σ x
  have h1 : permScale σ r x = (σ ^ (k * r)) a := by rw [← hk]; exact permScale_zpow_rep σ r a k ha
  have hσx : σ x = (σ ^ (k + 1)) a := by
    rw [← hk, add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
  rw [h1, hσx, permScale_zpow_rep σ r a (k + 1) ha, add_mul, one_mul, add_comm, zpow_add,
    zpow_natCast, Equiv.Perm.mul_apply]

private theorem permScale_comp (σ : Equiv.Perm α) {n m : ℕ} (hnm : σ ^ (n * m) = σ) (x : α) :
    permScale σ m (permScale σ n x) = x := by
  set a := permRep σ x
  have ha : permRep σ a = a := permRep_eq_of_sameCycle (permRep_sameCycle σ x)
  obtain ⟨k, hk⟩ := permRep_sameCycle σ x
  rw [← hk, permScale_zpow_rep σ n a k ha, permScale_zpow_rep σ m a (k * n) ha]
  rw [mul_assoc, mul_comm k, ← Nat.cast_mul, zpow_mul, zpow_natCast, hnm]

variable (α) in
/-- **Every symmetric group `Equiv.Perm α` is rational**, for any type `α` (finite or infinite). -/
@[simp]
theorem isRationalGroup_perm : IsRationalGroup (Equiv.Perm α) := by
  intro σ n hn
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hn
  have hnm : σ ^ (n * m) = σ := by rw [pow_mul, hm]
  let τ : Equiv.Perm α :=
    { toFun := permScale σ n, invFun := permScale σ m
      left_inv := permScale_comp σ hnm, right_inv := permScale_comp σ (by rwa [mul_comm]) }
  refine isConj_iff.mpr ⟨τ, mul_inv_eq_iff_eq_mul.mpr ?_⟩
  exact Equiv.ext (permScale_apply_eq σ n)

end Symmetric

section SpecificGroups

/-- The dihedral group `DihedralGroup n` is rational iff `n ∈ {0, 1, 2, 3, 4, 6}`. -/
theorem isRationalGroup_dihedralGroup_iff (n : ℕ) :
    IsRationalGroup (DihedralGroup n) ↔
      n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 := by
  constructor
  · intro h
    rw [← TauCeti.Nat.totient_le_two_iff, ← DihedralGroup.orderOf_r_one (n := n)]
    refine h.totient_orderOf_le_two_of_isConj_pow fun k hk ↦ ?_
    rw [DihedralGroup.r_one_pow, isConj_dihedralR_iff] at hk
    rcases hk with heq | heq
    · left; rw [DihedralGroup.r_one_pow, heq]
    · right; rw [DihedralGroup.r_one_pow, heq, DihedralGroup.inv_r]
  · intro h
    refine (isRationalGroup_iff_isConj_inv_of_totient_orderOf_le_two fun x ↦ ?_).mpr fun x _ ↦ ?_
    · rcases h with rfl | hfin
      · cases x with
        | r i =>
          rcases eq_or_ne i 0 with rfl | hi
          · rw [DihedralGroup.r_zero, orderOf_one]; decide
          · have h0 : orderOf (DihedralGroup.r i : DihedralGroup 0) = 0 := by
              rw [orderOf_eq_zero_iff']
              intro m hm hpow
              rw [DihedralGroup.r_pow, DihedralGroup.one_def, DihedralGroup.r.injEq] at hpow
              exact mul_ne_zero hi (Nat.cast_ne_zero.mpr hm.ne') hpow
            rw [h0]; decide
        | sr i => rw [DihedralGroup.orderOf_sr]; decide
      · have hx : orderOf x ∣ lcm n 2 := DihedralGroup.exponent ▸ Monoid.order_dvd_exponent x
        rcases hfin with rfl | rfl | rfl | rfl | rfl <;>
          exact (Nat.le_of_dvd (by decide) (Nat.totient_dvd_of_dvd hx)).trans (by decide)
    · cases x with
      | r i =>
        exact isConj_iff.mpr ⟨DihedralGroup.sr 0,
          conj_eq_inv_of_notMem_dihedralRotations (sr_notMem_dihedralRotations 0)
            (r_mem_dihedralRotations i)⟩
      | sr i => rw [DihedralGroup.inv_sr]

/-- The quaternion group `Q₈` (`QuaternionGroup 2`) is rational. -/
@[simp]
theorem isRationalGroup_quaternionGroup_two : IsRationalGroup (QuaternionGroup 2) := by
  refine (isRationalGroup_iff_isConj_inv_of_totient_orderOf_le_two fun x ↦ ?_).mpr fun x _ ↦ ?_
  · have hdvd : orderOf x ∣ 4 := exponent_quaternionGroup_two ▸ Monoid.order_dvd_exponent x
    exact (Nat.le_of_dvd (by decide) (Nat.totient_dvd_of_dvd hdvd)).trans (by decide)
  · cases x with
    | a i =>
      exact isConj_iff.mpr ⟨QuaternionGroup.xa 0,
        conj_eq_inv_of_notMem_quaternionRotations (xa_notMem_quaternionRotations 0)
          (a_mem_quaternionRotations i)⟩
    | xa i =>
      refine isConj_iff.mpr ⟨QuaternionGroup.a 1, ?_⟩
      rw [inv_quaternionGroup_xa, inv_quaternionGroup_a, QuaternionGroup.a_mul_xa,
        QuaternionGroup.xa_mul_a]
      congr 1
      have h2 : (-1 : ZMod (2 * 2)) + (-1 : ZMod (2 * 2)) = ((2 : ℕ) : ZMod (2 * 2)) := by decide
      rw [sub_eq_add_neg, add_assoc, h2, add_comm]

private theorem not_isRationalGroup_quaternionGroup_of_odd {n : ℕ} (hodd : Odd n) :
    ¬ IsRationalGroup (QuaternionGroup n) := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hodd (by decide)
  have : NeZero n := ⟨hn0⟩
  intro h
  have hk : (3 : ℕ).Coprime (orderOf (QuaternionGroup.xa 0 : QuaternionGroup n)) := by
    rw [QuaternionGroup.orderOf_xa]; decide
  obtain ⟨g, hg⟩ := isConj_iff.mp (h (QuaternionGroup.xa 0) 3 hk)
  have hpow : (QuaternionGroup.xa 0 : QuaternionGroup n) ^ 3 = QuaternionGroup.xa n := by
    have hinv : (QuaternionGroup.xa 0 : QuaternionGroup n) ^ 3 = (QuaternionGroup.xa 0)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← pow_succ, QuaternionGroup.xa_pow_four])
    rw [hinv, inv_quaternionGroup_xa, add_zero]
  rw [hpow] at hg
  have heven : ∃ j : ZMod (2 * n), (n : ZMod (2 * n)) = 2 * j := by
    cases g with
    | a j =>
      rw [inv_quaternionGroup_a, QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a,
        QuaternionGroup.xa.injEq] at hg
      exact ⟨-j, by rw [← hg]; ring⟩
    | xa j =>
      rw [inv_quaternionGroup_xa, QuaternionGroup.xa_mul_xa, QuaternionGroup.a_mul_xa,
        QuaternionGroup.xa.injEq] at hg
      exact ⟨j, by rw [← hg]; ring⟩
  obtain ⟨j, hj⟩ := heven
  have hcast := congrArg (ZMod.castHom (dvd_mul_right 2 n) (ZMod 2)) hj
  rw [map_natCast, map_mul, map_ofNat, (by decide : (2 : ZMod 2) = 0), zero_mul] at hcast
  have h2dvd : 2 ∣ n := (ZMod.natCast_eq_zero_iff n 2).mp hcast
  obtain ⟨k, rfl⟩ := hodd; omega

/-- The generalized quaternion (dicyclic) group `QuaternionGroup n` is rational iff `n = 0` or
`n = 2`. -/
theorem isRationalGroup_quaternionGroup_iff (n : ℕ) :
    IsRationalGroup (QuaternionGroup n) ↔ n = 0 ∨ n = 2 := by
  constructor
  · intro h
    have ht : (2 * n).totient ≤ 2 := by
      rw [← QuaternionGroup.orderOf_a_one (n := n)]
      refine h.totient_orderOf_le_two_of_isConj_pow fun k hk ↦ ?_
      obtain ⟨g, hg⟩ := isConj_iff.mp hk
      cases g with
      | a j =>
        left
        rw [inv_quaternionGroup_a, QuaternionGroup.a_mul_a, QuaternionGroup.a_mul_a] at hg
        rw [← hg]
        congr 1
        ring
      | xa j =>
        right
        rw [conj_eq_inv_of_notMem_quaternionRotations (xa_notMem_quaternionRotations j)
          (a_mem_quaternionRotations 1)] at hg
        exact hg.symm
    have hn : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by
      rcases TauCeti.Nat.totient_le_two_iff.mp ht with h0 | h1 | h2 | h3 | h4 | h6 <;> omega
    rcases hn with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd h (not_isRationalGroup_quaternionGroup_of_odd (by decide))
    · exact Or.inr rfl
    · exact absurd h (not_isRationalGroup_quaternionGroup_of_odd (by decide))
  · rintro (rfl | rfl)
    · exact QuaternionGroup.quaternionGroupZeroEquivDihedralGroupZero.isRationalGroup_congr.mpr
        ((isRationalGroup_dihedralGroup_iff 0).mpr (Or.inl rfl))
    · exact isRationalGroup_quaternionGroup_two

/-- The alternating group `A₃` (isomorphic to `C₃`) is not rational. -/
theorem not_isRationalGroup_alternatingGroup_fin_three :
    ¬ IsRationalGroup (alternatingGroup (Fin 3)) := fun h ↦
  not_isRationalGroup_multiplicative_zmod_three
    (h.of_mulEquiv alternatingGroupFinThreeZModMulEquiv.symm)

/-- The alternating group `A₄` is not rational: it maps surjectively onto `C₃`, which is not
rational. -/
theorem not_isRationalGroup_alternatingGroup_fin_four :
    ¬ IsRationalGroup (alternatingGroup (Fin 4)) := fun h ↦
  not_isRationalGroup_multiplicative_zmod_three
    (h.of_surjective alternatingGroupFourZModThreeHom_surjective)

end SpecificGroups

section NonClosure

/-- Rational groups are not closed under normal subgroups (and hence not under subgroups):
`A₃ ⊴ S₃` (`C₃ ⊴ S₃`) is a normal subgroup of a finite rational group that is not rational. -/
theorem exists_normal_subgroup_not_isRationalGroup :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (N : Subgroup G) (_ : N.Normal),
      IsRationalGroup G ∧ ¬ IsRationalGroup N :=
  ⟨Equiv.Perm (Fin 3), inferInstance, inferInstance, alternatingGroup (Fin 3), inferInstance,
    isRationalGroup_perm (Fin 3), not_isRationalGroup_alternatingGroup_fin_three⟩

/-- Rational groups are not closed under extensions: `C₄` is an extension of `C₂` by `C₂`, where
both kernel and quotient are rational but `C₄` is not. -/
theorem exists_extension_not_isRationalGroup :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (N : Subgroup G) (_ : N.Normal),
      IsRationalGroup N ∧ IsRationalGroup (G ⧸ N) ∧ ¬ IsRationalGroup G := by
  let G := Multiplicative (ZMod 4)
  let N : Subgroup G := Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4))
  have hN : IsRationalGroup N := by
    refine isRationalGroup_of_pow_two_eq_one fun ⟨x, hx⟩ ↦ Subtype.ext ?_
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    change (Multiplicative.ofAdd (2 : ZMod 4) ^ k) ^ 2 = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    have hsq : Multiplicative.ofAdd (2 : ZMod 4) ^ 2 = 1 := by decide
    rw [hsq, one_zpow]
  have hQ : IsRationalGroup (G ⧸ N) := by
    refine isRationalGroup_of_pow_two_eq_one fun q ↦ ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_zpowers_iff,
      ← ofAdd_toAdd x]
    generalize Multiplicative.toAdd x = a
    fin_cases a <;> first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩
  have hnotG : ¬ IsRationalGroup G := by rw [isRationalGroup_multiplicative_zmod_iff]; decide
  exact ⟨G, inferInstance, inferInstance, N, inferInstance, hN, hQ, hnotG⟩

/-! ### Sharpness examples for kept hypotheses -/

/-- Necessity of `IsMulTorsion G` in `IsRationalGroup.of_surjective_of_isMulTorsion`,
`IsRationalGroup.isConj_inv`, `isRationalGroup_iff_zpow`, `isRationalGroup_iff_zpowers`, and
`isRationalGroup_iff_pow_two_eq_one`: `Multiplicative ℤ` is rational and maps surjectively onto
the non-rational group `Multiplicative (ZMod 3)`, and its generator `ofAdd 1` is not conjugate to
its inverse. -/
example :
    IsRationalGroup (Multiplicative ℤ) ∧
      (∃ f : Multiplicative ℤ →* Multiplicative (ZMod 3), Function.Surjective f) ∧
      ¬ IsRationalGroup (Multiplicative (ZMod 3)) ∧
      ¬ IsConj (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd (1 : ℤ))⁻¹ := by
  refine ⟨isRationalGroup_multiplicative_int, ?_, not_isRationalGroup_multiplicative_zmod_three, ?_⟩
  · refine ⟨(Int.castAddHom (ZMod 3)).toMultiplicative, fun y ↦ ?_⟩
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective (Multiplicative.toAdd y)
    exact ⟨Multiplicative.ofAdd k, hk⟩
  · intro h
    obtain ⟨c, hc⟩ := isConj_iff.mp h
    have : (1 : ℤ) = -1 := by
      simpa using congrArg Multiplicative.toAdd hc
    omega

/-- Necessity of `IsMulCommutative G` in `isRationalGroup_iff_pow_two_eq_one`: `Q₈` is finite and
rational, yet contains elements whose square is not `1`. -/
example : IsRationalGroup (QuaternionGroup 2) ∧ ∃ x : QuaternionGroup 2, x ^ 2 ≠ 1 := by
  refine ⟨isRationalGroup_quaternionGroup_two, QuaternionGroup.xa 0, ?_⟩
  rw [QuaternionGroup.xa_sq, QuaternionGroup.one_def]
  decide

/-- Necessity of `Function.Surjective f` in `IsRationalGroup.of_surjective`: the trivial
homomorphism from `PUnit` to `Multiplicative (ZMod 3)` is non-surjective, with finite rational
domain and non-rational codomain. -/
example :
    ∃ f : PUnit →* Multiplicative (ZMod 3),
      ¬ Function.Surjective f ∧
      IsRationalGroup PUnit ∧ ¬ IsRationalGroup (Multiplicative (ZMod 3)) := by
  refine ⟨1, fun hsurj ↦ ?_, isRationalGroup_punit, not_isRationalGroup_multiplicative_zmod_three⟩
  obtain ⟨_, hx⟩ := hsurj (Multiplicative.ofAdd (1 : ZMod 3))
  simp only [one_apply] at hx
  exact absurd hx (by decide)

end NonClosure

end TauCeti
