/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.Torsion
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FinCases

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
* `TauCeti.IsRationalGroup.of_surjective_of_isMulTorsion`, `TauCeti.IsRationalGroup.of_surjective`,
  `TauCeti.IsRationalGroup.quotient`: closure under homomorphic images and quotients of torsion
  (in particular finite) groups.
* `TauCeti.isRationalGroup_prod`, `TauCeti.isRationalGroup_pi`: exact closure under binary and
  arbitrary direct products, with no finiteness assumptions.
* `TauCeti.isRationalGroup_of_pow_two_eq_one`, `TauCeti.isRationalGroup_iff_of_isMulCommutative`,
  `TauCeti.isRationalGroup_iff_pow_two_eq_one`, `TauCeti.isRationalGroup_multiplicative_zmod`:
  abelian and exponent-2 characterizations.
* `TauCeti.isRationalGroup_perm`, `Equiv.Perm.cycleType_pow_of_coprime`: `Equiv.Perm α` is
  rational for every type `α`, and coprime powers preserve cycle type.
* `TauCeti.isRationalGroup_dihedralGroup_iff`, `TauCeti.isRationalGroup_quaternionGroup_two`,
  `TauCeti.isRationalGroup_quaternionGroup_iff`: classification of rational dihedral and
  generalized quaternion groups.
* `TauCeti.not_isRationalGroup_multiplicative_zmod_three`,
  `TauCeti.not_isRationalGroup_alternatingGroup_fin_three`,
  `TauCeti.not_isRationalGroup_alternatingGroup_fin_four`,
  `TauCeti.exists_normal_subgroup_not_isRationalGroup`,
  `TauCeti.exists_subgroup_not_isRationalGroup`,
  `TauCeti.exists_extension_not_isRationalGroup`: non-rational witnesses (`C₃`, `A₃`, `A₄`) and
  non-closure under normal subgroups (`A₃ ⊴ S₃`) and extensions (`C₂ → C₄ → C₂`).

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
theorem isRationalGroup_punit : IsRationalGroup PUnit :=
  isRationalGroup_of_subsingleton

/-- In a rational group, every element of finite order is conjugate to its inverse. -/
theorem IsRationalGroup.isConj_inv_of_isOfFinOrder (h : IsRationalGroup G) {x : G}
    (hx : IsOfFinOrder x) : IsConj x x⁻¹ := by
  have hpos : 0 < orderOf x := orderOf_pos_iff.mpr hx
  have hcop : (orderOf x - 1).Coprime (orderOf x) := by
    conv_rhs => rw [← Nat.sub_add_cancel hpos]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hpow : x ^ (orderOf x - 1) = x⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
  simpa [hpow] using h x (orderOf x - 1) hcop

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

private theorem powers_eq_iff_exists_coprime {x y : G} :
    Submonoid.powers y = Submonoid.powers x ↔ ∃ n : ℕ, n.Coprime (orderOf x) ∧ y = x ^ n := by
  constructor
  · intro h
    have hy : y ∈ Submonoid.powers x := h ▸ Submonoid.mem_powers y
    have hx : x ∈ Submonoid.powers y := h.symm ▸ Submonoid.mem_powers x
    rw [Submonoid.mem_powers_iff] at hy hx
    obtain ⟨n, hn⟩ := hy
    obtain ⟨m, hm⟩ := hx
    have hnm : x ^ (n * m) = x ^ 1 := by rw [pow_mul, hn, hm, pow_one]
    rcases eq_or_ne (orderOf x) 0 with h0 | _
    · have hinj : Function.Injective (fun k : ℕ ↦ x ^ k) :=
        injective_pow_iff_not_isOfFinOrder.mpr (orderOf_eq_zero_iff.mp h0)
      have hn1 : n = 1 := (mul_eq_one.mp (hinj hnm)).left
      exact ⟨1, by simp, by rw [← hn, hn1]⟩
    · have hmod : n * m ≡ 1 [MOD orderOf x] :=
        (pow_eq_pow_iff_modEq (x := x)).mp hnm
      exact ⟨n, Nat.coprime_of_mul_modEq_one m hmod, hn.symm⟩
  · rintro ⟨n, hn, rfl⟩
    refine le_antisymm
      (Submonoid.powers_le.mpr (by rw [Submonoid.mem_powers_iff]; exact ⟨n, rfl⟩))
      (Submonoid.powers_le.mpr ?_)
    rw [Submonoid.mem_powers_iff]
    rcases Nat.lt_or_ge 1 (orderOf x) with h1 | h1
    · obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hn h1
      exact ⟨m, by rw [← pow_mul, ← pow_mod_orderOf, hm, pow_one]⟩
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h0 | h0
      · rw [h0, Nat.coprime_zero_right] at hn
        exact ⟨1, by rw [hn, pow_one, pow_one]⟩
      · exact ⟨0, by rw [pow_zero, orderOf_eq_one_iff.mp h0]⟩

/-- A group is rational iff any two elements generating the same cyclic submonoid are conjugate.
This holds with no finiteness or torsion assumption. -/
theorem isRationalGroup_iff_powers :
    IsRationalGroup G ↔ ∀ x y : G, Submonoid.powers y = Submonoid.powers x → IsConj x y := by
  constructor
  · intro h x y hxy
    obtain ⟨n, hn, rfl⟩ := powers_eq_iff_exists_coprime.mp hxy
    exact h x n hn
  · intro h x n hn
    exact h x (x ^ n) (powers_eq_iff_exists_coprime.mpr ⟨n, hn, rfl⟩)

private theorem powers_coe_eq_zpowers_coe {x : G} (hx : IsOfFinOrder x) :
    (Submonoid.powers x : Set G) = (Subgroup.zpowers x : Set G) := by
  ext y
  simp only [SetLike.mem_coe, Submonoid.mem_powers_iff, Subgroup.mem_zpowers_iff]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, by simpa using hn⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  have hpos : (0 : ℤ) < orderOf x := Nat.cast_pos.mpr (orderOf_pos_iff.mpr hx)
  refine ⟨(k % (orderOf x : ℤ)).toNat, ?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k hpos.ne'), zpow_mod_orderOf, hk]

private theorem zpowers_eq_iff_powers_eq {x y : G} (hx : IsOfFinOrder x) :
    Subgroup.zpowers y = Subgroup.zpowers x ↔ Submonoid.powers y = Submonoid.powers x := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ : y ∈ Subgroup.zpowers x := h ▸ Subgroup.mem_zpowers y
    have hy : IsOfFinOrder y := by rw [← hk]; exact hx.zpow
    exact SetLike.coe_injective (by
      rw [powers_coe_eq_zpowers_coe hy, powers_coe_eq_zpowers_coe hx, h])
  · intro h
    obtain ⟨n, hn⟩ : y ∈ Submonoid.powers x := h ▸ Submonoid.mem_powers y
    have hy : IsOfFinOrder y := by rw [← hn]; exact hx.pow
    exact SetLike.coe_injective (by
      rw [← powers_coe_eq_zpowers_coe hy, ← powers_coe_eq_zpowers_coe hx, h])

/-- A torsion group is rational iff any two generators of the same cyclic subgroup are conjugate. -/
theorem isRationalGroup_iff_zpowers (hG : IsMulTorsion G) :
    IsRationalGroup G ↔ ∀ x y : G, Subgroup.zpowers y = Subgroup.zpowers x → IsConj x y := by
  rw [isRationalGroup_iff_powers]
  exact forall₂_congr fun x _ ↦ imp_congr_left (zpowers_eq_iff_powers_eq (hG x)).symm

end Basic

section Closure

variable {G : Type u} [Group G] {H : Type v} [Group H]

private theorem exists_modEq_coprime_of_dvd {d e n : ℕ} (hde : d ∣ e) (he : e ≠ 0)
    (hn : n.Coprime d) : ∃ m : ℕ, m ≡ n [MOD d] ∧ m.Coprime e := by
  have : NeZero e := ⟨he⟩
  have : NeZero d := ⟨fun hd ↦ he (eq_zero_of_zero_dvd (hd ▸ hde))⟩
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hde (ZMod.unitOfCoprime n hn)
  refine ⟨u.val.val, ?_, ZMod.val_coe_unit_coprime u⟩
  rw [Nat.ModEq, ← ZMod.natCast_eq_natCast_iff']
  have hcast : ((u.val : ZMod e).cast : ZMod d) = (n : ZMod d) := by
    have := congrArg Units.val hu
    simpa [ZMod.unitsMap_val] using this
  have hval : ((u.val.val : ℕ) : ZMod d) = ((u.val : ZMod e).cast : ZMod d) := by
    rw [← ZMod.cast_natCast hde, ZMod.natCast_zmod_val]
  rw [hval, hcast]

/-- Every homomorphic image of a torsion rational group is rational. -/
theorem IsRationalGroup.of_surjective_of_isMulTorsion (hG : IsRationalGroup G)
    (htG : IsMulTorsion G) {f : G →* H} (hf : Function.Surjective f) : IsRationalGroup H := by
  intro y n hn
  obtain ⟨x, rfl⟩ := hf y
  have hde : orderOf (f x) ∣ orderOf x := orderOf_map_dvd f x
  have hx0 : orderOf x ≠ 0 := (orderOf_pos_iff.mpr (htG x)).ne'
  obtain ⟨m, hmn, hm⟩ := exists_modEq_coprime_of_dvd hde hx0 hn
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
theorem isRationalGroup_prod : IsRationalGroup (G × H) ↔ IsRationalGroup G ∧ IsRationalGroup H := by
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
theorem isRationalGroup_pi {ι : Type*} {F : ι → Type*} [∀ i, Group (F i)] :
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

private theorem pow_eq_self_of_pow_two_eq_one {x : G} (hx : x ^ 2 = 1) {n : ℕ}
    (hn : n.Coprime (orderOf x)) : x ^ n = x := by
  have hdvd : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one hx
  have hpos : 0 < orderOf x := Nat.pos_of_dvd_of_pos hdvd (by decide)
  rcases Nat.le_succ_iff.mp (Nat.le_of_dvd (by decide) hdvd) with h1 | h2
  · rw [orderOf_eq_one_iff.mp (le_antisymm h1 hpos), one_pow]
  · rw [h2] at hn
    have hmod : n % 2 = 1 := (Nat.mod_two_eq_zero_or_one n).resolve_left fun h0 ↦ by
      have := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (dvd_refl 2)
      rw [hn.gcd_eq_one] at this; omega
    rw [← pow_mod_orderOf, h2, hmod, pow_one]

/-- Any group in which every element has square `1` is rational. -/
theorem isRationalGroup_of_pow_two_eq_one (h : ∀ x : G, x ^ 2 = 1) : IsRationalGroup G :=
  fun x _ hn ↦ by rw [pow_eq_self_of_pow_two_eq_one (h x) hn]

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
    · rw [pow_eq_self_of_pow_two_eq_one (h x hx) hn]
    · rw [orderOf_eq_zero_iff.mpr hx, Nat.coprime_zero_right] at hn
      rw [hn, pow_one]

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
theorem isRationalGroup_multiplicative_int : IsRationalGroup (Multiplicative ℤ) :=
  isRationalGroup_of_isMulTorsionFree

/-- `Multiplicative (ZMod n)` is rational iff `n = 0`, `n = 1`, or `n = 2`. -/
theorem isRationalGroup_multiplicative_zmod (n : ℕ) :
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
    · intro x; exact Subsingleton.elim _ _
    · intro x
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_one, two_nsmul]
      generalize Multiplicative.toAdd x = a
      fin_cases a <;> decide

/-- The cyclic group `C₃` is not rational. -/
theorem not_isRationalGroup_multiplicative_zmod_three :
    ¬ IsRationalGroup (Multiplicative (ZMod 3)) := by
  rw [isRationalGroup_multiplicative_zmod]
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

private theorem zpow_mul_apply_eq {σ : Equiv.Perm α} {a : α} {k₁ k₂ : ℤ} (r : ℕ)
    (h : (σ ^ k₁) a = (σ ^ k₂) a) : (σ ^ (k₁ * r)) a = (σ ^ (k₂ * r)) a := by
  have hfix : (σ ^ (k₁ - k₂)) a = a := by
    rw [sub_eq_neg_add, zpow_add, zpow_neg, Equiv.Perm.mul_apply, h, ← Equiv.Perm.mul_apply,
      inv_mul_cancel, Equiv.Perm.one_apply]
  have heq : (σ ^ ((k₁ - k₂) * r)) a = a := by
    rw [zpow_mul, zpow_natCast]
    exact Function.IsFixedPt.perm_pow hfix r
  rw [show k₁ * r = k₂ * r + (k₁ - k₂) * r by ring, zpow_add, Equiv.Perm.mul_apply, heq]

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
  change (σ ^ (k₀ * r)) (permRep σ ((σ ^ k) a)) = (σ ^ (k * r)) a
  rw [hrep]
  exact zpow_mul_apply_eq r hk₀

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

/-- **Every symmetric group `Equiv.Perm α` is rational**, for any type `α` (finite or infinite). -/
theorem isRationalGroup_perm (α : Type u) : IsRationalGroup (Equiv.Perm α) := by
  intro σ n hn
  rcases Nat.lt_or_ge 1 (orderOf σ) with h1 | h1
  · obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hn h1
    have hnm : σ ^ (n * m) = σ := by rw [← pow_mod_orderOf, hm, pow_one]
    let τ : Equiv.Perm α :=
      { toFun := permScale σ n, invFun := permScale σ m
        left_inv := permScale_comp σ hnm, right_inv := permScale_comp σ (by rwa [mul_comm]) }
    refine isConj_iff.mpr ⟨τ, mul_inv_eq_iff_eq_mul.mpr ?_⟩
    exact Equiv.ext (permScale_apply_eq σ n)
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h0 | h0
    · rw [h0, Nat.coprime_zero_right] at hn; rw [hn, pow_one]
    · rw [orderOf_eq_one_iff.mp h0, one_pow]

/-- Raising a permutation to a power coprime to its order preserves its cycle type. -/
theorem _root_.Equiv.Perm.cycleType_pow_of_coprime {β : Type*} [Fintype β] [DecidableEq β]
    {σ : Equiv.Perm β} {n : ℕ} (hn : n.Coprime (orderOf σ)) :
    (σ ^ n).cycleType = σ.cycleType :=
  (Equiv.Perm.isConj_iff_cycleType_eq.mp (isRationalGroup_perm β σ n hn)).symm

end Symmetric

section SpecificGroups

private theorem isConj_pow_of_isConj_inv_of_orderOf_dvd {G : Type u} [Group G] {x : G}
    (hinv : IsConj x x⁻¹) (hd : orderOf x ∣ 4 ∨ orderOf x ∣ 6) {n : ℕ}
    (hn : n.Coprime (orderOf x)) : IsConj x (x ^ n) := by
  have hpos : 0 < orderOf x := hd.elim
    (fun h ↦ Nat.pos_of_dvd_of_pos h (by decide))
    (fun h ↦ Nat.pos_of_dvd_of_pos h (by decide))
  have hmod_cop : (n % orderOf x).Coprime (orderOf x) := by
    rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hn
  have hcases : n % orderOf x = 0 ∨ n % orderOf x = 1 ∨ n % orderOf x = orderOf x - 1 := by
    have hlt : n % orderOf x < orderOf x := Nat.mod_lt n hpos
    have hle : orderOf x ≤ 6 := hd.elim
      (fun h ↦ (Nat.le_of_dvd (by decide) h).trans (by decide))
      (fun h ↦ Nat.le_of_dvd (by decide) h)
    have hne5 : orderOf x ≠ 5 := fun h5 ↦ by rw [h5] at hd; omega
    have hcop := hmod_cop.gcd_eq_one
    generalize orderOf x = d at hpos hlt hle hne5 hcop
    generalize n % d = r at hlt hcop
    interval_cases d <;> interval_cases r <;> simp_all
  rw [← pow_mod_orderOf]
  rcases hcases with h0 | h1 | hsub
  · rw [h0] at hmod_cop
    have hord1 : orderOf x = 1 := by simpa [Nat.Coprime] using hmod_cop
    rw [orderOf_eq_one_iff.mp hord1, one_pow]
  · rw [h1, pow_one]
  · rw [hsub]
    have hpow : x ^ (orderOf x - 1) = x⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← pow_succ, Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
    rwa [hpow]

private theorem eq_pow_two_mul_pow_three_of_primeFactors_subset {n : ℕ} (h0 : n ≠ 0)
    (hp : ∀ p ∈ n.primeFactors, p < 5) :
    n = 2 ^ n.factorization 2 * 3 ^ n.factorization 3 := by
  have hsub : n.primeFactors ⊆ {2, 3} := fun p hpmem ↦ by
    have hpp := Nat.prime_of_mem_primeFactors hpmem
    have hlt : p < 5 := hp p hpmem
    have h2le := hpp.two_le
    have hne4 : p ≠ 4 := fun h ↦ by rw [h] at hpp; exact absurd hpp (by decide)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization h0]
  rw [Finset.prod_subset hsub]
  · rw [Finset.prod_pair (by decide)]
  · intro p _ hpnot
    have hzero : n.factorization p = 0 := by
      rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
    rw [hzero, pow_zero]

private theorem two_lt_totient_of_ne {n : ℕ} (h0 : n ≠ 0) (h1 : n ≠ 1) (h2 : n ≠ 2)
    (h3 : n ≠ 3) (h4 : n ≠ 4) (h6 : n ≠ 6) : 2 < n.totient := by
  have hpos : 0 < n.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero h0)
  have hdvd : ∀ {d : ℕ}, 2 < d.totient → d ∣ n → 2 < n.totient := fun hd hdn ↦
    lt_of_lt_of_le hd (Nat.le_of_dvd hpos (Nat.totient_dvd_of_dvd hdn))
  by_cases hp : ∃ p ∈ n.primeFactors, 5 ≤ p
  · obtain ⟨p, hpmem, hp5⟩ := hp
    have hpt : 2 < p.totient := by
      rw [Nat.totient_prime (Nat.prime_of_mem_primeFactors hpmem)]; omega
    exact hdvd hpt (Nat.dvd_of_mem_primeFactors hpmem)
  by_cases h8 : 8 ∣ n
  · exact hdvd (by decide) h8
  by_cases h9 : 9 ∣ n
  · exact hdvd (by decide) h9
  by_cases h12 : 12 ∣ n
  · exact hdvd (by decide) h12
  exfalso; push Not at hp
  have hfac := eq_pow_two_mul_pow_three_of_primeFactors_subset h0 hp
  have hf2 : n.factorization 2 ≤ 2 := by
    by_contra hlt; have h3le : 3 ≤ n.factorization 2 := by omega
    exact h8 (by rw [hfac]; exact dvd_mul_of_dvd_left (pow_dvd_pow 2 h3le) _)
  have hf3 : n.factorization 3 ≤ 1 := by
    by_contra hlt; have h2le : 2 ≤ n.factorization 3 := by omega
    exact h9 (by rw [hfac]; exact dvd_mul_of_dvd_right (pow_dvd_pow 3 h2le) _)
  generalize n.factorization 2 = a at hfac hf2
  generalize n.factorization 3 = b at hfac hf3
  interval_cases a <;> interval_cases b <;> simp_all

private theorem exists_unit_ne_one_ne_neg_one {n : ℕ} (h0 : n ≠ 0) (h1 : n ≠ 1) (h2 : n ≠ 2)
    (h3 : n ≠ 3) (h4 : n ≠ 4) (h6 : n ≠ 6) :
    ∃ u : (ZMod n)ˣ, u ≠ 1 ∧ u ≠ -1 := by
  have : NeZero n := ⟨h0⟩
  have hlt : ({1, -1} : Finset (ZMod n)ˣ).card < (Finset.univ : Finset (ZMod n)ˣ).card := by
    calc ({1, -1} : Finset (ZMod n)ˣ).card
      _ ≤ 2 := Finset.card_le_two
      _ < n.totient := two_lt_totient_of_ne h0 h1 h2 h3 h4 h6
      _ = Fintype.card (ZMod n)ˣ := (ZMod.card_units_eq_totient n).symm
      _ = (Finset.univ : Finset (ZMod n)ˣ).card := rfl
  obtain ⟨u, -, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
  exact ⟨u, hu⟩

private theorem dihedralGroup_conj_r {n : ℕ} (g : DihedralGroup n) (i : ZMod n) :
    g * DihedralGroup.r i * g⁻¹ = DihedralGroup.r i ∨
      g * DihedralGroup.r i * g⁻¹ = DihedralGroup.r (-i) := by
  cases g with
  | r j => left; simp [DihedralGroup.inv_r, add_comm]
  | sr j => right; simp [DihedralGroup.inv_sr]

private theorem isRationalGroup_dihedralGroup_zero : IsRationalGroup (DihedralGroup 0) := by
  rintro (i | i) k hk
  · rcases eq_or_ne i 0 with rfl | hi
    · rw [DihedralGroup.r_zero, one_pow]
    · have h0 : orderOf (DihedralGroup.r i : DihedralGroup 0) = 0 := by
        rw [orderOf_eq_zero_iff']
        intro m hm hpow
        rw [DihedralGroup.r_pow, DihedralGroup.one_def, DihedralGroup.r.injEq] at hpow
        have : CharZero (ZMod 0) := ZMod.charZero
        exact mul_ne_zero hi (Nat.cast_ne_zero.mpr hm.ne') hpow
      rw [h0, Nat.coprime_zero_right] at hk
      rw [hk, pow_one]
  · have hinv : IsConj (DihedralGroup.sr i : DihedralGroup 0) (DihedralGroup.sr i)⁻¹ := by
      rw [DihedralGroup.inv_sr]
    exact isConj_pow_of_isConj_inv_of_orderOf_dvd hinv
      (Or.inl (by rw [DihedralGroup.orderOf_sr]; decide)) hk

/-- The dihedral group `DihedralGroup n` is rational iff `n ∈ {0, 1, 2, 3, 4, 6}`. -/
theorem isRationalGroup_dihedralGroup_iff (n : ℕ) :
    IsRationalGroup (DihedralGroup n) ↔
      n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 := by
  constructor
  · intro h
    by_contra hne
    simp only [not_or] at hne
    obtain ⟨h0, h1, h2, h3, h4, h6⟩ := hne
    have : NeZero n := ⟨h0⟩
    obtain ⟨u, hu1, hun1⟩ := exists_unit_ne_one_ne_neg_one h0 h1 h2 h3 h4 h6
    have hk : (u.val.val).Coprime (orderOf (DihedralGroup.r 1 : DihedralGroup n)) := by
      rw [DihedralGroup.orderOf_r_one]
      exact ZMod.val_coe_unit_coprime u
    obtain ⟨g, hg⟩ := isConj_iff.mp (h (DihedralGroup.r 1) u.val.val hk)
    rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val] at hg
    rcases dihedralGroup_conj_r g 1 with heq | heq
    · rw [heq, DihedralGroup.r.injEq] at hg
      exact hu1 (Units.ext hg.symm)
    · rw [heq, DihedralGroup.r.injEq] at hg
      exact hun1 (Units.ext hg.symm)
  · rintro (rfl | hfin)
    · exact isRationalGroup_dihedralGroup_zero
    · intro x k hk
      have hinv : IsConj x x⁻¹ := by
        cases x with
        | r i =>
          refine isConj_iff.mpr ⟨DihedralGroup.sr 0, ?_⟩
          simp [DihedralGroup.inv_r, DihedralGroup.inv_sr]
        | sr i => rw [DihedralGroup.inv_sr]
      have hdvd : orderOf x ∣ 4 ∨ orderOf x ∣ 6 := by
        have hx : orderOf x ∣ lcm n 2 := by
          rw [← DihedralGroup.exponent]
          exact Monoid.order_dvd_exponent x
        rcases hfin with rfl | rfl | rfl | rfl | rfl <;>
          first | exact Or.inl (hx.trans (by decide)) | exact Or.inr (hx.trans (by decide))
      exact isConj_pow_of_isConj_inv_of_orderOf_dvd hinv hdvd hk

private theorem zmod_half_add_self (n : ℕ) : (n : ZMod (2 * n)) + (n : ZMod (2 * n)) = 0 := by
  rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]

private theorem quaternionGroup_inv_a {n : ℕ} (i : ZMod (2 * n)) :
    (QuaternionGroup.a i : QuaternionGroup n)⁻¹ = QuaternionGroup.a (-i) :=
  inv_eq_of_mul_eq_one_right (by simp [QuaternionGroup.a_mul_a])

private theorem quaternionGroup_inv_xa {n : ℕ} (i : ZMod (2 * n)) :
    (QuaternionGroup.xa i : QuaternionGroup n)⁻¹ = QuaternionGroup.xa ((n : ZMod (2 * n)) + i) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [QuaternionGroup.xa_mul_xa, ← add_assoc, zmod_half_add_self, zero_add, sub_self,
    QuaternionGroup.a_zero]

/-- The quaternion group `Q₈` (`QuaternionGroup 2`) is rational. -/
theorem isRationalGroup_quaternionGroup_two : IsRationalGroup (QuaternionGroup 2) := by
  intro x k hk
  have hinv : IsConj x x⁻¹ := by
    cases x with
    | a i =>
      refine isConj_iff.mpr ⟨QuaternionGroup.xa 0, ?_⟩
      rw [quaternionGroup_inv_a, quaternionGroup_inv_xa, QuaternionGroup.xa_mul_a,
        QuaternionGroup.xa_mul_xa, zero_add, add_zero, zmod_half_add_self, zero_sub]
    | xa i =>
      refine isConj_iff.mpr ⟨QuaternionGroup.a 1, ?_⟩
      rw [quaternionGroup_inv_xa, quaternionGroup_inv_a, QuaternionGroup.a_mul_xa,
        QuaternionGroup.xa_mul_a]
      congr 1
      have h2 : (-1 : ZMod (2 * 2)) + (-1 : ZMod (2 * 2)) = ((2 : ℕ) : ZMod (2 * 2)) := by decide
      rw [sub_eq_add_neg, add_assoc, h2, add_comm]
  have hdvd : orderOf x ∣ 4 := by
    have hx : orderOf x ∣ Monoid.exponent (QuaternionGroup 2) := Monoid.order_dvd_exponent x
    rwa [QuaternionGroup.exponent] at hx
  exact isConj_pow_of_isConj_inv_of_orderOf_dvd hinv (Or.inl hdvd) hk

private theorem quaternionGroup_conj_a {n : ℕ} (g : QuaternionGroup n) (i : ZMod (2 * n)) :
    g * QuaternionGroup.a i * g⁻¹ = QuaternionGroup.a i ∨
      g * QuaternionGroup.a i * g⁻¹ = QuaternionGroup.a (-i) := by
  cases g with
  | a j =>
    left
    rw [quaternionGroup_inv_a, QuaternionGroup.a_mul_a, QuaternionGroup.a_mul_a]
    congr 1
    ring
  | xa j =>
    right
    rw [quaternionGroup_inv_xa, QuaternionGroup.xa_mul_a, QuaternionGroup.xa_mul_xa]
    congr 1
    have h2n := zmod_half_add_self n
    calc (n : ZMod (2 * n)) + ((n : ZMod (2 * n)) + j) - (j + i)
      _ = ((n : ZMod (2 * n)) + n) + j - j - i := by ring
      _ = -i := by rw [h2n, zero_add, sub_self, zero_sub]

private theorem not_isRationalGroup_quaternionGroup_of_odd {n : ℕ} (hodd : Odd n) :
    ¬ IsRationalGroup (QuaternionGroup n) := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hodd (by decide)
  have : NeZero n := ⟨hn0⟩
  intro h
  have hk : (3 : ℕ).Coprime (orderOf (QuaternionGroup.xa 0 : QuaternionGroup n)) := by
    rw [QuaternionGroup.orderOf_xa]; decide
  obtain ⟨g, hg⟩ := isConj_iff.mp (h (QuaternionGroup.xa 0) 3 hk)
  have hpow : (QuaternionGroup.xa 0 : QuaternionGroup n) ^ 3 = QuaternionGroup.xa n := by
    rw [pow_succ, QuaternionGroup.xa_sq, QuaternionGroup.a_mul_xa, zero_sub]
    congr 1; rw [neg_eq_iff_add_eq_zero, zmod_half_add_self]
  rw [hpow] at hg
  have heven : ∃ j : ZMod (2 * n), (n : ZMod (2 * n)) = 2 * j := by
    cases g with
    | a j =>
      rw [quaternionGroup_inv_a, QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a,
        QuaternionGroup.xa.injEq] at hg
      exact ⟨-j, by rw [← hg]; ring⟩
    | xa j =>
      rw [quaternionGroup_inv_xa, QuaternionGroup.xa_mul_xa, QuaternionGroup.a_mul_xa,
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
    by_contra hne
    simp only [not_or] at hne
    obtain ⟨hn0, hn2⟩ := hne
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hodd
    · have : NeZero (2 * (k + k)) := ⟨by omega⟩
      obtain ⟨u, hu1, hun1⟩ := exists_unit_ne_one_ne_neg_one (n := 2 * (k + k))
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have hk : (u.val.val).Coprime (orderOf (QuaternionGroup.a 1 : QuaternionGroup (k + k))) := by
        rw [QuaternionGroup.orderOf_a_one]; exact ZMod.val_coe_unit_coprime u
      obtain ⟨g, hg⟩ := isConj_iff.mp (h (QuaternionGroup.a 1) u.val.val hk)
      rw [QuaternionGroup.a_one_pow, ZMod.natCast_zmod_val] at hg
      rcases quaternionGroup_conj_a g 1 with heq | heq
      · rw [heq, QuaternionGroup.a.injEq] at hg; exact hu1 (Units.ext hg.symm)
      · rw [heq, QuaternionGroup.a.injEq] at hg; exact hun1 (Units.ext hg.symm)
    · exact not_isRationalGroup_quaternionGroup_of_odd hodd h
  · rintro (rfl | rfl)
    · exact QuaternionGroup.quaternionGroupZeroEquivDihedralGroupZero.isRationalGroup_congr.mpr
        isRationalGroup_dihedralGroup_zero
    · exact isRationalGroup_quaternionGroup_two

/-- The alternating group `A₃` (isomorphic to `C₃`) is not rational. -/
theorem not_isRationalGroup_alternatingGroup_fin_three :
    ¬ IsRationalGroup (alternatingGroup (Fin 3)) := by
  have : IsMulCommutative (alternatingGroup (Fin 3)) :=
    alternatingGroup.isMulCommutative_of_card_le_three (by simp)
  rw [isRationalGroup_iff_pow_two_eq_one isMulTorsion_of_finite]
  intro h
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hmem : σ ∈ alternatingGroup (Fin 3) := by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul,
      Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]; decide
  have hsq : σ ^ 2 = 1 := congrArg Subtype.val (h ⟨σ, hmem⟩)
  exact absurd (congrArg (fun f : Equiv.Perm (Fin 3) ↦ f 0) hsq) (by decide)

private theorem alternatingGroup_fin_four_three_cycle_not_conj :
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
    ∀ τ : Equiv.Perm (Fin 4), Equiv.Perm.sign τ = 1 → τ * σ * τ⁻¹ ≠ σ ^ 2 := by
  intro σ τ hsign hconj
  have hmul : ∀ x : Fin 4, τ (σ x) = (σ ^ 2) (τ x) := fun x ↦
    congrArg (fun f : Equiv.Perm (Fin 4) ↦ f x) (mul_inv_eq_iff_eq_mul.mp hconj)
  have hfix3 : (σ ^ 2) (τ 3) = τ 3 := by rw [← hmul 3, (by decide : σ 3 = 3)]
  have hτ3 : τ 3 = 3 := by revert hfix3; generalize τ 3 = y; fin_cases y <;> decide
  have hτ1 : τ 1 = (σ ^ 2) (τ 0) := by rw [← (by decide : σ 0 = 1), hmul 0]
  have hτ2 : τ 2 = (σ ^ 2) (τ 1) := by rw [← (by decide : σ 1 = 2), hmul 1]
  have ext4 : ∀ {f g : Equiv.Perm (Fin 4)},
      f 0 = g 0 → f 1 = g 1 → f 2 = g 2 → f 3 = g 3 → f = g := fun e0 e1 e2 e3 ↦
    Equiv.ext fun x ↦ by fin_cases x; exacts [e0, e1, e2, e3]
  have hswap : τ = Equiv.swap 1 2 ∨ τ = Equiv.swap 0 1 ∨ τ = Equiv.swap 0 2 := by
    generalize h0 : τ 0 = y
    fin_cases y
    · exact Or.inl (ext4 (by rw [h0]; decide) (by rw [hτ1, h0]; decide)
        (by rw [hτ2, hτ1, h0]; decide) (by rw [hτ3]; decide))
    · exact Or.inr (Or.inl (ext4 (by rw [h0]; decide) (by rw [hτ1, h0]; decide)
        (by rw [hτ2, hτ1, h0]; decide) (by rw [hτ3]; decide)))
    · exact Or.inr (Or.inr (ext4 (by rw [h0]; decide) (by rw [hτ1, h0]; decide)
        (by rw [hτ2, hτ1, h0]; decide) (by rw [hτ3]; decide)))
    · exact absurd (τ.injective (h0.trans hτ3.symm)) (by decide)
  rcases hswap with rfl | rfl | rfl <;>
    (rw [Equiv.Perm.sign_swap (by decide)] at hsign; exact absurd hsign (by decide))

/-- The alternating group `A₄` is not rational: the 3-cycle `(0 1 2)` is not conjugate to its
square `(0 2 1)` inside `A₄`. -/
theorem not_isRationalGroup_alternatingGroup_fin_four :
    ¬ IsRationalGroup (alternatingGroup (Fin 4)) := by
  intro h
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hmem : σ ∈ alternatingGroup (Fin 4) := by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul,
      Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]; decide
  let x : alternatingGroup (Fin 4) := ⟨σ, hmem⟩
  have hord : orderOf x = 3 := by
    refine orderOf_eq_prime (Subtype.ext (by change σ ^ 3 = 1; decide)) fun h1 ↦ ?_
    have hσ1 : σ = 1 := congrArg Subtype.val h1
    exact absurd hσ1 (by decide)
  obtain ⟨τ, hτ⟩ := isConj_iff.mp (h x 2 (by rw [hord]; decide))
  exact alternatingGroup_fin_four_three_cycle_not_conj τ.val
    (Equiv.Perm.mem_alternatingGroup.mp τ.property) (congrArg Subtype.val hτ)

end SpecificGroups

section NonClosure

/-- Rational groups are not closed under normal subgroups: `A₃ ⊴ S₃` (`C₃ ⊴ S₃`) is a normal
subgroup of a finite rational group that is not rational. -/
theorem exists_normal_subgroup_not_isRationalGroup :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (N : Subgroup G) (_ : N.Normal),
      IsRationalGroup G ∧ ¬ IsRationalGroup N :=
  ⟨Equiv.Perm (Fin 3), inferInstance, inferInstance, alternatingGroup (Fin 3), inferInstance,
    isRationalGroup_perm (Fin 3), not_isRationalGroup_alternatingGroup_fin_three⟩

/-- Rational groups are not closed under subgroups (`C₃ ≤ S₃`). -/
theorem exists_subgroup_not_isRationalGroup :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (H : Subgroup G),
      IsRationalGroup G ∧ ¬ IsRationalGroup H :=
  ⟨Equiv.Perm (Fin 3), inferInstance, inferInstance, alternatingGroup (Fin 3),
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
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_zpowers_iff]
    have hx : x = Multiplicative.ofAdd (Multiplicative.toAdd x) := rfl
    rw [hx]
    generalize Multiplicative.toAdd x = a
    fin_cases a <;> first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩
  have hnotG : ¬ IsRationalGroup G := by rw [isRationalGroup_multiplicative_zmod]; decide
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
