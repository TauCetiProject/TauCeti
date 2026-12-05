/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Torsion
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Isolated involutions and local fusion

An element `t` of a group `G` is an **isolated involution** (`TauCeti.IsIsolatedInvolution t`) if
`orderOf t = 2` and no conjugate of `t` distinct from `t` commutes with `t`:
`∀ g : G, Commute (g * t * g⁻¹) t → g * t * g⁻¹ = t`.

For two elements `a, b : G` with `a * a = 1` and `b * b = 1`, the subgroup `⟨a, b⟩` is dihedral
and `(a * b) ^ (-j) * a * (a * b) ^ j = a * (a * b) ^ (2 * j)`. From this:
* if `orderOf (a * b)` is odd, `a` and `b` are conjugate inside `⟨a, b⟩`;
* if `orderOf (a * b) = 2 * k` with `0 < k`, then `(a * b) ^ k` is a central involution in
  `⟨a, b⟩`, and `a * (a * b) ^ k` is a distinct conjugate of `a` (when `k` is even) or of `b`
  (when `k` is odd) that commutes with `a`.

Consequently, if `t` is isolated and `w` is a conjugate of `t` such that `t * w` has finite
order, then `orderOf (t * w)` is odd; without assuming finite order, the infinite dihedral group
already exhibits an isolated reflection `s` and a conjugate `w` whose product has order `0`. When
`S` is a Sylow `2`-subgroup containing `t` (with `Finite (Sylow 2 G)` for the converse), `t` is
isolated if and only if `t` is **weakly closed in `S` as a singleton**: `g⁻¹ * t * g ∈ S` forces
`g⁻¹ * t * g = t`. Isolation implies that `t` lies in the center of every Sylow `2`-subgroup
containing it, centralizes every `2`-subgroup it normalizes, forces fusion of conjugates of `t`
inside any overgroup `H ≤ G` (`IsConj` in `H` once `t * x` has finite order), commutes with
`QuotientGroup.mk' N` on finite quotients with `t ∉ N` (lifting `C_{G/N}(t̄)` to `C_G(t)`), descends
and lifts across any normal subgroup of odd order without finiteness assumptions on `G`, and
forces `t * a` and `t * b` to be conjugate when `a, b ∈ C_G(t)` are conjugate in a torsion group.

## Main definitions

* `TauCeti.IsIsolatedInvolution`: predicate for an involution `t` whose only conjugate commuting
  with `t` is `t` itself.

## Main results

* `TauCeti.orderOf_eq_two_iff`: `orderOf x = 2 ↔ x ≠ 1 ∧ x * x = 1`.
* `TauCeti.isIsolatedInvolution_iff`, `TauCeti.isIsolatedInvolution_iff_isConj`: characterizations
  of isolated involutions.
* `TauCeti.zpow_neg_mul_mul_zpow_of_mul_self`, `TauCeti.zpow_neg_mul_mul_zpow_right_of_mul_self`:
  dihedral conjugation identities for two elements squaring to `1`.
* `TauCeti.nonempty_closure_pair_mulEquiv_dihedralGroup`: two nontrivial elements squaring to `1`
  generate a subgroup isomorphic to `DihedralGroup (orderOf (a * b))`.
* `TauCeti.isConj_closure_pair_of_odd_orderOf`: two involutions whose product has odd order are
  conjugate in the subgroup they generate.
* `TauCeti.IsIsolatedInvolution.odd_orderOf_mul`: for an isolated involution `t` and a conjugate
  `w` with `t * w` of finite order, `orderOf (t * w)` is odd.
* `TauCeti.isIsolatedInvolution_iff_forall_inv_mul_mem_sylow`: equivalence between isolation of `t`
  and weak closure of `{t}` in a Sylow `2`-subgroup containing `t`.
* `TauCeti.IsIsolatedInvolution.le_centralizer_of_isPGroup_of_mem_normalizer`: every `2`-subgroup
  normalized by an isolated involution `t` lies in `Subgroup.centralizer {t}`.
* `TauCeti.IsIsolatedInvolution.isConj_subgroup_of_mem`: fusion of conjugates of `t` inside any
  overgroup containing `t`.
* `TauCeti.IsIsolatedInvolution.quotient`,
  `TauCeti.IsIsolatedInvolution.centralizer_quotient_eq_map`: quotient descent and centralizer
  lifting for finite groups.
* `TauCeti.IsIsolatedInvolution.quotient_of_odd`, `TauCeti.isIsolatedInvolution_of_quotient_of_odd`,
  `TauCeti.isIsolatedInvolution_quotient_iff_of_odd`: descent and lifting across a normal subgroup
  of odd order.
* `TauCeti.IsIsolatedInvolution.isConj_mul_of_mem_centralizer`: product conjugacy in `C_G(t)`.

## References

* G. Glauberman, *Central elements in core-free groups*, J. Algebra 4 (1966), 403–420.
* R. M. Guralnick, H. P. Tong-Viet, and G. Tracey, *Weakly subnormal subgroups and variations of
  the Baer–Suzuki theorem*, Theorem 5.1.
* R. Waldecker, *Isolated Involutions in Finite Groups*, Chapter 1, Lemma 3.1.
-/

public section

namespace TauCeti

section Involution

/-- An element of a monoid has order `2` if and only if it is nontrivial and squares to `1`. -/
theorem orderOf_eq_two_iff {M : Type*} [Monoid M] {x : M} :
    orderOf x = 2 ↔ x ≠ 1 ∧ x * x = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [orderOf_eq_prime_iff, sq, and_comm]

end Involution

section IsolatedDef

variable {G : Type*} [Group G]

/-- An **isolated involution** in `G` is an element `t` of order `2` whose only conjugate commuting
with `t` is `t` itself. -/
structure IsIsolatedInvolution (t : G) : Prop where
  /-- The element has order `2`. -/
  orderOf_eq_two : orderOf t = 2
  /-- No conjugate of `t` other than `t` commutes with `t`. -/
  eq_of_commute_conj : ∀ g : G, Commute (g * t * g⁻¹) t → g * t * g⁻¹ = t

namespace IsIsolatedInvolution

variable {t : G}

/-- An isolated involution is nontrivial. -/
theorem ne_one (ht : IsIsolatedInvolution t) : t ≠ 1 :=
  (orderOf_eq_two_iff.mp ht.orderOf_eq_two).left

/-- An isolated involution satisfies `t * t = 1`. -/
theorem mul_self (ht : IsIsolatedInvolution t) : t * t = 1 :=
  (orderOf_eq_two_iff.mp ht.orderOf_eq_two).right

/-- An isolated involution satisfies `t ^ 2 = 1`. -/
theorem sq_eq_one (ht : IsIsolatedInvolution t) : t ^ 2 = 1 := by
  rw [sq, ht.mul_self]

/-- An isolated involution equals its own inverse. -/
theorem inv_eq_self (ht : IsIsolatedInvolution t) : t⁻¹ = t :=
  inv_eq_self_of_orderOf_eq_two ht.orderOf_eq_two

/-- An isolated involution has finite order. -/
theorem isOfFinOrder (ht : IsIsolatedInvolution t) : IsOfFinOrder t :=
  orderOf_pos_iff.mp (by rw [ht.orderOf_eq_two]; decide)

/-- A conjugate of an isolated involution `t` that commutes with `t` equals `t`. -/
theorem eq_of_isConj_of_commute (ht : IsIsolatedInvolution t) {w : G} (hw : IsConj t w)
    (hc : Commute w t) : w = t := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp hw
  exact ht.eq_of_commute_conj g hc

/-- Isolation pulls back along an injective group homomorphism. -/
theorem of_injective {H : Type*} [Group H] (f : H →* G) (hf : Function.Injective f) {t : H}
    (ht : IsIsolatedInvolution (f t)) : IsIsolatedInvolution t where
  orderOf_eq_two := by
    rw [← orderOf_injective f hf t]
    exact ht.orderOf_eq_two
  eq_of_commute_conj h hc := hf <| by
    have hc' : Commute (f h * f t * (f h)⁻¹) (f t) := by
      simpa [map_mul, map_inv] using hc.map f
    simpa [map_mul, map_inv] using ht.eq_of_commute_conj (f h) hc'

/-- An isolated involution of `G` lying in a subgroup `H` is isolated in `H`. -/
theorem subgroup {H : Subgroup G} {t : G} (ht : IsIsolatedInvolution t) (htH : t ∈ H) :
    IsIsolatedInvolution (⟨t, htH⟩ : H) :=
  ht.of_injective H.subtype H.subtype_injective (t := ⟨t, htH⟩)

end IsIsolatedInvolution

/-- Group isomorphisms preserve and reflect isolated involutions. -/
theorem _root_.MulEquiv.isIsolatedInvolution_iff {H : Type*} [Group H] (e : G ≃* H) {t : G} :
    IsIsolatedInvolution (e t) ↔ IsIsolatedInvolution t :=
  ⟨fun h => h.of_injective e.toMonoidHom e.injective, fun h => by
    have h' : IsIsolatedInvolution (e.symm (e t)) := by simpa using h
    exact h'.of_injective e.symm.toMonoidHom e.symm.injective⟩

/-- Definitional characterization of `TauCeti.IsIsolatedInvolution`. -/
theorem isIsolatedInvolution_iff {t : G} :
    IsIsolatedInvolution t ↔
      orderOf t = 2 ∧ ∀ g : G, Commute (g * t * g⁻¹) t → g * t * g⁻¹ = t :=
  ⟨fun ht => ⟨ht.orderOf_eq_two, ht.eq_of_commute_conj⟩, fun ⟨h2, hc⟩ => ⟨h2, hc⟩⟩

/-- Conjugacy characterization of `TauCeti.IsIsolatedInvolution`. -/
theorem isIsolatedInvolution_iff_isConj {t : G} :
    IsIsolatedInvolution t ↔ orderOf t = 2 ∧ ∀ w : G, IsConj t w → Commute w t → w = t :=
  ⟨fun ht => ⟨ht.orderOf_eq_two, fun _ => ht.eq_of_isConj_of_commute⟩,
    fun ⟨h2, hw⟩ => ⟨h2, fun g => hw _ (isConj_iff.mpr ⟨g, rfl⟩)⟩⟩

namespace IsIsolatedInvolution

/-- Any conjugate of an isolated involution is isolated. -/
theorem conj {t : G} (ht : IsIsolatedInvolution t) (g : G) :
    IsIsolatedInvolution (g * t * g⁻¹) :=
  ((MulAut.conj g).isIsolatedInvolution_iff).mpr ht

/-- Any element conjugate to an isolated involution is isolated. -/
theorem of_isConj {t w : G} (ht : IsIsolatedInvolution t) (hw : IsConj t w) :
    IsIsolatedInvolution w := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp hw
  exact ht.conj g

end IsIsolatedInvolution

/-- Conjugation preserves isolation. -/
@[simp]
theorem isIsolatedInvolution_conj_iff (g t : G) :
    IsIsolatedInvolution (g * t * g⁻¹) ↔ IsIsolatedInvolution t :=
  (MulAut.conj g).isIsolatedInvolution_iff

/-- Every central involution is isolated. -/
theorem isIsolatedInvolution_of_mem_center {t : G} (ht : t ∈ Subgroup.center G)
    (ht2 : orderOf t = 2) : IsIsolatedInvolution t where
  orderOf_eq_two := ht2
  eq_of_commute_conj g _ := by
    rw [Subgroup.mem_center_iff.mp ht g, mul_inv_cancel_right]

/-- In a commutative group, every involution is isolated. -/
theorem isIsolatedInvolution_of_isMulCommutative [IsMulCommutative G] {t : G}
    (ht2 : orderOf t = 2) : IsIsolatedInvolution t :=
  isIsolatedInvolution_of_mem_center (Subgroup.center_eq_top (G := G) ▸ Subgroup.mem_top t) ht2

end IsolatedDef

section DihedralPair

variable {G : Type*} [Group G]

/-- For two elements squaring to `1`, the first conjugates their product to its inverse. -/
theorem mul_mul_mul_eq_inv_of_mul_self {a b : G} (ha : a * a = 1) (hb : b * b = 1) :
    a * (a * b) * a = (a * b)⁻¹ := by
  simp [inv_eq_of_mul_eq_one_right ha, inv_eq_of_mul_eq_one_right hb, ← mul_assoc, ha]

/-- Dihedral conjugation formula for the first involution:
`(a * b) ^ (-j) * a * (a * b) ^ j = a * (a * b) ^ (2 * j)`. -/
theorem zpow_neg_mul_mul_zpow_of_mul_self {a b : G} (ha : a * a = 1) (hb : b * b = 1) (j : ℤ) :
    (a * b) ^ (-j) * a * (a * b) ^ j = a * (a * b) ^ (2 * j) := by
  have hconj : a * (a * b) * a⁻¹ = (a * b)⁻¹ := by
    simpa [inv_eq_of_mul_eq_one_right ha] using mul_mul_mul_eq_inv_of_mul_self ha hb
  have hpow : a * (a * b) ^ j * a⁻¹ = (a * b) ^ (-j) := by
    rw [← conj_zpow, hconj, inv_zpow, zpow_neg]
  calc
    (a * b) ^ (-j) * a * (a * b) ^ j
        = a * (a * b) ^ j * a⁻¹ * a * (a * b) ^ j := by rw [hpow]
    _ = a * ((a * b) ^ j * (a * b) ^ j) := by simp only [mul_assoc, inv_mul_cancel_left]
    _ = a * (a * b) ^ (2 * j) := by rw [← zpow_add, two_mul]

/-- Dihedral conjugation formula for the second involution:
`(a * b) ^ (-j) * b * (a * b) ^ j = a * (a * b) ^ (2 * j + 1)`. -/
theorem zpow_neg_mul_mul_zpow_right_of_mul_self {a b : G} (ha : a * a = 1) (hb : b * b = 1)
    (j : ℤ) : (a * b) ^ (-j) * b * (a * b) ^ j = a * (a * b) ^ (2 * j + 1) := by
  have hba : a * (a * b) = b := by rw [← mul_assoc, ha, one_mul]
  have hcomm : Commute (a * b) ((a * b) ^ j) := (Commute.refl (a * b)).zpow_right j
  calc
    (a * b) ^ (-j) * b * (a * b) ^ j
        = (a * b) ^ (-j) * (a * (a * b)) * (a * b) ^ j := by rw [hba]
    _ = (a * b) ^ (-j) * a * ((a * b) * (a * b) ^ j) := by simp only [mul_assoc]
    _ = (a * b) ^ (-j) * a * ((a * b) ^ j * (a * b)) := by rw [hcomm.eq]
    _ = ((a * b) ^ (-j) * a * (a * b) ^ j) * (a * b) := by simp only [mul_assoc]
    _ = a * (a * b) ^ (2 * j) * (a * b) := by rw [zpow_neg_mul_mul_zpow_of_mul_self ha hb j]
    _ = a * (a * b) ^ (2 * j + 1) := by rw [mul_assoc, zpow_add_one]

/-- Every element of `Subgroup.closure {a, b}` has the form `(a * b) ^ i` or `a * (a * b) ^ i`
when `a * a = 1` and `b * b = 1`. -/
theorem mem_closure_pair_iff_of_mul_self {a b : G} (ha : a * a = 1) (hb : b * b = 1) {x : G} :
    x ∈ Subgroup.closure ({a, b} : Set G) ↔
      ∃ i : ℤ, x = (a * b) ^ i ∨ x = a * (a * b) ^ i := by
  have hrange : (dihedralHom ha hb (pow_zero (a * b))).range = Subgroup.closure ({a, b} : Set G) :=
    range_dihedralHom ha hb (pow_zero (a * b))
  constructor
  · intro hx
    rw [← hrange] at hx
    obtain ⟨g, rfl⟩ := hx
    cases g with
    | r i => exact ⟨i, Or.inl (dihedralHom_r ha hb (pow_zero (a * b)) i)⟩
    | sr i => exact ⟨i, Or.inr (dihedralHom_sr ha hb (pow_zero (a * b)) i)⟩
  · rintro ⟨i, rfl | rfl⟩
    · exact zpow_mem (mul_mem (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp))) i
    · exact mul_mem (Subgroup.subset_closure (by simp))
        (zpow_mem (mul_mem (Subgroup.subset_closure (by simp))
          (Subgroup.subset_closure (by simp))) i)

/-- Two nontrivial elements squaring to `1` generate a dihedral subgroup of order
`2 * orderOf (a * b)`. -/
theorem nonempty_closure_pair_mulEquiv_dihedralGroup {a b : G} (ha : a * a = 1) (hb : b * b = 1)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) :
    Nonempty (DihedralGroup (orderOf (a * b)) ≃* Subgroup.closure ({a, b} : Set G)) := by
  let H := Subgroup.closure ({a, b} : Set G)
  let a' : H := ⟨a, Subgroup.subset_closure (by simp)⟩
  let b' : H := ⟨b, Subgroup.subset_closure (by simp)⟩
  have ha' : a' * a' = 1 := Subtype.ext ha
  have hb' : b' * b' = 1 := Subtype.ext hb
  have ha1' : a' ≠ 1 := fun h => ha1 (congrArg Subtype.val h)
  have hb1' : b' ≠ 1 := fun h => hb1 (congrArg Subtype.val h)
  have hord : orderOf (a' * b') = orderOf (a * b) := by
    simp [a', b']
  have hmem_gen : ∀ y (hy : y ∈ H), (⟨y, hy⟩ : H) ∈ Subgroup.closure ({a', b'} : Set H) := by
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem z hz =>
      rcases hz with rfl | rfl
      · exact Subgroup.subset_closure (by simp [a'])
      · exact Subgroup.subset_closure (by simp [b'])
    | one => exact one_mem _
    | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2
    | inv _ _ h1 => exact inv_mem h1
  have hgen : Subgroup.closure ({a', b'} : Set H) = ⊤ :=
    eq_top_iff.mpr fun ⟨y, hy⟩ _ => hmem_gen y hy
  exact nonempty_dihedralGroup_mulEquiv ha' hb' ha1' hb1' hord hgen

/-- The subgroup generated by two nontrivial elements squaring to `1` has cardinality
`2 * orderOf (a * b)`. -/
theorem natCard_closure_pair_of_mul_self {a b : G} (ha : a * a = 1) (hb : b * b = 1)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) :
    Nat.card (Subgroup.closure ({a, b} : Set G)) = 2 * orderOf (a * b) := by
  obtain ⟨e⟩ := nonempty_closure_pair_mulEquiv_dihedralGroup ha hb ha1 hb1
  rw [← Nat.card_congr e.toEquiv, DihedralGroup.nat_card]

/-- Two elements squaring to `1` whose product has odd order are conjugate inside the subgroup
they generate. -/
theorem isConj_closure_pair_of_odd_orderOf {a b : G} (ha : a * a = 1) (hb : b * b = 1)
    (hodd : Odd (orderOf (a * b))) :
    IsConj (⟨a, Subgroup.subset_closure (by simp)⟩ : Subgroup.closure ({a, b} : Set G))
      ⟨b, Subgroup.subset_closure (by simp)⟩ := by
  obtain ⟨k, hk⟩ := hodd
  let H := Subgroup.closure ({a, b} : Set G)
  let c : H := ⟨(a * b) ^ (k + 1 : ℤ),
    zpow_mem (mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))) _⟩
  refine isConj_iff.mpr ⟨c⁻¹, Subtype.ext ?_⟩
  have hord : (a * b) ^ (2 * k + 1 : ℤ) = 1 := by
    norm_cast
    rw [← hk, pow_orderOf_eq_one]
  have hexp : (2 * ((k : ℤ) + 1)) = (2 * (k : ℤ) + 1) + 1 := by ring
  have hconj := zpow_neg_mul_mul_zpow_of_mul_self ha hb (k + 1 : ℤ)
  calc
    ((c⁻¹ : H) : G) * a * ((c⁻¹ : H) : G)⁻¹
        = ((a * b) ^ (k + 1 : ℤ))⁻¹ * a * (a * b) ^ (k + 1 : ℤ) := by
      simp [c]
    _ = (a * b) ^ (-(k + 1 : ℤ)) * a * (a * b) ^ (k + 1 : ℤ) := by rw [← zpow_neg]
    _ = a * (a * b) ^ (2 * (k + 1 : ℤ)) := hconj
    _ = a * ((a * b) ^ (2 * (k : ℤ) + 1) * (a * b)) := by rw [hexp, zpow_add_one]
    _ = b := by rw [hord, one_mul, ← mul_assoc, ha, one_mul]

/-- Two elements squaring to `1` whose product has odd order are conjugate. -/
theorem isConj_of_odd_orderOf_mul {a b : G} (ha : a * a = 1) (hb : b * b = 1)
    (hodd : Odd (orderOf (a * b))) : IsConj a b := by
  obtain ⟨c, hc⟩ := isConj_iff.mp (isConj_closure_pair_of_odd_orderOf ha hb hodd)
  exact isConj_iff.mpr ⟨c.val, congrArg Subtype.val hc⟩

/-- When `orderOf (a * b) = 2 * k` with `0 < k`, `(a * b) ^ k` has order `2`. -/
theorem orderOf_pow_half_eq_two {a b : G} {k : ℕ} (hk : 0 < k) (hord : orderOf (a * b) = 2 * k) :
    orderOf ((a * b) ^ k) = 2 := by
  rw [orderOf_eq_two_iff]
  refine ⟨fun h1 => ?_, ?_⟩
  · have hdvd : orderOf (a * b) ∣ k := orderOf_dvd_of_pow_eq_one h1
    rw [hord] at hdvd
    have := Nat.le_of_dvd hk hdvd
    omega
  · rw [← pow_add, ← two_mul, ← hord, pow_orderOf_eq_one]

/-- When `orderOf (a * b) = 2 * k`, `(a * b) ^ k` is central in `Subgroup.closure {a, b}`. -/
theorem pow_half_mem_center_closure_pair {a b : G} {k : ℕ} (ha : a * a = 1) (hb : b * b = 1)
    (hord : orderOf (a * b) = 2 * k) :
    ⟨(a * b) ^ k, pow_mem (mul_mem (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp))) k⟩ ∈
      Subgroup.center (Subgroup.closure ({a, b} : Set G)) := by
  let w := (a * b) ^ k
  have hww : w * w = 1 := by
    rw [← pow_add, ← two_mul, ← hord, pow_orderOf_eq_one]
  have hwinv : w⁻¹ = w := inv_eq_of_mul_eq_one_right hww
  have hconj : a * (a * b) * a⁻¹ = (a * b)⁻¹ := by
    simpa [inv_eq_of_mul_eq_one_right ha] using mul_mul_mul_eq_inv_of_mul_self ha hb
  have hwa : a * w = w * a := by
    have hpow : a * w * a⁻¹ = w⁻¹ := by
      dsimp [w]
      rw [← conj_pow, hconj, inv_pow]
    rw [hwinv, inv_eq_of_mul_eq_one_right ha] at hpow
    calc
      a * w = (a * w * a) * a := by rw [mul_assoc, mul_assoc, ha, mul_one]
      _ = w * a := by rw [hpow]
  have hwb : b * w = w * b := by
    have hba : a * (a * b) = b := by rw [← mul_assoc, ha, one_mul]
    have hcomm : Commute (a * b) w := (Commute.refl (a * b)).pow_right k
    calc
      b * w = (a * (a * b)) * w := by rw [hba]
      _ = a * ((a * b) * w) := by rw [mul_assoc]
      _ = (a * w) * (a * b) := by rw [hcomm.eq, mul_assoc]
      _ = w * b := by rw [hwa, mul_assoc, hba]
  rw [Subgroup.mem_center_iff]
  rintro ⟨x, hx⟩
  refine Subtype.ext ?_
  simp only [Subgroup.coe_mul]
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with hya | hyb
    · rw [hya, hwa]
    · rw [hyb, hwb]
  | one => simp
  | mul x y _ _ hx1 hy1 => calc
    x * y * w = x * (w * y) := by rw [mul_assoc, hy1]
    _ = w * (x * y) := by rw [← mul_assoc, hx1, mul_assoc]
  | inv x _ hx1 =>
    calc
      x⁻¹ * w = x⁻¹ * (w * x) * x⁻¹ := by rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
      _ = x⁻¹ * (x * w) * x⁻¹ := by rw [← hx1]
      _ = w * x⁻¹ := by rw [← mul_assoc, inv_mul_cancel, one_mul]

/-- If `b * b = 1` and `orderOf (a * b) = 2 * (2 * r)` with `0 < r`, then `a` is not isolated. -/
theorem not_isIsolatedInvolution_of_orderOf_mul_eq_two_mul_even {a b : G} {r : ℕ}
    (hb : b * b = 1) (hr : 0 < r) (hord : orderOf (a * b) = 2 * (2 * r)) :
    ¬ IsIsolatedInvolution a := by
  intro iso
  have ha : a * a = 1 := iso.mul_self
  let w := (a * b) ^ (2 * r)
  have hw2 : orderOf w = 2 := orderOf_pow_half_eq_two (by omega) hord
  have hwne1 : w ≠ 1 := (orderOf_eq_two_iff.mp hw2).left
  have hwc := pow_half_mem_center_closure_pair ha hb hord
  have hcomm_aw : Commute w a := by
    have h := Subgroup.mem_center_iff.mp hwc ⟨a, Subgroup.subset_closure (by simp)⟩
    exact (congrArg Subtype.val h).symm
  have hconj : (a * b) ^ (-(r : ℤ)) * a * (a * b) ^ (r : ℤ) = a * w := by
    simpa [w, ← zpow_natCast, Nat.cast_mul, Nat.cast_ofNat] using
      zpow_neg_mul_mul_zpow_of_mul_self ha hb r
  have hiso := iso.eq_of_isConj_of_commute
    (isConj_iff.mpr ⟨(a * b) ^ (-(r : ℤ)), by simpa [zpow_neg] using hconj⟩)
    (Commute.mul_left (Commute.refl a) hcomm_aw)
  exact hwne1 (mul_left_cancel (a := a) (by simpa using hiso))

/-- If `IsConj a b` and `orderOf (a * b) = 2 * (2 * r + 1)`, then `a` is not isolated. -/
theorem not_isIsolatedInvolution_of_isConj_of_orderOf_mul_eq_two_mul_odd {a b : G} {r : ℕ}
    (hconj : IsConj a b) (hord : orderOf (a * b) = 2 * (2 * r + 1)) :
    ¬ IsIsolatedInvolution a := by
  intro iso
  have ha : a * a = 1 := iso.mul_self
  have hb : b * b = 1 := (iso.of_isConj hconj).mul_self
  let w := (a * b) ^ (2 * r + 1)
  have hw2 : orderOf w = 2 := orderOf_pow_half_eq_two (by omega) hord
  have hwne1 : w ≠ 1 := (orderOf_eq_two_iff.mp hw2).left
  have hwc := pow_half_mem_center_closure_pair ha hb hord
  have hcomm_aw : Commute w a := by
    have h := Subgroup.mem_center_iff.mp hwc ⟨a, Subgroup.subset_closure (by simp)⟩
    exact (congrArg Subtype.val h).symm
  have hconjb : (a * b) ^ (-(r : ℤ)) * b * (a * b) ^ (r : ℤ) = a * w := by
    simpa [w, ← zpow_natCast, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using
      zpow_neg_mul_mul_zpow_right_of_mul_self ha hb r
  have hiso := iso.eq_of_isConj_of_commute
    (hconj.trans (isConj_iff.mpr ⟨(a * b) ^ (-(r : ℤ)), by simpa [zpow_neg] using hconjb⟩))
    (Commute.mul_left (Commute.refl a) hcomm_aw)
  exact hwne1 (mul_left_cancel (a := a) (by simpa using hiso))

namespace IsIsolatedInvolution

/-- **Oddness of the product with a conjugate.** If `t` is an isolated involution and `w` is a
conjugate of `t` such that `t * w` has finite order, then `orderOf (t * w)` is odd. -/
theorem odd_orderOf_mul {t w : G} (ht : IsIsolatedInvolution t) (hw : IsConj t w)
    (hfin : IsOfFinOrder (t * w)) : Odd (orderOf (t * w)) := by
  by_contra hnot
  obtain ⟨k, hk⟩ := (Nat.not_odd_iff_even.mp hnot).two_dvd
  have hpos : 0 < k := by
    have := hfin.orderOf_pos
    omega
  have hw_mul : w * w = 1 := (ht.of_isConj hw).mul_self
  rcases Nat.even_or_odd k with hk_even | hk_odd
  · obtain ⟨r, hr⟩ := hk_even.two_dvd
    have hr0 : 0 < r := by omega
    exact not_isIsolatedInvolution_of_orderOf_mul_eq_two_mul_even hw_mul hr0
      (hk.trans (by rw [hr])) ht
  · obtain ⟨r, hr⟩ := hk_odd
    exact not_isIsolatedInvolution_of_isConj_of_orderOf_mul_eq_two_mul_odd hw
      (hk.trans (by rw [hr])) ht

/-- If `t` is an isolated involution and `w` is a non-conjugate element squaring to `1` such that
`t * w` has finite order, then `orderOf (t * w) = 2 * k` with `k` odd. -/
theorem exists_odd_orderOf_mul_eq_two_mul_of_not_isConj {t w : G} (ht : IsIsolatedInvolution t)
    (hw2 : w * w = 1) (hfin : IsOfFinOrder (t * w)) (hnc : ¬ IsConj t w) :
    ∃ k : ℕ, Odd k ∧ orderOf (t * w) = 2 * k := by
  have heven : Even (orderOf (t * w)) :=
    Nat.not_odd_iff_even.mp fun hodd => hnc (isConj_of_odd_orderOf_mul ht.mul_self hw2 hodd)
  obtain ⟨k, hk⟩ := heven.two_dvd
  have hkpos : 0 < k := by
    have := hfin.orderOf_pos
    omega
  refine ⟨k, ?_, hk⟩
  by_contra hk_not
  obtain ⟨r, hr⟩ := (Nat.not_odd_iff_even.mp hk_not).two_dvd
  have hr0 : 0 < r := by omega
  exact not_isIsolatedInvolution_of_orderOf_mul_eq_two_mul_even hw2 hr0
    (hk.trans (by rw [hr])) ht

end IsIsolatedInvolution

end DihedralPair

section Sylow

variable {G : Type*} [Group G]

private lemma isPGroup_two_closure_pair {a b : G} (ha : a * a = 1) (hb : b * b = 1)
    (hc : Commute a b) : IsPGroup 2 (Subgroup.closure ({a, b} : Set G)) := by
  have hcomm : IsMulCommutative (Subgroup.closure ({a, b} : Set G)) :=
    Subgroup.isMulCommutative_closure (by
      rintro x (rfl | rfl) y (rfl | rfl) _
      · exact Commute.refl _
      · exact hc
      · exact hc.symm
      · exact Commute.refl _)
  intro x
  refine ⟨1, Subtype.ext ?_⟩
  have hsq : ∀ y ∈ Subgroup.closure ({a, b} : Set G), y ^ 2 = 1 := by
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem z hz =>
      rcases hz with rfl | rfl
      · simpa [sq] using ha
      · simpa [sq] using hb
    | one => simp
    | mul u v hu hv h1 h2 =>
      have huv : Commute u v :=
        Subtype.ext_iff.mp (hcomm.is_comm.comm ⟨u, hu⟩ ⟨v, hv⟩)
      rw [huv.mul_pow, h1, h2, one_mul]
    | inv u _ h1 => rw [inv_pow, h1, inv_one]
  simpa using hsq x.val x.property

namespace IsIsolatedInvolution

/-- **Weak closure as a singleton**: an isolated involution `t` in a Sylow `2`-subgroup `S`
equals every conjugate `g⁻¹ * t * g` that lies in `S`. -/
theorem eq_of_inv_mul_mem_sylow {t : G} {S : Sylow 2 G} (ht : IsIsolatedInvolution t)
    (htS : t ∈ S) {g : G} (hg : g⁻¹ * t * g ∈ S) : g⁻¹ * t * g = t := by
  let w := g⁻¹ * t * g
  have htw : t * w ∈ S := S.mul_mem htS hg
  have hfin : IsOfFinOrder (t * w) := by
    have h := S.isPGroup.isOfFinOrder two_ne_zero ⟨t * w, htw⟩
    exact (Subgroup.subtype (S : Subgroup G)).isOfFinOrder h
  have hodd : Odd (orderOf (t * w)) := ht.odd_orderOf_mul (isConj_iff.mpr ⟨g⁻¹, by simp [w]⟩) hfin
  obtain ⟨k, hk⟩ := isPGroup_iff_orderOf_dvd_pow.mp S.isPGroup ⟨t * w, htw⟩
  rw [← Subgroup.orderOf_coe ⟨t * w, htw⟩] at hk
  have h1 : orderOf (t * w) = 1 :=
    Nat.eq_one_of_dvd_coprimes ((Nat.coprime_two_right.mpr hodd).pow_right k) dvd_rfl hk
  have htw1 : t * w = 1 := orderOf_eq_one_iff.mp h1
  calc
    w = (t * t) * w := by rw [ht.mul_self, one_mul]
    _ = t * (t * w) := by rw [mul_assoc]
    _ = t := by rw [htw1, mul_one]

/-- An isolated involution lies in the center of every Sylow `2`-subgroup containing it. -/
theorem mem_center_sylow {t : G} {S : Sylow 2 G} (ht : IsIsolatedInvolution t) (htS : t ∈ S) :
    (⟨t, htS⟩ : S) ∈ Subgroup.center S := by
  rw [Subgroup.mem_center_iff (G := (S : Subgroup G))]
  rintro ⟨s, hs⟩
  refine Subtype.ext ?_
  have hconj : s⁻¹ * t * s ∈ S := S.mul_mem (S.mul_mem (S.inv_mem hs) htS) hs
  have heq := ht.eq_of_inv_mul_mem_sylow htS hconj
  calc
    s * t = s * (s⁻¹ * t * s) := by rw [heq]
    _ = t * s := by simp [mul_assoc]

/-- Every Sylow `2`-subgroup containing an isolated involution `t` lies in
`Subgroup.centralizer {t}`. -/
theorem sylow_le_centralizer {t : G} {S : Sylow 2 G} (ht : IsIsolatedInvolution t) (htS : t ∈ S) :
    (S : Subgroup G) ≤ Subgroup.centralizer {t} := by
  intro s hs
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact congrArg Subtype.val
    ((Subgroup.mem_center_iff (G := (S : Subgroup G))).mp (ht.mem_center_sylow htS) ⟨s, hs⟩)

/-- `Subgroup.centralizer {t}` contains a Sylow `2`-subgroup of `G` when `t` is isolated. -/
theorem exists_sylow_le_centralizer {t : G} (ht : IsIsolatedInvolution t) :
    ∃ S : Sylow 2 G, t ∈ S ∧ (S : Subgroup G) ≤ Subgroup.centralizer {t} := by
  have hz : IsPGroup 2 (Subgroup.zpowers t) :=
    IsPGroup.of_card (by rw [Nat.card_zpowers, ht.orderOf_eq_two, pow_one])
  obtain ⟨S, hS⟩ := hz.exists_le_sylow
  have htS : t ∈ S := hS (Subgroup.mem_zpowers t)
  exact ⟨S, htS, ht.sylow_le_centralizer htS⟩

/-- Every `2`-subgroup normalized by an isolated involution `t` is centralized by `t`. -/
theorem le_centralizer_of_isPGroup_of_mem_normalizer {t : G} (ht : IsIsolatedInvolution t)
    {P : Subgroup G} (hP : IsPGroup 2 P) (htP : t ∈ Subgroup.normalizer (P : Set G)) :
    P ≤ Subgroup.centralizer {t} := by
  have hz : IsPGroup 2 (Subgroup.zpowers t) :=
    IsPGroup.of_card (by rw [Nat.card_zpowers, ht.orderOf_eq_two, pow_one])
  have hsup : IsPGroup 2 (P ⊔ Subgroup.zpowers t : Subgroup G) :=
    IsPGroup.to_sup_of_normal_left' hP hz (Subgroup.zpowers_le.mpr htP)
  obtain ⟨S, hS⟩ := hsup.exists_le_sylow
  have htS : t ∈ S := hS (Subgroup.mem_sup_right (Subgroup.mem_zpowers t))
  exact le_trans le_sup_left (le_trans hS (ht.sylow_le_centralizer htS))

end IsIsolatedInvolution

/-- An involution weakly closed as a singleton in a Sylow `2`-subgroup `S` is isolated, provided
`Finite (Sylow 2 G)`. -/
theorem isIsolatedInvolution_of_forall_inv_mul_mem_sylow [Finite (Sylow 2 G)] {t : G}
    {S : Sylow 2 G} (ht2 : orderOf t = 2) (htS : t ∈ S)
    (hwc : ∀ g : G, g⁻¹ * t * g ∈ S → g⁻¹ * t * g = t) : IsIsolatedInvolution t where
  orderOf_eq_two := ht2
  eq_of_commute_conj g hc := by
    have ht_mul : t * t = 1 := (orderOf_eq_two_iff.mp ht2).right
    have hSC : (S : Subgroup G) ≤ Subgroup.centralizer {t} := fun s hs =>
      Subgroup.mem_centralizer_singleton_iff.mpr <| by
        have heq := hwc s (S.mul_mem (S.mul_mem (S.inv_mem hs) htS) hs)
        calc s * t = s * (s⁻¹ * t * s) := by rw [heq]
          _ = t * s := by simp [mul_assoc]
    let C := Subgroup.centralizer ({t} : Set G)
    let x := g * t * g⁻¹
    have hxC : x ∈ C := Subgroup.mem_centralizer_singleton_iff.mpr hc.eq
    have htC : t ∈ C := Subgroup.mem_centralizer_singleton_iff.mpr rfl
    have hx_mul : x * x = 1 := by
      calc x * x = g * (t * t) * g⁻¹ := by simp [x, mul_assoc]
        _ = 1 := by rw [ht_mul, mul_one, mul_inv_cancel]
    have hQ : IsPGroup 2 (Subgroup.closure ({⟨x, hxC⟩, ⟨t, htC⟩} : Set C)) :=
      isPGroup_two_closure_pair (Subtype.ext hx_mul) (Subtype.ext ht_mul) (Subtype.ext hc.eq)
    obtain ⟨P, hP⟩ := hQ.exists_le_sylow
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨c, hcP⟩ := MulAction.exists_smul_eq C P (S.subtype hSC)
    have hcx_mem : c * ⟨x, hxC⟩ * c⁻¹ ∈ S.subtype hSC := by
      rw [← hcP, ← SetLike.mem_coe, Sylow.coe_smul]
      exact ⟨⟨x, hxC⟩, hP (Subgroup.subset_closure (by simp)), rfl⟩
    have hcxS : (c : G) * (g * t * g⁻¹) * (c : G)⁻¹ ∈ S := by
      have h1 : ((c * ⟨x, hxC⟩ * c⁻¹ : C) : G) ∈ S := hcx_mem
      simpa [x, mul_assoc] using h1
    have hconj_eq :
        (g⁻¹ * (c : G)⁻¹)⁻¹ * t * (g⁻¹ * (c : G)⁻¹) = (c : G) * (g * t * g⁻¹) * (c : G)⁻¹ := by
      simp [mul_assoc]
    have hct : (c : G) * t * (c : G)⁻¹ = t := by
      rw [Subgroup.mem_centralizer_singleton_iff.mp c.property, mul_inv_cancel_right]
    have hcx_eq : (c : G) * x * (c : G)⁻¹ = t := by
      rw [← hconj_eq]
      exact hwc (g⁻¹ * (c : G)⁻¹) (hconj_eq ▸ hcxS)
    calc x = (c : G)⁻¹ * ((c : G) * x * (c : G)⁻¹) * (c : G) := by simp [mul_assoc]
      _ = (c : G)⁻¹ * t * (c : G) := by rw [hcx_eq]
      _ = (c : G)⁻¹ * ((c : G) * t * (c : G)⁻¹) * (c : G) := by rw [hct]
      _ = t := by simp [mul_assoc]

/-- **Sylow characterization of isolated involutions**: for `t` of order `2` in a Sylow
`2`-subgroup `S`, `t` is isolated if and only if `t` is weakly closed in `S` as a singleton. -/
theorem isIsolatedInvolution_iff_forall_inv_mul_mem_sylow [Finite (Sylow 2 G)] {t : G}
    {S : Sylow 2 G} (ht2 : orderOf t = 2) (htS : t ∈ S) :
    IsIsolatedInvolution t ↔ ∀ g : G, g⁻¹ * t * g ∈ S → g⁻¹ * t * g = t :=
  ⟨fun ht _ => ht.eq_of_inv_mul_mem_sylow htS,
    fun hwc => isIsolatedInvolution_of_forall_inv_mul_mem_sylow ht2 htS hwc⟩

end Sylow

section TransportDescent

variable {G : Type*} [Group G]

namespace IsIsolatedInvolution

/-- **Fusion in overgroups**: if `t` is isolated in `G`, then any conjugate `x` of `t` lying in
a subgroup `H` containing `t` (with `t * x` of finite order) is already `H`-conjugate to `t`. -/
theorem isConj_subgroup_of_mem {t : G} (ht : IsIsolatedInvolution t) {H : Subgroup G}
    (htH : t ∈ H) {x : G} (hxH : x ∈ H) (hconj : IsConj t x) (hfin : IsOfFinOrder (t * x)) :
    IsConj (⟨t, htH⟩ : H) ⟨x, hxH⟩ := by
  have hodd := ht.odd_orderOf_mul hconj hfin
  have hx_mul : x * x = 1 := (ht.of_isConj hconj).mul_self
  have hle : Subgroup.closure ({t, x} : Set G) ≤ H := by
    rw [Subgroup.closure_le]
    rintro y (rfl | rfl) <;> assumption
  obtain ⟨c, hc⟩ := isConj_iff.mp (isConj_closure_pair_of_odd_orderOf ht.mul_self hx_mul hodd)
  have hc' : c.val * t * c.val⁻¹ = x := congrArg Subtype.val hc
  exact isConj_iff.mpr ⟨⟨c.val, hle c.property⟩, Subtype.ext (by simpa using hc')⟩

private lemma finite_closure_pair_of_commute {H : Type*} [Group H] {u v : H}
    (hu : u * u = 1) (hv : v * v = 1) (hc : Commute u v) :
    Finite (Subgroup.closure ({u, v} : Set H)) := by
  let Q := Subgroup.closure ({u, v} : Set H)
  let u' : Q := ⟨u, Subgroup.subset_closure (by simp)⟩
  let v' : Q := ⟨v, Subgroup.subset_closure (by simp)⟩
  have hu' : u' * u' = 1 := Subtype.ext hu
  have hv' : v' * v' = 1 := Subtype.ext hv
  have hc' : Commute u' v' := Subtype.ext hc.eq
  have huu' : ∀ z : Q, u' * (u' * z) = z := fun z => by rw [← mul_assoc, hu', one_mul]
  have hvv' : ∀ z : Q, v' * (v' * z) = z := fun z => by rw [← mul_assoc, hv', one_mul]
  have hvuv : ∀ z : Q, v' * (u' * z) = u' * (v' * z) := fun z => by
    rw [← mul_assoc, hc'.symm.eq, mul_assoc]
  let f : Bool × Bool → Q := fun (b₁, b₂) => (if b₁ then u' else 1) * (if b₂ then v' else 1)
  refine Finite.of_surjective f fun ⟨y, hy⟩ => ?_
  induction hy using Subgroup.closure_induction with
  | mem z hz =>
    rcases hz with rfl | rfl
    · exact ⟨(true, false), by simp [f, u']⟩
    · exact ⟨(false, true), by simp [f, v']⟩
  | one => exact ⟨(false, false), mul_one 1⟩
  | mul x₁ x₂ _ _ h₁ h₂ =>
    obtain ⟨⟨a₁, a₂⟩, ha⟩ := h₁
    obtain ⟨⟨b₁, b₂⟩, hb⟩ := h₂
    refine ⟨(xor a₁ b₁, xor a₂ b₂), ?_⟩
    have hmul : f (a₁, a₂) * f (b₁, b₂) = ⟨x₁ * x₂, mul_mem ‹_› ‹_›⟩ :=
      Subtype.ext (congrArg Subtype.val (congrArg₂ (· * ·) ha hb))
    rw [← hmul]
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
      simp [f, mul_assoc, hu', hv', huu', hc'.symm.eq, hvuv]
  | inv x₁ hx₁ h₁ =>
    obtain ⟨⟨a₁, a₂⟩, ha⟩ := h₁
    refine ⟨(a₁, a₂), ?_⟩
    have hinv : (f (a₁, a₂))⁻¹ = ⟨x₁⁻¹, inv_mem hx₁⟩ :=
      Subtype.ext (congrArg (·⁻¹) (congrArg Subtype.val ha))
    rw [← hinv]
    cases a₁ <;> cases a₂ <;>
      simp [f, inv_eq_of_mul_eq_one_right hu', inv_eq_of_mul_eq_one_right hv', hc'.symm.eq]

private lemma exists_mem_normal_conj_mem_isPGroup {N : Subgroup G} [N.Normal]
    {Q : Subgroup (G ⧸ N)} (hQ : IsPGroup 2 Q)
    [Finite (Q.comap (QuotientGroup.mk' N))] {t x : G} (ht : orderOf t = 2) (hx : orderOf x = 2)
    (htQ : QuotientGroup.mk' N t ∈ Q) (hxQ : QuotientGroup.mk' N x ∈ Q) :
    ∃ (n : G) (P : Subgroup G), IsPGroup 2 P ∧ n ∈ N ∧ t ∈ P ∧ n * x * n⁻¹ ∈ P := by
  let M := Q.comap (QuotientGroup.mk' N)
  let q : M →* Q := ((QuotientGroup.mk' N).comp M.subtype).codRestrict Q fun m => m.property
  have hq_surj : Function.Surjective q := fun ⟨y, hy⟩ => by
    obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective N y
    exact ⟨⟨m, hy⟩, rfl⟩
  have : Finite Q := Finite.of_surjective q hq_surj
  have hz_t : IsPGroup 2 (Subgroup.zpowers (⟨t, htQ⟩ : M)) := IsPGroup.of_card <| by
    rw [Nat.card_zpowers, ← Subgroup.orderOf_coe ⟨t, htQ⟩, ht, pow_one]
  have hz_x : IsPGroup 2 (Subgroup.zpowers (⟨x, hxQ⟩ : M)) := IsPGroup.of_card <| by
    rw [Nat.card_zpowers, ← Subgroup.orderOf_coe ⟨x, hxQ⟩, hx, pow_one]
  obtain ⟨S, hS⟩ := hz_t.exists_le_sylow
  obtain ⟨T, hT⟩ := hz_x.exists_le_sylow
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hS_top : (S.mapSurjective hq_surj : Sylow 2 Q) = (⊤ : Subgroup Q) :=
    ((S.mapSurjective hq_surj).maximal_isPGroup.eq_of_ge (hQ.to_subgroup ⊤) le_top).symm
  obtain ⟨m, hm⟩ := MulAction.exists_smul_eq M T S
  have hqm_mem : q m ∈ ((S.mapSurjective hq_surj : Sylow 2 Q) : Subgroup Q) := by
    rw [hS_top]; exact Subgroup.mem_top _
  rw [Sylow.coe_mapSurjective, Subgroup.mem_map] at hqm_mem
  obtain ⟨s, hs, hqs⟩ := hqm_mem
  have hn_mem : ((s⁻¹ * m : M) : G) ∈ N := by
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply N]
    have hq1 : q (s⁻¹ * m) = 1 := by rw [map_mul, map_inv, hqs, inv_mul_cancel]
    exact congrArg Subtype.val hq1
  have h_in_S : (s⁻¹ * m) * ⟨x, hxQ⟩ * (s⁻¹ * m)⁻¹ ∈ S := by
    have hxS : m * ⟨x, hxQ⟩ * m⁻¹ ∈ S := by
      have hx_smul : m * ⟨x, hxQ⟩ * m⁻¹ ∈ (↑(m • T) : Set M) := by
        rw [Sylow.coe_smul]
        exact ⟨⟨x, hxQ⟩, hT (Subgroup.mem_zpowers _), rfl⟩
      exact hm ▸ hx_smul
    have hs1 : s⁻¹ * (m * ⟨x, hxQ⟩ * m⁻¹) * s ∈ S :=
      S.mul_mem (S.mul_mem (S.inv_mem hs) hxS) hs
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using hs1
  exact ⟨((s⁻¹ * m : M) : G), (S : Subgroup M).map M.subtype, S.isPGroup.map M.subtype, hn_mem,
    ⟨⟨t, htQ⟩, hS (Subgroup.mem_zpowers _), rfl⟩, ⟨_, h_in_S, by simp⟩⟩

private lemma exists_mem_normal_conj_eq_of_commute_mk_aux {N : Subgroup G} [N.Normal]
    {t : G} (ht : IsIsolatedInvolution t) {g : G}
    (hc : Commute (QuotientGroup.mk' N (g * t * g⁻¹)) (QuotientGroup.mk' N t))
    (hfinM :
      Finite ((Subgroup.closure ({QuotientGroup.mk' N (g * t * g⁻¹),
        QuotientGroup.mk' N t} : Set (G ⧸ N))).comap (QuotientGroup.mk' N))) :
    ∃ n ∈ N, g * t * g⁻¹ = n * t * n⁻¹ := by
  let x := g * t * g⁻¹
  have hx_mul : x * x = 1 := (ht.conj g).mul_self
  have hQ : IsPGroup 2 (Subgroup.closure ({QuotientGroup.mk' N x, QuotientGroup.mk' N t} :
      Set (G ⧸ N))) := isPGroup_two_closure_pair
    (by rw [← map_mul, hx_mul, map_one]) (by rw [← map_mul, ht.mul_self, map_one]) hc
  obtain ⟨n, P, hP, hnN, htP, hnxP⟩ := exists_mem_normal_conj_mem_isPGroup hQ ht.orderOf_eq_two
    (ht.conj g).orderOf_eq_two (Subgroup.subset_closure (by simp))
    (Subgroup.subset_closure (Or.inl rfl))
  have htwP : t * (n * x * n⁻¹) ∈ P := P.mul_mem htP hnxP
  have hfin : IsOfFinOrder (t * (n * x * n⁻¹)) :=
    (Subgroup.subtype P).isOfFinOrder (hP.isOfFinOrder two_ne_zero ⟨t * (n * x * n⁻¹), htwP⟩)
  have hodd : Odd (orderOf (t * (n * x * n⁻¹))) :=
    ht.odd_orderOf_mul (isConj_iff.mpr ⟨n * g, by simp [x, mul_assoc]⟩) hfin
  obtain ⟨k, hk⟩ := isPGroup_iff_orderOf_dvd_pow.mp hP ⟨t * (n * x * n⁻¹), htwP⟩
  rw [← Subgroup.orderOf_coe ⟨t * (n * x * n⁻¹), htwP⟩] at hk
  have htw1 : t * (n * x * n⁻¹) = 1 := orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes ((Nat.coprime_two_right.mpr hodd).pow_right k) dvd_rfl hk)
  have heq : n * x * n⁻¹ = t := by
    calc n * x * n⁻¹ = (t * t) * (n * x * n⁻¹) := by rw [ht.mul_self, one_mul]
      _ = t * (t * (n * x * n⁻¹)) := by rw [mul_assoc]
      _ = t := by rw [htw1, mul_one]
  refine ⟨n⁻¹, N.inv_mem hnN, ?_⟩
  calc x = n⁻¹ * (n * x * n⁻¹) * n := by simp [mul_assoc]
    _ = n⁻¹ * t * (n⁻¹)⁻¹ := by rw [heq, inv_inv]

/-- **Quotient descent**: in a finite group, the image of an isolated involution `t` in a
quotient `G ⧸ N` with `t ∉ N` is an isolated involution. -/
theorem quotient [Finite G] {N : Subgroup G} [N.Normal] {t : G} (ht : IsIsolatedInvolution t)
    (htN : t ∉ N) : IsIsolatedInvolution (QuotientGroup.mk' N t) where
  orderOf_eq_two := by
    rw [orderOf_eq_two_iff]
    refine ⟨?_, ?_⟩
    · rwa [ne_eq, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    · rw [← map_mul, ht.mul_self, map_one]
  eq_of_commute_conj qbar hqbar := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N qbar
    have hc : Commute (QuotientGroup.mk' N (g * t * g⁻¹)) (QuotientGroup.mk' N t) := by
      simpa only [map_mul, map_inv] using hqbar
    obtain ⟨n, hn, heq⟩ := ht.exists_mem_normal_conj_eq_of_commute_mk_aux hc inferInstance
    rw [← map_inv, ← map_mul, ← map_mul, heq, map_mul, map_mul, map_inv]
    have hn1 : QuotientGroup.mk' N n = 1 := by
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact hn
    rw [hn1, one_mul, inv_one, mul_one]

/-- **Quotient descent across an odd normal subgroup**: if `N` is normal of odd order and `t` is an
isolated involution in `G`, then the image of `t` in `G ⧸ N` is isolated without finiteness
assumptions on `G`. -/
theorem quotient_of_odd {N : Subgroup G} [N.Normal] (hodd : Odd (Nat.card N)) {t : G}
    (ht : IsIsolatedInvolution t) : IsIsolatedInvolution (QuotientGroup.mk' N t) where
  orderOf_eq_two := by
    rw [orderOf_eq_two_iff]
    refine ⟨fun h1 => ?_, by rw [← map_mul, ht.mul_self, map_one]⟩
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
    have hdvd : orderOf (⟨t, h1⟩ : N) ∣ Nat.card N := orderOf_dvd_natCard _
    rw [← Subgroup.orderOf_coe ⟨t, h1⟩, ht.orderOf_eq_two] at hdvd
    exact Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hdvd) hodd
  eq_of_commute_conj qbar hqbar := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N qbar
    have hc : Commute (QuotientGroup.mk' N (g * t * g⁻¹)) (QuotientGroup.mk' N t) := by
      simpa only [map_mul, map_inv] using hqbar
    let x := g * t * g⁻¹
    let Q := Subgroup.closure ({QuotientGroup.mk' N x, QuotientGroup.mk' N t} : Set (G ⧸ N))
    have hQ_fin : Finite Q := finite_closure_pair_of_commute
      (by rw [← map_mul, (ht.conj g).mul_self, map_one])
      (by rw [← map_mul, ht.mul_self, map_one]) hc
    have hN_fin : Finite N := Nat.finite_of_card_ne_zero hodd.pos.ne'
    let M := Q.comap (QuotientGroup.mk' N)
    let q : M →* Q := ((QuotientGroup.mk' N).comp M.subtype).codRestrict Q fun m => m.property
    have hq_surj : Function.Surjective q := fun ⟨y, hy⟩ => by
      obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective N y
      exact ⟨⟨m, hy⟩, rfl⟩
    have hfin_fiber : ∀ y : Q, Finite {m : M // q m = y} := fun y => by
      obtain ⟨m₀, hm₀⟩ := hq_surj y
      refine Finite.of_injective
        (fun m : {m : M // q m = y} => (⟨(m₀⁻¹ * m.val : M), ?_⟩ : N)) fun a b hab => ?_
      · rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply N]
        have hq1 : q (m₀⁻¹ * m.val) = 1 := by
          rw [map_mul, map_inv, m.property, hm₀, inv_mul_cancel]
        exact congrArg Subtype.val hq1
      · have hval : ((m₀⁻¹ * a.val : M) : G) = ((m₀⁻¹ * b.val : M) : G) :=
          congrArg (fun z : N => z.val) hab
        exact Subtype.ext (mul_left_cancel (a := m₀⁻¹) (Subtype.ext hval))
    have hfinM : Finite M := Finite.of_equiv _ (Equiv.sigmaFiberEquiv q)
    obtain ⟨n, hn, heq⟩ := ht.exists_mem_normal_conj_eq_of_commute_mk_aux hc hfinM
    rw [← map_inv, ← map_mul, ← map_mul, heq, map_mul, map_mul, map_inv]
    have hn1 : QuotientGroup.mk' N n = 1 := by
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact hn
    rw [hn1, one_mul, inv_one, mul_one]

/-- **Centralizer lifting**: in a finite group, the centralizer of the image of an isolated
involution `t` in `G ⧸ N` is the image of `Subgroup.centralizer {t}`. -/
theorem centralizer_quotient_eq_map [Finite G] {N : Subgroup G} [N.Normal] {t : G}
    (ht : IsIsolatedInvolution t) :
    Subgroup.centralizer {QuotientGroup.mk' N t} =
      (Subgroup.centralizer {t}).map (QuotientGroup.mk' N) := by
  refine le_antisymm ?_ ?_
  · intro qbar hqbar
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N qbar
    have hcomm : Commute (QuotientGroup.mk' N g) (QuotientGroup.mk' N t) :=
      Subgroup.mem_centralizer_singleton_iff.mp hqbar
    have heq_bar : QuotientGroup.mk' N (g * t * g⁻¹) = QuotientGroup.mk' N t := by
      rw [map_mul, map_mul, map_inv, hcomm.eq, mul_inv_cancel_right]
    have hc : Commute (QuotientGroup.mk' N (g * t * g⁻¹)) (QuotientGroup.mk' N t) := by
      rw [heq_bar]
    obtain ⟨n, hn, heq⟩ := ht.exists_mem_normal_conj_eq_of_commute_mk_aux hc inferInstance
    have hn1 : QuotientGroup.mk' N n = 1 := by
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact hn
    refine ⟨n⁻¹ * g, Subgroup.mem_centralizer_singleton_iff.mpr ?_, ?_⟩
    · have hconj : (n⁻¹ * g) * t * (n⁻¹ * g)⁻¹ = t := by
        calc
          (n⁻¹ * g) * t * (n⁻¹ * g)⁻¹ = n⁻¹ * (g * t * g⁻¹) * n := by
            simp only [mul_inv_rev, inv_inv, mul_assoc]
          _ = n⁻¹ * (n * t * n⁻¹) * n := by rw [heq]
          _ = t := by simp [mul_assoc]
      calc
        n⁻¹ * g * t = ((n⁻¹ * g) * t * (n⁻¹ * g)⁻¹) * (n⁻¹ * g) := by simp [mul_assoc]
        _ = t * (n⁻¹ * g) := by rw [hconj]
    · simp only [map_mul, map_inv, hn1, inv_one, one_mul]
  · rw [Subgroup.map_le_iff_le_comap]
    intro g hg
    rw [Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff]
    exact (Subgroup.mem_centralizer_singleton_iff.mp hg).map (QuotientGroup.mk' N)

end IsIsolatedInvolution

/-- **Lifting through an odd normal subgroup**: if `N` is normal of odd order and the image of an
involution `t` in `G ⧸ N` is isolated, then `t` is isolated in `G`. -/
theorem isIsolatedInvolution_of_quotient_of_odd {N : Subgroup G} [N.Normal]
    (hodd : Odd (Nat.card N)) {t : G} (ht2 : orderOf t = 2)
    (hq : IsIsolatedInvolution (QuotientGroup.mk' N t)) : IsIsolatedInvolution t where
  orderOf_eq_two := ht2
  eq_of_commute_conj g hc := by
    have ht_mul : t * t = 1 := (orderOf_eq_two_iff.mp ht2).right
    have hgt_mul : (g * t * g⁻¹) * (g * t * g⁻¹) = 1 := by
      calc
        (g * t * g⁻¹) * (g * t * g⁻¹) = g * (t * t) * g⁻¹ := by
          simp only [mul_assoc, inv_mul_cancel_left]
        _ = 1 := by rw [ht_mul, mul_one, mul_inv_cancel]
    have hc_bar : Commute (QuotientGroup.mk' N g * QuotientGroup.mk' N t *
        (QuotientGroup.mk' N g)⁻¹) (QuotientGroup.mk' N t) := by
      simpa only [map_mul, map_inv] using hc.map (QuotientGroup.mk' N)
    have hbar : QuotientGroup.mk' N (g * t * g⁻¹) = QuotientGroup.mk' N t := by
      simpa only [map_mul, map_inv] using hq.eq_of_commute_conj (QuotientGroup.mk' N g) hc_bar
    have hmem : (g * t * g⁻¹) * t⁻¹ ∈ N := by
      rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply N, map_mul, map_inv, hbar,
        mul_inv_cancel]
    have hsq : ((g * t * g⁻¹) * t⁻¹) ^ 2 = 1 := by
      have hcomm : Commute (g * t * g⁻¹) t⁻¹ := by
        simpa [inv_eq_self_of_orderOf_eq_two ht2] using hc
      rw [hcomm.mul_pow, inv_pow, sq, sq, ht_mul, hgt_mul, inv_one, one_mul]
    have hdvd2 : orderOf (⟨(g * t * g⁻¹) * t⁻¹, hmem⟩ : N) ∣ 2 :=
      orderOf_dvd_of_pow_eq_one (Subtype.ext hsq)
    have hdvdN : orderOf (⟨(g * t * g⁻¹) * t⁻¹, hmem⟩ : N) ∣ Nat.card N :=
      orderOf_dvd_natCard _
    have hord1 : orderOf (⟨(g * t * g⁻¹) * t⁻¹, hmem⟩ : N) = 1 :=
      Nat.eq_one_of_dvd_coprimes (Nat.coprime_two_left.mpr hodd) hdvd2 hdvdN
    have heq1 : (g * t * g⁻¹) * t⁻¹ = 1 :=
      congrArg Subtype.val (orderOf_eq_one_iff.mp hord1)
    exact mul_inv_eq_one.mp heq1

/-- An involution `t` is isolated if and only if its image in `G ⧸ N` is isolated, for any normal
subgroup `N` of odd order. -/
theorem isIsolatedInvolution_quotient_iff_of_odd {N : Subgroup G} [N.Normal]
    (hodd : Odd (Nat.card N)) {t : G} (ht2 : orderOf t = 2) :
    IsIsolatedInvolution (QuotientGroup.mk' N t) ↔ IsIsolatedInvolution t :=
  ⟨isIsolatedInvolution_of_quotient_of_odd hodd ht2, fun ht => ht.quotient_of_odd hodd⟩

namespace IsIsolatedInvolution

/-- **Product conjugacy**: in a torsion group, if `t` is an isolated involution and
`a, b ∈ Subgroup.centralizer {t}` are conjugate in `G`, then `t * a` and `t * b` are conjugate in
`G`. -/
theorem isConj_mul_of_mem_centralizer (hG : IsMulTorsion G) {t a b : G}
    (ht : IsIsolatedInvolution t) (ha : a ∈ Subgroup.centralizer {t})
    (hb : b ∈ Subgroup.centralizer {t}) (hab : IsConj a b) : IsConj (t * a) (t * b) := by
  obtain ⟨g, hga⟩ := isConj_iff.mp hab
  have ht_comm_a : a * t = t * a := Subgroup.mem_centralizer_singleton_iff.mp ha
  have ht_comm_b : b * t = t * b := Subgroup.mem_centralizer_singleton_iff.mp hb
  have htH : t ∈ Subgroup.centralizer {b} :=
    Subgroup.mem_centralizer_singleton_iff.mpr ht_comm_b.symm
  have hgtH : g * t * g⁻¹ ∈ Subgroup.centralizer {b} := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    calc
      (g * t * g⁻¹) * b = (g * t * g⁻¹) * (g * a * g⁻¹) := by rw [hga]
      _ = g * (t * a) * g⁻¹ := by simp [mul_assoc]
      _ = g * (a * t) * g⁻¹ := by rw [ht_comm_a]
      _ = b * (g * t * g⁻¹) := by rw [← hga]; simp [mul_assoc]
  have hconjH := ht.isConj_subgroup_of_mem htH hgtH (isConj_iff.mpr ⟨g, rfl⟩)
    (hG (t * (g * t * g⁻¹)))
  obtain ⟨c, hc⟩ := isConj_iff.mp hconjH
  have hc_conj_gt : (c⁻¹ : Subgroup.centralizer {b}).val * (g * t * g⁻¹) *
      ((c⁻¹ : Subgroup.centralizer {b}).val)⁻¹ = t := by
    have hc' : c.val * t * c.val⁻¹ = g * t * g⁻¹ := congrArg Subtype.val hc
    calc
      (c⁻¹ : Subgroup.centralizer {b}).val * (g * t * g⁻¹) *
          ((c⁻¹ : Subgroup.centralizer {b}).val)⁻¹
          = c.val⁻¹ * (c.val * t * c.val⁻¹) * c.val := by simp [hc']
      _ = t := by simp [mul_assoc]
  have hc_conj_b : (c⁻¹ : Subgroup.centralizer {b}).val * b *
      ((c⁻¹ : Subgroup.centralizer {b}).val)⁻¹ = b := by
    have hcomm := Subgroup.mem_centralizer_singleton_iff.mp (c⁻¹).property
    rw [hcomm, mul_inv_cancel_right]
  refine isConj_iff.mpr ⟨(c⁻¹ : Subgroup.centralizer {b}).val * g, ?_⟩
  calc
    ((c⁻¹ : Subgroup.centralizer {b}).val * g) * (t * a) *
        ((c⁻¹ : Subgroup.centralizer {b}).val * g)⁻¹
        = ((c⁻¹ : Subgroup.centralizer {b}).val * (g * t * g⁻¹) *
            ((c⁻¹ : Subgroup.centralizer {b}).val)⁻¹) *
          ((c⁻¹ : Subgroup.centralizer {b}).val * (g * a * g⁻¹) *
            ((c⁻¹ : Subgroup.centralizer {b}).val)⁻¹) := by
      simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    _ = t * b := by rw [hc_conj_gt, hga, hc_conj_b]

end IsIsolatedInvolution

end TransportDescent

end TauCeti
