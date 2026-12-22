/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.Nilpotent
import TauCeti.GroupTheory.PGroup.Basic
import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic

/-!
# Finite `p`-groups whose abelian subgroups are cyclic

Let `p` be a prime and `P` a finite `p`-group. Every abelian subgroup of `P` is cyclic if and only
if `P` is cyclic or `p = 2` and `P` is a generalized quaternion group, that is, isomorphic to
`QuaternionGroup (2 ^ k)` of order `2 ^ (k + 2)` for some `k ≥ 1`. In the cohomology of finite
groups these are the `p`-groups with periodic cohomology, and the possible Sylow subgroups of a
finite group with periodic cohomology.

The dihedral group of order eight and `ℤ/p × ℤ/p` contain the noncyclic abelian group `ℤ/p × ℤ/p`,
so they are excluded.

## Main results

* `IsPGroup.exists_mem_center_forall_pow_eq_one_mem_zpowers`: if `P` is nontrivial and its abelian
  subgroups are cyclic, a central element `z` of order `p` generates the only subgroup of order `p`.
* `TauCeti.conj_eq_inv_of_pow_mem_zpowers`: let `s` normalize, but not centralize, a cyclic
  `p`-group `⟨r⟩` that contains `s ^ p` and all solutions of `x ^ p = 1`. Then `p = 2`, and `r`
  and `s` satisfy the relations of a generalized quaternion group.
* `IsPGroup.isCyclic_or_nonempty_mulEquiv_quaternionGroup`: the classification.
* `IsPGroup.forall_isCyclic_subgroup_iff_isCyclic`: the criterion for odd `p`.
* `IsPGroup.forall_isCyclic_subgroup_iff`: the criterion for `p = 2`.

## Implementation notes

The proof does not use induction on the order of `P`. A maximal abelian normal subgroup `⟨r⟩` is its
own centralizer. If it is not `P`, the relations above hold for `r` and every `s ∉ ⟨r⟩` with
`s ^ p ∈ ⟨r⟩`. So `p = 2` and `s` inverts `r`. Since `-1` is not a square modulo `4`, no element has
order four modulo `⟨r⟩`, hence all elements outside `⟨r⟩` invert `r` and `⟨r⟩` has index two.

## References

* C. Löh, *Group Cohomology*, lecture notes, 2019, Corollaries 1.6.18 and 1.6.19, Outlook 1.6.20.
* K. S. Brown, *Cohomology of Groups*, Springer GTM 87 (1982), Chapter IV, §4.
-/

public section

namespace TauCeti

open Subgroup

variable {G : Type*} [Group G] {p : ℕ}

/-! ### Powers in a cyclic-by-cyclic group -/

/-- If `s * r * s⁻¹ = r ^ k`, then
`(r ^ i * s) ^ n = r ^ (i * (1 + k + ⋯ + k ^ (n - 1))) * s ^ n`. -/
theorem zpow_mul_pow_of_conj_eq_zpow {r s : G} {k : ℤ} (h : s * r * s⁻¹ = r ^ k) (i : ℤ) (n : ℕ) :
    (r ^ i * s) ^ n = r ^ (i * ∑ j ∈ Finset.range n, k ^ j) * s ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs (e : ℤ) : s * r ^ e = r ^ (k * e) * s := by
      rw [zpow_mul, ← h, conj_zpow, inv_mul_cancel_right]
    calc (r ^ i * s) ^ (n + 1)
        = r ^ i * (s * r ^ (i * ∑ j ∈ Finset.range n, k ^ j)) * s ^ n := by
          rw [pow_succ', ih]
          simp only [mul_assoc]
      _ = r ^ (i + k * (i * ∑ j ∈ Finset.range n, k ^ j)) * s ^ (n + 1) := by
          rw [hs, zpow_add, pow_succ']
          simp only [mul_assoc]
      _ = r ^ (i * ∑ j ∈ Finset.range (n + 1), k ^ j) * s ^ (n + 1) := by
          rw [geom_sum_succ, mul_add, mul_one, add_comm i, mul_left_comm k i]

/-! ### The arithmetic of an automorphism of order `p` of a cyclic `p`-group -/

/-- If `p` divides `S` exactly once and divides `l`, then `i * S + l = 0` has a solution modulo
every power of `p`. -/
private theorem exists_pow_dvd_mul_add {q S l : ℤ} (hq : Prime q) (hS : q ∣ S) (hS2 : ¬ q ^ 2 ∣ S)
    (hl : q ∣ l) (m : ℕ) : ∃ i, q ^ m ∣ i * S + l := by
  obtain ⟨u, rfl⟩ := hS
  obtain ⟨v, rfl⟩ := hl
  have hu : ¬ q ∣ u := fun ⟨w, hw⟩ ↦ hS2 ⟨w, by rw [hw]; ring⟩
  obtain ⟨a, b, hab⟩ : IsCoprime (q ^ m) u := (hq.coprime_iff_not_dvd.mpr hu).pow_left
  exact ⟨-(b * v), a * q * v, by linear_combination (-(q * v)) * hab⟩

/-- The case `p = 2` of the next lemma, where `k ≡ -1` modulo `4`. -/
private theorem two_pow_dvd_of_forall_not_dvd {n : ℕ} {k l : ℤ}
    (hk : (2 : ℤ) ^ (n + 1) ∣ (k + 1) * (k - 1)) (hlk : (2 : ℤ) ^ (n + 1) ∣ l * (k - 1))
    (hno : ∀ i : ℤ, ¬ (2 : ℤ) ^ (n + 1) ∣ i * (k + 1) + l) (h4 : (2 : ℤ) ^ 2 ∣ k + 1) :
    (2 : ℤ) ^ (n + 1) ∣ k + 1 ∧ (2 : ℤ) ^ (n + 1) ∣ l - 2 ^ n := by
  obtain ⟨c, hc⟩ := h4
  -- `k - 1` is twice an odd number.
  have key : ∀ x : ℤ, (2 : ℤ) ^ (n + 1) ∣ x * (k - 1) → (2 : ℤ) ^ n ∣ x := by
    rintro x ⟨d, hd⟩
    have hcop : IsCoprime ((2 : ℤ) ^ n) (2 * c - 1) := IsCoprime.pow_left ⟨c, -1, by ring⟩
    refine hcop.dvd_of_dvd_mul_right ⟨d, ?_⟩
    have hk1 : k - 1 = 2 * (2 * c - 1) := by linear_combination hc
    rw [hk1, pow_succ] at hd
    refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
    linear_combination hd
  obtain ⟨e, he⟩ := key _ hk
  obtain ⟨f, hf⟩ := key _ hlk
  obtain ⟨u, hu | hu⟩ := Int.even_or_odd' f
  · exact (hno 0 ⟨u, by rw [hf, hu, pow_succ]; ring⟩).elim
  obtain ⟨v, hv | hv⟩ := Int.even_or_odd' e
  · exact ⟨⟨v, by rw [he, hv, pow_succ]; ring⟩, ⟨u, by rw [hf, hu, pow_succ]; ring⟩⟩
  · exact (hno 1 ⟨u + v + 1, by rw [he, hv, hf, hu, pow_succ]; ring⟩).elim

/-- Let `k ≢ 1` with `k ^ p ≡ 1` and `l * k ≡ l` modulo `p ^ m`. If `i * (1 + k + ⋯ + k ^ (p - 1))`
is never `-l` modulo `p ^ m`, then `p = 2`, `k ≡ -1` and `l ≡ 2 ^ (m - 1)`. -/
private theorem eq_two_and_dvd_of_forall_not_dvd [Fact p.Prime] {m : ℕ} {k l : ℤ}
    (hkp : (p : ℤ) ^ m ∣ k ^ p - 1) (hlk : (p : ℤ) ^ m ∣ l * (k - 1)) (hk : ¬ (p : ℤ) ^ m ∣ k - 1)
    (hno : ∀ i : ℤ, ¬ (p : ℤ) ^ m ∣ i * ∑ j ∈ Finset.range p, k ^ j + l) :
    p = 2 ∧ (p : ℤ) ^ m ∣ k + 1 ∧ ∃ n, m = n + 1 ∧ (p : ℤ) ^ m ∣ l - 2 ^ n := by
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := Nat.exists_eq_succ_of_ne_zero (by
    rintro rfl
    exact hk (by rw [pow_zero]; exact one_dvd _))
  have hpl : (p : ℤ) ∣ l := by
    by_contra h
    exact hk ((hp.coprime_iff_not_dvd.mpr h).pow_left.dvd_of_dvd_mul_left hlk)
  have hpk : (p : ℤ) ∣ k - 1 := by
    have h := (CharP.intCast_eq_zero_iff (ZMod p) p _).mpr
      ((dvd_pow_self (p : ℤ) n.succ_ne_zero).trans hkp)
    rw [← CharP.intCast_eq_zero_iff (ZMod p) p]
    simpa only [Int.cast_sub, Int.cast_pow, Int.cast_one, ZMod.pow_card] using h
  have hpS : (p : ℤ) ∣ ∑ j ∈ Finset.range p, k ^ j := by
    simpa only [geom_sum₂_with_one] using dvd_geom_sum₂_self (y := 1) hpk
  have hpS2 : (p : ℤ) ^ 2 ∣ ∑ j ∈ Finset.range p, k ^ j := by
    by_contra h
    obtain ⟨i, hi⟩ := exists_pow_dvd_mul_add hp hpS h hpl (n + 1)
    exact hno i hi
  rcases (Fact.out : p.Prime).eq_two_or_odd' with rfl | hodd
  · simp only [geom_sum_two, Nat.cast_ofNat] at hkp hlk hno hpS2
    have hk2 : (2 : ℤ) ^ (n + 1) ∣ (k + 1) * (k - 1) := by
      convert hkp using 1
      ring
    obtain ⟨h1, h2⟩ := two_pow_dvd_of_forall_not_dvd hk2 hlk hno hpS2
    exact ⟨rfl, by simpa only [Nat.cast_ofNat] using h1, n, rfl,
      by simpa only [Nat.cast_ofNat] using h2⟩
  · -- For odd `p` the sum `1 + k + ⋯ + k ^ (p - 1)` is divisible by `p` exactly once.
    have hpk' : ¬ (p : ℤ) ∣ k := fun h ↦ hp.not_dvd_one (by
      have := dvd_sub h hpk
      rwa [sub_sub_cancel] at this)
    have h := emultiplicity_geom_sum₂_eq_one (y := 1) hp hodd hpk hpk'
    simp only [geom_sum₂_with_one] at h
    refine absurd hpS2 (emultiplicity_lt_iff_not_dvd.mp ?_)
    rw [h]
    exact_mod_cast Nat.one_lt_two

/-! ### The relations of a generalized quaternion group -/

/-- **Recognizing the quaternion relations.** Let `⟨r⟩` be a cyclic group of order `p ^ m`, `p`
prime, that contains every solution of `x ^ p = 1`. If `s` normalizes `⟨r⟩`, does not commute with
`r`, and satisfies `s ^ p ∈ ⟨r⟩`, then `p = 2`, `s` inverts `r`, and `s ^ 2` is the element of order
two of `⟨r⟩`. -/
theorem conj_eq_inv_of_pow_mem_zpowers [Fact p.Prime] {m : ℕ} {r s : G} (hr : orderOf r = p ^ m)
    (hsp : s ^ p ∈ zpowers r) (hconj : s * r * s⁻¹ ∈ zpowers r) (hsr : ¬ Commute s r)
    (htorsion : ∀ x : G, x ^ p = 1 → x ∈ zpowers r) :
    p = 2 ∧ s * r * s⁻¹ = r⁻¹ ∧ ∃ n, orderOf r = 2 * n ∧ s ^ 2 = r ^ n := by
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hconj
  obtain ⟨l, hl⟩ := mem_zpowers_iff.mp hsp
  have hone (a : ℤ) : r ^ a = 1 ↔ (p : ℤ) ^ m ∣ a := by
    rw [← orderOf_dvd_iff_zpow_eq_one, hr, Nat.cast_pow]
  have heq (a b : ℤ) : r ^ a = r ^ b ↔ (p : ℤ) ^ m ∣ a - b := by
    rw [← hone, zpow_sub, mul_inv_eq_one]
  have hk1 : ¬ (p : ℤ) ^ m ∣ k - 1 := fun h ↦ hsr (mul_inv_eq_iff_eq_mul.mp
    (hk.symm.trans (by rw [(heq k 1).mpr h, zpow_one])))
  -- No element `r ^ i * s` is killed by `p`, since it lies outside `⟨r⟩`.
  have hno (i : ℤ) : ¬ (p : ℤ) ^ m ∣ i * ∑ j ∈ Finset.range p, k ^ j + l := fun hi ↦ by
    have h1 : (r ^ i * s) ^ p = 1 := by
      rw [zpow_mul_pow_of_conj_eq_zpow hk.symm, ← hl, ← zpow_add]
      exact (hone _).mpr hi
    obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp
      ((mul_mem_cancel_left (zpow_mem (mem_zpowers r) i)).mp (htorsion _ h1))
    exact hsr ((Commute.refl r).zpow_left j)
  -- `s ^ p` commutes with `r`: compare the `p`-th powers of `s` and of `r * s * r⁻¹`.
  have hkp : (p : ℤ) ^ m ∣ k ^ p - 1 := by
    have h1 : r ^ (1 - k) * s = r * s * r⁻¹ := by
      rw [zpow_sub, zpow_one, hk]
      group
    have h2 := zpow_mul_pow_of_conj_eq_zpow hk.symm (1 - k) p
    rw [h1, conj_pow, ← hl, ((Commute.refl r).zpow_right l).eq, mul_inv_cancel_right] at h2
    have h3 := (hone _).mp (right_eq_mul.mp h2)
    rw [← geom_sum_mul k p, ← dvd_neg]
    convert h3 using 1
    ring
  have hlk : (p : ℤ) ^ m ∣ l * (k - 1) := by
    have h1 : r ^ (k * l) = r ^ l := by
      rw [zpow_mul, hk, conj_zpow, hl, ← pow_succ', pow_succ, mul_inv_cancel_right]
    convert (heq _ _).mp h1 using 1
    ring
  obtain ⟨rfl, h1, n, rfl, h2⟩ := eq_two_and_dvd_of_forall_not_dvd hkp hlk hk1 hno
  refine ⟨rfl, ?_, 2 ^ n, by rw [hr, pow_succ'], ?_⟩
  · rw [← hk, ← zpow_neg_one]
    exact (heq _ _).mpr (by rwa [sub_neg_eq_add])
  · rw [← hl, ← zpow_natCast r]
    refine (heq _ _).mpr ?_
    push_cast at h2 ⊢
    exact h2

/-- No square inverts an element of order `2 ^ (m + 2)`: `-1` is not a square modulo `4`. -/
private theorem sq_conj_ne_inv {m : ℕ} {r t : G} (hr : orderOf r = 2 ^ (m + 2))
    (ht : t * r * t⁻¹ ∈ zpowers r) : t ^ 2 * r * (t ^ 2)⁻¹ ≠ r⁻¹ := fun h ↦ by
  obtain ⟨e, he⟩ := mem_zpowers_iff.mp ht
  have h1 : r ^ (e * e) = r ^ (-1 : ℤ) := by
    rw [zpow_mul, he, conj_zpow, he, zpow_neg_one, ← h]
    simp only [sq, mul_inv_rev, mul_assoc]
  rw [zpow_eq_zpow_iff_modEq, hr, Int.modEq_iff_dvd] at h1
  obtain ⟨d, hd⟩ : (4 : ℤ) ∣ -1 - e * e :=
    dvd_trans ⟨2 ^ m, by rw [pow_add]; push_cast; ring⟩ h1
  obtain ⟨c, rfl | rfl⟩ := Int.even_or_odd' e
  · exact absurd (show (4 : ℤ) ∣ -1 from ⟨d + c * c, by linear_combination hd⟩) (by decide)
  · exact absurd (show (4 : ℤ) ∣ -2 from ⟨d + c * c + c, by linear_combination hd⟩) (by decide)

/-! ### The classification -/

variable {P : Type*} [Group P]

/-- In a `p`-group, some power of an element outside a subgroup `A` lies outside `A` and has its
`p`-th power in `A`. -/
private theorem exists_pow_pow_notMem (hP : IsPGroup p P) {A : Subgroup P} {x : P} (hx : x ∉ A) :
    ∃ j, x ^ p ^ j ∉ A ∧ (x ^ p ^ j) ^ p ∈ A := by
  classical
  have H : ∃ n, x ^ p ^ n ∈ A := (hP x).imp fun n hn ↦ by
    rw [hn]
    exact one_mem A
  obtain ⟨j, hj⟩ : ∃ j, Nat.find H = j + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 ↦ hx (by
    have h1 := Nat.find_spec H
    rwa [h0, pow_zero, pow_one] at h1)
  refine ⟨j, Nat.find_min H (by omega), ?_⟩
  rw [← pow_mul, ← pow_succ, ← hj]
  exact Nat.find_spec H

/-- A `p`-group with a proper normal cyclic subgroup `⟨r⟩` that is its own centralizer and contains
every solution of `x ^ p = 1` is a generalized quaternion `2`-group. -/
private theorem nonempty_mulEquiv_quaternionGroup [Fact p.Prime] (hP : IsPGroup p P) {r : P}
    (hN : (zpowers r).Normal) (hC : ∀ x, Commute x r → x ∈ zpowers r)
    (htorsion : ∀ x : P, x ^ p = 1 → x ∈ zpowers r) (htop : zpowers r ≠ ⊤) :
    p = 2 ∧ ∃ k, 1 ≤ k ∧ Nonempty (P ≃* QuaternionGroup (2 ^ k)) := by
  obtain ⟨m, hm⟩ := IsPGroup.iff_orderOf.mp hP r
  have key (s : P) (hs : s ∉ zpowers r) (hsp : s ^ p ∈ zpowers r) :=
    conj_eq_inv_of_pow_mem_zpowers hm hsp (hN.conj_mem r (mem_zpowers r) s) (mt (hC s) hs) htorsion
  obtain ⟨x₀, hx₀⟩ : ∃ x, x ∉ zpowers r := by
    by_contra! H
    exact htop ((eq_top_iff' _).mpr H)
  obtain ⟨s, hs, hsp⟩ : ∃ s, s ∉ zpowers r ∧ s ^ p ∈ zpowers r :=
    (exists_pow_pow_notMem hP hx₀).elim fun j hj ↦ ⟨_, hj⟩
  obtain ⟨rfl, hinv, n, hn, hsq⟩ := key s hs hsp
  -- The order of `r` is at least four, since `s` inverts `r` and does not commute with it.
  obtain ⟨k, rfl, hk⟩ : ∃ k, n = 2 ^ (k + 1) ∧ orderOf r = 2 ^ (k + 2) := by
    rcases m with _ | _ | k
    · rw [hm, pow_zero] at hn
      omega
    · have h2 : r * r = 1 := by
        rw [← sq, ← orderOf_dvd_iff_pow_eq_one, hm, zero_add, pow_one]
      exact (hs (hC s (mul_inv_eq_iff_eq_mul.mp
        (hinv.trans (inv_eq_of_mul_eq_one_left h2))))).elim
    · refine ⟨k, Nat.eq_of_mul_eq_mul_left zero_lt_two ?_, hm⟩
      rw [← hn, hm, pow_succ' 2 (k + 1)]
  -- There is no element of order four modulo `⟨r⟩`.
  have hsqmem (x : P) (hx : x ∉ zpowers r) : x ^ 2 ∈ zpowers r := by
    obtain ⟨j, hj, hj'⟩ := exists_pow_pow_notMem hP hx
    rcases j with _ | i
    · rwa [pow_zero, pow_one] at hj'
    · refine (sq_conj_ne_inv hk (hN.conj_mem r (mem_zpowers r) (x ^ 2 ^ i)) ?_).elim
      rw [← pow_mul, ← pow_succ]
      exact (key _ hj hj').2.1
  have hgen : closure ({r, s} : Set P) = ⊤ := (eq_top_iff' _).mpr fun x ↦ by
    have hZ : zpowers r ≤ closure ({r, s} : Set P) := zpowers_le.mpr (subset_closure (by simp))
    by_cases hx : x ∈ zpowers r
    · exact hZ hx
    -- `x` and `s` both invert `r`, so `s⁻¹ * x` commutes with `r`.
    have hx' := (key x hx (hsqmem x hx)).2.1
    have hc : Commute (s⁻¹ * x) r := by
      have h1 : x * r = s * r * s⁻¹ * x := by rw [hinv, ← hx', inv_mul_cancel_right]
      rw [commute_iff_eq, mul_assoc, h1]
      group
    have h2 := mul_mem (subset_closure (show s ∈ ({r, s} : Set P) by simp)) (hZ (hC _ hc))
    rwa [mul_inv_cancel_left] at h2
  exact ⟨rfl, k + 1, Nat.le_add_left 1 k,
    (nonempty_quaternionGroup_mulEquiv hsq hinv hn hgen).map MulEquiv.symm⟩

/-- **A nontrivial finite `p`-group whose abelian subgroups are cyclic has exactly one subgroup of
order `p`.** It is generated by a central element `z` of order `p`, and contains every solution of
`x ^ p = 1`. -/
theorem _root_.IsPGroup.exists_mem_center_forall_pow_eq_one_mem_zpowers [Fact p.Prime] [Finite P]
    [Nontrivial P] (hP : IsPGroup p P)
    (h : ∀ A : Subgroup P, IsMulCommutative A → IsCyclic A) :
    ∃ z ∈ center P, orderOf z = p ∧ ∀ x : P, x ^ p = 1 → x ∈ zpowers z := by
  obtain ⟨z, hzc, hz⟩ := hP.exists_mem_center_orderOf_eq_prime
  refine ⟨z, hzc, hz, fun x hx ↦ ?_⟩
  have hxz : x * z = z * x := mem_center_iff.mp hzc x
  -- The subgroup generated by `z` and `x` is cyclic, so its subgroups are determined by the order.
  have hcyc : IsCyclic (closure ({z, x} : Set P)) :=
    h _ (isMulCommutative_closure (Set.pairwise_pair.mpr fun _ ↦ ⟨hxz.symm, hxz⟩))
  have hle : zpowers (⟨x, subset_closure (by simp)⟩ : closure ({z, x} : Set P)) ≤
      zpowers ⟨z, subset_closure (by simp)⟩ := by
    rw [IsCyclic.subgroup_le_iff_card_dvd, Nat.card_zpowers, Nat.card_zpowers, orderOf_mk,
      orderOf_mk, hz]
    exact orderOf_dvd_of_pow_eq_one hx
  obtain ⟨i, hi⟩ := mem_zpowers_iff.mp (hle (mem_zpowers _))
  exact mem_zpowers_iff.mpr ⟨i, by simpa using congrArg Subtype.val hi⟩

/-- **Finite `p`-groups whose abelian subgroups are cyclic.** For a prime `p`, a finite `p`-group in
which every abelian subgroup is cyclic is cyclic, or `p = 2` and the group is isomorphic to the
generalized quaternion group `QuaternionGroup (2 ^ k)`, of order `2 ^ (k + 2)`, for some `k ≥ 1`. -/
theorem _root_.IsPGroup.isCyclic_or_nonempty_mulEquiv_quaternionGroup [Fact p.Prime] [Finite P]
    (hP : IsPGroup p P) (h : ∀ A : Subgroup P, IsMulCommutative A → IsCyclic A) :
    IsCyclic P ∨ p = 2 ∧ ∃ k, 1 ≤ k ∧ Nonempty (P ≃* QuaternionGroup (2 ^ k)) := by
  cases subsingleton_or_nontrivial P
  · exact Or.inl inferInstance
  have := hP.isNilpotent
  obtain ⟨A, -, hA⟩ := Finite.exists_le_maximal
    (p := fun B : Subgroup P ↦ B.Normal ∧ IsMulCommutative B) (a := ⊥)
    ⟨inferInstance, ⟨⟨fun _ _ ↦ Subsingleton.elim _ _⟩⟩⟩
  have hCA := Group.IsNilpotent.centralizer_eq_of_maximal hA
  obtain ⟨hN, hcomm⟩ := hA.prop
  obtain ⟨r, rfl⟩ := A.isCyclic_iff_exists_zpowers_eq.mp (h A hcomm)
  by_cases htop : zpowers r = ⊤
  · exact Or.inl (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨r, htop⟩)
  have hC (x : P) (hx : Commute x r) : x ∈ zpowers r := by
    refine hCA.le (mem_centralizer_iff.mpr fun y hy ↦ ?_)
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp hy
    exact (hx.symm.zpow_left i).eq
  obtain ⟨z, hzc, -, hz⟩ := hP.exists_mem_center_forall_pow_eq_one_mem_zpowers h
  have hzr : zpowers z ≤ zpowers r := zpowers_le.mpr (hC z (mem_center_iff.mp hzc r).symm)
  exact Or.inr (nonempty_mulEquiv_quaternionGroup hP hN hC (fun x hx ↦ hzr (hz x hx)) htop)

/-- **For an odd prime `p`, every abelian subgroup of a finite `p`-group is cyclic if and only if
the group is cyclic.** -/
theorem _root_.IsPGroup.forall_isCyclic_subgroup_iff_isCyclic [Fact p.Prime] [Finite P]
    (hP : IsPGroup p P) (hp : p ≠ 2) :
    (∀ A : Subgroup P, IsMulCommutative A → IsCyclic A) ↔ IsCyclic P :=
  ⟨fun h ↦ (hP.isCyclic_or_nonempty_mulEquiv_quaternionGroup h).resolve_right fun h2 ↦ hp h2.1,
    fun _ _ _ ↦ inferInstance⟩

/-- **Every abelian subgroup of a finite `2`-group is cyclic if and only if the group is cyclic or
generalized quaternion**, that is, isomorphic to `QuaternionGroup (2 ^ k)`, of order `2 ^ (k + 2)`,
for some `k ≥ 1`. -/
theorem _root_.IsPGroup.forall_isCyclic_subgroup_iff [Finite P] (hP : IsPGroup 2 P) :
    (∀ A : Subgroup P, IsMulCommutative A → IsCyclic A) ↔
      IsCyclic P ∨ ∃ k, 1 ≤ k ∧ Nonempty (P ≃* QuaternionGroup (2 ^ k)) := by
  refine ⟨fun h ↦ (hP.isCyclic_or_nonempty_mulEquiv_quaternionGroup h).imp_right And.right, ?_⟩
  rintro (_ | ⟨k, -, ⟨e⟩⟩) A _
  · infer_instance
  · exact (e.subgroupMap A).isCyclic.mpr (isCyclic_subgroup_quaternionGroup _)

end TauCeti
