/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GeneratingVector.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.RingTheory.ZMod.LocalRing
import Mathlib.Tactic.LinearCombination

/-!
# Harvey's criterion for cyclic groups

W. J. Harvey determined the signatures `σ = (h; m₁, …, m_r)` with which a cyclic group of order
`n` acts on a compact Riemann surface. With `M = lcm (m₁, …, m_r)`, the group
`Multiplicative (ZMod n)` has a generating vector of a hyperbolic signature `σ` exactly when

1. `M ∣ n`, and `M = n` if `h = 0`;
2. the `lcm` of any `r - 1` of the periods is `M`;
3. `r ≠ 1`, and `r ≥ 3` if `h = 0`;
4. if `M` is even, the number of periods divisible by the largest power of `2` that divides `M`
   is even.

The group is abelian, so the commutators in the product relation vanish, and the relation says
that the branch entries sum to `0` in `ZMod n`. The core of the proof is thus a statement about
families of elements of `ZMod n` with prescribed orders and sum `0`
(`ZMod.exists_addOrderOf_eq_and_sum_eq_zero_iff`). For the sufficiency we write the entries as
`(n / m_j) u_j` with `u_j` prime to `m_j`, solve the condition `M ∣ ∑ (M / m_j) u_j` modulo each
prime power dividing `M` in the local ring `ZMod (p ^ k)`, and combine the solutions with the
Chinese remainder theorem.

Without hyperbolicity, condition 3 is not necessary: `(0; m, m)` with `m = n` and `(0; ∅)` with
`n = 1` have generating vectors. The criterion without condition 3 holds for every signature
(`TauCeti.GenVector.nonempty_zmod_iff`).

## Main statements

* `ZMod.exists_addOrderOf_eq_and_sum_eq_zero_iff`: a family of elements of `ZMod n` with orders
  `m_j` and sum `0` exists exactly when `lcm m ∣ n`, every `r - 1` of the `m_j` have the same
  `lcm` as all of them, and the parity condition on the `2`-parts holds.
* `TauCeti.GenVector.nonempty_zmod_iff`: Harvey's conditions 1, 2 and 4 characterize the
  signatures of generating vectors of `Multiplicative (ZMod n)`.
* `TauCeti.GenVector.nonempty_iff_of_isCyclic`: the same for every finite cyclic group.
* `TauCeti.GenVector.harvey_iff`: Harvey's criterion for a hyperbolic signature.

## References

* W. J. Harvey, *Cyclic groups of automorphisms of a compact Riemann surface*, Quart. J. Math.
  Oxford Ser. (2) 17 (1966), 86–97, Theorem 4.
-/

public section

open Finset

/-! ### Two auxiliary facts about local rings and prime power parts -/

/-- In a local ring, an element `c` is the sum of two units if `2` is a unit or `c` is not. -/
private theorem exists_isUnit_add_eq_of_isLocalRing {R : Type*} [CommRing R] [IsLocalRing R]
    (c : R) (hc : IsUnit (2 : R) ∨ ¬IsUnit c) : ∃ s t : R, IsUnit s ∧ IsUnit t ∧ s + t = c := by
  by_cases h1 : IsUnit (c - 1)
  · exact ⟨1, c - 1, isUnit_one, h1, by ring⟩
  have hu := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (c - 1) h1
  rcases hc with h2 | hc
  · exact ⟨2, -(1 - (c - 1)), h2, hu.neg, by ring⟩
  · exact absurd (by simpa [neg_sub] using
      (IsLocalRing.isUnit_one_sub_self_of_mem_nonunits c hc).neg) h1

/-- In a local ring, weights `w` of which two are units admit unit coefficients `u` with
`∑ w_k u_k = 0`, if `2` is a unit or the sum of the other weights is not. -/
private theorem exists_isUnit_sum_mul_eq_zero {R ι : Type*} [CommRing R] [IsLocalRing R]
    [Fintype ι] [DecidableEq ι] (w : ι → R) {i j : ι} (hij : i ≠ j) (hi : IsUnit (w i))
    (hj : IsUnit (w j)) (h : IsUnit (2 : R) ∨ ¬IsUnit (∑ k ∈ (univ.erase i).erase j, w k)) :
    ∃ u : ι → R, (∀ k, IsUnit (u k)) ∧ ∑ k, w k * u k = 0 := by
  obtain ⟨s, t, hs, ht, hst⟩ := exists_isUnit_add_eq_of_isLocalRing
    (-∑ k ∈ (univ.erase i).erase j, w k) (h.imp_right fun h hS => h (by simpa using hS.neg))
  refine ⟨fun k => if k = i then ↑hi.unit⁻¹ * s else if k = j then ↑hj.unit⁻¹ * t else 1,
    fun k => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact (Units.isUnit _).mul hs
    · exact (Units.isUnit _).mul ht
    · exact isUnit_one
  · rw [← add_sum_erase _ _ (mem_univ i),
      ← add_sum_erase _ _ (mem_erase.2 ⟨hij.symm, mem_univ j⟩)]
    have hrest : ∑ k ∈ (univ.erase i).erase j,
        w k * (if k = i then ↑hi.unit⁻¹ * s else if k = j then ↑hj.unit⁻¹ * t else 1) =
        ∑ k ∈ (univ.erase i).erase j, w k := by
      refine sum_congr rfl fun k hk => ?_
      obtain ⟨hkj, hki⟩ : k ≠ j ∧ k ≠ i := by simpa using hk
      simp [hkj, hki]
    rw [hrest]
    simp only [↓reduceIte, hij.symm, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
    linear_combination hst

namespace Nat

variable {m M p : ℕ}

/-- If `m ∣ M ≠ 0` and `m` does not contain the full power of the prime `p` in `M`, then `p`
divides the cofactor `M / m`. -/
private theorem prime_dvd_div_of_not_ordProj_dvd (hp : p.Prime) (hM : M ≠ 0) (hm : m ∣ M)
    (h : ¬p ^ M.factorization p ∣ m) : p ∣ M / m := by
  obtain ⟨c, hc⟩ := hm
  have hm0 : m ≠ 0 := by rintro rfl; exact hM (by simpa using hc)
  rw [hc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hm0)]
  by_contra hpc
  refine h (Nat.Coprime.dvd_of_dvd_mul_right ((hp.coprime_iff_not_dvd.2 hpc).pow_left _) ?_)
  rw [← hc]
  exact Nat.ordProj_dvd M p

/-- If `m ∣ M ≠ 0` and `m` does not contain the full power of the prime `p` in `M`, then `m`
divides `M / p`. -/
private theorem dvd_div_prime_of_not_ordProj_dvd (hp : p.Prime) (hM : M ≠ 0) (hm : m ∣ M)
    (h : ¬p ^ M.factorization p ∣ m) : m ∣ M / p := by
  rw [← Nat.mul_div_cancel' hm, Nat.mul_div_assoc _ (prime_dvd_div_of_not_ordProj_dvd hp hM hm h)]
  exact dvd_mul_right _ _

/-- If `m ∣ M ≠ 0` and `m` contains the full power of the prime `p` in `M`, then `p` does not
divide the cofactor `M / m`. -/
private theorem not_prime_dvd_div_of_ordProj_dvd (hp : p.Prime) (hM : M ≠ 0) (hm : m ∣ M)
    (h : p ^ M.factorization p ∣ m) : ¬p ∣ M / m := fun hpd =>
  Nat.pow_succ_factorization_not_dvd hM hp <| by
    have := Nat.mul_dvd_mul h hpd
    rwa [Nat.mul_div_cancel' hm, ← pow_succ] at this

end Nat

/-! ### Elements of `ZMod n` with prescribed orders and sum zero -/

section Family

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}

/-- If a finite family in an additive commutative group sums to `0`, then the `lcm` of the
orders of all but one of its members is the `lcm` of all the orders. -/
theorem lcm_erase_addOrderOf_eq_of_sum_eq_zero {G : Type*} [AddCommGroup G] {x : ι → G}
    (hx : ∑ j, x j = 0) (k : ι) :
    (univ.erase k).lcm (fun j => addOrderOf (x j)) = univ.lcm fun j => addOrderOf (x j) := by
  set L := (univ.erase k).lcm fun j => addOrderOf (x j)
  have hL : ∀ j ∈ univ.erase k, L • x j = 0 := fun j hj =>
    addOrderOf_dvd_iff_nsmul_eq_zero.1 (dvd_lcm hj)
  have hk : L • x k = 0 := by
    rw [← add_sum_erase _ _ (mem_univ k)] at hx
    have := congrArg (L • ·) hx
    simpa only [smul_add, smul_sum, sum_eq_zero hL, add_zero, smul_zero] using this
  refine Nat.dvd_antisymm (lcm_mono (erase_subset k univ)) (Finset.lcm_dvd fun j _ => ?_)
  by_cases hjk : j = k
  · exact hjk ▸ addOrderOf_dvd_of_nsmul_eq_zero hk
  · exact dvd_lcm (mem_erase.2 ⟨hjk, mem_univ j⟩)

omit [DecidableEq ι] in
/-- If `p` divides `M = lcm m ≠ 0` and every member of `s` misses the full power of `p` in `M`,
then the `lcm` over `s` is not `M`. -/
private theorem lcm_ne_of_forall_not_ordProj_dvd {p : ℕ} (hp : p.Prime)
    (hM : univ.lcm m ≠ 0) (hpM : p ∣ univ.lcm m) {s : Finset ι}
    (hs : ∀ j ∈ s, ¬p ^ (univ.lcm m).factorization p ∣ m j) : s.lcm m ≠ univ.lcm m := by
  intro h
  have hdvd : s.lcm m ∣ univ.lcm m / p := Finset.lcm_dvd fun j hj =>
    Nat.dvd_div_prime_of_not_ordProj_dvd hp hM (dvd_lcm (mem_univ j)) (hs j hj)
  rw [h] at hdvd
  have hpos : 0 < univ.lcm m / p := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hpM) hp.pos
  exact absurd (Nat.le_of_dvd hpos hdvd) (not_le.2 (Nat.div_lt_self (Nat.pos_of_ne_zero hM)
    hp.one_lt))

/-- If every `r - 1` of the `m_j` have `lcm M ≠ 0` and the prime `p` divides `M`, then at least
two of the `m_j` contain the full power of `p` in `M`. -/
private theorem exists_ne_ordProj_dvd (h2 : ∀ j, (univ.erase j).lcm m = univ.lcm m)
    (hM : univ.lcm m ≠ 0) {p : ℕ} (hp : p.Prime) (hpM : p ∣ univ.lcm m) :
    ∃ i j, i ≠ j ∧ p ^ (univ.lcm m).factorization p ∣ m i ∧
      p ^ (univ.lcm m).factorization p ∣ m j := by
  by_contra! H
  obtain ⟨i, hi⟩ : ∃ i, p ^ (univ.lcm m).factorization p ∣ m i := by
    by_contra! H'
    exact lcm_ne_of_forall_not_ordProj_dvd hp hM hpM (fun j _ => H' j) rfl
  refine lcm_ne_of_forall_not_ordProj_dvd hp hM hpM (fun j hj => ?_) (h2 i)
  exact H i j (Ne.symm (mem_erase.1 hj).1) hi

/-- The parity input for `p = 2`: if the number of `m_j` containing the full power of `2` in
`M = lcm m` is even, then, leaving out two of them, the cofactors `M / m_j` have an even sum. -/
private theorem even_sum_div_erase_erase (hM : univ.lcm m ≠ 0)
    (h4 : Even #{j | 2 ^ (univ.lcm m).factorization 2 ∣ m j}) {i j : ι} (hij : i ≠ j)
    (hi : 2 ^ (univ.lcm m).factorization 2 ∣ m i)
    (hj : 2 ^ (univ.lcm m).factorization 2 ∣ m j) :
    Even (∑ k ∈ (univ.erase i).erase j, univ.lcm m / m k) := by
  have hodd : ∀ k, Odd (univ.lcm m / m k) ↔ 2 ^ (univ.lcm m).factorization 2 ∣ m k := fun k => by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact ⟨not_imp_comm.1
        (Nat.prime_dvd_div_of_not_ordProj_dvd Nat.prime_two hM (dvd_lcm (mem_univ k))),
      Nat.not_prime_dvd_div_of_ordProj_dvd Nat.prime_two hM (dvd_lcm (mem_univ k))⟩
  rw [even_sum_iff_even_card_odd]
  set T : Finset ι := {j | 2 ^ (univ.lcm m).factorization 2 ∣ m j}
  have hiT : i ∈ T := by simpa [T] using hi
  have hjT : j ∈ T.erase i := mem_erase.2 ⟨hij.symm, by simpa [T] using hj⟩
  have hfilt : ({k ∈ (univ.erase i).erase j | Odd (univ.lcm m / m k)} : Finset ι) =
      (T.erase i).erase j := by
    ext k
    simp only [mem_filter, mem_erase, mem_univ, hodd, T]
    tauto
  have h1 := card_pos.2 ⟨j, hjT⟩
  rw [card_erase_of_mem hiT] at h1
  rw [hfilt, card_erase_of_mem hjT, card_erase_of_mem hiT]
  obtain ⟨t, ht⟩ := h4
  exact ⟨t - 1, by omega⟩

/-- The prime power step of the sufficiency: modulo a power `p ^ k` dividing `M = lcm m`,
coefficients prime to `p` solve `∑ (M / m_j) u_j ≡ 0`. -/
private theorem exists_coprime_prime_pow_dvd_sum (h2 : ∀ j, (univ.erase j).lcm m = univ.lcm m)
    (h4 : 2 ∣ univ.lcm m → Even #{j | 2 ^ (univ.lcm m).factorization 2 ∣ m j})
    (hM : univ.lcm m ≠ 0) {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hpk : p ^ k ∣ univ.lcm m) :
    ∃ u : ι → ℕ, (∀ j, (u j).Coprime (p ^ k)) ∧ p ^ k ∣ ∑ j, univ.lcm m / m j * u j := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero k := ⟨hk.ne'⟩
  have hpM : p ∣ univ.lcm m := (dvd_pow_self p hk.ne').trans hpk
  obtain ⟨i, j, hij, hi, hj⟩ := exists_ne_ordProj_dvd h2 hM hp hpM
  have hunit : ∀ l, p ^ (univ.lcm m).factorization p ∣ m l →
      IsUnit ((univ.lcm m / m l : ℕ) : ZMod (p ^ k)) := fun l hl =>
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp hk).2
      (Nat.not_prime_dvd_div_of_ordProj_dvd hp hM (dvd_lcm (mem_univ l)) hl)
  have h : IsUnit (2 : ZMod (p ^ k)) ∨
      ¬IsUnit (∑ l ∈ (univ.erase i).erase j, ((univ.lcm m / m l : ℕ) : ZMod (p ^ k))) := by
    by_cases hp2 : p = 2
    · subst hp2
      right
      rw [← Nat.cast_sum, ZMod.isUnit_natCast_iff_not_dvd_pow hp hk, not_not, ← even_iff_two_dvd]
      exact even_sum_div_erase_erase hM (h4 hpM) hij hi hj
    · left
      exact_mod_cast (ZMod.isUnit_natCast_iff_not_dvd_pow hp hk (a := 2)).2 fun h =>
        hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h)
  obtain ⟨u, hu, hsum⟩ := exists_isUnit_sum_mul_eq_zero _ hij (hunit i hi) (hunit j hj) h
  refine ⟨fun l => (u l).val, fun l => ?_, ?_⟩
  · rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact hu l
  · rw [← ZMod.natCast_eq_zero_iff]
    simpa only [Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val] using hsum

omit [DecidableEq ι] in
/-- The Chinese remainder step of the sufficiency: solutions modulo coprime `a` and `b` combine to
a solution modulo `a * b`. -/
private theorem exists_coprime_mul_dvd_sum {w : ι → ℕ} {a b : ℕ} (hab : a.Coprime b)
    (ha : ∃ u : ι → ℕ, (∀ j, (u j).Coprime (a.gcd (m j))) ∧ a ∣ ∑ j, w j * u j)
    (hb : ∃ u : ι → ℕ, (∀ j, (u j).Coprime (b.gcd (m j))) ∧ b ∣ ∑ j, w j * u j) :
    ∃ u : ι → ℕ, (∀ j, (u j).Coprime ((a * b).gcd (m j))) ∧ a * b ∣ ∑ j, w j * u j := by
  obtain ⟨u, hu, hau⟩ := ha
  obtain ⟨v, hv, hbv⟩ := hb
  let x : ι → ℕ := fun j => Nat.chineseRemainder hab (u j) (v j)
  have hx : ∀ j, x j ≡ u j [MOD a] ∧ x j ≡ v j [MOD b] := fun j =>
    (Nat.chineseRemainder hab (u j) (v j)).property
  refine ⟨x, fun j => ?_, hab.mul_dvd_of_dvd_of_dvd ?_ ?_⟩
  · refine Nat.Coprime.coprime_dvd_right (m := a.gcd (m j) * b.gcd (m j)) ?_
      (Nat.Coprime.mul_right ?_ ?_)
    · rw [Nat.gcd_comm, Nat.gcd_comm a, Nat.gcd_comm b]
      exact (hab.gcd_mul (m j)).dvd
    · exact ((hx j).1.of_dvd (Nat.gcd_dvd_left _ _)).gcd_eq.trans (hu j)
    · exact ((hx j).2.of_dvd (Nat.gcd_dvd_left _ _)).gcd_eq.trans (hv j)
  · exact (Nat.modEq_zero_iff_dvd.1 ((Nat.ModEq.sum fun j _ =>
      ((hx j).1.mul_left (w j))).trans (Nat.modEq_zero_iff_dvd.2 hau)))
  · exact (Nat.modEq_zero_iff_dvd.1 ((Nat.ModEq.sum fun j _ =>
      ((hx j).2.mul_left (w j))).trans (Nat.modEq_zero_iff_dvd.2 hbv)))

/-- Under Harvey's conditions 2 and 4 there are coefficients `u_j` prime to `m_j` with
`M ∣ ∑ (M / m_j) u_j`, where `M = lcm m ≠ 0`. -/
private theorem exists_coprime_dvd_sum (h2 : ∀ j, (univ.erase j).lcm m = univ.lcm m)
    (h4 : 2 ∣ univ.lcm m → Even #{j | 2 ^ (univ.lcm m).factorization 2 ∣ m j})
    (hM : univ.lcm m ≠ 0) :
    ∃ u : ι → ℕ, (∀ j, (u j).Coprime (m j)) ∧ univ.lcm m ∣ ∑ j, univ.lcm m / m j * u j := by
  suffices H : ∀ K, K ∣ univ.lcm m → ∃ u : ι → ℕ, (∀ j, (u j).Coprime (K.gcd (m j))) ∧
      K ∣ ∑ j, univ.lcm m / m j * u j by
    obtain ⟨u, hu, hd⟩ := H _ dvd_rfl
    refine ⟨u, fun j => ?_, hd⟩
    have := hu j
    rwa [Nat.gcd_eq_right (dvd_lcm (mem_univ j))] at this
  intro K
  induction K using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro hK
    obtain ⟨u, hu, hd⟩ := exists_coprime_prime_pow_dvd_sum h2 h4 hM hp hk hK
    exact ⟨u, fun j => (hu j).coprime_dvd_right (Nat.gcd_dvd_left _ _), hd⟩
  | zero => exact fun hK => absurd (Nat.eq_zero_of_zero_dvd hK) hM
  | one => exact fun _ => ⟨0, by simp, one_dvd _⟩
  | coprime a b _ _ hab iha ihb =>
    exact fun hK => exists_coprime_mul_dvd_sum hab (iha (dvd_of_mul_right_dvd hK))
      (ihb (dvd_of_mul_left_dvd hK))

end Family

namespace ZMod

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {m : ι → ℕ}

/-- A nonzero element of `ZMod n` killed by `2` is `n / 2`, in the sense that twice its value
is `n`. -/
private theorem two_mul_val_eq (y : ZMod n) (hy : y ≠ 0) (hy2 : 2 • y = 0) : 2 * y.val = n := by
  have hn : NeZero n := ⟨by rintro rfl; exact hy (by simpa using hy2)⟩
  refine Nat.eq_of_dvd_of_lt_two_mul (by simpa [ZMod.val_pos] using hy) ?_
    (by simpa using ZMod.val_lt y)
  rw [← ZMod.natCast_eq_zero_iff]
  simpa [nsmul_eq_mul, ZMod.natCast_zmod_val] using hy2

omit [DecidableEq ι] in
/-- Harvey's parity condition is necessary: if elements `x_j` of `ZMod n` of orders `m_j` sum to
`0` and `M = lcm m` is even, then the number of `m_j` containing the full power of `2` in `M` is
even. -/
private theorem even_card_of_sum_eq_zero [NeZero n] {x : ι → ZMod n}
    (hx : ∀ j, addOrderOf (x j) = m j) (hs : ∑ j, x j = 0) (hM : univ.lcm m ≠ 0)
    (h2 : 2 ∣ univ.lcm m) : Even #{j | 2 ^ (univ.lcm m).factorization 2 ∣ m j} := by
  set M := univ.lcm m
  set T : Finset ι := {j | 2 ^ M.factorization 2 ∣ m j}
  have hy : ∀ j, (M / 2) • x j = 0 ↔ j ∉ T := fun j => by
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero, hx j]
    simp only [T, mem_filter, mem_univ, true_and]
    refine ⟨fun hd hj => Nat.pow_succ_factorization_not_dvd hM Nat.prime_two ?_,
      Nat.dvd_div_prime_of_not_ordProj_dvd Nat.prime_two hM (dvd_lcm (mem_univ j))⟩
    rw [pow_succ', ← Nat.dvd_div_iff_mul_dvd h2]
    exact hj.trans hd
  have h2y : ∀ j, 2 • (M / 2) • x j = 0 := fun j => by
    rw [smul_smul, Nat.mul_div_cancel' h2, ← addOrderOf_dvd_iff_nsmul_eq_zero, hx j]
    exact dvd_lcm (mem_univ j)
  have hsT : ∑ j ∈ T, (M / 2) • x j = 0 := by
    rw [sum_subset (subset_univ T) fun j _ hj => (hy j).2 hj, ← smul_sum, hs, smul_zero]
  rcases T.eq_empty_or_nonempty with hTe | ⟨i, hi⟩
  · rw [hTe, card_empty]
    exact ⟨0, rfl⟩
  have hiy : (M / 2) • x i ≠ 0 := fun h => (hy i).1 h hi
  have hconst : ∀ j ∈ T, (M / 2) • x j = (M / 2) • x i := fun j hj => by
    refine ZMod.val_injective n (Nat.eq_of_mul_eq_mul_left two_pos ?_)
    rw [two_mul_val_eq _ (fun h => (hy j).1 h hj) (h2y j), two_mul_val_eq _ hiy (h2y i)]
  rw [sum_congr rfl hconst, sum_const] at hsT
  rw [even_iff_two_dvd, ← addOrderOf_eq_prime (h2y i) hiy]
  exact addOrderOf_dvd_of_nsmul_eq_zero hsT

/-- Elements of `ZMod n` with prescribed orders `m_j` and sum `0` exist exactly when the `lcm`
`M` of the `m_j` divides `n`, every `r - 1` of the `m_j` have `lcm` equal to `M`, and, if `M` is
even, the number of `m_j` divisible by the largest power of `2` that divides `M` is even. -/
theorem exists_addOrderOf_eq_and_sum_eq_zero_iff [NeZero n] :
    (∃ x : ι → ZMod n, (∀ j, addOrderOf (x j) = m j) ∧ ∑ j, x j = 0) ↔
      univ.lcm m ∣ n ∧ (∀ j, (univ.erase j).lcm m = univ.lcm m) ∧
        (2 ∣ univ.lcm m → Even #{j | 2 ^ (univ.lcm m).factorization 2 ∣ m j}) := by
  constructor
  · rintro ⟨x, hx, hs⟩
    have hm : m = fun j => addOrderOf (x j) := funext fun j => (hx j).symm
    have hMn : univ.lcm m ∣ n := Finset.lcm_dvd fun j _ => by
      rw [← hx j]
      exact (addOrderOf_dvd_natCard (x j)).trans (Nat.card_zmod n).dvd
    refine ⟨hMn, fun k => ?_,
      even_card_of_sum_eq_zero hx hs fun h => NeZero.ne n (Nat.eq_zero_of_zero_dvd (h ▸ hMn))⟩
    rw [hm]
    exact lcm_erase_addOrderOf_eq_of_sum_eq_zero hs k
  · rintro ⟨hMn, h2, h4⟩
    have hM : univ.lcm m ≠ 0 := fun h => NeZero.ne n (Nat.eq_zero_of_zero_dvd (h ▸ hMn))
    obtain ⟨u, hu, hd⟩ := exists_coprime_dvd_sum h2 h4 hM
    have hmn : ∀ j, m j ∣ n := fun j => (dvd_lcm (mem_univ j)).trans hMn
    refine ⟨fun j => ((n / m j * u j : ℕ) : ZMod n), fun j => ?_, ?_⟩
    · have hg : n.gcd (n / m j * u j) = n / m j := by
        calc n.gcd (n / m j * u j) = (n / m j * m j).gcd (n / m j * u j) := by
              rw [Nat.div_mul_cancel (hmn j)]
          _ = n / m j := by rw [Nat.gcd_mul_left, (hu j).symm.gcd_eq_one, mul_one]
      rw [ZMod.addOrderOf_coe _ (NeZero.ne n), hg, Nat.div_div_self (hmn j) (NeZero.ne n)]
    · rw [← Nat.cast_sum, ZMod.natCast_eq_zero_iff]
      have hsplit : ∀ j, n / m j * u j = n / univ.lcm m * (univ.lcm m / m j * u j) := fun j => by
        have hprod : n / univ.lcm m * (univ.lcm m / m j) * m j = n := by
          rw [mul_assoc, Nat.div_mul_cancel (dvd_lcm (mem_univ j)), Nat.div_mul_cancel hMn]
        rw [← mul_assoc]
        congr 1
        nth_rw 1 [← hprod]
        exact Nat.mul_div_cancel _ (Nat.pos_of_dvd_of_pos (hmn j) (NeZero.pos n))
      simp_rw [hsplit, ← mul_sum]
      conv_lhs => rw [← Nat.div_mul_cancel hMn]
      exact Nat.mul_dvd_mul_left _ hd

end ZMod

/-! ### Generating vectors of cyclic groups -/

namespace TauCeti

namespace GenVector

open scoped commutatorElement

variable {σ : Signature}

/-- In a commutative group, the branch entries of a generating vector have product one. -/
private theorem prod_c_eq_one {G : Type*} [CommGroup G] (v : GenVector G σ) :
    ∏ j, v.c j = 1 := by
  simpa [commutatorElement_def, List.prod_ofFn] using v.rel

/-- A subgroup of `Multiplicative (ZMod n)` that contains elements whose orders have an `lcm`
divisible by `n` is the whole group. -/
private theorem eq_top_of_dvd_lcm_orderOf {n : ℕ} [NeZero n] {ι : Type*}
    (H : Subgroup (Multiplicative (ZMod n))) {s : Finset ι} {g : ι → Multiplicative (ZMod n)}
    (hg : ∀ j ∈ s, g j ∈ H) (hn : n ∣ s.lcm fun j => orderOf (g j)) : H = ⊤ := by
  have hcard : Nat.card (Multiplicative (ZMod n)) = n := Nat.card_zmod n
  refine H.eq_top_of_card_eq (Nat.dvd_antisymm H.card_subgroup_dvd_card ?_)
  rw [hcard]
  exact hn.trans (Finset.lcm_dvd fun j hj => H.orderOf_dvd_natCard (hg j hj))

/-- **Harvey's criterion without hyperbolicity.** The cyclic group `Multiplicative (ZMod n)`
has a generating vector of signature `σ = (h; m₁, …, m_r)` exactly when, with
`M = lcm (m₁, …, m_r)`: `M ∣ n`, and `M = n` if `h = 0`; the `lcm` of any `r - 1` of the
periods is `M`; and, if `M` is even, the number of periods divisible by the largest power of
`2` that divides `M` is even. -/
theorem nonempty_zmod_iff {n : ℕ} [NeZero n] :
    Nonempty (GenVector (Multiplicative (ZMod n)) σ) ↔
      univ.lcm σ.m ∣ n ∧ (σ.h = 0 → univ.lcm σ.m = n) ∧
        (∀ j, (univ.erase j).lcm σ.m = univ.lcm σ.m) ∧
        (2 ∣ univ.lcm σ.m → Even #{j | 2 ^ (univ.lcm σ.m).factorization 2 ∣ σ.m j}) := by
  constructor
  · rintro ⟨v⟩
    obtain ⟨h1, h2, h4⟩ := (ZMod.exists_addOrderOf_eq_and_sum_eq_zero_iff (m := σ.m)).1
      ⟨fun j => (v.c j).toAdd, fun j => by
        rw [← orderOf_ofAdd_eq_addOrderOf]
        exact v.orderOf_c j, by rw [← toAdd_prod, prod_c_eq_one v, toAdd_one]⟩
    refine ⟨h1, fun hh => Nat.dvd_antisymm h1 ?_, h2, h4⟩
    have hle : Subgroup.closure (Set.range v.a ∪ Set.range v.b ∪ Set.range v.c) ≤
        (powMonoidHom (univ.lcm σ.m)).ker := by
      rw [Subgroup.closure_le]
      rintro g ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨j, rfl⟩)
      · exact absurd i.isLt (by omega)
      · exact absurd i.isLt (by omega)
      · rw [SetLike.mem_coe, MonoidHom.mem_ker, powMonoidHom_apply,
          ← orderOf_dvd_iff_pow_eq_one, v.orderOf_c]
        exact dvd_lcm (mem_univ j)
    have h1n := hle (v.closure_eq_top ▸ Subgroup.mem_top (Multiplicative.ofAdd (1 : ZMod n)))
    rwa [MonoidHom.mem_ker, powMonoidHom_apply, ← orderOf_dvd_iff_pow_eq_one,
      orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one] at h1n
  · rintro ⟨h1, h0, h2, h4⟩
    obtain ⟨x, hx, hs⟩ := ZMod.exists_addOrderOf_eq_and_sum_eq_zero_iff.2 ⟨h1, h2, h4⟩
    refine ⟨{ a := fun _ => Multiplicative.ofAdd 1
              b := fun _ => 1
              c := fun j => Multiplicative.ofAdd (x j)
              rel := ?_
              orderOf_c := fun j => by rw [orderOf_ofAdd_eq_addOrderOf, hx j]
              closure_eq_top := ?_ }⟩
    · simp [commutatorElement_def, List.prod_ofFn, ← ofAdd_sum, hs]
    · rcases Nat.eq_zero_or_pos σ.h with hh | hh
      · refine eq_top_of_dvd_lcm_orderOf _ (s := univ)
          (fun j _ => Subgroup.subset_closure (Or.inr ⟨j, rfl⟩)) ?_
        simp_rw [orderOf_ofAdd_eq_addOrderOf, hx]
        exact (h0 hh).symm.dvd
      · refine eq_top_of_dvd_lcm_orderOf _ (s := {(⟨0, hh⟩ : Fin σ.h)})
          (g := fun _ => Multiplicative.ofAdd (1 : ZMod n))
          (fun _ _ => Subgroup.subset_closure (Or.inl (Or.inl ⟨⟨0, hh⟩, rfl⟩))) ?_
        simp [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]

/-- **Harvey's criterion for finite cyclic groups**, without hyperbolicity: the conditions of
`TauCeti.GenVector.nonempty_zmod_iff` with `n` the order of the group. -/
theorem nonempty_iff_of_isCyclic {G : Type*} [Group G] [Finite G] [IsCyclic G] :
    Nonempty (GenVector G σ) ↔
      univ.lcm σ.m ∣ Nat.card G ∧ (σ.h = 0 → univ.lcm σ.m = Nat.card G) ∧
        (∀ j, (univ.erase j).lcm σ.m = univ.lcm σ.m) ∧
        (2 ∣ univ.lcm σ.m → Even #{j | 2 ^ (univ.lcm σ.m).factorization 2 ∣ σ.m j}) := by
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  rw [← (mapEquiv (σ := σ) (zmodCyclicMulEquiv ‹IsCyclic G›)).nonempty_congr]
  exact nonempty_zmod_iff

/-- Harvey's condition 2 rules out a single period, since every period is at least `2`. -/
private theorem r_ne_one_of_lcm_erase_eq (h2 : ∀ j, (univ.erase j).lcm σ.m = univ.lcm σ.m) :
    σ.r ≠ 1 := by
  intro hr
  have j : Fin σ.r := ⟨0, by omega⟩
  have he : univ.erase j = ∅ := by
    rw [← card_eq_zero, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, hr]
  have hj := dvd_lcm (f := σ.m) (mem_univ j)
  rw [← h2 j, he, lcm_empty] at hj
  have := σ.two_le j
  have := Nat.le_of_dvd one_pos hj
  omega

/-- **Harvey's criterion** (Harvey 1966, Theorem 4). For `n > 0` and a hyperbolic signature
`σ = (h; m₁, …, m_r)`, the cyclic group `Multiplicative (ZMod n)` has a generating vector of
signature `σ` exactly when, with `M = lcm (m₁, …, m_r)`:
1. `M ∣ n`, and `M = n` if `h = 0`;
2. the `lcm` of any `r - 1` of the periods is `M`;
3. `r ≠ 1`, and `r ≥ 3` if `h = 0`;
4. if `M` is even, the number of periods divisible by the largest power of `2` that divides `M`
   is even. -/
theorem harvey_iff (n : ℕ) (hn : 0 < n) (σ : Signature) (hσ : σ.IsHyperbolic) :
    Nonempty (GenVector (Multiplicative (ZMod n)) σ) ↔
      univ.lcm σ.m ∣ n ∧ (σ.h = 0 → univ.lcm σ.m = n) ∧
        (∀ j, (univ.erase j).lcm σ.m = univ.lcm σ.m) ∧ σ.r ≠ 1 ∧ (σ.h = 0 → 3 ≤ σ.r) ∧
        (2 ∣ univ.lcm σ.m → Even #{j | 2 ^ (univ.lcm σ.m).factorization 2 ∣ σ.m j}) := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [nonempty_zmod_iff]
  refine ⟨fun ⟨h1, h0, h2, h4⟩ => ⟨h1, h0, h2, r_ne_one_of_lcm_erase_eq h2, fun hh => ?_, h4⟩,
    fun ⟨h1, h0, h2, _, _, h4⟩ => ⟨h1, h0, h2, h4⟩⟩
  by_contra hr
  exact Signature.not_isHyperbolic_of_r_le_two hh (by omega) hσ

end GenVector

end TauCeti
