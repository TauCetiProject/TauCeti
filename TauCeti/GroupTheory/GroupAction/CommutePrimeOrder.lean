/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Period
import Mathlib.Algebra.Ring.Periodic
import Mathlib.RingTheory.Int.Basic

/-!
# Elements of prime-power order commuting with an element of prime order

Let a group `G` act on a set `X`, let `c` be an element of `G` with `c ^ p = 1` for a prime `p`,
and let `h` be an element of `p`-power order that commutes with `c`. This file gives a criterion,
in terms of a relation on `X` preserved by `h` and `c`, for `h` to be a power of `c`. Its use is to
show that a subgroup of order `p` of a permutation group is a Sylow subgroup, without computing the
order of the group: by `TauCeti.not_sq_dvd_natCard_of_forall_commute_mem_zpowers` it is enough that
the elements of `p`-power order commuting with a generator `c` are powers of `c`.

The criterion has two steps.

* *Orbits.* Since `h` commutes with `c`, it permutes the orbits of `c`. If a finite set `T` is
  mapped into itself by `h` and by `c` and has fewer than `p ^ 2` points, then `h` maps every
  point `y` of `T` that `c` does not fix into the orbit of `y` under `c`
  (`Commute.exists_smul_eq_pow_smul_of_ncard_lt`): otherwise the points `c ^ j • h ^ i • y` with
  `i, j < p` would be `p ^ 2` distinct points of `T`. The sets `T` are in practice the fibres of a
  function invariant under `h` and `c`.
* *Shifts.* If `h • y = c ^ j • y` and `h` maps the orbit of `z` to itself, and if the orbit of
  `z` contains a point related to `y` and a point not related to `y`, then `h • z = c ^ j • z`
  (`Commute.smul_eq_pow_smul_of_rel`): the set of the exponents `i` with `c ^ i • z` related to `y`
  is invariant under the translation by the difference of the two shifts and by `p`, and it is
  neither empty nor everything.

So, when `h` maps every orbit of `c` to itself and a point is joined to every other by a chain of
such pairs `y`, `z`, the element `h` acts as a single power of `c`
(`Commute.exists_forall_smul_eq_pow_smul_of_reflTransGen`), and it is that power when the action
is faithful (`Commute.mem_zpowers_of_reflTransGen`).

## Main results

* `Commute.exists_smul_eq_pow_smul_of_pow_smul_eq`: if `h ^ N = 1` and a power of `h` with
  exponent prime to `N` maps a point into its orbit under `c`, then so does `h`.
* `Commute.exists_smul_eq_pow_smul_of_ncard_lt`: an element of `p`-power order commuting with `c`
  preserves the orbits of `c` in an invariant set with fewer than `p ^ 2` points.
* `Commute.smul_eq_pow_smul_of_rel`: the shift of such an element along an orbit of `c` is the
  same on two orbits joined by a relation that is not constant along one of them.
* `Commute.exists_forall_smul_eq_pow_smul_of_reflTransGen`: an element that preserves the orbits
  of `c` and a relation connecting them acts as a power of `c`.
* `Commute.mem_zpowers_of_reflTransGen`: in a faithful action, such an element is a power of `c`.
-/

public section

namespace Commute

open Function

section Monoid

variable {M X : Type*} [Monoid M] [MulAction M X] {h c : M}

/-- If two commuting elements `h` and `c` of a monoid map a point `y` to the same point, then so
do their powers. -/
theorem pow_smul_eq_pow_smul (hhc : Commute h c) {y : X} (hy : h • y = c • y) (l : ℕ) :
    h ^ l • y = c ^ l • y := by
  induction l with
  | zero => rw [pow_zero, pow_zero]
  | succ l ih => rw [pow_succ, mul_smul, hy, smul_smul, (hhc.pow_left l).eq, mul_smul, ih,
      smul_smul, ← pow_succ']

/-- Let `h` commute with `c`, with `h ^ N = 1`. If a power `h ^ d` with `d` prime to `N` maps a
point `y` into its orbit under the powers of `c`, then so does `h`: it is a power of `h ^ d`. -/
theorem exists_smul_eq_pow_smul_of_pow_smul_eq (hhc : Commute h c) {N d : ℕ} (hh : h ^ N = 1)
    (hd : d.Coprime N) {e : ℕ} {y : X} (hde : h ^ d • y = c ^ e • y) :
    ∃ j : ℕ, h • y = c ^ j • y := by
  rcases Nat.lt_or_ge 1 N with hN | hN
  · obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hd hN
    refine ⟨e * m, ?_⟩
    rw [pow_mul, ← (hhc.pow_pow d e).pow_smul_eq_pow_smul hde m, ← pow_mul,
      pow_eq_pow_mod (d * m) hh, hm, pow_one]
  · obtain rfl | rfl : N = 0 ∨ N = 1 := by omega
    · rw [Nat.coprime_zero_right] at hd
      exact ⟨e, by rw [← hde, hd, pow_one]⟩
    · exact ⟨0, by rw [← pow_one h, hh, pow_zero]⟩

end Monoid

variable {G X : Type*} [Group G] [MulAction G X] {p : ℕ} {h c : G}

/-- Let `h` commute with `c`, with `h ^ p ^ n = 1` and `c ^ p = 1` for a prime `p`. If a finite
set `T` with fewer than `p ^ 2` points is mapped into itself by `h` and by `c`, then `h` maps
every point of `T` that `c` does not fix into its orbit under the powers of `c`. -/
theorem exists_smul_eq_pow_smul_of_ncard_lt (hhc : Commute h c) (hp : p.Prime) {n : ℕ}
    (hh : h ^ p ^ n = 1) (hc : c ^ p = 1) {T : Set X} (hT : T.Finite)
    (hTh : ∀ x ∈ T, h • x ∈ T) (hTc : ∀ x ∈ T, c • x ∈ T) (hcard : T.ncard < p ^ 2) {y : X}
    (hy : y ∈ T) (hcy : c • y ≠ y) : ∃ j : ℕ, h • y = c ^ j • y := by
  by_contra! hne
  have hpow {g : G} (hg : ∀ x ∈ T, g • x ∈ T) (k : ℕ) : ∀ x ∈ T, g ^ k • x ∈ T := by
    induction k with
    | zero => simp
    | succ k ih => exact fun x hx ↦ by rw [pow_succ', mul_smul]; exact hg _ (ih x hx)
  have hperiod : MulAction.period c y = p :=
    ((Nat.dvd_prime hp).mp
      (MulAction.pow_smul_eq_iff_period_dvd.mp (by rw [hc, one_smul]))).resolve_left
      fun h1 ↦ hcy (MulAction.period_eq_one_iff.mp h1)
  -- The points `c ^ j • h ^ i • y` with `i, j < p` are distinct points of `T`.
  let f (q : Fin p × Fin p) : X := c ^ (q.2 : ℕ) • h ^ (q.1 : ℕ) • y
  have hinj : Injective f := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hq
    wlog hle : (i : ℕ) ≤ i' generalizing i j i' j'
    · exact (this i' j' i j hq.symm (by omega)).symm
    -- Cancel `h ^ i`: the power `h ^ (i' - i)` maps `y` into its orbit under `c`.
    have h1 : h ^ (i : ℕ) • c ^ (j : ℕ) • y =
        h ^ (i : ℕ) • c ^ (j' : ℕ) • h ^ ((i' : ℕ) - i) • y := by
      calc h ^ (i : ℕ) • c ^ (j : ℕ) • y = c ^ (j : ℕ) • h ^ (i : ℕ) • y := by
            rw [smul_smul, smul_smul, (hhc.pow_pow i j).eq]
        _ = c ^ (j' : ℕ) • h ^ (i' : ℕ) • y := hq
        _ = c ^ (j' : ℕ) • h ^ (i : ℕ) • h ^ ((i' : ℕ) - i) • y := by
            rw [smul_smul (h ^ (i : ℕ)), ← pow_add, Nat.add_sub_cancel' hle]
        _ = h ^ (i : ℕ) • c ^ (j' : ℕ) • h ^ ((i' : ℕ) - i) • y := by
            rw [← mul_smul, ← mul_smul (h ^ (i : ℕ)), (hhc.pow_pow i j').eq]
    have h2 : h ^ ((i' : ℕ) - i) • y = c ^ (p - j' + j) • y := by
      rw [pow_add, mul_smul, smul_left_cancel _ h1, smul_smul, ← pow_add,
        Nat.sub_add_cancel j'.isLt.le, hc, one_smul]
    have hi : (i : ℕ) = i' := by
      by_contra hii
      obtain ⟨k, hk⟩ := hhc.exists_smul_eq_pow_smul_of_pow_smul_eq hh (Nat.Coprime.pow_right n
        (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm) h2
      exact hne k hk
    rw [hi, Nat.sub_self, pow_zero, one_smul] at h2
    have h3 := Nat.eq_of_dvd_of_lt_two_mul (by omega)
      (hperiod ▸ MulAction.pow_smul_eq_iff_period_dvd.mp h2.symm) (by omega)
    have hj : (j : ℕ) = j' := by omega
    exact Prod.ext (Fin.ext hi) (Fin.ext hj)
  have hle : (Finset.univ : Finset (Fin p × Fin p)).card ≤ hT.toFinset.card :=
    Finset.card_le_card_of_injOn f
      (fun q _ ↦ hT.mem_toFinset.mpr (hpow hTc _ _ (hpow hTh _ _ hy))) hinj.injOn
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← Set.ncard_eq_toFinset_card T hT]
    at hle
  nlinarith

/-- Let `h` commute with `c`, with `c ^ p = 1` for a prime `p`, and let `R` be a relation
preserved by `h` and by `c`. If `h • y = c ^ j • y` and `h • z = c ^ k • z`, and if the orbit of `z`
under the powers of `c` contains a point related to `y` and a point not related to `y`, then
`h • z = c ^ j • z`: the element `h` shifts the orbits of `y` and of `z` alike. -/
theorem smul_eq_pow_smul_of_rel (hhc : Commute h c) (hp : p.Prime) (hc : c ^ p = 1)
    {R : X → X → Prop} (hRh : ∀ x y, R (h • x) (h • y) ↔ R x y)
    (hRc : ∀ x y, R (c • x) (c • y) ↔ R x y) {y z : X} {j k : ℕ} (hy : h • y = c ^ j • y)
    (hz : h • z = c ^ k • z) {i₁ i₂ : ℕ} (h1 : R (c ^ i₁ • z) y) (h2 : ¬ R (c ^ i₂ • z) y) :
    h • z = c ^ j • z := by
  have hRc' (m : ℕ) (x y : X) : R (c ^ m • x) (c ^ m • y) ↔ R x y := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_smul, mul_smul, hRc, ih]
  -- The exponents `i` with `c ^ i • z` related to `y` are invariant under two translations.
  let F (i : ℤ) : Prop := R (c ^ i • z) y
  have hFp : Periodic F p := fun i ↦ by
    simp only [F, zpow_add, zpow_natCast, hc, mul_one]
  have hFkj : Periodic F ((k : ℤ) - j) := fun i ↦ by
    have h3 : c ^ (i + (k - j) : ℤ) • z = (c ^ j)⁻¹ • h • c ^ i • z := by
      rw [smul_smul h, (hhc.zpow_right i).eq, mul_smul, hz, smul_smul, smul_smul,
        ← zpow_natCast c k, ← zpow_natCast c j, ← zpow_neg, ← zpow_add, ← zpow_add]
      congr 2
      ring
    simp only [F]
    rw [h3, ← hRh (c ^ i • z) y, hy, ← hRc' j ((c ^ j)⁻¹ • h • c ^ i • z) y, smul_inv_smul]
  by_cases hdvd : (p : ℤ) ∣ (k : ℤ) - j
  · obtain ⟨t, ht⟩ := hdvd
    have h3 : c ^ k = c ^ j := by
      rw [← zpow_natCast c k, show (k : ℤ) = j + p * t by omega, zpow_add, zpow_mul,
        zpow_natCast, zpow_natCast, hc, one_zpow, mul_one]
    rw [hz, h3]
  · -- Otherwise the two translations generate all of them, and the set is empty or everything.
    obtain ⟨u, v, huv⟩ := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hdvd
    have hF1 : Periodic F 1 := huv ▸ (hFp.int_mul u).add_period (hFkj.int_mul v)
    have hF0 (i : ℕ) : F i = F 0 := by simpa using hF1.int_mul_eq i
    have h4 : F i₁ := by simpa only [F, zpow_natCast] using h1
    have h5 : ¬ F i₂ := by simpa only [F, zpow_natCast] using h2
    rw [hF0] at h4 h5
    exact absurd h4 h5

/-- Let `h` commute with `c`, with `c ^ p = 1` for a prime `p`, and let `R` be a relation
preserved by `h` and by `c`. Suppose that `h` maps every point into its orbit under the powers of
`c`, and that a point `x₀` is joined to every point by steps from `y` to `z` for which the orbit
of `z` contains a point related to `y` and a point not related to `y`. Then `h` acts as a power of
`c`. -/
theorem exists_forall_smul_eq_pow_smul_of_reflTransGen (hhc : Commute h c) (hp : p.Prime)
    (hc : c ^ p = 1) {R : X → X → Prop} (hRh : ∀ x y, R (h • x) (h • y) ↔ R x y)
    (hRc : ∀ x y, R (c • x) (c • y) ↔ R x y) (horb : ∀ z : X, ∃ k : ℕ, h • z = c ^ k • z)
    {x₀ : X}
    (hconn : ∀ z, Relation.ReflTransGen
      (fun y z ↦ (∃ i : ℕ, R (c ^ i • z) y) ∧ ∃ i : ℕ, ¬ R (c ^ i • z) y) x₀ z) :
    ∃ j : ℕ, ∀ z : X, h • z = c ^ j • z := by
  obtain ⟨j, hj⟩ := horb x₀
  refine ⟨j, fun z ↦ ?_⟩
  induction hconn z with
  | refl => exact hj
  | @tail _ z _ hstep ih =>
    obtain ⟨⟨i₁, h1⟩, i₂, h2⟩ := hstep
    obtain ⟨k, hk⟩ := horb z
    exact hhc.smul_eq_pow_smul_of_rel hp hc hRh hRc ih hk h1 h2

/-- In a faithful action, an element `h` as in
`Commute.exists_forall_smul_eq_pow_smul_of_reflTransGen` is a power of `c`. -/
theorem mem_zpowers_of_reflTransGen [FaithfulSMul G X] (hhc : Commute h c) (hp : p.Prime)
    (hc : c ^ p = 1) {R : X → X → Prop} (hRh : ∀ x y, R (h • x) (h • y) ↔ R x y)
    (hRc : ∀ x y, R (c • x) (c • y) ↔ R x y) (horb : ∀ z : X, ∃ k : ℕ, h • z = c ^ k • z)
    {x₀ : X}
    (hconn : ∀ z, Relation.ReflTransGen
      (fun y z ↦ (∃ i : ℕ, R (c ^ i • z) y) ∧ ∃ i : ℕ, ¬ R (c ^ i • z) y) x₀ z) :
    h ∈ Subgroup.zpowers c := by
  obtain ⟨j, hj⟩ := hhc.exists_forall_smul_eq_pow_smul_of_reflTransGen hp hc hRh hRc horb hconn
  rw [FaithfulSMul.eq_of_smul_eq_smul hj]
  exact Subgroup.npow_mem_zpowers c j

end Commute
