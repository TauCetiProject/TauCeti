/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Order.Interval.Set.Nat
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# Basic facts about `ZMod`

* `ZMod.zero_ne_one'`: the residues `0` and `1` modulo `m + 2` are distinct, without a
  `Fact (1 < m + 2)` instance in context. It names the pair of distinct indices `0, 1` of
  `ZMod (m + 2)` inside statements, such as the transvection `x₀₁` of a matrix group indexed by
  `ZMod (m + 2)`.
* `ZMod.sub_one_ne_add_one`: modulo `n > 2` the two neighbours `i - 1` and `i + 1` of a residue
  are distinct, as needed for consecutive indices of a cycle of length at least three.
* `ZMod.val_sub_eq_ite`: the representative of a difference in terms of its two operands,
  accounting for wraparound at zero.
* `ZMod.sign_addRight_one`: the shift `i ↦ i + 1` of `ZMod n` is a cycle of length `n`, so its
  sign is `(-1) ^ (n - 1)`. Mathlib computes this sign only for `finRotate n` on `Fin n`
  (`sign_finRotate`); the proof transports that along `ZMod.finEquiv`.
* `ZMod.sign_addRight_of_isUnit`: translation by any unit of `ZMod m` has sign `(-1) ^ (m - 1)`.
* `ZMod.sub_one_nsmul_eq_neg`: `(n - 1) • i = -i` in `ZMod n` for `n ≠ 0`, the form in which
  inversion in a cyclic group of order `n` is the `(n - 1)`-st power.
* `ZMod.sum_eq_zero_of_forall_neg_mem`: for odd `n`, a finite set of residues modulo `n` that is
  stable under negation sums to zero, since its sum is its own negative and `2` is invertible.
* `ZMod.val_add_cases`: the representative of `a + b` in `[0, n)` is `a.val + b.val`, reduced once
  by `n` when that sum reaches `n`. It packages `ZMod.val_add_of_lt` and `ZMod.val_add_val_of_le`
  as one disjunction of linear facts, the form `omega` uses for residues with a variable modulus.
* `ZMod.val_neg_of_val_ne_zero`, `ZMod.val_neg_one_eq_sub_one`: the representative of `-a` is
  `n - a.val` when `a.val ≠ 0`, and that of `-1` is `n - 1`. They restate
  `ZMod.val_neg_of_ne_zero` and `ZMod.val_neg_one` with a hypothesis on the representative instead
  of a `NeZero a` instance, and for any modulus `n ≠ 0` instead of one written `m.succ`.
* `ZMod.val_add_one_of_lt`: the representative of `a + 1` is `a.val + 1` below the modulus.
* `ZMod.natCast_sub_one_add_one`: `((n - 1 : ℕ) : ZMod n) + 1 = 0` for `0 < n`, the wraparound
  step from the last residue to `0` with the last residue written as a cast from `ℕ`.
* `ZMod.natCast_fin_val_injective`: distinct elements of `Fin n` have distinct residues.
* `ZMod.natCast_finRotate`: the cyclic permutation `finRotate n` adds one to the residue.
* `ZMod.ncard_setOf_val_lt`: for `k ≤ n`, exactly `k` residues have a representative below `k`;
  they form the arc `0, 1, …, k - 1` of the cycle `ZMod n`.
* `ZMod.setOf_val_lt_and_le_val_add_one_eq_singleton`: for `0 < k < n`, the last point `k - 1`
  is the only point of that arc whose successor lies outside it.
* `ZMod.natCard_fun_fin_pow`: there are `p ^ (k n)` tuples of `n` residues modulo `p ^ k`, the
  denominator of local proportions of polynomials over `ℤ / p ^ k`.
-/

public section

namespace ZMod

/-- The residues `0` and `1` modulo `m + 2` are distinct. -/
theorem zero_ne_one' (m : ℕ) : (0 : ZMod (m + 2)) ≠ 1 := by
  have : Fact (1 < m + 2) := ⟨by omega⟩
  exact zero_ne_one

/-- Modulo `n > 2`, the two neighbours `i - 1` and `i + 1` of a residue are distinct. -/
theorem sub_one_ne_add_one {n : ℕ} [Fact (2 < n)] (i : ZMod n) : i - 1 ≠ i + 1 :=
  fun h => neg_one_ne_one (add_left_cancel (a := i) ((sub_eq_add_neg i 1).symm.trans h))

/-- The representative of subtraction wraps around exactly when the subtrahend's
representative is larger. -/
theorem val_sub_eq_ite {n : ℕ} [NeZero n] (a b : ZMod n) :
    (a - b).val = if b.val ≤ a.val then a.val - b.val else n + a.val - b.val := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    -- At a successor modulus, `ZMod` uses `Fin` subtraction and `val` is `Fin.val`.
    split_ifs with h
    · exact Fin.coe_sub_iff_le.mpr h
    · exact Fin.coe_sub_iff_lt.mpr (not_le.mp h)

/-- The shift `i ↦ i + 1` of `ZMod n` is a cycle of length `n`, so its sign is `(-1) ^ (n - 1)`. -/
theorem sign_addRight_one (n : ℕ) [NeZero n] :
    Equiv.Perm.sign (Equiv.addRight (1 : ZMod n)) = (-1) ^ (n - 1) := by
  have h : (ZMod.finEquiv n).toEquiv.permCongr (finRotate n) = Equiv.addRight 1 := by
    ext i
    simp [Equiv.permCongr_apply, finRotate_apply]
  rw [← h, Equiv.Perm.sign_permCongr, sign_finRotate]

/-- Translation by a unit is conjugate to the one-step rotation and has sign `(-1)^(m-1)`. -/
theorem sign_addRight_of_isUnit {m : ℕ} [NeZero m] {a : ZMod m} (ha : IsUnit a) :
    Equiv.Perm.sign (Equiv.addRight a) = (-1) ^ (m - 1) := by
  rw [← ZMod.sign_addRight_one m]
  exact (Equiv.Perm.sign_eq_sign_of_equiv _ _ ha.unit.mulRight (by simp [add_mul])).symm

/-- `(n - 1) • i = -i` in `ZMod n` for `n ≠ 0`: negation is the `(n - 1)`-st multiple. -/
theorem sub_one_nsmul_eq_neg {n : ℕ} [NeZero n] (i : ZMod n) : (n - 1) • i = -i := by
  rw [nsmul_eq_mul, Nat.cast_sub NeZero.one_le, natCast_self, Nat.cast_one, zero_sub, neg_one_mul]

/-- For odd `n`, a finite set of residues modulo `n` that is stable under `x ↦ -x` sums to zero:
the sum is its own negative, and `x + x = 0` forces `x = 0` modulo an odd number. -/
theorem sum_eq_zero_of_forall_neg_mem {n : ℕ} (hn : Odd n) {s : Finset (ZMod n)}
    (hs : ∀ x ∈ s, -x ∈ s) : ∑ x ∈ s, x = 0 := by
  have h : ∑ x ∈ s, x = ∑ x ∈ s, -x :=
    Finset.sum_nbij' (fun x ↦ -x) (fun x ↦ -x) hs hs (by simp) (by simp) (by simp)
  rw [Finset.sum_neg_distrib, eq_neg_iff_add_eq_zero] at h
  exact (add_self_eq_zero_iff_eq_zero hn).1 h

/-- The representative of `a + b` is `a.val + b.val`, reduced once by `n` when that sum reaches
`n`. -/
theorem val_add_cases {n : ℕ} [NeZero n] (a b : ZMod n) :
    ((a + b).val = a.val + b.val ∧ a.val + b.val < n) ∨
      ((a + b).val + n = a.val + b.val ∧ n ≤ a.val + b.val) := by
  rcases lt_or_ge (a.val + b.val) n with h | h
  · exact .inl ⟨val_add_of_lt h, h⟩
  · exact .inr ⟨(val_add_val_of_le h).symm, h⟩

/-- The representative of `-a` is `n - a.val` when `a` has nonzero representative. -/
theorem val_neg_of_val_ne_zero {n : ℕ} [NeZero n] {a : ZMod n} (ha : a.val ≠ 0) :
    (-a).val = n - a.val :=
  have : NeZero a := ⟨fun h ↦ ha (by rw [h, val_zero])⟩
  val_neg_of_ne_zero a

/-- The representative of `-1` is `n - 1`. -/
theorem val_neg_one_eq_sub_one {n : ℕ} [NeZero n] : (-1 : ZMod n).val = n - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact val_neg_one m

/-- The representative of `a + 1` is `a.val + 1` when this does not reach `n`; this is the
`ZMod` form of `Fin.val_add_one_of_lt'`. -/
theorem val_add_one_of_lt {n : ℕ} {a : ZMod n} (h : a.val + 1 < n) : (a + 1).val = a.val + 1 := by
  have : Fact (1 < n) := ⟨by omega⟩
  rw [val_add_of_lt (by rwa [val_one]), val_one]

/-- For `0 < n`, the cast of `n - 1` into `ZMod n` is followed by `0`. -/
theorem natCast_sub_one_add_one {n : ℕ} (hn : 0 < n) : ((n - 1 : ℕ) : ZMod n) + 1 = 0 := by
  rw [← Nat.cast_add_one, Nat.sub_add_cancel hn, natCast_self]

/-- Distinct elements of `Fin n` have distinct residues modulo `n`. -/
theorem natCast_fin_val_injective {n : ℕ} : Function.Injective fun i : Fin n ↦ ((i : ℕ) : ZMod n) :=
  fun i j hij ↦ Fin.ext (CharP.natCast_injOn_Iio (ZMod n) n i.isLt j.isLt hij)

/-- The residue of the cyclic successor of `i : Fin n` is the residue of `i` plus one. -/
theorem natCast_finRotate {n : ℕ} (i : Fin n) :
    ((finRotate n i : ℕ) : ZMod n) = ((i : ℕ) : ZMod n) + 1 := by
  have h := Fin.coe_finRotate_pow 1 i
  rw [pow_one] at h
  rw [h, natCast_mod, Nat.cast_add_one]

/-- For `k ≤ n`, exactly `k` residues modulo `n` have a representative below `k`. The count of
its translate by `1` is `ZMod.card_filter_val_sub_one_lt`. -/
theorem ncard_setOf_val_lt {n k : ℕ} (hk : k ≤ n) : {x : ZMod n | x.val < k}.ncard = k := by
  rcases eq_or_ne n 0 with rfl | hn
  · obtain rfl := Nat.le_zero.1 hk
    simp
  have : NeZero n := ⟨hn⟩
  have himage : val '' {x : ZMod n | x.val < k} = Set.Iio k := by
    ext i
    refine ⟨fun ⟨_, hx, hxi⟩ ↦ hxi ▸ hx, fun hi ↦ ⟨i, ?_, ?_⟩⟩ <;>
      simp only [Set.mem_ofPred_eq, val_cast_of_lt (lt_of_lt_of_le (Set.mem_Iio.1 hi) hk)]
    exact hi
  rw [← Set.ncard_image_of_injective _ (val_injective n), himage, Set.ncard_Iio_nat]

/-- For `0 < k < n`, the last point `k - 1` is the only point of the arc `{x | x.val < k}` of
`ZMod n` whose successor has representative at least `k`, that is, lies outside the arc. -/
theorem setOf_val_lt_and_le_val_add_one_eq_singleton {n k : ℕ} (hk₀ : 0 < k) (hkn : k < n) :
    {x : ZMod n | x.val < k ∧ k ≤ (x + 1).val} = {((k - 1 : ℕ) : ZMod n)} := by
  have : NeZero n := ⟨by omega⟩
  ext x
  have hcast : x = ((k - 1 : ℕ) : ZMod n) ↔ x.val = k - 1 := by
    rw [← (val_injective n).eq_iff, val_cast_of_lt (by omega)]
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hcast]
  constructor
  · rintro ⟨hx, hx'⟩
    rw [val_add_one_of_lt (by omega)] at hx'
    omega
  · intro hx
    rw [val_add_one_of_lt (by omega)]
    omega

/-- There are `p ^ (k n)` tuples of `n` residues modulo `p ^ k`, counted in any semiring. -/
theorem natCard_fun_fin_pow {R : Type*} [Semiring R] (n p k : ℕ) :
    (Nat.card (Fin n → ZMod (p ^ k)) : R) = (p : R) ^ (k * n) := by
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul, Nat.cast_pow]

end ZMod
