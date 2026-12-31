/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Torsion
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Equally spaced cyclic points and periodic functions indexed by `ZMod`

Stepping from `k : ZMod N` to `k + 1` (`N ≠ 0`) either increments the canonical representative
`ZMod.val` by `1` or wraps around from `N - 1` to `0` (`ZMod.val_add_one_eq_or`). Consequently, for
equally spaced points `k.val * (L / N)` of step `L / N` in any division semiring, when `k` advances
to `k + 1`, the new point, or the new point plus `L`, is the old point plus `L / N`
(`ZMod.val_add_one_mul_div_eq_or`). In a division ring the second case is a shift by `L / N - L`.
So an `L`-periodic function `f` evaluated at `s₀ + k.val * (L / N)` takes, after `k` steps to
`k + 1`, the value of `f` at the old argument plus `L / N`
(`Function.Periodic.apply_add_val_add_one_mul_div`), and in a division ring, after `k` steps to
`k - 1`, the value of `f` at the old argument minus `L / N`
(`Function.Periodic.apply_add_val_sub_one_mul_div`).

Stepping back by a natural number `a` lowers `ZMod.val` by `a` and adds `N` once for each wrap
around, that is, for each `i < a` with `i ≡ k` (`ZMod.val_sub_natCast`).

The multiples of a unit `d : ZMod N` exhaust `ZMod N`, so a function on `ZMod N` with a unit period
is constant (`Function.Periodic.apply_eq_apply_zmod_of_isUnit`); over a prime `p` every nonzero
period is a unit (`Function.Periodic.apply_eq_apply_zmod`). Hence, when a
map `g` advances a family `u` indexed by `ZMod p` by one step, a single coincidence `u k = u l` with
`k ≠ l` makes `u` constant (`Function.Semiconj.apply_eq_apply_of_collision_zmod_add_one`); for any
`N ≠ 0`, so does a fixed point of `g` among the values
(`Function.Semiconj.apply_eq_of_isFixedPt_zmod_add_one`).

A function on `ZMod N` (`N ≠ 0`) with values in a torsion-free additive group is determined by its
differences along a unit and its total sum (`ZMod.eq_of_apply_add_sub_eq_of_sum_eq`).

The functions on `ℤ` of period `N : ℕ` are those that factor through `ZMod N`
(`Function.periodic_natCast_iff_exists_zmod`); for `N = 0` both conditions hold for every function.

## Main results

* `ZMod.val_add_one_eq_or`: `(k + 1).val = k.val + 1 ∨ (k + 1).val + N = k.val + 1` for `N ≠ 0`.
* `ZMod.one_add_val_sub_one`: `1 + (k - 1).val` is `N` if `k = 0` and `k.val` otherwise.
* `ZMod.val_sub_natCast`: `(k - a).val = k.val - a + N * #{i < a | i ≡ k}` for `N ≠ 0`.
* `ZMod.val_add_one_mul_div_eq_or`: when `k : ZMod N` advances to `k + 1`, the new value of
  `k.val * (L / N)`, or the new value plus `L`, is the old value plus `L / N`.
* `Set.Finite.eventually_forall_grid_notMem_of_prime`: in a characteristic-zero division semiring,
  grids of sufficiently large prime size avoid any finite set missing zero.
* `Function.Periodic.apply_add_val_add_one_mul_div`,
  `Function.Periodic.apply_add_val_sub_one_mul_div`: for an `L`-periodic function `f`, stepping
  `k : ZMod N` by `±1` in `f (s₀ + k.val * (L / N))` gives the value of `f` at the old argument
  `±L / N`, in a division semiring for the step `+1` and in a division ring for the step `-1`.
* `Function.periodic_natCast_iff_exists_zmod`: a function on `ℤ` has period `N : ℕ` if and only if
  it is `n ↦ g (n mod N)` for some `g` on `ZMod N`.
* `Function.Periodic.apply_eq_apply_zmod_of_isUnit`: a function on `ZMod N` with a unit period is
  constant.
* `Function.Periodic.apply_eq_apply_zmod`: a function on `ZMod p`, `p` prime, with a nonzero
  period is constant.
* `ZMod.eq_of_apply_add_sub_eq_of_sum_eq`: two functions on `ZMod N` into a torsion-free additive
  group with the same differences along a unit and the same sum are equal.
* `ZMod.injective_comp_sub`: the rotations `fun i ↦ u (i - c)` of a nonconstant function `u` on
  `ZMod p`, `p` prime, are pairwise distinct.
* `Function.Semiconj.apply_eq_of_isFixedPt_zmod_add_one`,
  `Function.Semiconj.apply_eq_apply_of_collision_zmod_add_one`: a family indexed by `ZMod N` that a
  map advances by one step is constant once, for `N ≠ 0`, one of its values is a fixed point of the
  map, or, for `N` prime, its values at two distinct indices coincide.
-/

public section

namespace ZMod

/-- Stepping by `1` in `ZMod N` (`N ≠ 0`) either increments the canonical representative
`ZMod.val` by `1` or wraps around from `N - 1` to `0` so that `(k + 1).val + N = k.val + 1`. -/
theorem val_add_one_eq_or {N : ℕ} [NeZero N] (k : ZMod N) :
    (k + 1).val = k.val + 1 ∨ (k + 1).val + N = k.val + 1 := by
  have hk : k + 1 = ((k.val + 1 : ℕ) : ZMod N) := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  by_cases hlt : k.val + 1 < N
  · exact Or.inl (by rw [hk, ZMod.val_natCast_of_lt hlt])
  · right
    have hN : k.val + 1 = N := by have := k.val_lt; omega
    rw [hk, hN, ZMod.natCast_self, ZMod.val_zero, zero_add]

/-- Stepping back by `1` in `ZMod N` (`N ≠ 0`): one more than the canonical representative of
`k - 1` is `N` if `k = 0`, and `k.val` otherwise. -/
theorem one_add_val_sub_one {N : ℕ} [NeZero N] (k : ZMod N) :
    1 + (k - 1).val = if k = 0 then N else k.val := by
  zify
  simp [ZMod.cast_sub_one]

open Finset in
/-- Stepping back by a natural number `a` in `ZMod N` (`N ≠ 0`) lowers the canonical representative
by `a`, and adds `N` once for each wrap around from `0` to `N - 1`: one for each `i < a` with
`i ≡ k`. -/
theorem val_sub_natCast {N : ℕ} [NeZero N] (k : ZMod N) (a : ℕ) :
    ((k - (a : ZMod N)).val : ℤ) = k.val - a + N * #{i ∈ range a | ((i : ℕ) : ZMod N) = k} := by
  induction a with
  | zero => simp
  | succ a ih =>
    -- the step from `k - a` to `k - (a + 1)` wraps around exactly when `a ≡ k`
    have h := one_add_val_sub_one (k - (a : ZMod N))
    simp only [sub_eq_zero, eq_comm (a := k)] at h
    rw [range_add_one, filter_insert, Nat.cast_add, Nat.cast_one, ← sub_sub]
    split_ifs at h ⊢ with hk
    · rw [hk, sub_self, val_zero, Nat.cast_zero] at ih
      rw [card_insert_of_notMem (by simp)]
      push_cast
      rw [mul_add, mul_one]
      omega
    · push_cast
      omega

/-- For equally spaced points `k.val * (L / N)` of step `L / N` in a division semiring (such as
`ℝ`), when `k : ZMod N` advances to `k + 1`, the new point, or the new point plus `L`, is the old
point plus `L / N`. In a division ring the second case is a shift by `L / N - L`. If `N` vanishes
in `𝕜`, the step `L / N` is `0` by the convention `x / 0 = 0`. -/
theorem val_add_one_mul_div_eq_or {𝕜 : Type*} [DivisionSemiring 𝕜] {N : ℕ}
    (k : ZMod N) (L : 𝕜) :
    ((k + 1).val : 𝕜) * (L / N) = (k.val : 𝕜) * (L / N) + L / N ∨
      ((k + 1).val : 𝕜) * (L / N) + L = (k.val : 𝕜) * (L / N) + L / N := by
  rcases eq_or_ne (N : 𝕜) 0 with hN0 | hN0
  · left
    simp [hN0]
  · have : NeZero N := ⟨by rintro rfl; exact hN0 Nat.cast_zero⟩
    rcases k.val_add_one_eq_or with h | h
    · left
      rw [h, Nat.cast_add, Nat.cast_one, add_one_mul]
    · right
      calc
        ((k + 1).val : 𝕜) * (L / N) + L
          = (((k + 1).val : 𝕜) + N) * (L / N) := by
            rw [add_mul, (Nat.cast_commute N (L / N)).eq, div_mul_cancel₀ L hN0]
        _ = ((k.val : 𝕜) + 1) * (L / N) := by rw [← Nat.cast_add, h, Nat.cast_add, Nat.cast_one]
        _ = (k.val : 𝕜) * (L / N) + L / N := add_one_mul _ _

end ZMod

open Filter Set in
/-- In a division semiring of characteristic zero, all sufficiently large prime grids avoid any
given finite set missing zero.
A nonzero point of a grid of size `N` cannot occur on a prime grid of size greater
than `N`, since its reduced denominator as a fraction of the period divides `N`. -/
theorem Set.Finite.eventually_forall_grid_notMem_of_prime {K : Type*} [DivisionSemiring K]
    [CharZero K] {s : Set K} (hs : s.Finite) (h0 : 0 ∉ s) (T : K) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ k : ZMod p, T * k.val / p ∉ s := by
  suffices h : ∀ᶠ p : ℕ in atTop, ∀ x ∈ s, p.Prime → ∀ k : ZMod p, T * k.val / p ≠ x from
    h.mono fun p hp hprime k hk ↦ hp _ hk hprime k rfl
  refine hs.eventually_all.2 fun x hx ↦ ?_
  have hx₀ : x ≠ 0 := ne_of_mem_of_not_mem hx h0
  by_cases h : ∃ (N : ℕ) (j : ZMod N), T * j.val / N = x
  · obtain ⟨N, j, hj⟩ := h
    obtain ⟨hm, hN⟩ := div_ne_zero_iff.mp (hj.trans_ne hx₀)
    have hT := (mul_ne_zero_iff.mp hm).1
    filter_upwards [eventually_gt_atTop N] with p hp
    intro hprime k hk
    have : NeZero p := ⟨hprime.ne_zero⟩
    have heq := ((Nat.cast_commute p (N : K)).div_eq_div_iff
      (Nat.cast_ne_zero.mpr hprime.ne_zero) hN).mp (hk.trans hj.symm)
    rw [mul_assoc, mul_assoc, mul_right_inj' hT] at heq
    have hmul : k.val * N = j.val * p := by exact_mod_cast heq
    have hd : p ∣ k.val * N := hmul ▸ dvd_mul_left p j.val
    have hk₀ := (hprime.dvd_mul.mp hd).resolve_right (Nat.not_dvd_of_pos_of_lt
      (Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp hN)) hp)
    have hz := Nat.eq_zero_of_dvd_of_lt hk₀ k.val_lt
    exact hx₀ (by simp [← hk, hz])
  · push Not at h
    exact Eventually.of_forall fun p _ ↦ h p

namespace Function

/-- For an `L`-periodic function `f` on a division semiring and equally spaced points
`s₀ + k.val * (L / N)` indexed by `k : ZMod N`, the value of `f` at the point of index `k + 1` is
the value of `f` at the point of index `k` plus `L / N`. -/
theorem Periodic.apply_add_val_add_one_mul_div {α β : Type*} [DivisionSemiring α] {f : α → β}
    {L : α} (hf : Periodic f L) {N : ℕ} (s₀ : α) (k : ZMod N) :
    f (s₀ + ((k + 1).val : α) * (L / N)) = f (s₀ + (k.val : α) * (L / N) + L / N) := by
  rcases k.val_add_one_mul_div_eq_or L with h | h
  · rw [h, add_assoc]
  · rw [← hf (s₀ + ((k + 1).val : α) * (L / N)), add_assoc s₀, h, ← add_assoc]

/-- For an `L`-periodic function `f` on a division ring and equally spaced points
`s₀ + k.val * (L / N)` indexed by `k : ZMod N`, the value of `f` at the point of index `k - 1` is
the value of `f` at the point of index `k` minus `L / N`. -/
theorem Periodic.apply_add_val_sub_one_mul_div {α β : Type*} [DivisionRing α] {f : α → β}
    {L : α} (hf : Periodic f L) {N : ℕ} (s₀ : α) (k : ZMod N) :
    f (s₀ + ((k - 1).val : α) * (L / N)) = f (s₀ + (k.val : α) * (L / N) - L / N) := by
  rcases (k - 1).val_add_one_mul_div_eq_or L with h | h
  · rw [sub_add_cancel] at h
    rw [h, ← add_assoc, add_sub_cancel_right]
  · rw [sub_add_cancel] at h
    have hsub : (s₀ + (k.val : α) * (L / N) - L / N) + L =
        s₀ + ((k - 1).val : α) * (L / N) := by
      rw [sub_add_eq_add_sub, add_assoc s₀, h, ← add_assoc, add_sub_cancel_right]
    rw [← hsub, hf]

/-- A function on `ℤ` has period `N : ℕ` if and only if it factors through `ZMod N`. -/
theorem periodic_natCast_iff_exists_zmod {α : Type*} {f : ℤ → α} {N : ℕ} :
    Periodic f (N : ℤ) ↔ ∃ g : ZMod N → α, ∀ n : ℤ, f n = g n := by
  refine ⟨fun h ↦ ⟨fun r ↦ f r.cast, fun n ↦ ?_⟩, fun ⟨g, hg⟩ n ↦ by simp [hg]⟩
  simp only [ZMod.coe_intCast, Int.emod_def, mul_comm (N : ℤ), ← smul_eq_mul,
    h.sub_zsmul_eq]

/-- A function on `ZMod N` with a period `d` that is a unit is constant: the multiples of `d`
exhaust `ZMod N`. -/
theorem Periodic.apply_eq_apply_zmod_of_isUnit {α : Type*} {N : ℕ} {u : ZMod N → α}
    {d : ZMod N} (hu : Periodic u d) (hd : IsUnit d) (k l : ZMod N) : u k = u l := by
  obtain ⟨d, rfl⟩ := hd
  have hl : k + ((ZMod.cast ((l - k) * (d⁻¹ : (ZMod N)ˣ) : ZMod N) : ℤ) : ZMod N) * d = l := by
    rw [ZMod.intCast_zmod_cast, Units.inv_mul_cancel_right, add_sub_cancel]
  rw [← hl, hu.int_mul _ k]

/-- A function on `ZMod p`, `p` prime, with a nonzero period `d` is constant: the multiples of `d`
exhaust `ZMod p`. -/
theorem Periodic.apply_eq_apply_zmod {α : Type*} {p : ℕ} [Fact p.Prime] {u : ZMod p → α}
    {d : ZMod p} (hu : Periodic u d) (hd : d ≠ 0) (k l : ZMod p) : u k = u l :=
  hu.apply_eq_apply_zmod_of_isUnit hd.isUnit k l

end Function

/-- A function `c` on `ZMod N` (`N ≠ 0`) with values in a torsion-free additive group is determined
by its differences `c (r + a) - c r` along a unit `a` and its total sum. -/
theorem ZMod.eq_of_apply_add_sub_eq_of_sum_eq {M : Type*} [AddCommGroup M] [IsAddTorsionFree M]
    {N : ℕ} [NeZero N] {a : ZMod N} (ha : IsUnit a) {c c' : ZMod N → M}
    (h : ∀ r, c (r + a) - c r = c' (r + a) - c' r) (hsum : ∑ r, c r = ∑ r, c' r) : c = c' := by
  have hper : Function.Periodic (c - c') a := fun r ↦ by
    simpa [sub_eq_sub_iff_sub_eq_sub] using h r
  have hconst (r : ZMod N) : (c - c') r = (c - c') 0 := hper.apply_eq_apply_zmod_of_isUnit ha r 0
  have hzero : (c - c') 0 = 0 := by
    have hs : ∑ r, (c - c') r = 0 := by simp [Finset.sum_sub_distrib, hsum]
    simp only [hconst, Finset.sum_const, Finset.card_univ, ZMod.card] at hs
    exact (nsmul_eq_zero_iff_right (NeZero.ne N)).1 hs
  funext r
  rw [← sub_eq_zero, ← Pi.sub_apply, hconst, hzero]

/-- A nonconstant function on `ZMod p`, `p` prime, has `p` distinct rotations: the shifts
`c ↦ fun i ↦ u (i - c)` are injective, since two equal shifts would give `u` a nonzero period. -/
theorem ZMod.injective_comp_sub {α : Type*} {p : ℕ} [Fact p.Prime] {u : ZMod p → α}
    {k l : ZMod p} (hkl : u k ≠ u l) : Function.Injective fun c i ↦ u (i - c) := by
  intro c d h
  by_contra hcd
  refine hkl (Function.Periodic.apply_eq_apply_zmod (d := d - c) (fun i ↦ ?_)
    (sub_ne_zero.2 (Ne.symm hcd)) k l)
  simpa [add_sub_assoc] using congrFun h (i + d)

namespace Function

namespace Semiconj

variable {α : Type*} {g : α → α}

/-- If a map `g` advances a family `u` indexed by `ZMod N`, `N ≠ 0`, by one step,
`u (k + 1) = g (u k)`, and one of the values `u k` is a fixed point of `g`, then every value `u l`
equals it. -/
theorem apply_eq_of_isFixedPt_zmod_add_one {N : ℕ} [NeZero N] {u : ZMod N → α}
    (hu : Semiconj u (· + 1) g) {v : α} (hv : IsFixedPt g v) {k : ZMod N} (hk : u k = v)
    (l : ZMod N) : u l = v := by
  -- `l` is reached from `k` in `(l - k).val` steps.
  have hl : k + (l - k).val • (1 : ZMod N) = l := by
    rw [nsmul_one, ZMod.natCast_zmod_val, add_sub_cancel]
  rw [← hl, ← add_right_iterate_apply, (hu.iterate_right _).eq, hk, iterate_fixed hv]

/-- If a map `g` advances a family `u` indexed by `ZMod p`, `p` prime, by one step,
`u (k + 1) = g (u k)`, then a single coincidence `u k = u l` with `k ≠ l` makes `u` constant. -/
theorem apply_eq_apply_of_collision_zmod_add_one {p : ℕ} [Fact p.Prime] {u : ZMod p → α}
    (hu : Semiconj u (· + 1) g) {k l : ZMod p} (hkl : k ≠ l) (h : u k = u l) (a b : ZMod p) :
    u a = u b := by
  refine Periodic.apply_eq_apply_zmod (d := l - k) (fun m => ?_) (sub_ne_zero.2 hkl.symm) a b
  -- Advancing the coincidence by `m - k` steps gives `u m = u (m + (l - k))`.
  have hm : ∀ c : ZMod p, c + (m - k).val • (1 : ZMod p) = c + (m - k) := fun c => by
    rw [nsmul_one, ZMod.natCast_zmod_val]
  have := congrArg g^[(m - k).val] h
  rw [← (hu.iterate_right _).eq, ← (hu.iterate_right _).eq, add_right_iterate_apply,
    add_right_iterate_apply, hm, hm, add_sub_cancel] at this
  rw [this]
  congr 1
  ring

end Semiconj

end Function
