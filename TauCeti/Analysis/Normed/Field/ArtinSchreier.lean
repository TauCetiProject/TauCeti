/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.PurelyInseparable.Exponent
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

import TauCeti.Analysis.Normed.Field.Powers
import TauCeti.FieldTheory.Perfect

/-!
# The Artin–Schreier image in a complete normed field

Let `L` be a complete normed field of characteristic `p` and `℘(c) = c ^ p - c`. The image `℘(L)` is
the group whose quotient `L ⧸ ℘(L)` classifies the cyclic extensions of `L` of degree `p`. It is
large, as it contains a neighbourhood of zero, but this file shows that it is thin far from zero:
if `b * z ^ p ∈ ℘(L)` for elements `z` of arbitrarily large norm, then `b` is a `p`-th power.

Suppose that `L` is an extension of an imperfect subfield `K` with nontrivial norm. If a line
`K • d` lies in `℘(L)`, then its elements are `p`-th powers whose `p`-th roots again lie in `℘(L)`,
so they have `p ^ n`-th roots in `L` for all `n`. If `d ≠ 0`, then so do the elements of `K`, which
is impossible if for example `L / K` is finite; so in that case `℘(L)` contains no nonzero line. For
a `K`-automorphism `σ` of `L` and `d = σ a - a`, this shows that `σ` acts nontrivially on
`L ⧸ ℘(L)` unless it is the identity.

## Main results

* `TauCeti.exists_pow_eq_of_forall_exists_pow_sub_self_eq`: `b` is a `p`-th power if `b * z ^ p`
  lies in the Artin–Schreier image for `z` of arbitrarily large norm.
* `TauCeti.exists_pow_eq_smul_of_forall_exists_pow_sub_self_eq_smul`: the elements of a `K`-line in
  the Artin–Schreier image have `p ^ n`-th roots for all `n`.
* `TauCeti.eq_zero_of_forall_exists_pow_sub_self_eq_smul`: the Artin–Schreier image contains no
  nonzero `K`-line.
-/

public section

namespace TauCeti

/-- A solution `c` of `c ^ n - c = b * z ^ n` with `1 < n` and `1 ≤ ‖z‖` grows at most linearly
in `‖z‖`. -/
theorem norm_le_mul_of_pow_sub_self_eq {L : Type*} [NormedDivisionRing L] {n : ℕ} (hn : 1 < n)
    {b c z : L} (hz : 1 ≤ ‖z‖) (h : c ^ n - c = b * z ^ n) : ‖c‖ ≤ (‖b‖ + 1) * ‖z‖ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain hcz | hzc := le_total ‖c‖ ‖z‖
  · exact hcz.trans (le_mul_of_one_le_left (norm_nonneg z) (by simp))
  have hc : 1 ≤ ‖c‖ := hz.trans hzc
  refine le_of_mul_le_mul_right ?_ (pow_pos (one_pos.trans_le hc) (m + 1))
  calc ‖c‖ * ‖c‖ ^ (m + 1) = ‖b * z ^ (m + 2) + c‖ := by
        rw [← h, sub_add_cancel, norm_pow, pow_succ' _ (m + 1)]
    _ ≤ ‖b‖ * (‖z‖ * ‖z‖ ^ (m + 1)) + 1 * ‖c‖ ^ (m + 1) := by
        grw [norm_add_le, norm_mul, norm_pow, pow_succ' _ (m + 1), one_mul,
          ← le_self_pow₀ hc m.succ_ne_zero]
    _ ≤ ‖b‖ * (‖z‖ * ‖c‖ ^ (m + 1)) + ‖z‖ * ‖c‖ ^ (m + 1) := by gcongr
    _ = (‖b‖ + 1) * ‖z‖ * ‖c‖ ^ (m + 1) := by ring

section CompleteSpace

variable {L : Type*} [NormedField L] [CompleteSpace L] {p : ℕ} [Fact p.Prime] [CharP L p]

/-- In a complete normed field of characteristic `p`, if `b * z ^ p` has the form `c ^ p - c` for
elements `z` of arbitrarily large norm, then `b` is a `p`-th power. Indeed `(c / z) ^ p` differs
from `b` by `c / z ^ p`, which tends to zero, and the `p`-th powers are closed. -/
theorem exists_pow_eq_of_forall_exists_pow_sub_self_eq {b : L}
    (h : ∀ R : ℝ, ∃ z c : L, R < ‖z‖ ∧ c ^ p - c = b * z ^ p) : ∃ a : L, a ^ p = b := by
  suffices b ∈ Set.range (frobenius L p) by simpa [frobenius_def] using this
  rw [← (isClosed_range_frobenius p).closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨z, c, hz, hc⟩ := h (max 1 ((‖b‖ + 1) / ε))
  have hz1 : 1 < ‖z‖ := (le_max_left _ _).trans_lt hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp (one_pos.trans hz1)
  have hzε : (‖b‖ + 1) / ε < ‖z‖ := (le_max_right _ _).trans_lt hz
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hsub : (c / z) ^ p - b = c / z ^ p := by
    rw [div_pow, eq_div_iff (pow_ne_zero p hz0), sub_mul, div_mul_cancel₀ _ (pow_ne_zero p hz0),
      ← hc, sub_sub_cancel]
  refine ⟨_, ⟨c / z, rfl⟩, ?_⟩
  rw [dist_comm, dist_eq_norm, frobenius_def, hsub, norm_div, norm_pow]
  calc ‖c‖ / ‖z‖ ^ p ≤ (‖b‖ + 1) * ‖z‖ / ‖z‖ ^ 2 := by
        gcongr
        exacts [norm_le_mul_of_pow_sub_self_eq hp hz1.le hc, hz1.le, hp]
    _ = (‖b‖ + 1) / ‖z‖ := by field_simp
    _ < ε := by rwa [div_lt_comm₀ (by positivity) hε]

variable {K : Type*} [NontriviallyNormedField K] [NormedAlgebra K L]

/-- Let `L` be a complete normed field of characteristic `p` over a nontrivially normed field `K`.
If every `K`-multiple of `d : L` has the form `c ^ p - c`, then every `K`-multiple of `d` has a
`p ^ n`-th root in `L`, for every `n`, and that root again has the form `c ^ p - c`. -/
theorem exists_pow_eq_smul_of_forall_exists_pow_sub_self_eq_smul {d : L}
    (h : ∀ y : K, ∃ c : L, c ^ p - c = y • d) (n : ℕ) (y : K) :
    ∃ c : L, (c ^ p - c) ^ p ^ n = y • d := by
  induction n generalizing y with
  | zero => simpa using h y
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih y
    -- `z ^ p * (c ^ p - c)` is the `p ^ n`-th root of a multiple of `d`, for every `z` in `K`.
    obtain ⟨b, hb⟩ : ∃ b : L, b ^ p = c ^ p - c := by
      refine exists_pow_eq_of_forall_exists_pow_sub_self_eq fun R ↦ ?_
      obtain ⟨z, hz⟩ := NormedField.exists_lt_norm K R
      obtain ⟨e, he⟩ := ih ((z ^ p) ^ p ^ n * y)
      refine ⟨algebraMap K L z, e, by rwa [norm_algebraMap'], iterateFrobenius_inj L p n ?_⟩
      rw [iterateFrobenius_def, iterateFrobenius_def, he, mul_pow, hc, mul_smul, Algebra.smul_def,
        map_pow, map_pow, mul_comm]
    -- `b` differs from `b ^ p = c ^ p - c` by `b ^ p - b`.
    refine ⟨c - b, ?_⟩
    have hcb : (c - b) ^ p - (c - b) = b := by
      rw [sub_pow_char]
      linear_combination -hb
    rw [hcb, pow_succ', pow_mul, hb, hc]

/-- **The Artin–Schreier image contains no line.** Let `L` be an extension of an imperfect
nontrivially normed field `K` of characteristic `p`, complete for a norm extending that of `K`. If
every `K`-multiple of `d : L` has the form `c ^ p - c` with `c : L`, then `d = 0`.

The purely inseparable elements of `L` over `K` are required to have bounded exponent, which holds
when `L / K` is finite and also when it is separable. Perfect fields `K` have to be excluded:
`X ^ p - X - a` always has a root in an algebraically closed field. -/
theorem eq_zero_of_forall_exists_pow_sub_self_eq_smul
    [IsPurelyInseparable.HasExponent K (perfectClosure K L)] (hK : ¬ PerfectField K) {d : L}
    (h : ∀ y : K, ∃ c : L, c ^ p - c = y • d) : d = 0 := by
  have : CharP K p := (algebraMap K L).charP (algebraMap K L).injective p
  by_contra hd
  obtain ⟨-, t, ht⟩ := prime_and_exists_forall_pow_ne_of_not_perfectField p hK
  obtain ⟨n, hn⟩ := (IsPurelyInseparable.hasExponent_iff' K (perfectClosure K L) p).1 ‹_›
  -- The quotient `x` of `p ^ (n + 1)`-th roots of `t • d` and `d` is such a root of `t`.
  obtain ⟨a, ha⟩ := exists_pow_eq_smul_of_forall_exists_pow_sub_self_eq_smul h (n + 1) t
  obtain ⟨e, he⟩ := exists_pow_eq_smul_of_forall_exists_pow_sub_self_eq_smul h (n + 1) 1
  set x := (a ^ p - a) / (e ^ p - e)
  have hx : x ^ p ^ (n + 1) = algebraMap K L t := by
    rw [div_pow, ha, he, one_smul, Algebra.smul_def, mul_div_cancel_right₀ _ hd]
  -- By the choice of `n`, already `x ^ p ^ n` lies in `K`, and it is a `p`-th root of `t`.
  obtain ⟨b, hb⟩ := hn ⟨x, (mem_perfectClosure_iff_pow_mem p).2 ⟨n + 1, t, hx.symm⟩⟩
  replace hb : algebraMap K L b = x ^ p ^ n := by
    simpa only [map_pow, IntermediateField.algebraMap_apply,
      IntermediateField.coe_algebraMap_apply] using congrArg (algebraMap (perfectClosure K L) L) hb
  exact ht b ((algebraMap K L).injective (by rw [map_pow, hb, ← pow_mul, ← pow_succ, hx]))

end CompleteSpace

end TauCeti
