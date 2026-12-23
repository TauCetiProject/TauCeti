/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.Separable

import TauCeti.Analysis.Normed.Field.Powers
import TauCeti.FieldTheory.Perfect
import TauCeti.FieldTheory.PurelyInseparable.Basic

/-!
# The Artin–Schreier image in a complete normed field

Let `L` be a complete normed field of characteristic `p` and `℘(c) = c ^ p - c`. The image `℘(L)` is
the group whose quotient `L ⧸ ℘(L)` classifies the cyclic extensions of `L` of degree `p`. It is
large, as it contains a neighbourhood of zero, but this file shows that it is thin far from zero:
if `b * z ^ p ∈ ℘(L)` for elements `z` of arbitrarily large norm, then `b` is a `p`-th power.

Suppose that `L` is separable over an imperfect subfield `K` with nontrivial norm. Then not all
elements of `K` become `p`-th powers in `L`, so no line `K • d` with `d ≠ 0` lies in `℘(L)`. For a
`K`-automorphism `σ` of `L` and `d = σ a - a`, this shows that `σ` acts nontrivially on `L ⧸ ℘(L)`
unless it is the identity.

## Main results

* `TauCeti.exists_pow_eq_of_forall_exists_pow_sub_self_eq`: `b` is a `p`-th power if `b * z ^ p`
  lies in the Artin–Schreier image for `z` of arbitrarily large norm.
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

end CompleteSpace

/-- **The Artin–Schreier image contains no line.** Let `L` be a separable extension of an imperfect
nontrivially normed field `K` of characteristic `p`, complete for a norm extending that of `K`. If
every `K`-multiple of `d : L` has the form `c ^ p - c` with `c : L`, then `d = 0`.

Perfect fields have to be excluded: `X ^ p - X - a` always has a root in an algebraically closed
field. -/
theorem eq_zero_of_forall_exists_pow_sub_self_eq_smul {K L : Type*} [NontriviallyNormedField K]
    [NormedField L] [CompleteSpace L] [NormedAlgebra K L] [Algebra.IsSeparable K L]
    {p : ℕ} [Fact p.Prime] [CharP K p] (hK : ¬ PerfectField K) {d : L}
    (h : ∀ y : K, ∃ c : L, c ^ p - c = y • d) : d = 0 := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  by_contra hd
  have key (y : K) : ∃ a : L, a ^ p = y • d := by
    refine exists_pow_eq_of_forall_exists_pow_sub_self_eq fun R ↦ ?_
    obtain ⟨z, hz⟩ := NormedField.exists_lt_norm K R
    obtain ⟨c, hc⟩ := h (z ^ p * y)
    refine ⟨algebraMap K L z, c, by rwa [norm_algebraMap'], ?_⟩
    rw [hc, Algebra.smul_def, Algebra.smul_def, map_mul, map_pow]
    ring
  obtain ⟨-, t, ht⟩ := prime_and_exists_forall_pow_ne_of_not_perfectField p hK
  obtain ⟨a, ha⟩ := key t
  obtain ⟨e, he⟩ := key 1
  have hae : (a / e) ^ p = algebraMap K L t := by
    rw [div_pow, ha, he, one_smul, Algebra.smul_def, mul_div_cancel_right₀ _ hd]
  -- `a / e` is a `p`-th root of `t` which is separable over `K`, so it lies in `K`.
  obtain ⟨b, hb⟩ := (Algebra.IsSeparable.isSeparable K (a / e)).mem_range_algebraMap_of_pow_mem
    (p := p) (n := 1) ⟨t, by rw [pow_one, hae]⟩
  exact ht b ((algebraMap K L).injective (by rw [map_pow, hb, hae]))

end TauCeti
