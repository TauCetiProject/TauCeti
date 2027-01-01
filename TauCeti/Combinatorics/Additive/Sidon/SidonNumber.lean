/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Data.ZMod.Defs
public import TauCeti.Combinatorics.Additive.Sidon.UpperBound
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.LSeries.WeakPNT
import TauCeti.Combinatorics.Additive.Sidon.Singer

/-!
# The size of the largest Sidon set

`TauCeti.sidonNumber N` is the largest number of elements of a Sidon subset of `{1, …, N}`.
This file shows that it is asymptotic to `√N` (`TauCeti.sidonNumber_isEquivalent`), and that it
is at least `√N / 2` for every `N` (`TauCeti.sqrt_div_two_le_sidonNumber`).

The upper half is the Erdős–Turán–Lindström bound
`Finset.IsSidon.card_lt_sqrt_add_rpow_add_one`. The lower half comes from Singer's perfect
difference sets: for a finite field with `q` elements they are Sidon sets of `q + 1` residues
modulo `q² + q + 1`, and a Sidon set of residues modulo `m`, read through its representatives in
`[0, m)` shifted by one, is a Sidon set of integers in `{1, …, m}`
(`Finset.IsSidon.exists_subset_Icc_card_eq`), because `a + b = c + d` in `ℕ` implies it modulo
`m`. So `q² + q + 1 ≤ N` gives `q + 1 ≤ sidonNumber N` (`TauCeti.card_add_one_le_sidonNumber`).

* For the explicit bound, Bertrand's postulate gives, for `N ≥ 9` and `s = ⌊√N⌋`, a prime `q`
  with `(s - 1) / 2 < q ≤ s - 1`, so that `q² + q + 1 ≤ N` and `2 (q + 1) > √N`.
* For the asymptotic, the prime number theorem gives, for every `ε > 0` and all large `N`, a
  prime `q` with `(1 - ε)(√N - 1) < q ≤ √N - 1`, so that `sidonNumber N > (1 - ε) √N`.

## Main definitions

* `TauCeti.sidonNumber N`: the largest number of elements of a Sidon subset of `{1, …, N}`.

## Main results

* `TauCeti.exists_isSidon_sqrt_div_two_le`: `{1, …, N}` contains a Sidon set of at least
  `√N / 2` elements.
* `TauCeti.sidonNumber_lt_sqrt_add_rpow_add_one`: `sidonNumber N < √N + N^(1/4) + 1`.
* `TauCeti.sidonNumber_mul_sidonNumber_sub_one_le_two_mul`: the counting bound
  `sidonNumber N * (sidonNumber N - 1) ≤ 2 * (N - 1)`.
* `TauCeti.sidonNumber_isEquivalent`: `sidonNumber N` is asymptotic to `√N`.

## References

* K. O'Bryant, *A complete annotated bibliography of work related to Sidon sequences*, Electron.
  J. Combin., Dynamic Survey DS11 (2004), Theorem 5 and its proof, and the annotations of
  Chowla (1944) and Erdős (1944), who observed that Singer's sets and the upper bound give the
  asymptotic.
-/

public section

open Filter Asymptotics Real

namespace Finset

/-- A Sidon set of residues modulo `m` gives a Sidon set of the same size in `{1, …, m}`: its
representatives in `[0, m)`, shifted by one. -/
theorem IsSidon.exists_subset_Icc_card_eq {m : ℕ} [NeZero m] {A : Finset (ZMod m)}
    (hA : A.IsSidon) : ∃ B ⊆ Icc 1 m, B.IsSidon ∧ #B = #A := by
  refine ⟨A.image fun x => x.val + 1, ?_, hA.image fun a _ b _ c _ d _ h => ?_,
    card_image_of_injective _ fun x y h => ZMod.val_injective m (by simpa using h)⟩
  · simp only [subset_iff, mem_image, mem_Icc, forall_exists_index, and_imp]
    rintro _ x - rfl
    exact ⟨Nat.le_add_left 1 _, x.val_lt⟩
  · have := congrArg (Nat.cast : ℕ → ZMod m) (show a.val + b.val = c.val + d.val by omega)
    simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using this

end Finset

namespace TauCeti

open Finset

/-- The largest number of elements of a Sidon subset of `{1, …, N}`. -/
def sidonNumber (N : ℕ) : ℕ :=
  ((Icc 1 N).powerset.filter (IsSidon : Finset ℕ → Prop)).sup card

/-- A Sidon subset of `{1, …, N}` has at most `sidonNumber N` elements. -/
theorem _root_.Finset.IsSidon.card_le_sidonNumber {N : ℕ} {A : Finset ℕ} (hA : A.IsSidon)
    (hAN : A ⊆ Icc 1 N) : #A ≤ sidonNumber N :=
  le_sup (f := card) (mem_filter.2 ⟨mem_powerset.2 hAN, hA⟩)

/-- Some Sidon subset of `{1, …, N}` has exactly `sidonNumber N` elements. -/
theorem exists_isSidon_card_eq_sidonNumber (N : ℕ) :
    ∃ A ⊆ Icc 1 N, A.IsSidon ∧ #A = sidonNumber N := by
  obtain ⟨A, hA, h⟩ := exists_mem_eq_sup ((Icc 1 N).powerset.filter IsSidon)
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, isSidon_empty⟩⟩ card
  obtain ⟨hAN, hA⟩ := mem_filter.1 hA
  exact ⟨A, mem_powerset.1 hAN, hA, h.symm⟩

/-- `k ≤ sidonNumber N` exactly when `{1, …, N}` contains a Sidon set of at least `k`
elements. -/
theorem le_sidonNumber_iff {k N : ℕ} :
    k ≤ sidonNumber N ↔ ∃ A ⊆ Icc 1 N, A.IsSidon ∧ k ≤ #A := by
  refine ⟨fun h => ?_, fun ⟨A, hAN, hA, hk⟩ => hk.trans (hA.card_le_sidonNumber hAN)⟩
  obtain ⟨A, hAN, hA, hcard⟩ := exists_isSidon_card_eq_sidonNumber N
  exact ⟨A, hAN, hA, hcard ▸ h⟩

/-- `sidonNumber` is monotone. -/
theorem sidonNumber_mono : Monotone sidonNumber := fun _ _ hNM =>
  le_sidonNumber_iff.2 <| let ⟨A, hAN, hA, hcard⟩ := exists_isSidon_card_eq_sidonNumber _
    ⟨A, hAN.trans (Icc_subset_Icc_right hNM), hA, hcard.ge⟩

/-- The Erdős–Turán–Lindström bound for `sidonNumber`: `sidonNumber N < √N + N^(1/4) + 1`. -/
theorem sidonNumber_lt_sqrt_add_rpow_add_one (N : ℕ) :
    (sidonNumber N : ℝ) < √(N : ℝ) + (N : ℝ) ^ ((1 : ℝ) / 4) + 1 := by
  obtain ⟨A, hAN, hA, hcard⟩ := exists_isSidon_card_eq_sidonNumber N
  exact hcard ▸ hA.card_lt_sqrt_add_rpow_add_one hAN

/-- The counting bound for `sidonNumber`: `sidonNumber N * (sidonNumber N - 1) ≤ 2 * (N - 1)`. -/
theorem sidonNumber_mul_sidonNumber_sub_one_le_two_mul (N : ℕ) :
    sidonNumber N * (sidonNumber N - 1) ≤ 2 * (N - 1) := by
  obtain ⟨A, hAN, hA, hcard⟩ := exists_isSidon_card_eq_sidonNumber N
  exact hcard ▸ hA.card_mul_card_sub_one_le_two_mul hAN

/-- For a finite field with `q` elements, `q² + q + 1 ≤ N` gives `q + 1 ≤ sidonNumber N`:
Singer's perfect difference set, read in the integers, is a Sidon set of `q + 1` elements of
`{1, …, q² + q + 1}`. -/
theorem card_add_one_le_sidonNumber (k : Type*) [Field k] [Finite k] {N : ℕ}
    (hN : Nat.card k ^ 2 + Nat.card k + 1 ≤ N) : Nat.card k + 1 ≤ sidonNumber N := by
  obtain ⟨A, hcard, hA, -⟩ := exists_perfect_difference_set k
  obtain ⟨B, hBm, hB, hBA⟩ := hA.exists_subset_Icc_card_eq
  exact le_sidonNumber_iff.2 ⟨B, hBm.trans (Icc_subset_Icc_right hN), hB, (hBA.trans hcard).ge⟩

/-- For a prime `q`, `q² + q + 1 ≤ N` gives `q + 1 ≤ sidonNumber N`. -/
private theorem add_one_le_sidonNumber_of_prime {q N : ℕ} (hq : q.Prime)
    (hN : q ^ 2 + q + 1 ≤ N) : q + 1 ≤ sidonNumber N := by
  have : Fact q.Prime := ⟨hq⟩
  simpa only [Nat.card_zmod] using card_add_one_le_sidonNumber (ZMod q) (by simpa using hN)

/-- `N ≤ 4 sidonNumber N ²` for every `N`. -/
private theorem le_four_mul_sidonNumber_sq (N : ℕ) : N ≤ 4 * sidonNumber N ^ 2 := by
  -- The sets `{1}` and `{1, 2}` cover `N ≤ 8`.
  by_cases hN : N ≤ 8
  · have h₁ : 1 ≤ N → 1 ≤ sidonNumber N := fun h =>
      le_sidonNumber_iff.2 ⟨{1}, by simpa using h, isSidon_singleton 1, by simp⟩
    have h₂ : 4 ≤ N → 2 ≤ sidonNumber N := fun h =>
      le_sidonNumber_iff.2 ⟨{1, 2}, by grind [insert_subset_iff], by decide, by simp⟩
    rcases Nat.lt_or_ge N 1 with h | h
    · omega
    rcases Nat.lt_or_ge N 4 with h' | h'
    · nlinarith [h₁ h]
    · nlinarith [h₂ h']
  -- `s = ⌊√N⌋ ≥ 3`, and Bertrand's postulate gives a prime `q` with `n < q ≤ 2n` for
  -- `n = ⌊(s - 1) / 2⌋ ≥ 1`.
  set s := Nat.sqrt N
  have hs₁ : s ^ 2 ≤ N := Nat.sqrt_le' N
  have hs₂ : N < (s + 1) ^ 2 := Nat.lt_succ_sqrt' N
  have hs : 3 ≤ s := by nlinarith
  obtain ⟨q, hq, hnq, hqn⟩ := Nat.exists_prime_lt_and_le_two_mul ((s - 1) / 2) (by omega)
  have hqs : q + 1 ≤ s := by omega
  have hsq : s + 2 ≤ 2 * (q + 1) := by omega
  have := add_one_le_sidonNumber_of_prime hq (by nlinarith)
  nlinarith

/-- For every `N`, `sidonNumber N ≥ √N / 2`. -/
theorem sqrt_div_two_le_sidonNumber (N : ℕ) : √(N : ℝ) / 2 ≤ sidonNumber N := by
  rw [div_le_iff₀ two_pos, sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have : (N : ℝ) ≤ 4 * (sidonNumber N : ℝ) ^ 2 := by exact_mod_cast le_four_mul_sidonNumber_sq N
  linarith

/-- For every `N`, `{1, …, N}` contains a Sidon set of at least `√N / 2` elements. -/
theorem exists_isSidon_sqrt_div_two_le (N : ℕ) :
    ∃ A ⊆ Icc 1 N, A.IsSidon ∧ √(N : ℝ) / 2 ≤ #A := by
  obtain ⟨A, hAN, hA, hcard⟩ := exists_isSidon_card_eq_sidonNumber N
  exact ⟨A, hAN, hA, hcard ▸ sqrt_div_two_le_sidonNumber N⟩

/-- For `c < 1`, eventually `c √N < sidonNumber N`. -/
private theorem eventually_mul_sqrt_lt_sidonNumber {c : ℝ} (hc : c < 1) :
    ∀ᶠ N : ℕ in atTop, c * √(N : ℝ) < sidonNumber N := by
  -- The prime number theorem gives a prime `q` with `c (√N - 1) < q ≤ √N - 1`, so
  -- `q² + q + 1 ≤ N` and `sidonNumber N ≥ q + 1 > c √N`.
  have hx : Tendsto (fun N : ℕ => √(N : ℝ) - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1) (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hx.eventually (Nat.eventually_exists_prime_mem_Ioc_sub (sub_pos.2 hc))]
    with N ⟨q, hq, hq₁, hq₂⟩
  have hqN : ((q : ℝ) + 1) ^ 2 ≤ N :=
    (le_sqrt (by positivity) N.cast_nonneg).1 (by linarith)
  have hq : ((q + 1 : ℕ) : ℝ) ≤ sidonNumber N :=
    Nat.cast_le.2 (add_one_le_sidonNumber_of_prime hq (by exact_mod_cast (by nlinarith :
      ((q : ℝ) ^ 2 + q + 1 ≤ N))))
  push_cast at hq
  nlinarith [sqrt_nonneg (N : ℝ)]

/-- For `c > 1`, eventually `sidonNumber N < c √N`. -/
private theorem eventually_sidonNumber_lt_mul_sqrt {c : ℝ} (hc : 1 < c) :
    ∀ᶠ N : ℕ in atTop, (sidonNumber N : ℝ) < c * √(N : ℝ) := by
  -- With `t = N^(1/4)`, so that `√N = t²`, the bound is `sidonNumber N < t² + t + 1`, and
  -- `t + 1 ≤ (c - 1) t²` once `t ≥ 1` and `t ≥ 2 / (c - 1)`.
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 4)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 1, ht.eventually_ge_atTop (2 / (c - 1))] with N h₁ h₂
  have hst : √(N : ℝ) = ((N : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul N.cast_nonneg]
    norm_num
  have hc' : 0 < c - 1 := sub_pos.2 hc
  have h₃ : 2 ≤ (c - 1) * (N : ℝ) ^ ((1 : ℝ) / 4) := by
    rwa [div_le_iff₀ hc', mul_comm] at h₂
  have := sidonNumber_lt_sqrt_add_rpow_add_one N
  rw [hst] at this ⊢
  nlinarith

/-- **The size of the largest Sidon set.** The largest Sidon subset of `{1, …, N}` has
asymptotically `√N` elements. -/
theorem sidonNumber_isEquivalent :
    (fun N : ℕ => (sidonNumber N : ℝ)) ~[atTop] fun N : ℕ => √(N : ℝ) := by
  have hpos : ∀ᶠ N : ℕ in atTop, 0 < √(N : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact sqrt_pos.2 (by exact_mod_cast hN)
  rw [isEquivalent_iff_tendsto_one (hpos.mono fun _ h => h.ne')]
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · filter_upwards [eventually_mul_sqrt_lt_sidonNumber hc, hpos] with N h hN
    exact (lt_div_iff₀ hN).2 h
  · filter_upwards [eventually_sidonNumber_lt_mul_sqrt hc, hpos] with N h hN
    exact (div_lt_iff₀ hN).2 h

end TauCeti
