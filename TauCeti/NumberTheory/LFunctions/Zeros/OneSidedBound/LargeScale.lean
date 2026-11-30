/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Sparsity
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.DigitBox.Asymptotic
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Ranks
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Scales

/-!
# Simultaneous choice of ranks and cutoffs

The large cutoff must be rounded to a multiple of the cyclotomic order at the very same
rank used to choose the sparse places and the level primes. The least dyadic rank fixes
that order as a function of the initial cutoff, so the polynomial bound for the order
can be used in the rounding theorem without changing the rank. The digit box for the
sparse places must fit in that tower, with a cardinality budget paid by the same rounded
cutoff.

`Parameters.eventually_exists_admissible_sparse_labels` supplies the marked labels at
these cutoffs and ranks using `Parameters.exists_large_sparse_place_labels`.

The choices are those of `New.eventually_exists_data_of_isAdmissibleData` in
`grh/src/New/Reduction/Data/Existence.lean` in [lsernau/grh-lean][short-proof]
(Apache 2.0, Copyright 2026 Anthropic, PBC).

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/Reduction/Data/Existence.lean
-/

public section

open Filter Real

namespace TauCeti.OneSidedBound.Parameters

/-- For `0 < ε < 1 / 100` and every sufficiently large integer `x`, the least dyadic chain
length and least ternary target rank admit the prescribed separated cutoffs. In particular
`b` is rounded to a multiple of `q₁ * x₁` for the tower determined by that chain length.
The same tower satisfies the sparsity threshold and the search-modulus bound for the level primes.
A fixed digit dimension `n` works at all sufficiently large cutoffs; at each cutoff the
dyadic side length `H` fits modulo `2 ^ s` and its sphere-count lower bound, multiplied by `log b`,
covers the tower degree. The real parameter `C` is the required lower bound for `log (log b)`. -/
theorem eventually_exists_admissible_ranks_and_scales (P : Parameters) (C : ℝ) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε < 1 / 100) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ x : ℕ in atTop, ∃ e e' x₁ b H : ℕ,
      let m : ℕ := 2 ^ e
      let r : ℕ := 3 ^ e'
      let s := 22 * e
      0 < e ∧ 0 < e' ∧
        IsLeast {u : ℕ | (∃ i : ℕ, u = 2 ^ i) ∧ √(x : ℝ) ≤ u} m ∧
        IsLeast {u : ℕ | (∃ i : ℕ, u = 3 ^ i) ∧ x ^ 5 ≤ u} r ∧
        (m : ℝ) < 2 * √(x : ℝ) ∧ r < 3 * x ^ 5 ∧
        (s : ℝ) ≤ 32 * log (x : ℝ) ∧ P.q₁ s ≤ x ^ 12 ∧
        P.q₂ s ≤ x ^ (33 * (P.q₀ * P.d)) ∧
        2 * l₀ s * ((r + 1 - m) * (5 * r) + 1) < 2 ^ s ∧
        x₁ = ⌊exp ((x : ℝ) ^ (ε / 6))⌋₊ ∧ 0 < x₁ ∧ 0 < b ∧
        IsLeast {n : ℕ | P.q₁ s * x₁ ∣ n ∧ exp ((x : ℝ) ^ ε) < (n : ℝ)} b ∧
        (x : ℝ) ^ (ε / 6) - 1 ≤ log x₁ ∧
        (x : ℝ) ^ ε ≤ log b ∧ log b ≤ (x : ℝ) ^ ε + 1 ∧
        C ≤ log (log b) ∧ (log b) ^ (100 : ℕ) ≤ x ∧
        x ^ (10 ^ 6) ≤ x₁ ∧ x₁ ^ (10 ^ 6) ≤ b ∧ (log x₁) ^ (6 : ℕ) ≤ log b ∧
        0 < H ∧ (2 * l₀ s * H) ^ n ≤ 2 ^ s ∧
        (towerDeg s : ℝ) ≤ ((H : ℝ) ^ n / (n * H ^ 2)) * log b ∧ ∃ k : ℕ, H = 2 ^ k := by
  have hranks := eventually_exists_admissible_ranks P.q₀ P.d P.q₀_pos
  have hcanonical : ∀ (x e : ℕ),
      IsLeast {u : ℕ | (∃ i : ℕ, u = 2 ^ i) ∧ √(x : ℝ) ≤ u} (2 ^ e) →
        e = Nat.clog 4 x := by
    intro x e hm
    have hsq (i : ℕ) : ((2 ^ i : ℕ) : ℝ) ^ 2 = ((4 ^ i : ℕ) : ℝ) := by
      push_cast
      rw [← pow_mul, pow_mul']
      norm_num
    have hmem (i : ℕ) : √(x : ℝ) ≤ ((2 ^ i : ℕ) : ℝ) ↔ x ≤ 4 ^ i := by
      rw [sqrt_le_iff, hsq, and_iff_right (Nat.cast_nonneg _), Nat.cast_le]
    let f := Nat.clog 4 x
    have hef : (2 ^ e : ℕ) ≤ 2 ^ f :=
      hm.2 ⟨⟨f, rfl⟩, (hmem f).mpr (Nat.le_pow_clog (by decide) x)⟩
    exact le_antisymm ((pow_le_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp hef)
      ((Nat.clog_le_iff_le_pow (by decide)).mpr ((hmem e).mp hm.1.2))
  let q (x : ℕ) := P.q₁ (22 * Nat.clog 4 x)
  have hq : ∀ᶠ x : ℕ in atTop, (q x : ℝ) ≤ (x : ℝ) ^ (12 : ℝ) := by
    filter_upwards [hranks] with x ⟨e, _, _, _, hm, _, _, _, _, _, _, hq₁, _, _⟩
    rw [← Nat.cast_ofNat (R := ℝ) (n := 12), Real.rpow_natCast]
    exact_mod_cast (by simpa only [q, ← hcanonical x e hm, q₁_def, towerDeg_def, l₀_def] using hq₁ :
      q x ≤ x ^ 12)
  have hscales := eventually_exists_admissible_scales (C := C) hε (10 ^ 6) (10 ^ 6) 100
    (by norm_num; linarith only [hε']) (Eventually.of_forall fun x ↦ P.q₁_pos _) hq
  obtain ⟨n, hn, hbox⟩ := eventually_exists_sparse_place_digit_bound hε
  refine ⟨n, hn, ?_⟩
  filter_upwards [hranks, hscales, tendsto_natCast_atTop_atTop.eventually hbox] with x hr hs hdigit
  obtain ⟨e, e', he, he', hm, hr, hm', hr', hlog, hlo, _, hq₁, hq₂, hsparse⟩ := hr
  rw [← hcanonical x e hm] at hs
  obtain ⟨x₁, b, hx₁, hx₁pos, hbpos, hleast, hlogx₁, hlogb, hlogb', hC, hb, hxx₁,
    hx₁b, hlogs⟩ := hs
  have horder : P.q₁ (22 * e) ≤ x ^ 12 := by
    simpa only [q₁_def, towerDeg_def, l₀_def] using hq₁
  have hup : 2 ^ (22 * e) ≤ P.q₁ (22 * e) := by
    have hfactor : 0 < P.q₀ * (3 * l₀ (22 * e)) :=
      Nat.mul_pos P.q₀_pos (by rw [l₀_def]; positivity)
    rw [q₁_def, towerDeg_def, ← mul_assoc]
    exact Nat.le_mul_of_pos_left _ hfactor
  obtain ⟨H, hH, hfit, hcard, hdyadic⟩ := hdigit (22 * e) (b : ℝ) (by exact_mod_cast hlo)
    (by exact_mod_cast hup.trans horder) hlogb
  exact ⟨e, e', x₁, b, H, he, he', hm, hr, hm', hr', hlog, horder,
    by simpa only [q₂_def] using hq₂, by simpa only [l₀_def] using hsparse,
    hx₁, hx₁pos, hbpos, hleast, hlogx₁, hlogb, hlogb', hC, hb, hxx₁, hx₁b, hlogs, hH, hfit, hcard,
    hdyadic⟩

/-- For `0 < ε < 1 / 100`, at each sufficiently large integer `x` the least dyadic and
ternary ranks and the rounded cutoffs admit a family of units modulo `P.q₁ (22 * e)` whose
reductions modulo `P.q₀` are `-1`. The family has size at least `towerDeg (22 * e) / log b`
and is sparse up to the product of the source rank and row step.
The search modulus and the cutoffs use the same tower exponent `22 * e`.
The large cutoff also satisfies `C ≤ log (log b)`.
See `New.Parameters.exists_isSparse_of_ranks` in [lsernau/grh-lean][short-proof]
(Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem eventually_exists_admissible_sparse_labels (P : Parameters) (C : ℝ) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε < 1 / 100) :
    ∀ᶠ x : ℕ in atTop, ∃ (e e' x₁ b : ℕ) (S : Finset (ZMod (P.q₁ (22 * e)))ˣ),
      0 < e ∧ 0 < e' ∧
        IsLeast {u : ℕ | (∃ i : ℕ, u = 2 ^ i) ∧ √(x : ℝ) ≤ u} (2 ^ e) ∧
        IsLeast {u : ℕ | (∃ i : ℕ, u = 3 ^ i) ∧ x ^ 5 ≤ u} (3 ^ e') ∧
        (2 : ℝ) ^ e < 2 * √(x : ℝ) ∧ 3 ^ e' < 3 * x ^ 5 ∧
        ((22 * e : ℕ) : ℝ) ≤ 32 * log (x : ℝ) ∧ P.q₁ (22 * e) ≤ x ^ 12 ∧
        P.q₂ (22 * e) ≤ x ^ (33 * (P.q₀ * P.d)) ∧
        x₁ = ⌊exp ((x : ℝ) ^ (ε / 6))⌋₊ ∧ 0 < x₁ ∧ 0 < b ∧
        IsLeast {n : ℕ | P.q₁ (22 * e) * x₁ ∣ n ∧ exp ((x : ℝ) ^ ε) < (n : ℝ)} b ∧
        (x : ℝ) ^ (ε / 6) - 1 ≤ log x₁ ∧
        (x : ℝ) ^ ε ≤ log b ∧ log b ≤ (x : ℝ) ^ ε + 1 ∧
        C ≤ log (log b) ∧ (log b) ^ (100 : ℕ) ≤ x ∧
        x ^ (10 ^ 6) ≤ x₁ ∧ x₁ ^ (10 ^ 6) ≤ b ∧ (log x₁) ^ (6 : ℕ) ≤ log b ∧
        P.IsSparse (22 * e) ((3 ^ e' + 1 - 2 ^ e) * (5 * 3 ^ e')) S ∧
        (∀ σ ∈ S, ZMod.unitsMap (P.q₀_dvd_q₁ (22 * e)) σ = -1) ∧
        (towerDeg (22 * e) : ℝ) ≤ (S.card : ℝ) * log b := by
  obtain ⟨_, _, hscales⟩ := P.eventually_exists_admissible_ranks_and_scales C hε hε'
  filter_upwards [hscales] with x hx
  obtain ⟨e, e', x₁, b, H, he, he', hm, hr, hm', hr', hs, hq₁, hq₂, hcutoff,
    hx₁, hx₁pos, hbpos, hleast, hlogx₁, hlogb, hlogb', hC, hb, hxx₁, hx₁b, hlogs,
    _, hfit, hbudget, _⟩ := hx
  obtain ⟨S, hcard, hSparse, hclass⟩ := P.exists_large_sparse_place_labels hfit hcutoff
  have hmcast : (2 : ℝ) ^ e < 2 * √(x : ℝ) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hm'
  have hsize : (towerDeg (22 * e) : ℝ) ≤ (S.card : ℝ) * log b := by
    exact hbudget.trans (mul_le_mul_of_nonneg_right hcard (Real.log_natCast_nonneg b))
  exact ⟨e, e', x₁, b, S, he, he', hm, hr, hmcast, hr', hs, hq₁, hq₂,
    hx₁, hx₁pos, hbpos, hleast, hlogx₁, hlogb, hlogb', hC, hb, hxx₁, hx₁b, hlogs,
    hSparse, hclass, hsize⟩

end TauCeti.OneSidedBound.Parameters
