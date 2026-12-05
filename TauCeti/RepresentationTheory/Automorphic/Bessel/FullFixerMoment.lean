/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Second moments over a full set of Bessel frame fixers

Fixing a frame vector at all `f` chosen places puts the nonscalar reductions in the range of
the many-meeting-place estimate. The scalar cosets have a separate cardinality bound. This
file combines the two contributions with the error from expanding the squares, giving the
full-assignment estimate for concentration on intersections of local fixers.

The estimates follow `New.Filling.secondMoment_fixer_univ_le` in
`New/Spanning/Unfolding/MomentBounds.lean` of [lsernau/grh-lean][short-proof] (revision `72fead1`).

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead1/grh/src
-/

public section

open Finset Real

namespace TauCeti.Bessel

/-- The gap between `11kf` and `6kf` pays for the scalar cosets and the identity error. -/
private theorem scalar_coset_budget {b I C : ℝ} {M k f : ℕ} (hb : 8 ≤ b) (hI : 0 ≤ I)
    (hM : (M : ℝ) ≤ b ^ 23) (hrank : 23 * f + 1 ≤ 5 * (k * f))
    (hid : b ^ (11 * (k * f)) * I ≤ C) :
    8 * max 1 ((M : ℝ) ^ f) * I ≤ C / b ^ (6 * (k * f)) := by
  have hb₁ : 1 ≤ b := by linarith
  have hM' : max 1 ((M : ℝ) ^ f) ≤ (b ^ 23) ^ f :=
    max_le (one_le_pow₀ (one_le_pow₀ hb₁)) (pow_le_pow_left₀ (Nat.cast_nonneg _) hM _)
  have hscale : 8 * max 1 ((M : ℝ) ^ f) ≤ b ^ (5 * (k * f)) := by
    calc
      _ ≤ b * (b ^ 23) ^ f := by gcongr
      _ = b ^ (23 * f + 1) := by rw [← pow_mul, ← pow_succ']
      _ ≤ _ := pow_le_pow_right₀ hb₁ hrank
  apply (le_div_iff₀ (by positivity)).2
  calc
    _ = (8 * max 1 ((M : ℝ) ^ f)) * b ^ (6 * (k * f)) * I := by ring
    _ ≤ b ^ (5 * (k * f)) * b ^ (6 * (k * f)) * I := by gcongr
    _ = b ^ (11 * (k * f)) * I := by rw [← pow_add]; congr 2; omega
    _ ≤ _ := hid

/-- After fixing vectors at every chosen place, the link bound saves an extra `b^(2kf)`. -/
private theorem meeting_place_budget {b p C : ℝ} {n : ℕ} (hb : 8 ≤ b) (hC : 0 ≤ C)
    (hn : 0 < n) (hp : b ^ 10 ≤ p) :
    (b ^ 2 / p) ^ n * C ≤ C / b ^ (6 * n) / 8 := by
  have hb₁ : 1 ≤ b := by linarith
  have hb₀ : 0 < b := by linarith
  have hp₀ : 0 < p := (pow_pos hb₀ 10).trans_le hp
  have hpow : b ^ (6 * n) * 8 ≤ b ^ (10 * n) / b ^ (2 * n) := by
    apply (le_div_iff₀ (by positivity)).2
    calc
      _ = (b ^ (6 * n) * b ^ (2 * n)) * 8 := by ring
      _ = b ^ (8 * n) * 8 := by rw [← pow_add]; congr 2; omega
      _ ≤ b ^ (8 * n) * b ^ (2 * n) :=
        mul_le_mul_of_nonneg_left (hb.trans (by
          simpa using pow_le_pow_right₀ hb₁ (show 1 ≤ 2 * n by omega))) (by positivity)
      _ = _ := by rw [← pow_add]; congr 1; omega
  calc
    _ ≤ (b ^ 2 / b ^ 10) ^ n * C := by gcongr
    _ = C / (b ^ (10 * n) / b ^ (2 * n)) := by
      rw [div_pow, ← pow_mul, ← pow_mul, div_div_eq_mul_div, mul_comm C, div_mul_eq_mul_div]
    _ ≤ C / (b ^ (6 * n) * 8) := div_le_div_of_nonneg_left hC (by positivity) hpow
    _ = _ := (div_div _ _ _).symm

/-- Let `F` be a set of reductions fixing a frame vector at each of `f` places, and `S` the
scalar cosets. A scalar mass bound and the square-root bound on `F \ S` imply that the mass
on `F` is at most the main second moment `C` divided by `b^(6kf)`. Here `M` is the product of
the two level primes and `k` is the source rank. The nonscalar bound uses the many-meeting-place
contribution `(b² / p)^(kf) C` and the expansion error `√I / b^15`, where `I` is the identity
second moment and `p` is the first level prime. -/
theorem sum_secondMoment_le_of_full_fixer {G : Type*} [DecidableEq G] (F S : Finset G)
    (β : G → ℝ) {b p I C : ℝ} {M k f : ℕ}
    (hb : 8 ≤ b) (hI : 0 ≤ I) (hM : (M : ℝ) ≤ b ^ 23)
    (hp : b ^ 10 ≤ p) (hrank : 23 * f + 1 ≤ 5 * (k * f))
    (hid : b ^ (11 * (k * f)) * I ≤ C)
    (hscalar : ∑ g ∈ F ∩ S, β g ≤ 2 * (M : ℝ) ^ f * I)
    (hoff : √(∑ g ∈ F \ S, β g) ≤ √((b ^ 2 / p) ^ (k * f) * C) + √I / b ^ 15) :
    ∑ g ∈ F, β g ≤ C / b ^ (6 * (k * f)) := by
  have hb₁ : 1 ≤ b := by linarith
  have hC : 0 ≤ C := (by positivity : 0 ≤ b ^ (11 * (k * f)) * I).trans hid
  let T := C / b ^ (6 * (k * f))
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hs : 8 * max 1 ((M : ℝ) ^ f) * I ≤ T := scalar_coset_budget hb hI hM hrank hid
  have hscalar' : 8 * (M : ℝ) ^ f * I ≤ T := by
    exact le_trans (by gcongr; exact le_max_right _ _) hs
  have hI' : I ≤ T / 8 := by
    apply (le_div_iff₀ (by norm_num)).2
    refine le_trans ?_ hs
    calc
      I * 8 = 8 * 1 * I := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  have hp₀ : 0 < p := (by positivity : 0 < b ^ 10).trans_le hp
  have hf : (b ^ 2 / p) ^ (k * f) * C ≤ T / 8 :=
    meeting_place_budget hb hC (by omega) hp
  have hcut : (√I / b ^ 15) ^ 2 ≤ I := by
    rw [div_pow, sq_sqrt hI]
    exact div_le_self hI (one_le_pow₀ (one_le_pow₀ hb₁))
  have hrest : (∑ g ∈ F \ S, β g) ≤ T / 2 := by
    by_cases hβ : 0 ≤ ∑ g ∈ F \ S, β g
    · have hL : 0 ≤ (b ^ 2 / p) ^ (k * f) * C := by positivity
      calc
        _ = (√(∑ g ∈ F \ S, β g)) ^ 2 := (sq_sqrt hβ).symm
        _ ≤ (√((b ^ 2 / p) ^ (k * f) * C) + √I / b ^ 15) ^ 2 := by gcongr
        _ ≤ 2 * (√((b ^ 2 / p) ^ (k * f) * C) ^ 2 + (√I / b ^ 15) ^ 2) := add_sq_le
        _ = 2 * ((b ^ 2 / p) ^ (k * f) * C + (√I / b ^ 15) ^ 2) := by rw [Real.sq_sqrt hL]
        _ ≤ T / 2 := by linarith
    · exact (le_of_not_ge hβ).trans (by positivity)
  rw [← sum_inter_add_sum_sdiff F S β]
  linarith only [hrest, hscalar, hscalar', hT]

end TauCeti.Bessel
