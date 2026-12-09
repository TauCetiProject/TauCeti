/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.NumberTheory.Height.FamilyOverPairs.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.Basic

/-!
# Inverse squared norms from test pairings

To bound the inverse squared norm of a family of theta lifts, test each lift at a
prime-adic embedding and at that embedding precomposed with complex conjugation. The
pairing of the two projections to the lift line supplies the upper bound. In particular,
the two lower bounds must test the **same** lift, even if the lift varies with the embedding.

## Provenance

* The two-test argument of `New.Data.heightLe_inv_ratio` in
  `grh/src/New/OneLift/HeckeValues/TwistedValueHeights.lean` of `grh-lean`
  (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0).
* Ports the approach of @sqrt-of-2,
  [Tau Ceti PR #51712](https://github.com/TauCetiProject/TauCeti/pull/51712).
-/

public section

open Real
open scoped InnerProductSpace

namespace TauCeti.PrimePadicIso

/-- Lower bounds on the pairings with `v` at `ι` and `ι.conj`, relative to the norm of `z`
at the respective embedding times `exp (-e)`, and a projected-pairing bound of `exp b` give
`‖ι.iso (z * star z / ⟪v, v⟫_ℂ)‖ ≤ exp (b + 2 * e)`. -/
theorem norm_div_inner_self_le_of_test_pairings (ι : PrimePadicIso)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v x y : E} {z : ℂ} {e b : ℝ}
    (hx : ‖ι.iso z‖ * exp (-e) ≤ ‖ι.iso ⟪x, v⟫_ℂ‖)
    (hy : ‖ι.conj.iso z‖ * exp (-e) ≤ ‖ι.conj.iso ⟪y, v⟫_ℂ‖)
    (hproj : ‖ι.iso ⟪(ℂ ∙ v).starProjection x, (ℂ ∙ v).starProjection y⟫_ℂ‖ ≤ exp b) :
    ‖ι.iso (z * star z / ⟪v, v⟫_ℂ)‖ ≤ exp (b + 2 * e) := by
  by_cases hv : v = 0
  · simp [hv, (exp_pos _).le]
  have hnorm : 0 < ‖ι.iso ⟪v, v⟫_ℂ‖ :=
    norm_pos_iff.mpr ((map_ne_zero ι.iso).mpr (inner_self_ne_zero.mpr hv))
  have hprod := mul_le_mul hx hy (by positivity) (norm_nonneg _)
  have hconj : star ⟪y, v⟫_ℂ = ⟪v, y⟫_ℂ := inner_conj_symm v y
  rw [norm_conj_iso, norm_conj_iso, hconj] at hprod
  have hexp : exp (-e) * exp (-e) * exp (2 * e) = 1 := by
    rw [← exp_add, ← exp_add, show -e + -e + 2 * e = 0 by ring, exp_zero]
  rw [map_div₀, norm_div, div_le_iff₀ hnorm]
  calc
    _ = ‖ι.iso z‖ * exp (-e) * (‖ι.iso (star z)‖ * exp (-e)) * exp (2 * e) := by
      rw [map_mul, norm_mul]
      linear_combination (‖ι.iso z‖ * ‖ι.iso (star z)‖) * hexp.symm
    _ ≤ ‖ι.iso ⟪x, v⟫_ℂ‖ * ‖ι.iso ⟪v, y⟫_ℂ‖ * exp (2 * e) :=
      mul_le_mul_of_nonneg_right hprod (exp_pos _).le
    _ = ‖ι.iso ⟪v, v⟫_ℂ‖ * ‖ι.iso ⟪(ℂ ∙ v).starProjection x, (ℂ ∙ v).starProjection y⟫_ℂ‖ *
        exp (2 * e) := by
      rw [← norm_mul, ← map_mul, inner_mul_inner_eq_inner_self_mul_inner_starProjection,
        map_mul, norm_mul]
    _ ≤ ‖ι.iso ⟪v, v⟫_ℂ‖ * exp b * exp (2 * e) := by gcongr
    _ = exp (b + 2 * e) * ‖ι.iso ⟪v, v⟫_ℂ‖ := by rw [exp_add]; ring

/-- The family `a_ι ^ 2 / ⟪v_ι, v_ι⟫` has height at most `2 * α + B` under the two tests
with clearing scalar `c`. The scalar costs twice its archimedean bound `α`; the total local
budget `B` bounds the sum of the two test losses and the projected pairing bound over primes. -/
theorem heightLe_sq_div_inner_self_of_test_pairings
    {E : PrimePadicIso → Type*} [∀ ι, NormedAddCommGroup (E ι)] [∀ ι, InnerProductSpace ℂ (E ι)]
    {v : ∀ ι, E ι} {a : PrimePadicIso → ℝ} {c : ℂ} {α B : ℝ} {e b : ℕ → ℝ}
    (hc : c ≠ 0) (hσ : ∀ σ : ℂ ≃+* ℂ, ‖σ c‖ ≤ exp α)
    (htest : ∀ ι, ∃ x y : E ι,
      ‖ι.iso (c * a ι)‖ * exp (-e ι.prime) ≤ ‖ι.iso ⟪x, v ι⟫_ℂ‖ ∧
      ‖ι.conj.iso (c * a ι)‖ * exp (-e ι.prime) ≤ ‖ι.conj.iso ⟪y, v ι⟫_ℂ‖ ∧
      ‖ι.iso ⟪(ℂ ∙ v ι).starProjection x, (ℂ ∙ v ι).starProjection y⟫_ℂ‖ ≤ exp (b ι.prime))
    (hbudget : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∑ p ∈ S, (b p + 2 * e p) ≤ B) :
    HeightLe (fun ι ↦ (a ι : ℂ) ^ 2 / ⟪v ι, v ι⟫_ℂ) (2 * α + B) := by
  have hstar (σ : ℂ ≃+* ℂ) : ‖σ (star c)‖ ≤ exp α :=
    hσ (Complex.conjAe.toRingEquiv.trans σ)
  refine HeightLe.of_mul_le (H := c * star c) (mul_ne_zero hc (by simpa using hc))
    (α := 2 * α) (fun σ ↦ ?_) (fun p ↦ b p + 2 * e p) (fun ι ↦ ?_) (fun S hS ↦ ?_)
  · rw [map_mul, norm_mul, two_mul, exp_add]
    exact mul_le_mul (hσ σ) (hstar σ) (norm_nonneg _) (exp_pos _).le
  · obtain ⟨x, y, hx, hy, hp⟩ := htest ι
    have h := ι.norm_div_inner_self_le_of_test_pairings hx hy hp
    have ha : star (a ι : ℂ) = (a ι : ℂ) := Complex.conj_ofReal (a ι)
    rw [star_mul', ha] at h
    convert h using 3
    ring
  · exact add_le_add_right (hbudget S hS) _

/-- The inverse ratio of normalized squared norms has height bounded by the cost of the
reference norm, twice the cost of the inverse auxiliary ratios, twice the archimedean cost of the
clearing scalar and the total local cost. Multiplying by a natural-number modulus to a
nonnegative power incurs no extra cost, even at primes dividing the modulus. -/
theorem heightLe_normalized_inner_self_ratio_of_test_pairings
    {E : PrimePadicIso → Type*} [∀ ι, NormedAddCommGroup (E ι)] [∀ ι, InnerProductSpace ℂ (E ι)]
    {v : ∀ ι, E ι} {a : PrimePadicIso → ℝ} {c n₀ : ℂ} {α B C A : ℝ} {e b : ℕ → ℝ}
    (N : PrimePadicIso → ℕ) (d : ℕ)
    (hc : c ≠ 0) (hσ : ∀ σ : ℂ ≃+* ℂ, ‖σ c‖ ≤ exp α)
    (htest : ∀ ι, ∃ x y : E ι,
      ‖ι.iso (c * a ι)‖ * exp (-e ι.prime) ≤ ‖ι.iso ⟪x, v ι⟫_ℂ‖ ∧
      ‖ι.conj.iso (c * a ι)‖ * exp (-e ι.prime) ≤ ‖ι.conj.iso ⟪y, v ι⟫_ℂ‖ ∧
      ‖ι.iso ⟪(ℂ ∙ v ι).starProjection x, (ℂ ∙ v ι).starProjection y⟫_ℂ‖ ≤ exp (b ι.prime))
    (hbudget : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∑ p ∈ S, (b p + 2 * e p) ≤ B)
    (href : HeightLe (fun _ ↦ n₀) C) (haux : HeightLe (fun ι ↦ (a ι : ℂ)⁻¹) A)
    (ha : ∀ ι, v ι ≠ 0 → a ι ≠ 0) :
    HeightLe (fun ι ↦ (N ι : ℂ) ^ d * (n₀ / ⟪v ι, v ι⟫_ℂ)) (C + 2 * A + 2 * α + B) := by
  have hq := heightLe_sq_div_inner_self_of_test_pairings hc hσ htest hbudget
  have hr : HeightLe (fun ι ↦ n₀ / ⟪v ι, v ι⟫_ℂ) (C + 2 * A + 2 * α + B) := by
    refine (href.mul ((haux.pow 2).mul hq)).mono (by push_cast; linarith) fun ι ↦ ?_
    by_cases hv : v ι = 0
    · simp [hv]
    have hann : (a ι : ℂ) ≠ 0 := by exact_mod_cast ha ι hv
    have heq : n₀ * ((a ι : ℂ)⁻¹ ^ 2 * ((a ι : ℂ) ^ 2 / ⟪v ι, v ι⟫_ℂ)) =
        n₀ / ⟪v ι, v ι⟫_ℂ := by
      field_simp [hann]
    simp only [Pi.mul_apply, Pi.pow_apply, heq, le_refl]
  simpa only [Nat.cast_pow] using hr.natCast_mul (fun ι ↦ N ι ^ d)

end TauCeti.PrimePadicIso
