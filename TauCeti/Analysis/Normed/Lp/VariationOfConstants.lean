/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.ODE.DiscreteGronwall
import TauCeti.Analysis.Normed.Lp.L2Norm
import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Square summability by variation of constants

Let `p, q` be square summable sequences in a possibly nonunital normed ring. A sequence of the form
`uₙ₊₁ = sₙ qₙ₊₁ - tₙ pₙ₊₁`, whose coefficients change by `sₙ₊₁ - sₙ = c uₙ₊₁ pₙ₊₁` and
`tₙ₊₁ - tₙ = c uₙ₊₁ qₙ₊₁`, is again square summable. This is the shape of the variation of
constants formula for a second order linear recurrence with the fundamental solutions `p` and `q`:
the coefficients satisfy a discrete Grönwall inequality with the summable rates `‖c‖ (‖pₙ₊₁‖ +
‖qₙ₊₁‖)²`, so they stay bounded, and `u` is dominated by a square summable sequence. The bound is
explicit in the initial coefficients and in `c`, so it is uniform in a parameter on which these
depend boundedly.

## Main results

* `Memℓp.norm_le_of_variation_of_constants`: the pointwise bound of `uₙ₊₁` by a constant times
  `‖pₙ₊₁‖ + ‖qₙ₊₁‖`.
* `Memℓp.two_of_variation_of_constants`: `u ∈ ℓ²`.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, Cham, 2017,
  proof of Theorem 6.16, pp. 130-131.
-/

public section

open Finset TauCeti

namespace Memℓp

variable {𝕜 : Type*} [NonUnitalNormedRing 𝕜]

/-- Let `p, q ∈ ℓ²` and let `uₙ₊₁ = sₙ qₙ₊₁ - tₙ pₙ₊₁`, where the increments of the coefficients
`s` and `t` are `c uₙ₊₁ pₙ₊₁` and `c uₙ₊₁ qₙ₊₁`. With `vₙ = ‖pₙ₊₁‖ + ‖qₙ₊₁‖`,
`‖uₙ₊₁‖ ≤ (‖s₀‖ + ‖t₀‖) exp(‖c‖ ∑ₖ vₖ²) vₙ`. -/
theorem norm_le_of_variation_of_constants {p q u s t : ℕ → 𝕜} {c : 𝕜} (hp : Memℓp p 2)
    (hq : Memℓp q 2) (hu : ∀ n, u (n + 1) = s n * q (n + 1) - t n * p (n + 1))
    (hs : ∀ n, s (n + 1) = s n + c * (u (n + 1) * p (n + 1)))
    (ht : ∀ n, t (n + 1) = t n + c * (u (n + 1) * q (n + 1))) (n : ℕ) :
    ‖u (n + 1)‖ ≤ (‖s 0‖ + ‖t 0‖) *
      Real.exp (‖c‖ * ∑' k, (‖p (k + 1)‖ + ‖q (k + 1)‖) ^ 2) *
        (‖p (n + 1)‖ + ‖q (n + 1)‖) := by
  -- `X` bounds the coefficients and `v ∈ ℓ²` bounds the solutions `p` and `q`.
  obtain ⟨X, hX⟩ : ∃ X : ℕ → ℝ, ∀ n, X n = ‖s n‖ + ‖t n‖ := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℕ → ℝ, ∀ n, v n = ‖p (n + 1)‖ + ‖q (n + 1)‖ := ⟨_, fun _ ↦ rfl⟩
  have hX₀ (n : ℕ) : 0 ≤ X n := hX n ▸ by positivity
  have hv₀ (n : ℕ) : 0 ≤ v n := hv n ▸ by positivity
  have hv₂ : Memℓp v 2 := by
    have h := (memℓp_nat_add_iff 1).2 (hp.norm.add hq.norm)
    exact funext hv ▸ h
  have huX (n : ℕ) : ‖u (n + 1)‖ ≤ X n * v n := by
    grw [hu, norm_sub_le, norm_mul_le, norm_mul_le, hX, hv]
    nlinarith [mul_nonneg (norm_nonneg (s n)) (norm_nonneg (p (n + 1))),
      mul_nonneg (norm_nonneg (t n)) (norm_nonneg (q (n + 1)))]
  -- Grönwall's inequality for `X` has the summable rates `‖c‖ v²`, so `X` is bounded.
  have hstep (n : ℕ) : X (n + 1) ≤ (1 + ‖c‖ * v n ^ 2) * X n + 0 := by
    calc X (n + 1) ≤ X n + ‖c‖ * (‖u (n + 1)‖ * v n) := by
          have h₁ := norm_add_le (s n) (c * (u (n + 1) * p (n + 1)))
          have h₂ := norm_add_le (t n) (c * (u (n + 1) * q (n + 1)))
          grw [← hs, norm_mul_le, norm_mul_le] at h₁
          grw [← ht, norm_mul_le, norm_mul_le] at h₂
          rw [hX n, hX (n + 1), hv n]
          linarith
      _ ≤ X n + ‖c‖ * (X n * v n * v n) := by gcongr; exacts [hv₀ n, huX n]
      _ = (1 + ‖c‖ * v n ^ 2) * X n + 0 := by ring
  have hsum : Summable fun n ↦ ‖c‖ * v n ^ 2 := (memℓp_two_iff_summable_sq.1 hv₂).mul_left _
  have hbound : X n ≤ X 0 * Real.exp (‖c‖ * ∑' k, v k ^ 2) := by
    refine (discrete_gronwall (hX₀ 0) (fun n _ ↦ hstep n) (fun n _ ↦ by positivity)
      (fun _ _ ↦ le_rfl) n.zero_le).trans ?_
    rw [sum_const_zero, add_zero, ← tsum_mul_left]
    gcongr
    · exact hX₀ 0
    · exact hsum.sum_le_tsum _ fun n _ ↦ by positivity
  simp only [← hv, ← hX]
  exact (huX n).trans (mul_le_mul_of_nonneg_right hbound (hv₀ n))

/-- Let `p, q ∈ ℓ²` and let `uₙ₊₁ = sₙ qₙ₊₁ - tₙ pₙ₊₁`, where the increments of the coefficients
`s` and `t` are `c uₙ₊₁ pₙ₊₁` and `c uₙ₊₁ qₙ₊₁`. Then `u ∈ ℓ²`. -/
theorem two_of_variation_of_constants {p q u s t : ℕ → 𝕜} {c : 𝕜} (hp : Memℓp p 2)
    (hq : Memℓp q 2) (hu : ∀ n, u (n + 1) = s n * q (n + 1) - t n * p (n + 1))
    (hs : ∀ n, s (n + 1) = s n + c * (u (n + 1) * p (n + 1)))
    (ht : ∀ n, t (n + 1) = t n + c * (u (n + 1) * q (n + 1))) : Memℓp u 2 :=
  (memℓp_nat_add_iff 1).1 <| (((memℓp_nat_add_iff 1).2 (hp.norm.add hq.norm)).const_mul _).mono
    (hp.norm_le_of_variation_of_constants hq hu hs ht)

end Memℓp
