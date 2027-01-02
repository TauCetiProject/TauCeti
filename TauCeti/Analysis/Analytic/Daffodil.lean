/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Normed.Module.Ray
import TauCeti.Analysis.Convex.StrictConvexSpace

/-!
# The Daffodil lemma

Let `aₙ ≥ 0` be real coefficients whose support is aperiodic: for every `d ≥ 2` it contains two
indices that are not congruent modulo `d`. If `∑ aₙ |z|ⁿ` converges and `z` lies off the ray
`[0, ∞)`, then `|∑ aₙ zⁿ| < ∑ aₙ |z|ⁿ`.

Equality in the triangle inequality would put all terms `aₙ zⁿ` with `aₙ ≠ 0` on one ray, so that
`wᵐ = wⁿ` for `w = z / |z|` and all `m`, `n` in the support. Then `m ≡ n` modulo the order of `w`;
by aperiodicity that order is `1`, so `w = 1` and `z` lies on `[0, ∞)`. The strict inequality for
two terms off a common ray is `TauCeti.norm_tsum_lt_tsum_norm_of_not_sameRay`.

Aperiodicity cannot be dropped: for `aₙ = 1` at even `n` and `aₙ = 0` at odd `n` the two sides
agree at every `z = -r` with `0 ≤ r < 1`.

The same argument on the unit circle, for a finite set `S` of indices contained in no `dℕ` with
`d ≥ 2`, shows that `e^{inθ}`, `n ∈ S`, are all `1` only when `θ` is a multiple of `2π`. In cosine
form this is `∑_{n ∈ S} (1 - cos nθ) > 0`, the estimate behind the decay of `e^{P(z)}` off the
positive axis for a polynomial `P` with nonnegative coefficients. By compactness the sum is bounded
below by a positive constant on every range `δ ≤ |θ| ≤ π` with `δ > 0`.

## Main results

* `TauCeti.norm_tsum_lt_of_aperiodic_of_summable`: the Daffodil lemma under convergence of
  `∑ aₙ |z|ⁿ`.
* `TauCeti.norm_tsum_lt_of_aperiodic`: the Daffodil lemma inside the disc of convergence.
* `TauCeti.sum_one_sub_cos_pos`: `∑_{n ∈ S} (1 - cos nθ) > 0` for `S` in no `dℕ` with `d ≥ 2`
  and `θ` not a multiple of `2π`.
* `TauCeti.exists_pos_le_sum_one_sub_cos`: a positive lower bound for `∑_{n ∈ S} (1 - cos nθ)`,
  uniform on `δ ≤ |θ| ≤ π` for every `δ > 0`.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Definition IV.5 and Lemma IV.1, p. 266.
-/

public section

namespace TauCeti

/-- **Daffodil lemma.** Let `aₙ ≥ 0` have aperiodic support (for every `d ≥ 2` there are indices
`m`, `n` with `aₘ ≠ 0`, `aₙ ≠ 0` and `m ≢ n [MOD d]`). If `∑ aₙ |z|ⁿ` converges and `z` lies off
the ray `[0, ∞)`, then `|∑ aₙ zⁿ| < ∑ aₙ |z|ⁿ`. -/
theorem norm_tsum_lt_of_aperiodic_of_summable {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hper : ∀ d : ℕ, 2 ≤ d → ∃ m n, a m ≠ 0 ∧ a n ≠ 0 ∧ ¬m ≡ n [MOD d]) {z : ℂ}
    (hsum : Summable fun n ↦ a n * ‖z‖ ^ n) (hz : z.im ≠ 0 ∨ z.re < 0) :
    ‖∑' n, (a n : ℂ) * z ^ n‖ < ∑' n, a n * ‖z‖ ^ n := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  have hr : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz0)
  have hnorm (n : ℕ) : ‖(a n : ℂ) * z ^ n‖ = a n * ‖z‖ ^ n := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha n), norm_pow]
  simp only [← hnorm] at hsum ⊢
  obtain ⟨m, n, hmn⟩ : ∃ m n, ¬SameRay ℝ ((a m : ℂ) * z ^ m) ((a n : ℂ) * z ^ n) := by
    by_contra! hray
    -- On a common ray, the terms of the support all have the same direction `(z / |z|)ⁿ`.
    obtain ⟨u, hu⟩ : ∃ u : ℂˣ, (u : ℂ) = z / ‖z‖ := ⟨Units.mk0 _ (div_ne_zero hz0 hr), rfl⟩
    have hmod (m n : ℕ) (hm : a m ≠ 0) (hn : a n ≠ 0) : m ≡ n [MOD orderOf u] := by
      refine pow_eq_pow_iff_modEq.1 (Units.ext ?_)
      have h := SameRay.norm_smul_eq (hray m n)
      rw [hnorm, hnorm, Complex.real_smul, Complex.real_smul] at h
      have hab : (a m : ℂ) * a n ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hm)
        (Complex.ofReal_ne_zero.2 hn)
      rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hu, div_pow, div_pow,
        div_eq_div_iff (pow_ne_zero _ hr) (pow_ne_zero _ hr)]
      refine mul_left_cancel₀ hab ?_
      push_cast at h
      linear_combination -h
    rcases Nat.lt_or_ge (orderOf u) 2 with hu2 | hu2
    · obtain ⟨m, n, hm, hn, hne⟩ := hper 2 le_rfl
      obtain hd | hd : orderOf u = 0 ∨ orderOf u = 1 := by omega
      · have h0 := hmod m n hm hn
        rw [hd, Nat.modEq_zero_iff] at h0
        exact hne (h0 ▸ Nat.ModEq.refl m)
      · -- The direction `z / |z|` is `1`, so `z = |z|` lies on `[0, ∞)`.
        have hw : z = ‖z‖ := by
          rw [← div_eq_one_iff_eq hr, ← hu, orderOf_eq_one_iff.1 hd, Units.val_one]
        rw [hw, Complex.ofReal_im, Complex.ofReal_re] at hz
        exact hz.elim (fun h ↦ h rfl) fun h ↦ (norm_nonneg z).not_gt h
    · obtain ⟨m, n, hm, hn, hne⟩ := hper _ hu2
      exact hne (hmod m n hm hn)
  exact norm_tsum_lt_tsum_norm_of_not_sameRay hsum hmn

/-- **Daffodil lemma** inside the disc of convergence. Let `aₙ ≥ 0` have aperiodic support and
let `∑ aₙ rⁿ` converge for `0 ≤ r < R`. Then `|∑ aₙ zⁿ| < ∑ aₙ |z|ⁿ` for every `z` with `|z| < R`
off the ray `[0, ∞)`. -/
theorem norm_tsum_lt_of_aperiodic {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hper : ∀ d : ℕ, 2 ≤ d → ∃ m n, a m ≠ 0 ∧ a n ≠ 0 ∧ ¬m ≡ n [MOD d])
    {R : ℝ} (hsum : ∀ r : ℝ, 0 ≤ r → r < R → Summable fun n ↦ a n * r ^ n)
    {z : ℂ} (hz : ‖z‖ < R) (hz' : z.im ≠ 0 ∨ z.re < 0) :
    ‖∑' n, (a n : ℂ) * z ^ n‖ < ∑' n, a n * ‖z‖ ^ n :=
  norm_tsum_lt_of_aperiodic_of_summable ha hper (hsum _ (norm_nonneg z) hz) hz'

/-- **The Daffodil argument on the unit circle.** Let `S` be a finite set of indices contained in
no `dℕ` with `d ≥ 2`. If `θ` is not a multiple of `2π`, then `e^{inθ} ≠ 1` for some `n ∈ S`; in
cosine form, `∑_{n ∈ S} (1 - cos nθ) > 0`. -/
theorem sum_one_sub_cos_pos {S : Finset ℕ} (hS : ∀ d : ℕ, 2 ≤ d → ∃ n ∈ S, ¬d ∣ n) {θ : ℝ}
    (hθ : ∀ k : ℤ, θ ≠ k * (2 * Real.pi)) : 0 < ∑ n ∈ S, (1 - Real.cos (n * θ)) := by
  have hnonneg (n : ℕ) : 0 ≤ 1 - Real.cos (n * θ) := sub_nonneg.2 (Real.cos_le_one _)
  refine (Finset.sum_nonneg fun n _ ↦ hnonneg n).lt_of_ne fun h ↦ ?_
  -- Otherwise `u = e^{iθ}` satisfies `uⁿ = 1` for every `n ∈ S`.
  have hdvd (n : ℕ) (hn : n ∈ S) : orderOf (Complex.exp (θ * Complex.I)) ∣ n := by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun n _ ↦ hnonneg n).1 h.symm n hn
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 (by linarith)
    refine orderOf_dvd_of_pow_eq_one ?_
    rw [← Complex.exp_natCast_mul, Complex.exp_eq_one_iff]
    refine ⟨k, ?_⟩
    rw [← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← hk]
    push_cast
    ring
  rcases Nat.lt_or_ge (orderOf (Complex.exp (θ * Complex.I))) 2 with hu | hu
  · obtain h0 | h1 : orderOf (Complex.exp (θ * Complex.I)) = 0 ∨
        orderOf (Complex.exp (θ * Complex.I)) = 1 := by omega
    · obtain ⟨n, hn, h2⟩ := hS 2 le_rfl
      have hn0 := hdvd n hn
      rw [h0, zero_dvd_iff] at hn0
      exact h2 (hn0 ▸ dvd_zero 2)
    · obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 (orderOf_eq_one_iff.1 h1)
      refine hθ k ?_
      simpa using congrArg Complex.im hk
  · obtain ⟨n, hn, hnd⟩ := hS _ hu
    exact hnd (hdvd n hn)

/-- **The Daffodil argument on the unit circle, uniformly.** Let `S` be a finite set of indices
contained in no `dℕ` with `d ≥ 2`, and let `δ > 0`. Then `∑_{n ∈ S} (1 - cos nθ)` has a positive
lower bound `m` on `δ ≤ |θ| ≤ π`. This follows from `TauCeti.sum_one_sub_cos_pos` by compactness. -/
theorem exists_pos_le_sum_one_sub_cos {S : Finset ℕ}
    (hS : ∀ d : ℕ, 2 ≤ d → ∃ n ∈ S, ¬d ∣ n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m > 0, ∀ θ : ℝ, δ ≤ |θ| → |θ| ≤ Real.pi → m ≤ ∑ n ∈ S, (1 - Real.cos (n * θ)) := by
  set K := {θ : ℝ | δ ≤ |θ| ∧ |θ| ≤ Real.pi}
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset
    ((isClosed_le continuous_const continuous_abs).inter
      (isClosed_le continuous_abs continuous_const)) fun θ hθ ↦ abs_le.1 hθ.2
  rcases K.eq_empty_or_nonempty with hK0 | hne
  · exact ⟨1, one_pos, fun θ h₁ h₂ ↦ absurd (show θ ∈ K from ⟨h₁, h₂⟩) (hK0 ▸ Set.notMem_empty θ)⟩
  have hf : Continuous fun θ : ℝ ↦ ∑ n ∈ S, (1 - Real.cos (n * θ)) := by fun_prop
  obtain ⟨θ₁, hθ₁, hmin⟩ := hK.exists_isMinOn hne hf.continuousOn
  refine ⟨_, sum_one_sub_cos_pos hS fun k hk ↦ ?_, fun θ h₁ h₂ ↦ isMinOn_iff.1 hmin θ ⟨h₁, h₂⟩⟩
  -- A multiple `θ₁ = 2πk` of `2π` cannot satisfy `0 < δ ≤ |θ₁| ≤ π`.
  obtain ⟨h₁, h₂⟩ := hθ₁
  rw [hk, abs_mul, abs_of_pos Real.two_pi_pos] at h₁ h₂
  rcases eq_or_ne k 0 with hk0 | hk0
  · rw [hk0, Int.cast_zero, abs_zero, zero_mul] at h₁
    linarith
  · have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    nlinarith [Real.pi_pos]

end TauCeti
