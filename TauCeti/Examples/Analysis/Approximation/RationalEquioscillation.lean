/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Approximation.Rational.Equioscillation

/-!
# Equioscillation of best rational approximations: examples

For denominators of degree `0` the characterization of best rational approximations is the
alternation theorem for polynomials. The best approximation of `x ^ 2` on `[-1, 1]` of type `(1, 1)`
is the constant `1 / 2`, of defect `1`
(`TauCeti.Examples.RationalEquioscillation.norm_square_sub_eq_infDist_iff`): the error has `3 = 1 +
1 + 2 - 1` alternating extreme points and not `4`, so the defect cannot be left out of the
characterization.
-/

public section

open Metric Polynomial RatFunc Set

namespace TauCeti.Examples.RationalEquioscillation

-- Denominators of degree `0`: the alternation theorem for polynomials of degree at most `m`.
example {a b : ℝ} (hab : a < b) (m : ℕ) (f g : C(Icc a b, ℝ)) {p : ℝ[X]} (hp : p.natDegree ≤ m)
    (hg : ∀ x : Icc a b, g x = p.eval (x : ℝ)) :
    ‖f - g‖ = infDist f (polyDegLE a b m : Set C(Icc a b, ℝ)) ↔ Equioscillates (f - g) (m + 2) := by
  have hr : IsRationalOn a b m 0 (algebraMap ℝ[X] (RatFunc ℝ) p) := by
    simpa [isRationalOn_iff] using hp
  have hd := Nat.le_zero.1 (rationalDefect_le m 0 (algebraMap ℝ[X] (RatFunc ℝ) p))
  simpa [hd] using norm_sub_eq_infDist_rationalSet_iff hab m 0 f hr (g := g) (by simpa using hg)

variable {f c : C(Icc (-1 : ℝ) 1, ℝ)}

/-- The constant `1 / 2` is of type `(1, 1)`. -/
theorem isRationalOn_half :
    IsRationalOn (-1) 1 1 1 (algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C (1 / 2))) := by
  simp [isRationalOn_iff]

/-- The distance of `x ^ 2` from the constant `1 / 2` on `[-1, 1]` is `1 / 2`. -/
theorem norm_square_sub_half (hf : ∀ x, f x = (x : ℝ) ^ 2) (hc : ∀ x, c x = 1 / 2) :
    ‖f - c‖ = 1 / 2 := by
  refine le_antisymm ((ContinuousMap.norm_le _ (by norm_num)).2 fun x ↦ ?_) ?_
  · rw [sub_apply, hf, hc, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [x.property.1, x.property.2, sq_nonneg (x : ℝ)]
  · have := (f - c).norm_coe_le_norm ⟨0, by norm_num, by norm_num⟩
    rw [sub_apply, hf, hc] at this
    norm_num at this ⊢
    exact this

/-- `x ^ 2 - 1 / 2` equioscillates between the points `-1, 0, 1`. -/
theorem equioscillates_square_sub_half (hf : ∀ x, f x = (x : ℝ) ^ 2)
    (hc : ∀ x, c x = 1 / 2) : Equioscillates (f - c) 3 := by
  refine equioscillates_iff.2 ⟨![⟨-1, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩,
    ⟨1, by norm_num, by norm_num⟩], ?_, 1, .inl rfl, fun i ↦ ?_⟩
  · refine Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_
    fin_cases i <;> simp [← Subtype.coe_lt_coe]
  · rw [norm_square_sub_half hf hc, sub_apply, hf, hc]
    fin_cases i <;> norm_num

/-- The constant `1 / 2` is the best approximation of `x ^ 2` on `[-1, 1]` of type `(1, 1)`, and the
only one. -/
theorem norm_square_sub_eq_infDist_iff (hf : ∀ x, f x = (x : ℝ) ^ 2) (hc : ∀ x, c x = 1 / 2)
    {g : C(Icc (-1 : ℝ) 1, ℝ)}
    (hg : g ∈ rationalSet (-1) 1 1 1) :
    ‖f - g‖ = infDist f (rationalSet (-1) 1 1 1) ↔ g = c := by
  have hcr (x : Icc (-1 : ℝ) 1) : c x =
      (algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C (1 / 2))).num.eval (x : ℝ) /
        (algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C (1 / 2))).denom.eval (x : ℝ) := by simp [hc]
  have hbest : ‖f - c‖ = infDist f (rationalSet (-1) 1 1 1) := by
    refine (norm_sub_eq_infDist_rationalSet_iff (by norm_num) 1 1 f isRationalOn_half hcr).2 ?_
    rw [rationalDefect_of_ne_zero 1 1 (by simp)]
    simpa using equioscillates_square_sub_half hf hc
  exact ⟨fun h ↦ eq_of_norm_sub_eq_infDist_rationalSet hg h
    (mem_rationalSet.2 ⟨_, isRationalOn_half, hcr⟩) hbest, fun h ↦ h ▸ hbest⟩

/-- `x ^ 2 - 1 / 2` does not equioscillate between `4 = 1 + 1 + 2` points of `[-1, 1]`. -/
theorem not_equioscillates_square_sub_half (hf : ∀ x, f x = (x : ℝ) ^ 2) (hc : ∀ x, c x = 1 / 2) :
    ¬Equioscillates (f - c) 4 := by
  intro h
  obtain ⟨x, hx, habs⟩ := h.exists_abs_apply_eq_norm
  have hval (i) : (x i : ℝ) = -1 ∨ (x i : ℝ) = 0 ∨ (x i : ℝ) = 1 := by
    have hi := habs i
    rw [norm_square_sub_half hf hc, sub_apply, hf, hc, abs_eq (by norm_num)] at hi
    rcases hi with hi | hi
    · rcases sq_eq_one_iff.1 (by linarith : (x i : ℝ) ^ 2 = 1) with h | h
      · exact .inr (.inr h)
      · exact .inl h
    · exact .inr (.inl (pow_eq_zero_iff two_ne_zero |>.1 (by linarith)))
  have h01 : (x 0 : ℝ) < x 1 := hx (by decide)
  have h12 : (x 1 : ℝ) < x 2 := hx (by decide)
  have h23 : (x 2 : ℝ) < x 3 := hx (by decide)
  rcases hval 0 with h0 | h0 | h0 <;> rcases hval 1 with h1 | h1 | h1 <;>
    rcases hval 2 with h2 | h2 | h2 <;> rcases hval 3 with h3 | h3 | h3 <;> linarith

end TauCeti.Examples.RationalEquioscillation
