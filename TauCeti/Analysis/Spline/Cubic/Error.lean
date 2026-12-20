/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Spline.Cubic.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.Taylor.Lagrange
import TauCeti.Analysis.Calculus.Taylor.LinearInterpolation
import TauCeti.Data.Fin.Basic

/-!
# Error of complete cubic spline interpolation

Let `s` be a cubic spline on breakpoints `x 0 < x 1 < ⋯ < x n`, `n ≥ 1`, interpolating a function
`f` of class `C⁴` on `[x 0, x n]` and satisfying the complete end conditions `s' = f'` at both
ends, all derivatives being taken within `[x 0, x n]`. If `|f⁽⁴⁾| ≤ L`, every step is at most `h`
and `h ≤ K (x (i + 1) - x i)` for every step, then

* `|f⁽ᵏ⁾ - s⁽ᵏ⁾| ≤ 2 L h^(4 - k)` on `[x 0, x n]` for `k = 0, 1, 2`;
* `|f''' - s'''| ≤ 2 K L h` in the interior of every piece.

The mesh ratio `K` enters only the bound on the third derivative. The theorem does not assume the
breakpoints increasing: the two conditions on the steps force this, except when no step is
positive, where the bounds hold trivially.

The proof follows Stoer and Bulirsch. The moments `s''(x i)` satisfy a diagonally dominant
tridiagonal system whose rows are the continuity of `s'` at the breakpoints and the end
conditions; by Taylor's theorem the second derivatives `f''(x i)` satisfy the same system up to a
defect of order `L h³`, so that `|s''(x i) - f''(x i)| ≤ (3 / 4) L h²`. On each piece `s''` is
the linear interpolant of its values at the ends, which gives the bounds for `k = 2` and `k = 3`,
and the bounds for `k = 1` and `k = 0` follow from the residuals of linear interpolation, since
`f - s` vanishes at the breakpoints.

## Main results

* `TauCeti.IsCubicSpline.iteratedDeriv_three_eq`: in the interior of a piece, the third
  derivative of a cubic spline is the slope of its second derivative across the piece.
* `TauCeti.completeSpline_error_le_two`: the error bounds above.

## References

* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  Theorem (2.4.3.3), p. 109, and its proof, pp. 107–109.

Adapted from B. Braams, `lean-NASC` (<https://github.com/bjbraams/lean-NASC>), file
`NASC/SplinesAndKernels/CubicSplines.lean`, theorem `completeSpline_derivative_error_le`, which
treats `k ≤ 2` for globally `C⁴` functions.
-/

public section

open Polynomial Set
open scoped Topology

namespace TauCeti

/-! ### Cubic polynomials -/

/-- A polynomial of degree at most three and its first three derivatives, in terms of its
coefficients. -/
private theorem exists_eval_cubic {p : ℝ[X]} (hp : p.natDegree ≤ 3) :
    ∃ c₀ c₁ c₂ c₃ : ℝ, ∀ y : ℝ, p.eval y = c₀ + c₁ * y + c₂ * y ^ 2 + c₃ * y ^ 3 ∧
      p.derivative.eval y = c₁ + 2 * c₂ * y + 3 * c₃ * y ^ 2 ∧
      p.derivative.derivative.eval y = 2 * c₂ + 6 * c₃ * y ∧
      p.derivative.derivative.derivative.eval y = 6 * c₃ := by
  obtain ⟨c, rfl⟩ : ∃ c : ℕ → ℝ, p = ∑ i ∈ Finset.range 4, C (c i) * X ^ i :=
    ⟨_, p.as_sum_range_C_mul_X_pow' (by omega)⟩
  refine ⟨c 0, c 1, c 2, c 3, fun y ↦ ?_⟩
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, derivative_add, derivative_C_mul_X_pow,
    eval_add, eval_mul, eval_C, eval_pow, eval_X, zero_add]
  refine ⟨by ring, ?_, ?_, ?_⟩ <;> push_cast <;> ring

/-- The slope of a cubic polynomial at `u` in terms of its values and its second derivatives at
`u` and at another point `v`. -/
private theorem eval_derivative_cubic {p : ℝ[X]} (hp : p.natDegree ≤ 3) {u v : ℝ} (huv : u ≠ v) :
    p.derivative.eval u = (p.eval v - p.eval u) / (v - u) -
      (v - u) / 3 * p.derivative.derivative.eval u -
      (v - u) / 6 * p.derivative.derivative.eval v := by
  obtain ⟨c₀, c₁, c₂, c₃, h⟩ := exists_eval_cubic hp
  have hvu : v - u ≠ 0 := sub_ne_zero.2 huv.symm
  rw [(h u).1, (h v).1, (h u).2.1, (h u).2.2.1, (h v).2.2.1]
  field_simp
  ring

/-! ### Taylor estimates within an interval -/

variable {f s : ℝ → ℝ} {a b M : ℝ}

/-- The defect of the second derivatives of `f` in the moment equation of a cubic spline on the
segment from `u` to `v`: it is at most `M |v - u|³ / 8`. -/
private theorem abs_moment_defect_le (hf : ContDiffOn ℝ 4 f (Icc a b))
    (hM : ∀ r ∈ Icc a b, |iteratedDerivWithin 4 f (Icc a b) r| ≤ M) {u v : ℝ}
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≠ v) :
    |(v - u) / 3 * iteratedDerivWithin 2 f (Icc a b) u +
        (v - u) / 6 * iteratedDerivWithin 2 f (Icc a b) v -
        ((f v - f u) / (v - u) - derivWithin f (Icc a b) u)| ≤ M * |v - u| ^ 3 / 8 := by
  have hd : v - u ≠ 0 := sub_ne_zero.2 huv.symm
  obtain ⟨ξ, hξ, hT⟩ := exists_eq_add_iteratedDerivWithin_four_mul (d := v - u) (convex_Icc a b)
    hu (by rwa [add_sub_cancel]) hd hf
  rw [add_sub_cancel] at hT hξ
  have h₄ := hM ξ ((convex_Icc a b).ordConnected.uIcc_subset hu hv (uIoo_subset_uIcc_self hξ))
  have h₂ := hf.norm_iteratedDerivWithin_sub_sub_smul_le (k := 2) (by norm_num) hM hu hv
  simp only [smul_eq_mul, Real.norm_eq_abs, Nat.reduceAdd] at h₂
  have key : (v - u) / 3 * iteratedDerivWithin 2 f (Icc a b) u +
      (v - u) / 6 * iteratedDerivWithin 2 f (Icc a b) v -
      ((f v - f u) / (v - u) - derivWithin f (Icc a b) u) =
      (v - u) / 6 * (iteratedDerivWithin 2 f (Icc a b) v - iteratedDerivWithin 2 f (Icc a b) u -
        (v - u) * iteratedDerivWithin 3 f (Icc a b) u) -
      iteratedDerivWithin 4 f (Icc a b) ξ * (v - u) ^ 3 / 24 := by
    rw [hT]
    field_simp
    ring
  rw [key]
  calc _ ≤ |(v - u) / 6 * (iteratedDerivWithin 2 f (Icc a b) v -
          iteratedDerivWithin 2 f (Icc a b) u - (v - u) * iteratedDerivWithin 3 f (Icc a b) u)| +
        |iteratedDerivWithin 4 f (Icc a b) ξ * (v - u) ^ 3 / 24| := abs_sub _ _
    _ = |v - u| / 6 * |iteratedDerivWithin 2 f (Icc a b) v - iteratedDerivWithin 2 f (Icc a b) u -
          (v - u) * iteratedDerivWithin 3 f (Icc a b) u| +
        |iteratedDerivWithin 4 f (Icc a b) ξ| * |v - u| ^ 3 / 24 := by
        simp only [abs_mul, abs_div, abs_pow, Nat.abs_ofNat]
    _ ≤ |v - u| / 6 * (M * (v - u) ^ 2 / 2) + M * |v - u| ^ 3 / 24 := by gcongr
    _ = M * |v - u| ^ 3 / 8 := by rw [← sq_abs (v - u)]; ring

/-! ### The moment equations -/

variable {n : ℕ} {x : Fin (n + 1) → ℝ}

/-- One row of the moment equations of a cubic spline `s` interpolating `f`: on a piece containing
the breakpoints `x i₁ ≠ x i₂`, the errors of the second derivatives at `x i₁` and `x i₂` and the
error of the first derivative at `x i₁` satisfy the moment equation up to the defect of
`abs_moment_defect_le`. -/
private theorem abs_moment_row_le (hx : StrictMono x)
    (hf : ContDiffOn ℝ 4 f (Icc (x 0) (x (Fin.last n))))
    (hM : ∀ r ∈ Icc (x 0) (x (Fin.last n)),
      |iteratedDerivWithin 4 f (Icc (x 0) (x (Fin.last n))) r| ≤ M)
    (hs : IsCubicSpline x s) (hfs : ∀ i, s (x i) = f (x i)) (j : Fin n) {i₁ i₂ : Fin (n + 1)}
    (h₁ : x i₁ ∈ Icc (x j.castSucc) (x j.succ)) (h₂ : x i₂ ∈ Icc (x j.castSucc) (x j.succ))
    (hne : i₁ ≠ i₂) :
    |(x i₂ - x i₁) / 3 * (iteratedDerivWithin 2 s (Icc (x 0) (x (Fin.last n))) (x i₁) -
          iteratedDerivWithin 2 f (Icc (x 0) (x (Fin.last n))) (x i₁)) +
        (x i₂ - x i₁) / 6 * (iteratedDerivWithin 2 s (Icc (x 0) (x (Fin.last n))) (x i₂) -
          iteratedDerivWithin 2 f (Icc (x 0) (x (Fin.last n))) (x i₂)) +
        (derivWithin s (Icc (x 0) (x (Fin.last n))) (x i₁) -
          derivWithin f (Icc (x 0) (x (Fin.last n))) (x i₁))| ≤
      M * |x i₂ - x i₁| ^ 3 / 8 := by
  obtain ⟨p, hp3, hp⟩ := hs.exists_eq_eval j
  have hne' : x i₁ ≠ x i₂ := hx.injective.ne hne
  have hc := eval_derivative_cubic hp3 hne'
  rw [← hp _ h₁, ← hp _ h₂, hfs, hfs] at hc
  have hsub := hx.monotone.Icc_castSucc_succ_subset j
  rw [hs.eqOn_derivWithin hx j hp h₁, hs.eqOn_iteratedDerivWithin_two hx j hp h₁,
    hs.eqOn_iteratedDerivWithin_two hx j hp h₂, ← abs_neg]
  convert abs_moment_defect_le hf hM (hsub h₁) (hsub h₂) hne' using 2
  beta_reduce
  rw [hc]
  ring

/-- Combining the rows of the moment equations on the two sides of a breakpoint: if
`σL ≤ 0 ≤ σR`, `σL < σR`, are the signed lengths of the adjacent pieces, both at most `h` in
absolute value, then the error `C` of the second derivative at the breakpoint and the errors `A`,
`B` at the neighbours satisfy a diagonally dominant inequality. A length `0` stands for a missing
piece at an end, where the end condition supplies the row. -/
private theorem exists_abs_two_mul_add_le {σL σR h A B C E : ℝ} (hL : σL ≤ 0) (hR : 0 ≤ σR)
    (hLR : σL < σR) (hLh : -h ≤ σL) (hRh : σR ≤ h)
    (rowL : |σL / 3 * C + σL / 6 * A + E| ≤ M * |σL| ^ 3 / 8)
    (rowR : |σR / 3 * C + σR / 6 * B + E| ≤ M * |σR| ^ 3 / 8) :
    ∃ μ : ℝ, 0 ≤ μ ∧ μ ≤ 1 ∧ |2 * C + (μ * A + (1 - μ) * B)| ≤ 3 / 4 * M * h ^ 2 := by
  have hpos : 0 < σR - σL := sub_pos.2 hLR
  refine ⟨-σL / (σR - σL), div_nonneg (neg_nonneg.2 hL) hpos.le,
    (div_le_one hpos).2 (by linarith), ?_⟩
  have key : 2 * C + (-σL / (σR - σL) * A + (1 - -σL / (σR - σL)) * B) =
      6 / (σR - σL) * ((σR / 3 * C + σR / 6 * B + E) - (σL / 3 * C + σL / 6 * A + E)) := by
    field_simp
    ring
  rw [abs_of_nonpos hL] at rowL
  rw [abs_of_nonneg hR] at rowR
  -- One of the two pieces has positive length, so its row forces `0 ≤ M`.
  have hM : 0 ≤ M := by
    rcases hL.lt_or_eq with hL' | rfl
    · nlinarith [abs_nonneg (σL / 3 * C + σL / 6 * A + E), pow_pos (neg_pos.2 hL') 3]
    · nlinarith [abs_nonneg (σR / 3 * C + σR / 6 * B + E), pow_pos hLR 3]
  have hq : (-σL) ^ 3 + σR ^ 3 ≤ (σR - σL) * h ^ 2 := by
    have h₁ : (-σL) ^ 2 - (-σL) * σR + σR ^ 2 ≤ h ^ 2 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ h + σL) (by linarith : 0 ≤ h - σR)]
    nlinarith [mul_le_mul_of_nonneg_left h₁ hpos.le]
  rw [key, abs_mul, abs_of_pos (by positivity : 0 < 6 / (σR - σL))]
  calc 6 / (σR - σL) * |(σR / 3 * C + σR / 6 * B + E) - (σL / 3 * C + σL / 6 * A + E)|
      ≤ 6 / (σR - σL) * (M * ((σR - σL) * h ^ 2) / 8) := by
        gcongr
        refine (abs_sub _ _).trans ?_
        nlinarith [mul_le_mul_of_nonneg_left hq hM]
    _ = 3 / 4 * M * h ^ 2 := by field_simp; ring

/-- A diagonally dominant system: if every `d i` satisfies `|2 d i + w| ≤ B` for a convex
combination `w` of two entries of `d`, then `|d i| ≤ B` for all `i`. -/
private theorem abs_le_of_forall_exists_abs_two_mul_add_le {d : Fin (n + 1) → ℝ} {B : ℝ}
    (h : ∀ i, ∃ j k : Fin (n + 1), ∃ μ : ℝ, 0 ≤ μ ∧ μ ≤ 1 ∧
      |2 * d i + (μ * d j + (1 - μ) * d k)| ≤ B) (i : Fin (n + 1)) :
    |d i| ≤ B := by
  obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |d i|)
    Finset.univ_nonempty
  obtain ⟨j, k, μ, hμ₀, hμ₁, hrow⟩ := h i₀
  have hw : |μ * d j + (1 - μ) * d k| ≤ |d i₀| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hμ₀, abs_of_nonneg (sub_nonneg.2 hμ₁)]
    nlinarith [hmax j (Finset.mem_univ _), hmax k (Finset.mem_univ _)]
  have h₂ : |2 * d i₀| ≤ B + |d i₀| := by
    calc |2 * d i₀| = |(2 * d i₀ + (μ * d j + (1 - μ) * d k)) - (μ * d j + (1 - μ) * d k)| := by
          ring_nf
      _ ≤ B + |d i₀| := (abs_sub _ _).trans (add_le_add hrow hw)
  rw [abs_mul, abs_two] at h₂
  exact (hmax i (Finset.mem_univ _)).trans (by linarith)

/-- Let `d`, `e` satisfy the rows of the moment equations, up to `M (xₖ - xᵢ)³ / 8`, for both orders
`(i, k)` of the ends of every piece of `x 0 < ⋯ < x (n + 1)`, the pieces being at most `h` long, and
let `e` vanish at both ends. Then `d` satisfies at every breakpoint a diagonally dominant
inequality. -/
private theorem exists_abs_two_mul_add_le_of_rows {x d e : Fin (n + 1 + 1) → ℝ} {h : ℝ}
    (hx : StrictMono x) (hh : ∀ j : Fin (n + 1), x j.succ - x j.castSucc ≤ h)
    (hrow : ∀ (j : Fin (n + 1)) (i k), (i = j.castSucc ∧ k = j.succ) ∨
        (i = j.succ ∧ k = j.castSucc) →
      |(x k - x i) / 3 * d i + (x k - x i) / 6 * d k + e i| ≤ M * |x k - x i| ^ 3 / 8)
    (he₀ : e 0 = 0) (he₁ : e (Fin.last (n + 1)) = 0) (i : Fin (n + 1 + 1)) :
    ∃ j k : Fin (n + 1 + 1), ∃ μ : ℝ, 0 ≤ μ ∧ μ ≤ 1 ∧
      |2 * d i + (μ * d j + (1 - μ) * d k)| ≤ 3 / 4 * M * h ^ 2 := by
  have hh0 : 0 ≤ h := (sub_pos.2 (hx (Fin.castSucc_lt_succ (i := 0)))).le.trans (hh _)
  -- The neighbour on the left, or `x 0` itself at the left end.
  obtain ⟨a, hah, ha, ha0, rowL⟩ : ∃ a, -h ≤ x a - x i ∧ x a ≤ x i ∧ (i ≠ 0 → x a < x i) ∧
      |(x a - x i) / 3 * d i + (x a - x i) / 6 * d a + e i| ≤ M * |x a - x i| ^ 3 / 8 := by
    cases i using Fin.cases with
    | zero => exact ⟨0, by simpa, le_rfl, (absurd rfl ·), by simp [he₀]⟩
    | succ j =>
      have hj := hx j.castSucc_lt_succ
      exact ⟨_, by linarith [hh j], hj.le, fun _ ↦ hj, hrow j _ _ (.inr ⟨rfl, rfl⟩)⟩
  -- The neighbour on the right, or `x (n + 1)` itself at the right end.
  obtain ⟨b, hbh, hb, hb0, rowR⟩ : ∃ b, x b - x i ≤ h ∧ x i ≤ x b ∧
      (i ≠ Fin.last (n + 1) → x i < x b) ∧
      |(x b - x i) / 3 * d i + (x b - x i) / 6 * d b + e i| ≤ M * |x b - x i| ^ 3 / 8 := by
    cases i using Fin.lastCases with
    | last => exact ⟨Fin.last (n + 1), by simpa, le_rfl, (absurd rfl ·), by simp [he₁]⟩
    | cast j =>
      have hj := hx j.castSucc_lt_succ
      exact ⟨_, hh j, hj.le, fun _ ↦ hj, hrow j _ _ (.inl ⟨rfl, rfl⟩)⟩
  have hab : x a < x b := by
    rcases eq_or_ne i 0 with rfl | hi
    · exact ha.trans_lt (hb0 (Fin.last_pos).ne)
    · exact (ha0 hi).trans_le hb
  exact ⟨a, b, exists_abs_two_mul_add_le (sub_nonpos.2 ha) (sub_nonneg.2 hb)
    (sub_lt_sub_right hab _) hah hbh rowL rowR⟩

/-- **The moments of the complete spline.** The second derivatives of the complete cubic spline
interpolant at the breakpoints `x 0 < ⋯ < x (n + 1)` differ from those of `f` by at most
`(3 / 4) M h²`. -/
private theorem abs_iteratedDerivWithin_two_sub_le_of_complete {x : Fin (n + 1 + 1) → ℝ}
    (hx : StrictMono x) (hf : ContDiffOn ℝ 4 f (Icc (x 0) (x (Fin.last (n + 1)))))
    (hM : ∀ r ∈ Icc (x 0) (x (Fin.last (n + 1))),
      |iteratedDerivWithin 4 f (Icc (x 0) (x (Fin.last (n + 1)))) r| ≤ M)
    {h : ℝ} (hh : ∀ j : Fin (n + 1), x j.succ - x j.castSucc ≤ h)
    (hs : IsCubicSpline x s) (hfs : ∀ i, s (x i) = f (x i))
    (hend : (EndCondition.complete (derivWithin f (Icc (x 0) (x (Fin.last (n + 1)))) (x 0))
      (derivWithin f (Icc (x 0) (x (Fin.last (n + 1)))) (x (Fin.last (n + 1))))).Holds
        (x 0) (x (Fin.last (n + 1))) s) (i : Fin (n + 1 + 1)) :
    |iteratedDerivWithin 2 s (Icc (x 0) (x (Fin.last (n + 1)))) (x i) -
      iteratedDerivWithin 2 f (Icc (x 0) (x (Fin.last (n + 1)))) (x i)| ≤ 3 / 4 * M * h ^ 2 := by
  rw [EndCondition.holds_complete] at hend
  refine abs_le_of_forall_exists_abs_two_mul_add_le
    (d := fun i ↦ iteratedDerivWithin 2 s (Icc (x 0) (x (Fin.last (n + 1)))) (x i) -
      iteratedDerivWithin 2 f (Icc (x 0) (x (Fin.last (n + 1)))) (x i))
    (exists_abs_two_mul_add_le_of_rows (e := fun i ↦
      derivWithin s (Icc (x 0) (x (Fin.last (n + 1)))) (x i) -
        derivWithin f (Icc (x 0) (x (Fin.last (n + 1)))) (x i)) hx hh (fun j i k hik ↦ ?_)
      (sub_eq_zero.2 hend.1) (sub_eq_zero.2 hend.2)) i
  have hj := hx.monotone (Fin.castSucc_le_succ j)
  rcases hik with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact abs_moment_row_le hx hf hM hs hfs j (left_mem_Icc.2 hj) (right_mem_Icc.2 hj)
      j.castSucc_lt_succ.ne
  · exact abs_moment_row_le hx hf hM hs hfs j (right_mem_Icc.2 hj) (left_mem_Icc.2 hj)
      j.castSucc_lt_succ.ne'

/-! ### The error on a piece -/

/-- In the interior of a piece, the third derivative of a cubic spline is the slope of its second
derivative within `[x 0, x n]` across the piece. -/
theorem IsCubicSpline.iteratedDeriv_three_eq (hx : StrictMono x) (hs : IsCubicSpline x s)
    (i : Fin n) {y : ℝ} (hy : y ∈ Ioo (x i.castSucc) (x i.succ)) :
    iteratedDeriv 3 s y =
      (iteratedDerivWithin 2 s (Icc (x 0) (x (Fin.last n))) (x i.succ) -
        iteratedDerivWithin 2 s (Icc (x 0) (x (Fin.last n))) (x i.castSucc)) /
        (x i.succ - x i.castSucc) := by
  obtain ⟨p, hp3, hp⟩ := hs.exists_eq_eval i
  have hi := hx i.castSucc_lt_succ
  obtain ⟨c₀, c₁, c₂, c₃, hc⟩ := exists_eval_cubic hp3
  have hev : s =ᶠ[𝓝 y] fun z ↦ p.eval z :=
    Filter.eventuallyEq_of_mem (Icc_mem_nhds hy.1 hy.2) hp
  rw [hev.iteratedDeriv_eq, hs.eqOn_iteratedDerivWithin_two hx i hp (right_mem_Icc.2 hi.le),
    hs.eqOn_iteratedDerivWithin_two hx i hp (left_mem_Icc.2 hi.le)]
  have hd (q : ℝ[X]) : deriv (fun z ↦ q.eval z) = fun z ↦ q.derivative.eval z :=
    funext fun z ↦ q.deriv
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, hd]
  simp only [(hc _).2.2.2, (hc _).2.2.1]
  field_simp [sub_ne_zero.2 hi.ne']
  ring

/-- On a piece `[x j, x (j + 1)]` of length `δ`, if the moment errors at its ends are at most `B`,
then the second derivatives of `f` and `s` differ by at most `B + M δ² / 8`, and the third
derivative of `f` differs from the slope of `s''` across the piece by at most
`(2 B + M δ² / 2) / δ`. -/
private theorem abs_iteratedDerivWithin_sub_le_of_piece (hx : StrictMono x)
    (hf : ContDiffOn ℝ 4 f (Icc (x 0) (x (Fin.last n))))
    (hM : ∀ r ∈ Icc (x 0) (x (Fin.last n)),
      |iteratedDerivWithin 4 f (Icc (x 0) (x (Fin.last n))) r| ≤ M)
    (hs : IsCubicSpline x s) {B : ℝ}
    (hB : ∀ i, |iteratedDerivWithin 2 s (Icc (x 0) (x (Fin.last n))) (x i) -
      iteratedDerivWithin 2 f (Icc (x 0) (x (Fin.last n))) (x i)| ≤ B)
    (j : Fin n) {y : ℝ} (hy : y ∈ Icc (x j.castSucc) (x j.succ)) :
    |iteratedDerivWithin 2 f (Icc (x 0) (x (Fin.last n))) y -
        iteratedDerivWithin 2 s (Icc (x 0) (x (Fin.last n))) y| ≤
      B + M * (x j.succ - x j.castSucc) ^ 2 / 8 ∧
    |iteratedDerivWithin 3 f (Icc (x 0) (x (Fin.last n))) y -
        (iteratedDerivWithin 2 s (Icc (x 0) (x (Fin.last n))) (x j.succ) -
          iteratedDerivWithin 2 s (Icc (x 0) (x (Fin.last n))) (x j.castSucc)) /
          (x j.succ - x j.castSucc)| ≤
      (2 * B + M * (x j.succ - x j.castSucc) ^ 2 / 2) / (x j.succ - x j.castSucc) := by
  obtain ⟨p, hp3, hp⟩ := hs.exists_eq_eval j
  obtain ⟨c₀, c₁, c₂, c₃, hc⟩ := exists_eval_cubic hp3
  have hlt := hx j.castSucc_lt_succ
  have hδ := sub_pos.2 hlt
  have hsub := hx.monotone.Icc_castSucc_succ_subset j
  have ha := left_mem_Icc.2 hlt.le
  have hb := right_mem_Icc.2 hlt.le
  have hR {z : ℝ} (hz : z ∈ Icc (x j.castSucc) (x j.succ)) :=
    hf.norm_iteratedDerivWithin_sub_sub_smul_le (k := 2) (by norm_num) hM (hsub hy) (hsub hz)
  simp only [smul_eq_mul, Real.norm_eq_abs, Nat.reduceAdd] at hR
  have hBa := hB j.castSucc
  have hBb := hB j.succ
  have hS {z : ℝ} (hz : z ∈ Icc (x j.castSucc) (x j.succ)) :
      iteratedDerivWithin 2 s (Icc (x 0) (x (Fin.last n))) z = 2 * c₂ + 6 * c₃ * z :=
    (hs.eqOn_iteratedDerivWithin_two hx j hp hz).trans (hc z).2.2.1
  rw [hS ha, abs_sub_comm] at hBa
  rw [hS hb, abs_sub_comm] at hBb
  rw [hS hy, hS ha, hS hb]
  have hP : 0 ≤ x j.succ - y := sub_nonneg.2 hy.2
  have hQ : 0 ≤ y - x j.castSucc := sub_nonneg.2 hy.1
  obtain ⟨hBa₁, hBa₂⟩ := abs_le.1 hBa
  obtain ⟨hBb₁, hBb₂⟩ := abs_le.1 hBb
  obtain ⟨hRa₁, hRa₂⟩ := abs_le.1 (hR ha)
  obtain ⟨hRb₁, hRb₂⟩ := abs_le.1 (hR hb)
  have hPQ : (x j.succ - y) * (y - x j.castSucc) ≤ (x j.succ - x j.castSucc) ^ 2 / 4 := by
    nlinarith [sq_nonneg (x j.succ - y - (y - x j.castSucc))]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM _ (hsub hy))
  -- Both estimates are proved after multiplication by the length of the piece.
  have hmul (z : ℝ) : |z| * (x j.succ - x j.castSucc) = |z * (x j.succ - x j.castSucc)| := by
    rw [abs_mul, abs_of_pos hδ]
  constructor
  · refine le_of_mul_le_mul_right ?_ hδ
    rw [hmul, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hBa₂ hP, mul_le_mul_of_nonneg_left hBa₁ hP,
      mul_le_mul_of_nonneg_left hBb₂ hQ, mul_le_mul_of_nonneg_left hBb₁ hQ,
      mul_le_mul_of_nonneg_left hRa₂ hP, mul_le_mul_of_nonneg_left hRa₁ hP,
      mul_le_mul_of_nonneg_left hRb₂ hQ, mul_le_mul_of_nonneg_left hRb₁ hQ,
      mul_le_mul_of_nonneg_left hPQ (by positivity : 0 ≤ M * (x j.succ - x j.castSucc) / 2)]
  · have h₃ : (2 * c₂ + 6 * c₃ * x j.succ - (2 * c₂ + 6 * c₃ * x j.castSucc)) /
        (x j.succ - x j.castSucc) = 6 * c₃ := by
      field_simp
      ring
    rw [h₃, le_div_iff₀ hδ, hmul, abs_le]
    constructor <;> nlinarith [mul_nonneg hM0 (mul_nonneg hP hQ)]

/-! ### The error bounds -/

/-- The degenerate case of the error bounds: if some step of `x` is not positive, while `h`
bounds every step and `h ≤ K` times every step, then no step is positive. So `[x 0, x n]` is
empty or a single breakpoint, where `f` and `s` agree and all derivatives within it vanish, and
every open piece is empty. -/
private theorem completeSpline_error_le_two_of_le {L h K : ℝ}
    (hh : ∀ i : Fin n, x i.succ - x i.castSucc ≤ h)
    (hK : ∀ i : Fin n, h ≤ K * (x i.succ - x i.castSucc)) (hfs : ∀ i, s (x i) = f (x i))
    {i₀ : Fin n} (hi₀ : x i₀.succ ≤ x i₀.castSucc) :
    (∀ k ≤ 2, ∀ y ∈ Icc (x 0) (x (Fin.last n)),
      |iteratedDerivWithin k f (Icc (x 0) (x (Fin.last n))) y -
        iteratedDerivWithin k s (Icc (x 0) (x (Fin.last n))) y| ≤ 2 * L * h ^ (4 - k)) ∧
    ∀ i : Fin n, ∀ y ∈ Ioo (x i.castSucc) (x i.succ),
      |iteratedDerivWithin 3 f (Icc (x 0) (x (Fin.last n))) y - iteratedDeriv 3 s y| ≤
        2 * K * L * h := by
  -- A positive step `j` would give `0 < h ≤ K dⱼ` and `h ≤ K dᵢ₀` with `dᵢ₀ ≤ 0`.
  have hanti : Antitone x := Fin.antitone_iff_succ_le.2 fun j ↦ by
    by_contra hj
    have h₀ : 0 < K * (x i₀.succ - x i₀.castSucc) := by linarith [hh j, hK i₀]
    have h₁ : 0 < K * (x j.succ - x j.castSucc) := by linarith [hh j, hK j]
    nlinarith [mul_pos h₀ (sub_pos.2 (not_le.1 hj)), mul_pos h₁ (sub_pos.2 (not_le.1 hj)),
      mul_nonpos_iff.2 (Or.inr ⟨(sub_nonpos.2 hi₀), h₁.le⟩)]
  refine ⟨fun k hk y hy ↦ ?_, fun i y hy ↦ absurd (hy.1.trans hy.2)
    (not_lt.2 (hanti (Fin.castSucc_le_succ i)))⟩
  have hl : x (Fin.last n) = x 0 := le_antisymm (hanti (Fin.zero_le _)) (hy.1.trans hy.2)
  obtain rfl : y = x 0 := le_antisymm (hy.2.trans hl.le) hy.1
  -- All breakpoints coincide, so `h = 0`.
  have hc (i : Fin (n + 1)) : x i = x 0 :=
    le_antisymm (hanti (Fin.zero_le i)) (hl ▸ hanti (Fin.le_last i))
  have hstep : x i₀.succ - x i₀.castSucc = 0 := by rw [hc i₀.succ, hc i₀.castSucc, sub_self]
  obtain rfl : h = 0 :=
    le_antisymm (by simpa [hstep] using hK i₀) (by simpa [hstep] using hh i₀)
  -- A single point has no accumulation point, so derivatives within it vanish.
  have hacc : ¬AccPt (x 0) (Filter.principal {x 0}) := fun h ↦
    (accPt_iff_frequently.1 h).exists.elim fun y hy ↦ hy.1 hy.2
  have hz (g : ℝ → ℝ) (m : ℕ) : iteratedDerivWithin (m + 1) g {x 0} (x 0) = 0 := by
    rw [iteratedDerivWithin_succ]
    exact derivWithin_zero_of_not_accPt hacc
  rw [hl, Icc_self, zero_pow (by omega), mul_zero]
  cases k with
  | zero => simp [hfs 0]
  | succ m => simp [hz]

/-- **Error of complete cubic spline interpolation.** Let `s` be a cubic spline on breakpoints
`x 0, …, x n`, `n ≥ 1`, interpolating a function `f` of class `C⁴` on `[x 0, x n]` with the
complete end conditions `s' = f'` at `x 0` and `x n`. If `|f⁽⁴⁾| ≤ L` on `[x 0, x n]`, every step
`x (i + 1) - x i` is at most `h` and `h ≤ K (x (i + 1) - x i)`, then
`|f⁽ᵏ⁾ - s⁽ᵏ⁾| ≤ 2 L h^(4 - k)` on `[x 0, x n]` for `k ≤ 2`, and `|f''' - s'''| ≤ 2 K L h` in the
interior of every piece. All derivatives of `f`, and those of `s` of order at most `2`, are taken
within `[x 0, x n]`. The breakpoints need not be assumed increasing: the conditions on the steps
force them to be strictly increasing unless no step is positive, and then `[x 0, x n]` has at most
one point and the bounds hold trivially. -/
theorem completeSpline_error_le_two (hn : 0 < n) {L h K : ℝ}
    (hf : ContDiffOn ℝ 4 f (Icc (x 0) (x (Fin.last n))))
    (hL : ∀ y ∈ Icc (x 0) (x (Fin.last n)),
      |iteratedDerivWithin 4 f (Icc (x 0) (x (Fin.last n))) y| ≤ L)
    (hh : ∀ i : Fin n, x i.succ - x i.castSucc ≤ h)
    (hK : ∀ i : Fin n, h ≤ K * (x i.succ - x i.castSucc))
    (hs : IsCubicSpline x s) (hfs : ∀ i, s (x i) = f (x i))
    (hend : (EndCondition.complete (derivWithin f (Icc (x 0) (x (Fin.last n))) (x 0))
      (derivWithin f (Icc (x 0) (x (Fin.last n))) (x (Fin.last n)))).Holds
        (x 0) (x (Fin.last n)) s) :
    (∀ k ≤ 2, ∀ y ∈ Icc (x 0) (x (Fin.last n)),
      |iteratedDerivWithin k f (Icc (x 0) (x (Fin.last n))) y -
        iteratedDerivWithin k s (Icc (x 0) (x (Fin.last n))) y| ≤ 2 * L * h ^ (4 - k)) ∧
    ∀ i : Fin n, ∀ y ∈ Ioo (x i.castSucc) (x i.succ),
      |iteratedDerivWithin 3 f (Icc (x 0) (x (Fin.last n))) y - iteratedDeriv 3 s y| ≤
        2 * K * L * h := by
  by_cases hpos : ∀ i : Fin n, x i.castSucc < x i.succ
  swap
  · obtain ⟨i₀, hi₀⟩ := not_forall.1 hpos
    exact completeSpline_error_le_two_of_le hh hK hfs (not_lt.1 hi₀)
  have hx : StrictMono x := Fin.strictMono_iff_lt_succ.2 hpos
  have hab := hx.zero_lt_last hn
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL _ (left_mem_Icc.2 hab.le))
  have hpiece := abs_iteratedDerivWithin_sub_le_of_piece hx hf hL hs (B := 3 / 4 * L * h ^ 2) <| by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 hn
    exact abs_iteratedDerivWithin_two_sub_le_of_complete hx hf hL hh hs hfs hend
  have hh0 : 0 ≤ h := (sub_pos.2 (hpos ⟨0, hn⟩)).le.trans (hh _)
  refine ⟨fun k hk y hy ↦ ?_, fun i y hy ↦ ?_⟩
  · obtain ⟨j, hj⟩ := exists_mem_Icc_castSucc_succ x hn.ne' hy
    have hlt := hx j.castSucc_lt_succ
    have hδh := hh j
    have hδ := sub_pos.2 hlt
    have hδ2 : (x j.succ - x j.castSucc) ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ hδ.le hδh 2
    have h₂ (z : ℝ) (hz : z ∈ Icc (x j.castSucc) (x j.succ)) :
        |iteratedDerivWithin 2 f (Icc (x 0) (x (Fin.last n))) z -
          iteratedDerivWithin 2 s (Icc (x 0) (x (Fin.last n))) z| ≤ L * h ^ 2 :=
      (hpiece j hz).1.trans (by nlinarith [mul_le_mul_of_nonneg_left hδ2 hL0])
    have hf₂ := hf.of_le (m := 2) (by norm_num)
    have hsub := hx.monotone.Icc_castSucc_succ_subset j
    have h₁ := hf₂.norm_derivWithin_sub_le_of_norm_iteratedDerivWithin_two_sub_le hs.contDiffOn hlt
      hsub (hfs _).symm (hfs _).symm h₂ hj
    have h₀ := hf₂.norm_sub_le_of_norm_iteratedDerivWithin_two_sub_le hs.contDiffOn hsub
      (hfs _).symm (hfs _).symm h₂ hj
    rw [Real.norm_eq_abs] at h₁ h₀
    have hLh : 0 ≤ L * h ^ 2 := by positivity
    interval_cases k
    · simp only [iteratedDerivWithin_zero]
      refine h₀.trans ((by gcongr : _ ≤ L * h ^ 2 * h ^ 2 / 8).trans ?_)
      norm_num
      nlinarith [mul_nonneg hLh (sq_nonneg h)]
    · simp only [iteratedDerivWithin_one]
      refine h₁.trans ((by gcongr : _ ≤ L * h ^ 2 * h / 2).trans ?_)
      norm_num
      nlinarith [mul_nonneg hLh hh0]
    · exact (h₂ y hj).trans (by norm_num; nlinarith)
  · have hlt := hx i.castSucc_lt_succ
    have hδh := hh i
    have hδ := sub_pos.2 hlt
    rw [hs.iteratedDeriv_three_eq hx i hy]
    refine (hpiece i (Ioo_subset_Icc_self hy)).2.trans ?_
    rw [div_le_iff₀ hδ]
    nlinarith [mul_le_mul_of_nonneg_left (hK i) (mul_nonneg hL0 hh0),
      mul_le_mul_of_nonneg_left hδh (mul_nonneg hL0 hδ.le),
      mul_le_mul_of_nonneg_left hδh (mul_nonneg hL0 hh0)]

end TauCeti
