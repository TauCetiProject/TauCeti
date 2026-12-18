/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Spline.Cubic.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import TauCeti.Analysis.Calculus.Taylor.Lagrange
import TauCeti.Analysis.Calculus.Taylor.LipschitzDeriv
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
and the bounds for `k = 1` and `k = 0` follow from Rolle's theorem and the mean value inequality,
since `f - s` vanishes at the breakpoints.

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

/-- The second derivative of a `C⁴` function on `[a, b]` whose fourth derivative is bounded by `M`
differs from its tangent line at `y` by at most `M (u - y)² / 2`. -/
private theorem abs_iteratedDerivWithin_two_sub_le (hf : ContDiffOn ℝ 4 f (Icc a b))
    (hM : ∀ r ∈ Icc a b, |iteratedDerivWithin 4 f (Icc a b) r| ≤ M) {y u : ℝ}
    (hy : y ∈ Icc a b) (hu : u ∈ Icc a b) :
    |iteratedDerivWithin 2 f (Icc a b) u - iteratedDerivWithin 2 f (Icc a b) y -
      (u - y) * iteratedDerivWithin 3 f (Icc a b) y| ≤ M * (u - y) ^ 2 / 2 := by
  rcases le_or_gt b a with hba | hab
  · -- A degenerate interval has at most one point.
    obtain rfl : u = y := by linarith [hu.1, hu.2, hy.1, hy.2]
    simp
  have hI := uniqueDiffOn_Icc hab
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM y hy)
  have hlip : LipschitzOnWith M.toNNReal (iteratedDerivWithin 3 f (Icc a b)) (Icc a b) :=
    (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun r hr ↦ hf.hasDerivWithinAt_iteratedDerivWithin (k := 3) (by norm_num) hI hr)
      fun r hr ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal _ hM0]
        exact hM r hr
  simpa only [smul_eq_mul, Real.norm_eq_abs, Real.coe_toNNReal _ hM0, Nat.reduceAdd] using
    norm_sub_sub_smul_le_of_lipschitzOnWith
      (fun r hr ↦ hf.hasDerivWithinAt_iteratedDerivWithin (k := 2) (by norm_num) hI hr) hlip hy hu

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
  have h₂ := abs_iteratedDerivWithin_two_sub_le hf hM hu hv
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
    _ ≤ |v - u| / 6 * (M * (v - u) ^ 2 / 2) + M * |v - u| ^ 3 / 24 := by
        rw [abs_mul, abs_div, abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6),
          abs_of_pos (by norm_num : (0 : ℝ) < 24)]
        gcongr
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

/-- **The moments of the complete spline.** The second derivatives of the complete cubic spline
interpolant at the breakpoints differ from those of `f` by at most `(3 / 4) M h²`. -/
private theorem abs_iteratedDerivWithin_two_sub_le_of_complete (hx : StrictMono x) (hn : 0 < n)
    (hf : ContDiffOn ℝ 4 f (Icc (x 0) (x (Fin.last n))))
    (hM : ∀ r ∈ Icc (x 0) (x (Fin.last n)),
      |iteratedDerivWithin 4 f (Icc (x 0) (x (Fin.last n))) r| ≤ M)
    {h : ℝ} (hh : ∀ j : Fin n, x j.succ - x j.castSucc ≤ h)
    (hs : IsCubicSpline x s) (hfs : ∀ i, s (x i) = f (x i))
    (hend : (EndCondition.complete (derivWithin f (Icc (x 0) (x (Fin.last n))) (x 0))
      (derivWithin f (Icc (x 0) (x (Fin.last n))) (x (Fin.last n)))).Holds
        (x 0) (x (Fin.last n)) s) (i : Fin (n + 1)) :
    |iteratedDerivWithin 2 s (Icc (x 0) (x (Fin.last n))) (x i) -
      iteratedDerivWithin 2 f (Icc (x 0) (x (Fin.last n))) (x i)| ≤ 3 / 4 * M * h ^ 2 := by
  have hh0 : 0 ≤ h :=
    (sub_pos.2 (hx (Fin.castSucc_lt_succ (i := (⟨0, hn⟩ : Fin n))))).le.trans (hh _)
  have row := abs_moment_row_le hx hf hM hs hfs
  rw [EndCondition.holds_complete] at hend
  -- The row on the left of `x i`, with a piece of length `0` at the left end.
  have hleft (i : Fin (n + 1)) : ∃ a : Fin (n + 1), ∃ σ : ℝ, -h ≤ σ ∧ σ ≤ 0 ∧ (i ≠ 0 → σ < 0) ∧
      |σ / 3 * (iteratedDerivWithin 2 s (Icc (x 0) (x (Fin.last n))) (x i) -
          iteratedDerivWithin 2 f (Icc (x 0) (x (Fin.last n))) (x i)) +
        σ / 6 * (iteratedDerivWithin 2 s (Icc (x 0) (x (Fin.last n))) (x a) -
          iteratedDerivWithin 2 f (Icc (x 0) (x (Fin.last n))) (x a)) +
        (derivWithin s (Icc (x 0) (x (Fin.last n))) (x i) -
          derivWithin f (Icc (x 0) (x (Fin.last n))) (x i))| ≤ M * |σ| ^ 3 / 8 := by
    rcases eq_or_ne i 0 with rfl | hi
    · exact ⟨0, 0, neg_nonpos.2 hh0, le_rfl, fun hi ↦ absurd rfl hi, by simp [hend.1]⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
    have hj := hx.monotone (Fin.castSucc_le_succ j)
    refine ⟨j.castSucc, x j.castSucc - x j.succ, by linarith [hh j], by linarith,
      fun _ ↦ by linarith [hx j.castSucc_lt_succ], ?_⟩
    exact row j (right_mem_Icc.2 hj) (left_mem_Icc.2 hj) j.castSucc_lt_succ.ne'
  -- The row on the right of `x i`, with a piece of length `0` at the right end.
  have hright (i : Fin (n + 1)) : ∃ b : Fin (n + 1), ∃ σ : ℝ, 0 ≤ σ ∧ σ ≤ h ∧
      (i ≠ Fin.last n → 0 < σ) ∧
      |σ / 3 * (iteratedDerivWithin 2 s (Icc (x 0) (x (Fin.last n))) (x i) -
          iteratedDerivWithin 2 f (Icc (x 0) (x (Fin.last n))) (x i)) +
        σ / 6 * (iteratedDerivWithin 2 s (Icc (x 0) (x (Fin.last n))) (x b) -
          iteratedDerivWithin 2 f (Icc (x 0) (x (Fin.last n))) (x b)) +
        (derivWithin s (Icc (x 0) (x (Fin.last n))) (x i) -
          derivWithin f (Icc (x 0) (x (Fin.last n))) (x i))| ≤ M * |σ| ^ 3 / 8 := by
    rcases eq_or_ne i (Fin.last n) with rfl | hi
    · exact ⟨Fin.last n, 0, le_rfl, hh0, fun hi ↦ absurd rfl hi, by simp [hend.2]⟩
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hi
    have hj := hx.monotone (Fin.castSucc_le_succ j)
    refine ⟨j.succ, x j.succ - x j.castSucc, by linarith [hx j.castSucc_lt_succ], hh j,
      fun _ ↦ by linarith [hx j.castSucc_lt_succ], ?_⟩
    exact row j (left_mem_Icc.2 hj) (right_mem_Icc.2 hj) j.castSucc_lt_succ.ne
  refine abs_le_of_forall_exists_abs_two_mul_add_le
    (d := fun i ↦ iteratedDerivWithin 2 s (Icc (x 0) (x (Fin.last n))) (x i) -
      iteratedDerivWithin 2 f (Icc (x 0) (x (Fin.last n))) (x i)) (fun i ↦ ?_) i
  obtain ⟨a, σL, hLh, hL, hL0, rowL⟩ := hleft i
  obtain ⟨b, σR, hR, hRh, hR0, rowR⟩ := hright i
  have hLR : σL < σR := by
    rcases eq_or_ne i 0 with rfl | hi
    · exact hL.trans_lt (hR0 fun h0 ↦ hn.ne' (by simpa using (congrArg Fin.val h0).symm))
    · exact (hL0 hi).trans_le hR
  obtain ⟨μ, hμ⟩ := exists_abs_two_mul_add_le hL hR hLR hLh hRh rowL rowR
  exact ⟨a, b, μ, hμ⟩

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
  have hRa := abs_iteratedDerivWithin_two_sub_le hf hM (hsub hy) (hsub ha)
  have hRb := abs_iteratedDerivWithin_two_sub_le hf hM (hsub hy) (hsub hb)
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
  obtain ⟨hRa₁, hRa₂⟩ := abs_le.1 hRa
  obtain ⟨hRb₁, hRb₂⟩ := abs_le.1 hRb
  have hPQ : (x j.succ - y) * (y - x j.castSucc) ≤ (x j.succ - x j.castSucc) ^ 2 / 4 := by
    nlinarith [sq_nonneg (x j.succ - y - (y - x j.castSucc))]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM _ (hsub hy))
  constructor
  · rw [← mul_le_mul_iff_of_pos_right hδ, ← abs_of_pos hδ, ← abs_mul, abs_of_pos hδ, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hBa₂ hP, mul_le_mul_of_nonneg_left hBa₁ hP,
      mul_le_mul_of_nonneg_left hBb₂ hQ, mul_le_mul_of_nonneg_left hBb₁ hQ,
      mul_le_mul_of_nonneg_left hRa₂ hP, mul_le_mul_of_nonneg_left hRa₁ hP,
      mul_le_mul_of_nonneg_left hRb₂ hQ, mul_le_mul_of_nonneg_left hRb₁ hQ,
      mul_le_mul_of_nonneg_left hPQ (by positivity : 0 ≤ M * (x j.succ - x j.castSucc) / 2)]
  · have h₃ : (2 * c₂ + 6 * c₃ * x j.succ - (2 * c₂ + 6 * c₃ * x j.castSucc)) /
        (x j.succ - x j.castSucc) = 6 * c₃ := by
      field_simp
      ring
    rw [h₃, le_div_iff₀ hδ, ← abs_of_pos hδ, ← abs_mul, abs_of_pos hδ, abs_le]
    constructor <;> nlinarith [mul_nonneg hM0 (mul_nonneg hP hQ)]

/-- Two functions of class `C²` on `[a, b]` that agree at the ends of a subinterval `[c, d]`, and
whose second derivatives within `[a, b]` differ by at most `C` on `[c, d]`, have first derivatives
differing by at most `C (d - c)` and values differing by at most `C (d - c)²` on `[c, d]`. -/
private theorem abs_sub_le_of_abs_iteratedDerivWithin_two_sub_le {c d C : ℝ} (hcd : c < d)
    (hsub : Icc c d ⊆ Icc a b) (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hs : ContDiffOn ℝ 2 s (Icc a b)) (hc : f c = s c) (hd : f d = s d)
    (hC : ∀ y ∈ Icc c d,
      |iteratedDerivWithin 2 f (Icc a b) y - iteratedDerivWithin 2 s (Icc a b) y| ≤ C)
    {y : ℝ} (hy : y ∈ Icc c d) :
    |derivWithin f (Icc a b) y - derivWithin s (Icc a b) y| ≤ C * (d - c) ∧
      |f y - s y| ≤ C * (d - c) ^ 2 := by
  have hI := uniqueDiffOn_Icc
    ((hsub (left_mem_Icc.2 hcd.le)).1.trans_lt (hcd.trans_le (hsub (right_mem_Icc.2 hcd.le)).2))
  have h₁ {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Icc a b)) {r : ℝ} (hr : r ∈ Icc c d) :
      HasDerivWithinAt g (derivWithin g (Icc a b) r) (Icc c d) r :=
    ((hg.differentiableOn (by norm_num) r (hsub hr)).hasDerivWithinAt).mono hsub
  have h₂ {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Icc a b)) {r : ℝ} (hr : r ∈ Icc c d) :
      HasDerivWithinAt (derivWithin g (Icc a b)) (iteratedDerivWithin 2 g (Icc a b) r)
        (Icc c d) r := by
    simpa only [iteratedDerivWithin_one] using
      (hg.hasDerivWithinAt_iteratedDerivWithin (k := 1) (by norm_num) hI (hsub hr)).mono hsub
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC c (left_mem_Icc.2 hcd.le))
  obtain ⟨ξ, hξ, hξ0⟩ := exists_hasDerivAt_eq_zero hcd
    (fun r hr ↦ ((h₁ hf hr).sub (h₁ hs hr)).continuousWithinAt)
    (by simp only [Pi.sub_apply, hc, hd, sub_self])
    fun r hr ↦ ((h₁ hf (Ioo_subset_Icc_self hr)).sub
      (h₁ hs (Ioo_subset_Icc_self hr))).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  have hd₁ {r : ℝ} (hr : r ∈ Icc c d) :
      |derivWithin f (Icc a b) r - derivWithin s (Icc a b) r| ≤ C * (d - c) := by
    have h := (convex_Icc c d).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr ↦ (h₂ hf hr).sub (h₂ hs hr)) (fun r hr ↦ hC r hr) (Ioo_subset_Icc_self hξ) hr
    rw [Pi.sub_apply, Pi.sub_apply, hξ0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (abs_sub_le_iff.2 ⟨by linarith [hr.2, hξ.1], by linarith [hr.1, hξ.2]⟩) hC0)
  refine ⟨hd₁ hy, ?_⟩
  have h := (convex_Icc c d).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr ↦ (h₁ hf hr).sub (h₁ hs hr)) (fun r hr ↦ hd₁ hr) (left_mem_Icc.2 hcd.le) hy
  rw [Pi.sub_apply, Pi.sub_apply, hc, sub_self, sub_zero, Real.norm_eq_abs,
    Real.norm_eq_abs] at h
  calc |f y - s y| ≤ C * (d - c) * |y - c| := h
    _ ≤ C * (d - c) * (d - c) := by
        gcongr
        exact abs_sub_le_iff.2 ⟨by linarith [hy.2], by linarith [hy.1]⟩
    _ = C * (d - c) ^ 2 := by ring

/-! ### The error bounds -/

/-- The degenerate case of the error bounds: if some step of `x` is not positive, while `h`
bounds every step and `h ≤ K` times every step, then no step is positive. So `[x 0, x n]` is
empty or a single breakpoint, where `f` and `s` agree and all derivatives within it vanish, and
every open piece is empty. -/
private theorem completeSpline_error_le_two_of_le {L h K : ℝ}
    (hL : ∀ y ∈ Icc (x 0) (x (Fin.last n)),
      |iteratedDerivWithin 4 f (Icc (x 0) (x (Fin.last n))) y| ≤ L)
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
  -- All breakpoints coincide, so `0 ≤ h`.
  have hc (i : Fin (n + 1)) : x i = x 0 :=
    le_antisymm (hanti (Fin.zero_le i)) (hl ▸ hanti (Fin.le_last i))
  have hh0 : 0 ≤ h := by linarith [hh i₀, hc i₀.succ, hc i₀.castSucc]
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL _ hy)
  -- A single point has no accumulation point, so derivatives within it vanish.
  have hacc : ¬AccPt (x 0) (Filter.principal {x 0}) := fun h ↦
    (accPt_iff_frequently.1 h).exists.elim fun y hy ↦ hy.1 hy.2
  have hz (g : ℝ → ℝ) (m : ℕ) : iteratedDerivWithin (m + 1) g {x 0} (x 0) = 0 := by
    rw [iteratedDerivWithin_succ]
    exact derivWithin_zero_of_not_accPt hacc
  rw [hl, Icc_self]
  interval_cases k
  · simp only [iteratedDerivWithin_zero, hfs 0, sub_self, abs_zero]
    positivity
  · rw [hz, hz, sub_self, abs_zero]
    positivity
  · rw [hz, hz, sub_self, abs_zero]
    positivity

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
    exact completeSpline_error_le_two_of_le hL hh hK hfs (not_lt.1 hi₀)
  have hx : StrictMono x := Fin.strictMono_iff_lt_succ.2 hpos
  have hab := hx.zero_lt_last hn
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL _ (left_mem_Icc.2 hab.le))
  have hpiece := abs_iteratedDerivWithin_sub_le_of_piece hx hf hL hs
    (abs_iteratedDerivWithin_two_sub_le_of_complete hx hn hf hL hh hs hfs hend)
  refine ⟨fun k hk y hy ↦ ?_, fun i y hy ↦ ?_⟩
  · obtain ⟨j, hj⟩ := exists_mem_Icc_castSucc_succ x hn.ne' hy
    have hlt := hx j.castSucc_lt_succ
    have hδh := hh j
    have hδ := sub_pos.2 hlt
    have hh0 : 0 ≤ h := hδ.le.trans hδh
    have hδ2 : (x j.succ - x j.castSucc) ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ hδ.le hδh 2
    have h₂ (z : ℝ) (hz : z ∈ Icc (x j.castSucc) (x j.succ)) :
        |iteratedDerivWithin 2 f (Icc (x 0) (x (Fin.last n))) z -
          iteratedDerivWithin 2 s (Icc (x 0) (x (Fin.last n))) z| ≤ L * h ^ 2 :=
      (hpiece j hz).1.trans (by nlinarith [mul_le_mul_of_nonneg_left hδ2 hL0])
    obtain ⟨h₁, h₀⟩ := abs_sub_le_of_abs_iteratedDerivWithin_two_sub_le hlt
      (hx.monotone.Icc_castSucc_succ_subset j) (hf.of_le (by norm_num)) hs.contDiffOn
      (hfs _).symm (hfs _).symm h₂ hj
    have hLh : 0 ≤ L * h ^ 2 := by positivity
    interval_cases k
    · calc |iteratedDerivWithin 0 f (Icc (x 0) (x (Fin.last n))) y -
            iteratedDerivWithin 0 s (Icc (x 0) (x (Fin.last n))) y| ≤
            L * h ^ 2 * (x j.succ - x j.castSucc) ^ 2 := by
            simpa only [iteratedDerivWithin_zero] using h₀
        _ ≤ L * h ^ 2 * h ^ 2 := by gcongr
        _ ≤ 2 * L * h ^ (4 - 0) := by norm_num; nlinarith [mul_nonneg hLh (sq_nonneg h)]
    · calc |iteratedDerivWithin 1 f (Icc (x 0) (x (Fin.last n))) y -
            iteratedDerivWithin 1 s (Icc (x 0) (x (Fin.last n))) y| ≤
            L * h ^ 2 * (x j.succ - x j.castSucc) := by
            simpa only [iteratedDerivWithin_one] using h₁
        _ ≤ L * h ^ 2 * h := by gcongr
        _ ≤ 2 * L * h ^ (4 - 1) := by norm_num; nlinarith [mul_nonneg hLh hh0]
    · exact (h₂ y hj).trans (by norm_num; nlinarith)
  · have hlt := hx i.castSucc_lt_succ
    have hδh := hh i
    have hδ := sub_pos.2 hlt
    have hh0 : 0 ≤ h := hδ.le.trans hδh
    rw [hs.iteratedDeriv_three_eq hx i hy]
    refine (hpiece i (Ioo_subset_Icc_self hy)).2.trans ?_
    rw [div_le_iff₀ hδ]
    nlinarith [mul_le_mul_of_nonneg_left (hK i) (mul_nonneg hL0 hh0),
      mul_le_mul_of_nonneg_left hδh (mul_nonneg hL0 hδ.le),
      mul_le_mul_of_nonneg_left hδh (mul_nonneg hL0 hh0)]

end TauCeti
