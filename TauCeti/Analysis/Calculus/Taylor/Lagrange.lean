/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Analysis.Calculus.IteratedDeriv.Within

/-!
# The Lagrange remainder within a convex set and the second difference quotient

Mathlib's `taylor_mean_remainder_lagrange` expands `f x` about `x₀` with the derivatives taken
within the interval `uIcc x₀ x` between the two points. For a function that is `C^(n+1)` on a
convex set `s` containing both points the same expansion holds with all derivatives taken within
`s`, which is the form needed when several expansions about the same point are combined. For a
function on `ℝ` whose derivatives `f, f′, …, f^(n)` are differentiable it holds with the ordinary
iterated derivatives, with no continuity of `f^(n+1)`.

Adding the expansions of order three at `x + h` and `x - h` gives the classical estimate of the
symmetric second difference quotient:
`|(f (x + h) - 2 f x + f (x - h)) / h² - f''(x)| ≤ h² M / 12`, where `M` bounds the fourth
derivative on `(x - h, x + h)`. The constant `1 / 12` is attained by `f x = x ^ 4` at `x = 0`.

## Main results

* `TauCeti.exists_sub_taylorWithinEval_eq_iteratedDerivWithin_mul`: Taylor's theorem with the
  Lagrange form of the remainder, with derivatives within a convex set.
* `TauCeti.exists_sub_taylorWithinEval_univ_eq_iteratedDeriv_mul`: the same with the derivatives
  of a function on all of `ℝ`, assuming only that `f, f′, …, f^(n)` are differentiable.
* `TauCeti.exists_mem_Icc_sub_taylorWithinEval_univ_eq_mul`: if moreover `f^(n+1)` takes values
  in `[a, b]`, the remainder is `c (x - x₀)^(n+1) / (n+1)!` with `c ∈ [a, b]`, for all `x₀, x`.
* `TauCeti.abs_secondDifference_sub_iteratedDerivWithin_le`: the second difference quotient of a
  function that is `C⁴` on a convex set differs from the second derivative within that set by at
  most `h² M / 12`.
* `TauCeti.abs_secondDifference_sub_le`: the same on the interval `[x - h, x + h]` itself, for
  `0 ≤ h`.

## References

* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  (7.4.11), p. 585.
-/

public section

open Set
open scoped Nat Topology

namespace TauCeti

/-- **Taylor's theorem with the Lagrange form of the remainder, within a convex set.** If `f` is
`C^(n+1)` on a convex set `s` of real numbers and `x₀ ≠ x` are points of `s`, then for some `x'`
strictly between `x₀` and `x`,
`f x - (P_n f)(x₀, x) = f^(n+1)(x') (x - x₀)^(n+1) / (n+1)!`, where the Taylor polynomial and the
derivative are taken within `s`. -/
theorem exists_sub_taylorWithinEval_eq_iteratedDerivWithin_mul {f : ℝ → ℝ} {s : Set ℝ}
    {x₀ x : ℝ} {n : ℕ} (hs : Convex ℝ s) (hx₀ : x₀ ∈ s) (hx : x ∈ s) (hne : x₀ ≠ x)
    (hf : ContDiffOn ℝ (n + 1) f s) :
    ∃ x' ∈ uIoo x₀ x, f x - taylorWithinEval f n s x₀ x =
      iteratedDerivWithin (n + 1) f s x' * (x - x₀) ^ (n + 1) / (n + 1)! := by
  have hsub : uIcc x₀ x ⊆ s := hs.ordConnected.uIcc_subset hx₀ hx
  have hu : UniqueDiffOn ℝ (uIcc x₀ x) := uniqueDiffOn_uIcc hne
  have hs' : UniqueDiffOn ℝ s := uniqueDiffOn_convex hs
    ((nonempty_uIoo.2 hne).mono (interior_maximal (uIoo_subset_uIcc_self.trans hsub) isOpen_Ioo))
  -- Within the interval between the two points the derivatives are those within `s`.
  have key {k : ℕ} (hk : k ≤ n + 1) {y : ℝ} (hy : y ∈ uIcc x₀ x) :
      iteratedDerivWithin k f (uIcc x₀ x) y = iteratedDerivWithin k f s y :=
    hf.iteratedDerivWithin_eq_of_subset (mod_cast hk) hsub hu hs' hy
  obtain ⟨x', hx', h⟩ := taylor_mean_remainder_lagrange hne (hf.of_succ.mono hsub)
    (((hf.mono hsub).differentiableOn_iteratedDerivWithin (mod_cast n.lt_succ_self) hu).mono
      uIoo_subset_uIcc_self)
  refine ⟨x', hx', ?_⟩
  rw [← key le_rfl (uIoo_subset_uIcc_self hx'), ← h, taylor_within_apply, taylor_within_apply]
  refine congrArg (f x - ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
  rw [key (Finset.mem_range.1 hk).le left_mem_uIcc]

/-- **Taylor's theorem with the Lagrange form of the remainder, for derivatives on `ℝ`.** If
`f, f′, …, f^(n)` are differentiable on `ℝ` and `x₀ ≠ x`, then for some `x'` strictly between `x₀`
and `x`, `f x - (P_n f)(x₀, x) = f^(n+1)(x') (x - x₀)^(n+1) / (n+1)!`, where `P_n f` is the Taylor
polynomial with the ordinary derivatives. The derivative `f^(n+1)` need not be continuous. -/
theorem exists_sub_taylorWithinEval_univ_eq_iteratedDeriv_mul {f : ℝ → ℝ} {n : ℕ}
    (hf : ∀ j ≤ n, Differentiable ℝ (iteratedDeriv j f)) {x₀ x : ℝ} (hne : x₀ ≠ x) :
    ∃ x' ∈ uIoo x₀ x, f x - taylorWithinEval f n univ x₀ x =
      iteratedDeriv (n + 1) f x' * (x - x₀) ^ (n + 1) / (n + 1)! := by
  have hc : ContDiff ℝ n f :=
    contDiff_of_differentiable_iteratedDeriv fun m hm => hf m (mod_cast hm)
  have hu : UniqueDiffOn ℝ (uIcc x₀ x) := uniqueDiffOn_uIcc hne
  -- On the closed interval the derivatives within it are the ordinary ones, up to order `n`.
  have key {j : ℕ} (hj : j ≤ n) {y : ℝ} (hy : y ∈ uIcc x₀ x) :
      iteratedDerivWithin j f (uIcc x₀ x) y = iteratedDeriv j f y :=
    iteratedDerivWithin_eq_iteratedDeriv hu (hc.of_le (mod_cast hj)).contDiffAt hy
  obtain ⟨x', hx', h⟩ := taylor_mean_remainder_lagrange hne hc.contDiffOn
    ((hf n le_rfl).differentiableOn.congr fun y hy => key le_rfl (uIoo_subset_uIcc_self hy))
  refine ⟨x', hx', ?_⟩
  -- At the interior point `x'` the derivative within the interval of `f^(n)` is `f^(n+1)(x')`.
  have hnhds : uIcc x₀ x ∈ 𝓝 x' :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx') uIoo_subset_uIcc_self
  rw [iteratedDerivWithin_succ, derivWithin_congr (fun y hy => key le_rfl hy)
      (key le_rfl (uIoo_subset_uIcc_self hx')), derivWithin_of_mem_nhds hnhds,
    ← iteratedDeriv_succ] at h
  rw [← h, taylor_within_apply, taylor_within_apply]
  refine congrArg (f x - ·) (Finset.sum_congr rfl fun i hi => ?_)
  rw [iteratedDerivWithin_univ, key (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) left_mem_uIcc]

/-- **The Lagrange remainder for a bounded derivative.** If `f, f′, …, f^(n)` are differentiable
on `ℝ` and `f^(n+1)` takes values in `[a, b]`, then for all `x₀` and `x` the remainder
`f x - (P_n f)(x₀, x)` is `c (x - x₀)^(n+1) / (n+1)!` for some `c ∈ [a, b]`. -/
theorem exists_mem_Icc_sub_taylorWithinEval_univ_eq_mul {f : ℝ → ℝ} {n : ℕ} {a b : ℝ}
    (hf : ∀ j ≤ n, Differentiable ℝ (iteratedDeriv j f))
    (hab : ∀ y, iteratedDeriv (n + 1) f y ∈ Icc a b) (x₀ x : ℝ) :
    ∃ c ∈ Icc a b, f x - taylorWithinEval f n univ x₀ x = c * (x - x₀) ^ (n + 1) / (n + 1)! := by
  rcases eq_or_ne x₀ x with rfl | hne
  · exact ⟨a, ⟨le_rfl, (hab x₀).1.trans (hab x₀).2⟩, by simp [taylorWithinEval_self]⟩
  · obtain ⟨x', -, hx'⟩ := exists_sub_taylorWithinEval_univ_eq_iteratedDeriv_mul hf hne
    exact ⟨_, hab x', hx'⟩

/-- The expansion of order three about `x` at `x + d`, with the Lagrange remainder and all
derivatives within a convex set. -/
private theorem exists_eq_add_iteratedDerivWithin_four_mul {f : ℝ → ℝ} {s : Set ℝ} {x d : ℝ}
    (hs : Convex ℝ s) (hx : x ∈ s) (hxd : x + d ∈ s) (hd : d ≠ 0) (hf : ContDiffOn ℝ 4 f s) :
    ∃ ξ ∈ uIoo x (x + d), f (x + d) = f x + derivWithin f s x * d +
      iteratedDerivWithin 2 f s x * d ^ 2 / 2 + iteratedDerivWithin 3 f s x * d ^ 3 / 6 +
      iteratedDerivWithin 4 f s ξ * d ^ 4 / 24 := by
  obtain ⟨ξ, hξ, h⟩ := exists_sub_taylorWithinEval_eq_iteratedDerivWithin_mul (n := 3) hs hx hxd
    (by simpa using hd) hf
  refine ⟨ξ, hξ, ?_⟩
  simp only [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_zero, add_sub_cancel_left,
    iteratedDerivWithin_zero, iteratedDerivWithin_one, smul_eq_mul] at h
  norm_num [Nat.factorial] at h
  linear_combination h

/-- **The second difference quotient within a convex set.** If `f` is `C⁴` on a convex set `s`
containing `x - h` and `x + h`, with `0 < h`, and the fourth derivative within `s` is bounded by
`M` in absolute value on `(x - h, x + h)`, then the second difference quotient
`(f (x + h) - 2 f x + f (x - h)) / h²` differs from the second derivative within `s` at `x` by at
most `h² M / 12`. -/
theorem abs_secondDifference_sub_iteratedDerivWithin_le {f : ℝ → ℝ} {s : Set ℝ} {x h M : ℝ}
    (hh : 0 < h) (hs : Convex ℝ s) (hl : x - h ∈ s) (hr : x + h ∈ s) (hf : ContDiffOn ℝ 4 f s)
    (hM : ∀ y ∈ Ioo (x - h) (x + h), |iteratedDerivWithin 4 f s y| ≤ M) :
    |(f (x + h) - 2 * f x + f (x - h)) / h ^ 2 - iteratedDerivWithin 2 f s x| ≤
      h ^ 2 * M / 12 := by
  have hx : x ∈ s := hs.ordConnected.out hl hr ⟨by linarith, by linarith⟩
  obtain ⟨ξ₁, hξ₁, h₁⟩ := exists_eq_add_iteratedDerivWithin_four_mul hs hx hr hh.ne' hf
  obtain ⟨ξ₂, hξ₂, h₂⟩ := exists_eq_add_iteratedDerivWithin_four_mul (d := -h) hs hx
    (by rwa [← sub_eq_add_neg]) (neg_ne_zero.2 hh.ne') hf
  rw [uIoo_of_lt (by linarith)] at hξ₁
  rw [uIoo_of_gt (by linarith), ← sub_eq_add_neg] at hξ₂
  rw [← sub_eq_add_neg] at h₂
  have key : (f (x + h) - 2 * f x + f (x - h)) / h ^ 2 - iteratedDerivWithin 2 f s x =
      (iteratedDerivWithin 4 f s ξ₁ + iteratedDerivWithin 4 f s ξ₂) * (h ^ 2 / 24) := by
    rw [h₁, h₂]
    field_simp
    ring
  rw [key, abs_mul, abs_of_nonneg (by positivity : 0 ≤ h ^ 2 / 24)]
  calc |iteratedDerivWithin 4 f s ξ₁ + iteratedDerivWithin 4 f s ξ₂| * (h ^ 2 / 24)
      ≤ (M + M) * (h ^ 2 / 24) := by
        gcongr
        exact (abs_add_le _ _).trans (add_le_add (hM ξ₁ ⟨by linarith [hξ₁.1], hξ₁.2⟩)
          (hM ξ₂ ⟨hξ₂.1, by linarith [hξ₂.2]⟩))
    _ = h ^ 2 * M / 12 := by ring

/-- **The second difference quotient.** If `f` is `C⁴` on `[x - h, x + h]` with `0 ≤ h` and the
fourth derivative within that interval is bounded by `M` in absolute value on `(x - h, x + h)`,
then `|(f (x + h) - 2 f x + f (x - h)) / h² - f''(x)| ≤ h² M / 12`, the second derivative being
taken within the interval. For `h = 0` both sides are `0`: the quotient is `0 / 0 = 0` and the
second derivative within a single point is `0`. -/
theorem abs_secondDifference_sub_le {f : ℝ → ℝ} {x h M : ℝ} (hh : 0 ≤ h)
    (hf : ContDiffOn ℝ 4 f (Icc (x - h) (x + h)))
    (hM : ∀ y ∈ Ioo (x - h) (x + h), |iteratedDerivWithin 4 f (Icc (x - h) (x + h)) y| ≤ M) :
    |(f (x + h) - 2 * f x + f (x - h)) / h ^ 2 -
        iteratedDerivWithin 2 f (Icc (x - h) (x + h)) x| ≤ h ^ 2 * M / 12 := by
  rcases hh.eq_or_lt with rfl | hh
  · -- A single point has no accumulation point, so derivatives within it vanish.
    have hx : ¬AccPt x (Filter.principal {x}) := fun h ↦
      (accPt_iff_frequently.1 h).exists.elim fun y hy ↦ hy.1 hy.2
    simp [iteratedDerivWithin_succ, derivWithin_zero_of_not_accPt hx]
  · exact abs_secondDifference_sub_iteratedDerivWithin_le hh (convex_Icc _ _)
      (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) hf hM

end TauCeti
