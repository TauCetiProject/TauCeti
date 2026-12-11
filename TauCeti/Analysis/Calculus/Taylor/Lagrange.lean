/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Calculus.IteratedDeriv.Within

/-!
# The Lagrange remainder within a convex set and the second difference quotient

Mathlib's `taylor_mean_remainder_lagrange` expands `f x` about `x₀` with the derivatives taken
within the interval `uIcc x₀ x` between the two points. For a function that is `C^(n+1)` on a
convex set `s` containing both points the same expansion holds with all derivatives taken within
`s`, which is the form needed when several expansions about the same point are combined.

Adding the expansions of order three at `x + h` and `x - h` gives the classical estimate of the
symmetric second difference quotient:
`|(f (x + h) - 2 f x + f (x - h)) / h² - f''(x)| ≤ h² M / 12`, where `M` bounds the fourth
derivative on `(x - h, x + h)`. The constant `1 / 12` is attained by `f x = x ^ 4` at `x = 0`.

## Main results

* `TauCeti.exists_sub_taylorWithinEval_eq_iteratedDerivWithin_mul`: Taylor's theorem with the
  Lagrange form of the remainder, with derivatives within a convex set.
* `TauCeti.abs_secondDifference_sub_iteratedDerivWithin_le`: the second difference quotient of a
  function that is `C⁴` on a convex set differs from the second derivative within that set by at
  most `h² M / 12`.
* `TauCeti.abs_secondDifference_sub_le`: the same on the interval `[x - h, x + h]` itself, for
  `0 ≤ h`.
* `TauCeti.abs_derivWithin_sub_derivWithin_le`: a bounded second derivative makes the first
  derivative Lipschitz.
* `TauCeti.abs_secondDifference_le_of_abs_iteratedDeriv_le`: `|f (x + h) - 2 f x + f (x - h)|`
  is at most `2 M h²` when `|f''| ≤ M` on `(x - h, x + h)`.
* `TauCeti.abs_sub_sub_mul_le_of_abs_iteratedDeriv_le`: the first-order expansion at an end
  point with a one-sided derivative, `|f x - f a - f' (x - a)| ≤ M (x - a)²`.

## References

* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  (7.4.11), p. 585.
-/

public section

open Filter Set Topology
open scoped Nat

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

/-! ### Bounded second derivative -/

/-- **A bounded second derivative makes the first derivative Lipschitz.** If `f` is `C²` on a
convex set `s` and `|f''| ≤ M` on `s`, the derivatives taken within `s`, then
`|f' x - f' y| ≤ M |x - y|` for `x, y ∈ s`. -/
theorem abs_derivWithin_sub_derivWithin_le {f : ℝ → ℝ} {s : Set ℝ} {x y M : ℝ}
    (hs : Convex ℝ s) (hf : ContDiffOn ℝ 2 f s)
    (hM : ∀ z ∈ s, |iteratedDerivWithin 2 f s z| ≤ M) (hx : x ∈ s) (hy : y ∈ s) :
    |derivWithin f s x - derivWithin f s y| ≤ M * |x - y| := by
  rcases eq_or_ne x y with rfl | hne
  · simp
  -- The open interval between `x` and `y` gives `s` an interior point.
  have hsub : uIoo x y ⊆ s := uIoo_subset_uIcc_self.trans (hs.ordConnected.uIcc_subset hx hy)
  obtain ⟨m, hm⟩ := nonempty_uIoo.2 hne
  have hs' : UniqueDiffOn ℝ s := uniqueDiffOn_convex hs ⟨m, interior_maximal hsub isOpen_Ioo hm⟩
  have h₁ := (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin (n := 1) hs').1 hf
  rw [iteratedDerivWithin_one] at h₁
  have hb (z : ℝ) (hz : z ∈ s) : ‖derivWithin (derivWithin f s) s z‖ ≤ M := by
    simpa only [iteratedDerivWithin_succ, iteratedDerivWithin_one, iteratedDerivWithin_zero,
      Real.norm_eq_abs] using hM z hz
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_derivWithin_le (h₁.2.differentiableOn one_ne_zero) hb hs hy hx

/-- **The second difference and a bounded second derivative.** If `0 ≤ h`, `f` is continuous on
`[x - h, x + h]` and `C²` on `(x - h, x + h)` with `|f''| ≤ M` there, then
`|f (x + h) - 2 f x + f (x - h)| ≤ 2 M h²`. -/
theorem abs_secondDifference_le_of_abs_iteratedDeriv_le {f : ℝ → ℝ} {x h M : ℝ} (hh : 0 ≤ h)
    (hc : ContinuousOn f (Icc (x - h) (x + h))) (hf : ContDiffOn ℝ 2 f (Ioo (x - h) (x + h)))
    (hM : ∀ y ∈ Ioo (x - h) (x + h), |iteratedDeriv 2 f y| ≤ M) :
    |f (x + h) - 2 * f x + f (x - h)| ≤ 2 * M * h ^ 2 := by
  rcases hh.eq_or_lt with rfl | hh
  · simp only [add_zero, sub_zero]
    ring_nf
    simp
  set s := Ioo (x - h) (x + h)
  have hM' (y : ℝ) (hy : y ∈ s) : |iteratedDerivWithin 2 f s y| ≤ M := by
    rw [iteratedDerivWithin_of_isOpen isOpen_Ioo hy]
    exact hM y hy
  have hd (c : ℝ) (hc : c ∈ s) : HasDerivAt f (derivWithin f s c) c :=
    ((hf.differentiableOn two_ne_zero c hc).hasDerivWithinAt).hasDerivAt (isOpen_Ioo.mem_nhds hc)
  have hx : x ∈ s := ⟨by linarith, by linarith⟩
  obtain ⟨c₁, hc₁, e₁⟩ := exists_hasDerivAt_eq_slope f (derivWithin f s) (by linarith : x < x + h)
    (hc.mono (Icc_subset_Icc (by linarith) le_rfl)) fun c hc ↦ hd c ⟨by linarith [hc.1], hc.2⟩
  obtain ⟨c₂, hc₂, e₂⟩ := exists_hasDerivAt_eq_slope f (derivWithin f s) (by linarith : x - h < x)
    (hc.mono (Icc_subset_Icc le_rfl (by linarith))) fun c hc ↦ hd c ⟨hc.1, by linarith [hc.2]⟩
  have hL := abs_derivWithin_sub_derivWithin_le (convex_Ioo _ _) hf hM'
    (⟨by linarith [hc₁.1], hc₁.2⟩ : c₁ ∈ s) (⟨hc₂.1, by linarith [hc₂.2]⟩ : c₂ ∈ s)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x hx)
  have he : f (x + h) - 2 * f x + f (x - h) =
      h * (derivWithin f s c₁ - derivWithin f s c₂) := by
    rw [e₁, e₂, add_sub_cancel_left, sub_sub_cancel, mul_sub, mul_div_cancel₀ _ hh.ne',
      mul_div_cancel₀ _ hh.ne']
    ring
  have hcc : |c₁ - c₂| ≤ 2 * h := abs_le.2 ⟨by linarith [hc₁.1, hc₂.2], by linarith [hc₁.2, hc₂.1]⟩
  rw [he, abs_mul, abs_of_pos hh]
  calc h * |derivWithin f s c₁ - derivWithin f s c₂| ≤ h * (M * (2 * h)) := by gcongr; nlinarith
    _ = 2 * M * h ^ 2 := by ring

/-- **First-order expansion at an end point with a bounded second derivative.** If `a ≤ x`, `f`
has right derivative `f'` at `a`, is continuous on `[a, x]`, and is `C²` on `(a, x)` with
`|f''| ≤ M` there, then `|f x - f a - f' (x - a)| ≤ M (x - a)²`. -/
theorem abs_sub_sub_mul_le_of_abs_iteratedDeriv_le {f : ℝ → ℝ} {a x f' M : ℝ}
    (hax : a ≤ x) (hc : ContinuousOn f (Icc a x)) (hd : HasDerivWithinAt f f' (Ici a) a)
    (hf : ContDiffOn ℝ 2 f (Ioo a x)) (hM : ∀ y ∈ Ioo a x, |iteratedDeriv 2 f y| ≤ M) :
    |f x - f a - f' * (x - a)| ≤ M * (x - a) ^ 2 := by
  rcases hax.eq_or_lt with rfl | hax
  · simp
  set s := Ioo a x
  have hM' (y : ℝ) (hy : y ∈ s) : |iteratedDerivWithin 2 f s y| ≤ M := by
    rw [iteratedDerivWithin_of_isOpen isOpen_Ioo hy]
    exact hM y hy
  obtain ⟨m, hm⟩ := nonempty_Ioo.2 hax
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM m hm)
  have hslope (u : ℝ) (hu : u ∈ Ioc a x) :
      ∃ c ∈ Ioo a u, derivWithin f s c = (f u - f a) / (u - a) :=
    exists_hasDerivAt_eq_slope f (derivWithin f s) hu.1 (hc.mono (Icc_subset_Icc le_rfl hu.2))
      fun c hc ↦ ((hf.differentiableOn two_ne_zero c ⟨hc.1, hc.2.trans_le hu.2⟩).hasDerivWithinAt
        ).hasDerivAt (isOpen_Ioo.mem_nhds ⟨hc.1, hc.2.trans_le hu.2⟩)
  obtain ⟨c, hc, e⟩ := hslope x ⟨hax, le_rfl⟩
  -- The derivative at `c` is within `M (x - a)` of every slope near `a`, hence of `f'`.
  have key : |derivWithin f s c - f'| ≤ M * (x - a) := by
    have h₁ := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl a)).1 hd.Ioi_of_Ici
    have ht : Tendsto (fun u ↦ M * (x - a) + |slope f a u - f'|) (𝓝[>] a)
        (𝓝 (M * (x - a))) := by
      simpa using tendsto_const_nhds.add (h₁.sub_const f').abs
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT hax] with u hu
    obtain ⟨c', hc', e'⟩ := hslope u ⟨hu.1, hu.2.le⟩
    rw [slope_def_field, ← e']
    have hL := abs_derivWithin_sub_derivWithin_le (convex_Ioo _ _) hf hM' hc
      (⟨hc'.1, hc'.2.trans hu.2⟩ : c' ∈ s)
    have hcc : |c - c'| ≤ x - a := abs_le.2 ⟨by linarith [hc.1, hc'.2, hu.2],
      by linarith [hc.2, hc'.1]⟩
    calc |derivWithin f s c - f'|
        ≤ |derivWithin f s c - derivWithin f s c'| + |derivWithin f s c' - f'| :=
          abs_sub_le _ _ _
      _ ≤ M * (x - a) + |derivWithin f s c' - f'| := by gcongr; nlinarith
  have he : f x - f a - f' * (x - a) = (x - a) * (derivWithin f s c - f') := by
    rw [e]
    field_simp
  rw [he, abs_mul, abs_of_pos (sub_pos.2 hax)]
  calc (x - a) * |derivWithin f s c - f'| ≤ (x - a) * (M * (x - a)) := by
        gcongr
    _ = M * (x - a) ^ 2 := by ring

end TauCeti
