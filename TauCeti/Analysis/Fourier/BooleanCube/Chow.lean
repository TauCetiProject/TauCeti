/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Plancherel

/-!
# Chow's theorem in degree `k`

A sign-valued function `f` on the cube `ι → ZMod 2` that has the sign of a real function `ℓ`
of degree at most `k` (Walsh coefficients vanishing at every set of more than `k` coordinates),
with `ℓ` nonzero on the cube, is determined by its Walsh coefficients at the sets of at most `k`
coordinates: every function with values in `[-1, 1]`, in particular every sign-valued function,
with the same such coefficients is `f`. By Plancherel's identity the averages of `f ℓ` and `g ℓ`
only see these coefficients, so they agree, while pointwise `g ℓ ≤ |ℓ| = f ℓ`, with equality only
where `g = f`.

## Main results

* `TauCeti.eq_of_walshCoeff_eq`: Chow's theorem in degree `k`.

## References

* C. K. Chow, *On the characterization of threshold functions*, Proceedings of the Second
  Annual Symposium on Switching Circuit Theory and Logical Design (1961), 34–38.
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014
  (arXiv:2105.10386), Section 5.1: Theorem 5.8 with Exercise 5.9 (the degree-`k` version of
  Chow's theorem).
-/

public section

open Finset
open scoped BigOperators

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Chow's theorem in degree `k`.** Let `f` be sign-valued with the sign of a function `ℓ`
of degree at most `k`, in the sense that `0 < f x * ℓ x` at every point. Then every function `g`
with values in `[-1, 1]` whose Walsh coefficients agree with those of `f` at all sets of at most
`k` coordinates is `f`. -/
theorem eq_of_walshCoeff_eq {k : ℕ} {f g ℓ : (ι → ZMod 2) → ℝ}
    (hf : ∀ x, f x = 1 ∨ f x = -1) (hg : ∀ x, |g x| ≤ 1)
    (hℓ : ∀ S : Finset ι, k < #S → walshCoeff ℓ S = 0) (hfℓ : ∀ x, 0 < f x * ℓ x)
    (hfg : ∀ S : Finset ι, #S ≤ k → walshCoeff g S = walshCoeff f S) : g = f := by
  -- By Plancherel's identity, `g ℓ` and `f ℓ` have the same average.
  have hexp : 𝔼 x, g x * ℓ x = 𝔼 x, f x * ℓ x := by
    rw [expect_mul_eq_sum_walshCoeff, expect_mul_eq_sum_walshCoeff]
    refine sum_congr rfl fun S _ ↦ ?_
    rcases le_or_gt #S k with hS | hS
    · rw [hfg S hS]
    · simp [hℓ S hS]
  -- Pointwise, `g ℓ ≤ |ℓ| = f ℓ`.
  have hle (x) : g x * ℓ x ≤ f x * ℓ x := by
    have hfx : |f x| = 1 := by rcases hf x with h | h <;> simp [h]
    calc g x * ℓ x ≤ |g x| * |ℓ x| := (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ |f x| * |ℓ x| := by rw [hfx]; gcongr; exact hg x
      _ = f x * ℓ x := by rw [← abs_mul, abs_of_pos (hfℓ x)]
  -- Equal averages of pointwise ordered functions force equality at every point.
  funext x
  have heq : g x * ℓ x = f x * ℓ x := by
    by_contra hne
    exact (expect_lt_expect (fun y _ ↦ hle y) ⟨x, mem_univ x, (hle x).lt_of_ne hne⟩).ne hexp
  refine mul_right_cancel₀ (fun h ↦ ?_) heq
  simpa [h] using hfℓ x

end TauCeti
