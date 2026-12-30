/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Laplacian.Contraction
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

/-!
# Iterated Laplacians

On a finite-dimensional real inner product space `E`, the derivatives of the `r`-th iterated
Laplacian `Δ^[r] f` of a map of class `C^n` (which is of class `C^(n - 2r)`, by
`ContDiff.iterate_laplacian`) are controlled by those of `f`: pointwise,
`‖D^m Δ^[r] f x‖ ≤ (dim E)^r ‖D^(m + 2r) f x‖`, and the same bound holds for the differences
of these derivatives at two points. In particular a Hölder bound on `D^(m + 2r) f` gives one on
`D^m Δ^[r] f`. These bound the data `D^m Δ^r g` whose Cauchy potentials are the time
derivatives `∂ₜ^r D^m u` of the solution of the heat equation with initial datum `g`.

## Main declarations

* `TauCeti.norm_iteratedFDeriv_iterate_laplacian_le`: the pointwise bound.
* `TauCeti.norm_iteratedFDeriv_iterate_laplacian_sub_le`: the bound on differences.
-/

public section

namespace TauCeti

open InnerProductSpace Laplacian

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The differences of the derivatives of the iterated Laplacians of two maps are controlled by
those of the maps. The bounds for one map are the cases `g = 0` and `g = f`. -/
private theorem norm_iteratedFDeriv_iterate_laplacian_sub_iterate_laplacian_le {f g : E → F}
    {n : ℕ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) {r m : ℕ} (h : m + 2 * r ≤ n) (x y : E) :
    ‖iteratedFDeriv ℝ m (Δ^[r] f) x - iteratedFDeriv ℝ m (Δ^[r] g) y‖ ≤
      Module.finrank ℝ E ^ r *
        ‖iteratedFDeriv ℝ (m + 2 * r) f x - iteratedFDeriv ℝ (m + 2 * r) g y‖ := by
  induction r generalizing m with
  | zero => simp
  | succ r ih =>
    have hr : ((m + 2 : ℕ) : WithTop ℕ∞) + 2 * r ≤ n := by
      exact_mod_cast (by omega : m + 2 + 2 * r ≤ n)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ← (hf.iterate_laplacian hr).laplacian_iteratedFDeriv,
      ← (hg.iterate_laplacian hr).laplacian_iteratedFDeriv,
      laplacian_eq_traceL, laplacian_eq_traceL, ← map_sub]
    refine (ContinuousLinearMap.norm_traceL_apply_le _).trans ?_
    rw [norm_fderiv_fderiv_sub, norm_iteratedFDeriv_iteratedFDeriv_sub,
      pow_succ', mul_assoc, show m + 2 * (r + 1) = 2 + m + 2 * r by omega]
    exact mul_le_mul_of_nonneg_left (ih (by omega)) (Nat.cast_nonneg _)

/-- The derivatives of an iterated Laplacian are pointwise controlled by those of the map:
`‖D^m Δ^[r] f x‖ ≤ (dim E)^r ‖D^(m + 2r) f x‖` for `f` of class `C^n`, `m + 2r ≤ n`. -/
theorem norm_iteratedFDeriv_iterate_laplacian_le {f : E → F} {n : ℕ} (hf : ContDiff ℝ n f)
    {r m : ℕ} (h : m + 2 * r ≤ n) (x : E) :
    ‖iteratedFDeriv ℝ m (Δ^[r] f) x‖ ≤
      Module.finrank ℝ E ^ r * ‖iteratedFDeriv ℝ (m + 2 * r) f x‖ := by
  have hΔ : Δ^[r] (0 : E → F) = 0 := Function.iterate_fixed laplacian_const r
  simpa only [hΔ, iteratedFDeriv_zero, Pi.zero_apply, sub_zero] using
    norm_iteratedFDeriv_iterate_laplacian_sub_iterate_laplacian_le hf
      (contDiff_const (c := (0 : F))) h x x

/-- The differences of the derivatives of an iterated Laplacian are controlled by those of the
map: `‖D^m Δ^[r] f x - D^m Δ^[r] f y‖ ≤ (dim E)^r ‖D^(m + 2r) f x - D^(m + 2r) f y‖` for `f` of
class `C^n`, `m + 2r ≤ n`. -/
theorem norm_iteratedFDeriv_iterate_laplacian_sub_le {f : E → F} {n : ℕ} (hf : ContDiff ℝ n f)
    {r m : ℕ} (h : m + 2 * r ≤ n) (x y : E) :
    ‖iteratedFDeriv ℝ m (Δ^[r] f) x - iteratedFDeriv ℝ m (Δ^[r] f) y‖ ≤
      Module.finrank ℝ E ^ r *
        ‖iteratedFDeriv ℝ (m + 2 * r) f x - iteratedFDeriv ℝ (m + 2 * r) f y‖ :=
  norm_iteratedFDeriv_iterate_laplacian_sub_iterate_laplacian_le hf hf h x y

end TauCeti
