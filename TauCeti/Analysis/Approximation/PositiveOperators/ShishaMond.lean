/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Ordered
public import TauCeti.Analysis.Normed.Module.ModulusOfContinuity
import TauCeti.Analysis.Approximation.PositiveOperators.Basic

/-!
# The quantitative Korovkin estimate

For a positive linear map `T` on the continuous functions of a compact interval, Korovkin's theorem
says that `T f` is close to `f` when `T` nearly fixes `1`, `t` and `t²`. This file proves a
pointwise estimate of that kind, of the type of O. Shisha and B. Mond: for `δ > 0`,

`|T f x - f x| ≤ |f x| |T 1 x - 1| + (T 1 x + δ⁻² T((· - x)²) x) ω(f, δ)`,

where `ω(f, δ)` is the modulus of continuity. For a sequence of positive linear maps one takes for
`δ²` the size of the second moments `T((· - x)²) x`.

The estimate holds on every compact convex set `s` of a real normed space, with
`T(dist(·, x)²)` for the second moment, and for maps into the continuous functions of another space
`Y`. The proof applies `T` to the inequality `|f t - f x| ≤ (1 + (dist t x / δ)²) ω(f, δ)`
between functions of `t`.

## Main results

* `PositiveLinearMap.abs_apply_sub_le_of_convex`: the estimate of `T f y - f x` for a positive
  linear map `T : C(s, ℝ) →ₚ[ℝ] C(Y, ℝ)`, `x ∈ s` and `y ∈ Y`.
* `PositiveLinearMap.abs_apply_sub_le`: the estimate on a compact interval.

## References

* O. Shisha, B. Mond, *The degree of convergence of sequences of linear positive operators*,
  Proc. Nat. Acad. Sci. U.S.A. **60** (1968), 1196–1200.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren der mathematischen
  Wissenschaften 303, Springer, Berlin, 1993, Chapter 1, §3.
-/

public section

open Set TauCeti

namespace PositiveLinearMap

/-- **The quantitative Korovkin estimate** on a compact convex set `s` of a real normed space. For
a positive linear map `T` from `C(s, ℝ)` to `C(Y, ℝ)`, `δ > 0`, `x ∈ s` and `y ∈ Y`,
`|T f y - f x| ≤ |f x| |T 1 y - 1| + (T 1 y + δ⁻² T(dist(·, x)²) y) ω(f, δ)`. -/
theorem abs_apply_sub_le_of_convex {E Y : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Y] {s : Set E} [CompactSpace s] (T : C(s, ℝ) →ₚ[ℝ] C(Y, ℝ))
    (hs : Convex ℝ s) (f : C(s, ℝ)) {δ : ℝ} (hδ : 0 < δ) (x : s) (y : Y) :
    |T f y - f x| ≤ |f x| * |T 1 y - 1| +
      (T 1 y + δ⁻¹ ^ 2 * T ⟨fun t ↦ dist t x ^ 2, by fun_prop⟩ y) * modulusOfContinuity f δ := by
  have h := T.abs_apply_le_add_mul (h := f - f x • 1) (p := ⟨fun t ↦ dist t x ^ 2, by fun_prop⟩)
    (ε := modulusOfContinuity f δ) (C := δ⁻¹ ^ 2 * modulusOfContinuity f δ) (fun t ↦ by
      have h := hs.dist_le_one_add_sq_mul_modulusOfContinuity f hδ (le_refl (dist t x))
      rw [Real.dist_eq, div_eq_inv_mul, mul_pow] at h
      simpa [add_mul, mul_right_comm] using h) y
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul] at h
  calc |T f y - f x| = |f x * (T 1 y - 1) + (T f y - f x * T 1 y)| := by ring_nf
    _ ≤ |f x * (T 1 y - 1)| + |T f y - f x * T 1 y| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul]
      linarith

/-- **The quantitative Korovkin estimate** on a compact interval. For a positive linear map `L` of
`C([a, b], ℝ)`, `δ > 0` and `x ∈ [a, b]`,
`|L f x - f x| ≤ |f x| |L 1 x - 1| + (L 1 x + δ⁻² L((· - x)²) x) ω(f, δ)`. -/
theorem abs_apply_sub_le {a b : ℝ} (L : C(Icc a b, ℝ) →ₚ[ℝ] C(Icc a b, ℝ)) (f : C(Icc a b, ℝ))
    {δ : ℝ} (hδ : 0 < δ) (x : Icc a b) :
    |L f x - f x| ≤ |f x| * |L 1 x - 1| +
      (L 1 x + δ⁻¹ ^ 2 * L ⟨fun t ↦ ((t : ℝ) - x) ^ 2, by fun_prop⟩ x) *
        modulusOfContinuity f δ := by
  simpa only [Subtype.dist_eq, Real.dist_eq, sq_abs] using
    L.abs_apply_sub_le_of_convex (convex_Icc a b) f hδ x x

end PositiveLinearMap
