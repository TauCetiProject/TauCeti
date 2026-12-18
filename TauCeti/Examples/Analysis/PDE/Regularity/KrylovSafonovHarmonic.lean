/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Holder
import TauCeti.Analysis.Holder.MeanValue
import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Laplacian

/-!
# The Krylov–Safonov estimate for the Laplacian

The interior Hölder estimate of Krylov and Safonov
(`TauCeti.PDE.exists_holderOnWith_of_sum_mul_fderiv_fderiv_eq`) says that a `C²` solution of
`∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu = f` in `B(x₀, 2 r) ⊆ ℝⁿ`, with `|u| ≤ M` there, is `α`-Hölder on `B(x₀, r)` with
constant `C r^(-α) (M + r ‖f‖_{Lⁿ(B(x₀, 2 r))} / λ)`. Here `0 < α ≤ 1` and `C` depend only on
`n` and the ellipticity ratio, and the coefficients are arbitrary. This file checks the estimate
on the simplest equation it covers, `a = I` and `f = 0`, whose solutions are the harmonic
functions, in the dimension `n + 1`. There the interior derivative bound for harmonic functions
gives the same form of estimate with the exponent `1`.

In the namespace `TauCeti.Examples.KrylovSafonovHarmonic`:

* `harmonicOnNhd_of_sum_one_mul_fderiv_fderiv_eq_zero`: a `C²` solution of
  `∑ᵢⱼ δⁱʲ ∂ᵢ∂ⱼu = 0` on an open set is harmonic there, since the operator with the identity
  coefficient matrix is the Laplacian (`TauCeti.PDE.sum_one_smul_fderiv_fderiv_eq_laplacian`).
* `holderOnWith_of_sum_one_mul_fderiv_fderiv_eq_zero`: **the estimate with exponent one.** For
  `a = I` and `f = 0`, the solution is `α`-Hölder on `B(x₀, r)` with constant
  `2ⁿ⁺² (n + 1) r^(-α) M` for *every* `α ≤ 1`, including `α = 1`, with a constant that does not
  depend on `α`. This is the interior estimate for bounded harmonic functions
  (`InnerProductSpace.HarmonicOnNhd.holderOnWith_ball_of_norm_le`), the Hölder form of the
  interior gradient bound. The Krylov–Safonov theorem, which covers arbitrary coefficients,
  provides only some exponent `α ≤ 1` depending on the dimension and the ellipticity ratio, so
  for the Laplacian its conclusion is weaker than this one.
* `not_exists_forall_holderOnWith_of_sum_one_mul_fderiv_fderiv_eq_zero`: **the exponent one is the
  largest.** For `α > 1` no constant `C` makes every such solution `α`-Hölder on `B(x₀, r)` with
  constant `C r^(-α) M`. The witness is the first coordinate function `x ↦ x 0`, which solves
  the equation on every ball but is not constant, while a function `α`-Hölder with `α > 1` on a ball
  is constant (`HolderOnWith.eq_of_one_lt`).

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 2.10 (interior derivative estimates for harmonic functions) and Corollary 9.24 (the
  Krylov–Safonov Hölder estimate).
* L. C. Evans, *Partial Differential Equations*, 2nd ed., §2.2.3, Theorem 7.
-/

public section

open InnerProductSpace Laplacian Metric Module Set
open scoped NNReal

namespace TauCeti.Examples.KrylovSafonovHarmonic

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- A `C²` solution of `∑ᵢⱼ δⁱʲ ∂ᵢ∂ⱼu = 0`, the non-divergence-form equation with the identity
coefficient matrix and no datum, on an open set `s` is harmonic on `s`. -/
theorem harmonicOnNhd_of_sum_one_mul_fderiv_fderiv_eq_zero {u : E → ℝ} {s : Set E}
    (hs : IsOpen s) (hu : ContDiffOn ℝ 2 u s)
    (heq : ∀ x ∈ s, ∑ i, ∑ j, (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j *
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = 0) :
    HarmonicOnNhd u s := by
  intro x hx
  refine ⟨hu.contDiffAt (hs.mem_nhds hx), ?_⟩
  filter_upwards [hs.mem_nhds hx] with y hy
  rw [← TauCeti.PDE.sum_one_smul_fderiv_fderiv_eq_laplacian u]
  simpa only [smul_eq_mul, Pi.zero_apply] using heq y hy

/-- **The Krylov–Safonov estimate for the Laplacian, with exponent one.** Let `u` be `C²` on
`B(x₀, 2 r) ⊆ ℝⁿ⁺¹` with `|u| ≤ M` and `∑ᵢⱼ δⁱʲ ∂ᵢ∂ⱼu = 0` there. Then for every `α ≤ 1`, `u` is
`α`-Hölder on `B(x₀, r)` with constant `2ⁿ⁺² (n + 1) r^(-α) M`. This is the form of the
Krylov–Safonov estimate `C r^(-α) (M + r ‖f‖ / λ)` with `f = 0` and `λ = 1`, holding with the
exponent `1` and a constant independent of `α`. -/
theorem holderOnWith_of_sum_one_mul_fderiv_fderiv_eq_zero {u : E → ℝ} {x₀ : E} {r M : ℝ}
    {α : ℝ≥0} (hα : α ≤ 1) (hu : ContDiffOn ℝ 2 u (ball x₀ (2 * r)))
    (hM : ∀ x ∈ ball x₀ (2 * r), |u x| ≤ M)
    (heq : ∀ x ∈ ball x₀ (2 * r), ∑ i, ∑ j, (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j *
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = 0) :
    HolderOnWith (2 ^ (n + 2) * (n + 1) * r ^ (-(α : ℝ)) * M).toNNReal α u (ball x₀ r) := by
  have h := (harmonicOnNhd_of_sum_one_mul_fderiv_fderiv_eq_zero isOpen_ball hu heq)
    |>.holderOnWith_ball_of_norm_le (fun x hx ↦ (Real.norm_eq_abs _).trans_le (hM x hx)) hα
  have hC : (2 : ℝ) ^ (n + 2) * (n + 1) * r ^ (-(α : ℝ)) * M =
      2 ^ (finrank ℝ E + 1) * finrank ℝ E * M * r ^ (-(α : ℝ)) := by
    rw [finrank_euclideanSpace_fin]
    push_cast
    ring
  rwa [hC]

/-- The first coordinate function `x ↦ x 0` on `ℝⁿ⁺¹` is linear, so its second derivative vanishes
and it solves `∑ᵢⱼ δⁱʲ ∂ᵢ∂ⱼu = 0` everywhere. -/
theorem sum_one_mul_fderiv_fderiv_proj_eq_zero (x : E) :
    ∑ i, ∑ j, (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j *
      fderiv ℝ (fderiv ℝ (EuclideanSpace.proj (0 : Fin (n + 1)) : E → ℝ)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = 0 := by
  have h : fderiv ℝ (EuclideanSpace.proj (0 : Fin (n + 1)) : E → ℝ) =
      fun _ ↦ EuclideanSpace.proj 0 :=
    funext fun _ ↦ ContinuousLinearMap.fderiv _
  rw [h]
  simp

/-- **The exponent one is the largest.** For `α > 1` there is no constant `C` such that every `C²`
solution of `∑ᵢⱼ δⁱʲ ∂ᵢ∂ⱼu = 0` on `B(x₀, 2 r) ⊆ ℝⁿ⁺¹` with `|u| ≤ M` there is `α`-Hölder on
`B(x₀, r)` with constant `C r^(-α) M`. The first coordinate function `x ↦ x 0`, on the balls
about `0`, is a witness: it is not constant on `B(0, 1)`, while a function `α`-Hölder there is. -/
theorem not_exists_forall_holderOnWith_of_sum_one_mul_fderiv_fderiv_eq_zero {α : ℝ≥0}
    (hα : 1 < α) :
    ¬ ∃ C : ℝ, ∀ {u : E → ℝ} {x₀ : E} {r M : ℝ}, 0 < r → ContDiffOn ℝ 2 u (ball x₀ (2 * r)) →
      (∀ x ∈ ball x₀ (2 * r), |u x| ≤ M) →
      (∀ x ∈ ball x₀ (2 * r), ∑ i, ∑ j, (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = 0) →
      HolderOnWith (C * r ^ (-(α : ℝ)) * M).toNNReal α u (ball x₀ r) := by
  rintro ⟨C, hC⟩
  set p := (EuclideanSpace.proj (0 : Fin (n + 1)) : E →L[ℝ] ℝ)
  -- On `B(0, 2)` the coordinate is at most `2` in absolute value.
  have hM : ∀ x ∈ ball (0 : E) (2 * 1), |p x| ≤ 2 := fun x hx ↦ by
    rw [mem_ball_zero_iff, mul_one] at hx
    simpa [p] using (PiLp.norm_apply_le x 0).trans hx.le
  have h := hC (u := p) (x₀ := 0) one_pos p.contDiff.contDiffOn hM
    fun x _ ↦ sum_one_mul_fderiv_fderiv_proj_eq_zero x
  -- An `α`-Hölder function on the ball with `α > 1` is constant, but `p 0 ≠ p (½ e₀)`.
  have hmem : (2⁻¹ : ℝ) • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) ∈ ball (0 : E) 1 := by
    rw [mem_ball_zero_iff, norm_smul, PiLp.norm_single]
    norm_num
  have := h.eq_of_one_lt hα isOpen_ball (convex_ball _ _).isPreconnected
    (mem_ball_self one_pos) hmem
  simp [p] at this

end TauCeti.Examples.KrylovSafonovHarmonic
