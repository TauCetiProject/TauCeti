/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Analysis.Convex.Conjugate.Basic
public import TauCeti.Analysis.PDE.HopfLax.Lipschitz
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Legendre.Basic
import TauCeti.Analysis.Convex.Subdifferential.Basic
import TauCeti.Analysis.Convex.Superlinear

/-!
# The Hopf–Lax value solves the Hamilton–Jacobi equation where it is differentiable

Let `H : E → ℝ` be a convex superlinear Hamiltonian on a finite-dimensional real inner product
space, `L = H*` its real Legendre transform and `g : E → ℝ` a Lipschitz initial datum. The
Hopf–Lax value

`u (t, x) = min_y (g y + t L ((x - y) / t))`, `t > 0`,

of `TauCeti.hopfLax` satisfies the Hamilton–Jacobi equation `∂ₜ u + H (∇ₓ u) = 0` at every point
`(t, x)` with `t > 0` at which it is differentiable, and hence, being Lipschitz, almost everywhere
on the open half-space `t > 0`. The time derivative is `deriv (fun s ↦ u s x) t` and the space
gradient is `gradient (u t) x`; differentiability is joint, of `Function.uncurry u` at `(t, x)`.

The two inequalities come from comparing `u` along straight lines `h ↦ (t + h, x + h w)`.

* Moving at any velocity `w` for a time `h ≥ 0` costs at most `h L w` (the subsolution inequality
  `TauCeti.hopfLax_add_add_smul_le`), so `∂ₜ u + ⟪∇ₓ u, w⟫ ≤ L w` for every `w`, that is
  `∂ₜ u + L* (∇ₓ u) ≤ 0`.
* If `y` attains the minimum at `(t, x)`, then along the segment from `(0, y)` to `(t, x)` the
  inequality is an equality also for `h < 0`, so `∂ₜ u + ⟪∇ₓ u, w⟫ = L w` for the velocity
  `w = (x - y) / t` of that segment, and `∂ₜ u + L* (∇ₓ u) ≥ 0`.

The first statement holds for every convex Lagrangian growing at least linearly with the
Lipschitz constant of `g`, and the second at every minimizer. For a convex superlinear
Lagrangian `L` in finite dimension a minimizer exists, which gives `∂ₜ u + L* (∇ₓ u) = 0`. When
`L = H*` for a convex superlinear `H`, convex duality `L* = H` turns this into the
Hamilton–Jacobi equation.

## Main results

* `LipschitzWith.deriv_hopfLax_add_inner_gradient_le`: `∂ₜ u + ⟪∇ₓ u, w⟫ ≤ L w` for every `w` at a
  point of differentiability.
* `LipschitzWith.deriv_hopfLax_add_inner_gradient_eq`: equality for the velocity of a minimizing
  segment.
* `LipschitzWith.deriv_hopfLax_add_legendreTransformToReal_eq_zero`: `∂ₜ u + L* (∇ₓ u) = 0` for a
  convex superlinear Lagrangian in finite dimension.
* `LipschitzWith.deriv_hopfLax_legendreTransformToReal_add_eq_zero`: the Hamilton–Jacobi equation
  `∂ₜ u + H (∇ₓ u) = 0` at points of differentiability, for `L = H*` with `H` convex and
  superlinear.
* `LipschitzWith.ae_differentiableAt_uncurry_hopfLax`: in finite dimension the Hopf–Lax value is
  differentiable almost everywhere on `t > 0`, for every additive Haar measure on `ℝ × E`.
* `LipschitzWith.ae_deriv_hopfLax_legendreTransformToReal_add_eq_zero`: the Hamilton–Jacobi
  equation holds almost everywhere on `t > 0`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society 2010, §3.3.2, Theorems 5 and 6.
-/

public section

noncomputable section

open Set Filter Function MeasureTheory
open scoped NNReal Topology InnerProductSpace

namespace TauCeti

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L g : E → ℝ} {K : ℝ≥0} {M : ℝ}

/-- **Rademacher's theorem for the Hopf–Lax value.** For a `K`-Lipschitz datum and a convex
Lagrangian with `K ‖w‖ - M ≤ L w` on a finite-dimensional space, the Hopf–Lax value is
differentiable at almost every point of the open half-space `t > 0` of `ℝ × E`, for any additive
Haar measure on `ℝ × E`. -/
theorem _root_.LipschitzWith.ae_differentiableAt_uncurry_hopfLax [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure (ℝ × E)} [μ.IsAddHaarMeasure]
    (hg : LipschitzWith K g) (hL : ∀ w, K * ‖w‖ - M ≤ L w) (hLc : ConvexOn ℝ univ L) :
    ∀ᵐ p ∂μ, 0 < p.1 → DifferentiableAt ℝ (uncurry (hopfLax L g)) p := by
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set E)) := isOpen_Ioi.prod isOpen_univ
  filter_upwards [(hg.lipschitzOnWith_uncurry_hopfLax hL hLc).ae_differentiableWithinAt_of_mem]
    with p hp hp₀
  have hmem : p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set E) := ⟨hp₀, mem_univ _⟩
  exact (hp hmem).differentiableAt (hopen.mem_nhds hmem)

end Normed

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L g : E → ℝ} {K : ℝ≥0}
  {M t : ℝ} {x : E}

/-- Along the line `h ↦ (t + h, x + h w)` through a point where the Hopf–Lax value is
differentiable, the value minus `h L w` has derivative `∂ₜ u + ⟪∇ₓ u, w⟫ - L w` at `h = 0`. -/
private theorem hasDerivAt_hopfLax_line [CompleteSpace E]
    (hu : DifferentiableAt ℝ (uncurry (hopfLax L g)) (t, x)) (w : E) :
    HasDerivAt (fun h ↦ hopfLax L g (t + h) (x + h • w) - h * L w)
      (deriv (fun s ↦ hopfLax L g s x) t + ⟪gradient (hopfLax L g t) x, w⟫_ℝ - L w) 0 := by
  have hγ : HasDerivAt (fun h : ℝ ↦ (t + h, x + h • w)) ((1 : ℝ), w) 0 := by
    simpa using HasDerivAt.prodMk ((hasDerivAt_id (0 : ℝ)).const_add t)
      (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x)
  have hcomp := HasFDerivAt.comp_hasDerivAt_of_eq 0 hu.hasFDerivAt hγ (by simp)
  rw [fderiv_uncurry_apply hu, one_smul, ← toDual_gradient,
    InnerProductSpace.toDual_apply_apply] at hcomp
  exact hcomp.sub (hasDerivAt_mul_const (L w))

/-- **The Hopf–Lax value is a subsolution where it is differentiable.** For a `K`-Lipschitz datum
and a convex Lagrangian with `K ‖w‖ - M ≤ L w`, at a point `(t, x)` with `t > 0` where the Hopf–Lax
value `u` is differentiable, `∂ₜ u + ⟪∇ₓ u, w⟫ ≤ L w` for every velocity `w`. -/
theorem _root_.LipschitzWith.deriv_hopfLax_add_inner_gradient_le [CompleteSpace E]
    (hg : LipschitzWith K g) (hL : ∀ w, K * ‖w‖ - M ≤ L w) (hLc : ConvexOn ℝ univ L)
    (ht : 0 < t) (hu : DifferentiableAt ℝ (uncurry (hopfLax L g)) (t, x)) (w : E) :
    deriv (fun s ↦ hopfLax L g s x) t + ⟪gradient (hopfLax L g t) x, w⟫_ℝ ≤ L w := by
  rw [← sub_nonpos]
  refine le_of_tendsto (hasDerivAt_hopfLax_line hu w).tendsto_slope_zero_right
    (eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦ ?_)
  have hle := hopfLax_add_add_smul_le (x := x) (w := w)
    (hg.bddBelow_range_hopfLax_penalty hL (add_pos ht hh) _) hLc ht hh.le
  simp only [zero_add, zero_smul, add_zero, zero_mul, sub_zero, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hh.le) (by linarith)

/-- **The Hopf–Lax value along a minimizing segment.** For a `K`-Lipschitz datum and a convex
Lagrangian with `K ‖w‖ - M ≤ L w`, let `y` attain the minimum in the Hopf–Lax formula at `(t, x)`,
`t > 0`, where the Hopf–Lax value `u` is differentiable. Then `∂ₜ u + ⟪∇ₓ u, w⟫ = L w` for the
velocity `w = (x - y) / t` of the segment from `(0, y)` to `(t, x)`. -/
theorem _root_.LipschitzWith.deriv_hopfLax_add_inner_gradient_eq [CompleteSpace E]
    (hg : LipschitzWith K g) (hL : ∀ w, K * ‖w‖ - M ≤ L w) (hLc : ConvexOn ℝ univ L)
    (ht : 0 < t) {y : E} (hy : hopfLax L g t x = g y + t * L (t⁻¹ • (x - y)))
    (hu : DifferentiableAt ℝ (uncurry (hopfLax L g)) (t, x)) :
    deriv (fun s ↦ hopfLax L g s x) t + ⟪gradient (hopfLax L g t) x, t⁻¹ • (x - y)⟫_ℝ =
      L (t⁻¹ • (x - y)) := by
  set w := t⁻¹ • (x - y)
  -- Forward in time this is the subsolution inequality; backward in time the point
  -- `(t + h, x + h w)` stays on the minimizing segment, where `y` gives the bound.
  have hmax : IsLocalMax (fun h ↦ hopfLax L g (t + h) (x + h • w) - h * L w) 0 := by
    filter_upwards [Ioi_mem_nhds (neg_lt_zero.2 ht)] with h hh
    have hth : 0 < t + h := by rw [mem_Ioi] at hh; linarith
    have hne : t + h ≠ 0 := hth.ne'
    simp only [zero_smul, add_zero, zero_mul, sub_zero]
    rcases le_or_gt 0 h with h0 | -
    · linarith [hopfLax_add_add_smul_le (x := x) (w := w)
        (hg.bddBelow_range_hopfLax_penalty hL hth _) hLc ht h0]
    · have hpath : (t + h)⁻¹ • (x + h • w - y) = w := by
        simp only [w]
        match_scalars
        · field_simp
        · field_simp
          ring
      have hle := hopfLax_le (hg.bddBelow_range_hopfLax_penalty hL hth (x + h • w)) y
      rw [hpath, add_mul] at hle
      linarith
  linarith [hmax.hasDerivAt_eq_zero (hasDerivAt_hopfLax_line hu w)]

variable [FiniteDimensional ℝ E]

/-- **The Hopf–Lax value solves `∂ₜ u + L* (∇ₓ u) = 0` where it is differentiable.** For a
Lipschitz datum and a convex superlinear Lagrangian `L` on a finite-dimensional real inner product
space, at a point `(t, x)` with `t > 0` where the Hopf–Lax value `u` is differentiable,
`∂ₜ u + L* (∇ₓ u) = 0`, where `L*` is the real Legendre transform of `L`. -/
theorem _root_.LipschitzWith.deriv_hopfLax_add_legendreTransformToReal_eq_zero
    (hg : LipschitzWith K g) (hLc : ConvexOn ℝ univ L)
    (hLs : Tendsto (fun w ↦ L w / ‖w‖) (cocompact E) atTop) (ht : 0 < t)
    (hu : DifferentiableAt ℝ (uncurry (hopfLax L g)) (t, x)) :
    deriv (fun s ↦ hopfLax L g s x) t + legendreTransformToReal L (gradient (hopfLax L g t) x) =
      0 := by
  have hLcont : Continuous L := continuousOn_univ.1 (hLc.continuousOn isOpen_univ)
  obtain ⟨M, hM⟩ := hLcont.lowerSemicontinuous.exists_forall_mul_norm_sub_le_of_superlinear hLs K
  obtain ⟨y, -, hy⟩ := hg.exists_isMinOn_hopfLax hLcont.lowerSemicontinuous hLs ht x
  -- The velocity of a minimizing segment maximizes `w ↦ ⟪w, ∇ₓ u⟫ - L w`, with value `-∂ₜ u`.
  set G := gradient (hopfLax L g t) x
  have heq := hg.deriv_hopfLax_add_inner_gradient_eq hM hLc ht hy hu
  have hmax : IsMaxOn (fun w ↦ ⟪w, G⟫_ℝ - L w) univ (t⁻¹ • (x - y)) :=
    isMaxOn_univ_iff.2 fun w ↦ by
      linarith [hg.deriv_hopfLax_add_inner_gradient_le hM hLc ht hu w, real_inner_comm G w,
        real_inner_comm G (t⁻¹ • (x - y))]
  rw [hmax.legendreTransformToReal_eq]
  linarith [real_inner_comm G (t⁻¹ • (x - y))]

variable {H : E → ℝ}

/-- **The Hopf–Lax formula solves the Hamilton–Jacobi equation where it is differentiable.** Let
`H` be a convex superlinear Hamiltonian on a finite-dimensional real inner product space, `L = H*`
its real Legendre transform, and `g` a Lipschitz datum. At a point `(t, x)` with `t > 0` where the
Hopf–Lax value `u` of `g` for the Lagrangian `L` is differentiable, `∂ₜ u + H (∇ₓ u) = 0`. -/
theorem _root_.LipschitzWith.deriv_hopfLax_legendreTransformToReal_add_eq_zero
    (hg : LipschitzWith K g) (hH : ConvexOn ℝ univ H)
    (hHs : Tendsto (fun p ↦ H p / ‖p‖) (cocompact E) atTop) (ht : 0 < t)
    (hu : DifferentiableAt ℝ (uncurry (hopfLax (legendreTransformToReal H) g)) (t, x)) :
    deriv (fun s ↦ hopfLax (legendreTransformToReal H) g s x) t +
      H (gradient (hopfLax (legendreTransformToReal H) g t) x) = 0 := by
  have hHc : Continuous H := continuousOn_univ.1 (hH.continuousOn isOpen_univ)
  have hfin := hHc.lowerSemicontinuous.fenchelConjugate_coe_ne_top_of_superlinear hHs
  have h := hg.deriv_hopfLax_add_legendreTransformToReal_eq_zero
    (convexOn_legendreTransformToReal hfin)
    (hHc.upperSemicontinuous.tendsto_legendreTransformToReal_div_norm_cocompact_atTop hfin) ht hu
  rwa [hH.legendreTransformToReal_legendreTransformToReal hHc.lowerSemicontinuous hfin] at h

/-- **The Hopf–Lax formula solves the Hamilton–Jacobi equation almost everywhere.** Let `H` be a
convex superlinear Hamiltonian on a finite-dimensional real inner product space, `L = H*` its real
Legendre transform, and `g` a Lipschitz datum. Then the Hopf–Lax value `u` of `g` for the
Lagrangian `L` satisfies `∂ₜ u + H (∇ₓ u) = 0` at almost every point of the open half-space `t > 0`
of `ℝ × E`, for any additive Haar measure on `ℝ × E`. -/
theorem _root_.LipschitzWith.ae_deriv_hopfLax_legendreTransformToReal_add_eq_zero
    [MeasurableSpace E] [BorelSpace E] {μ : Measure (ℝ × E)} [μ.IsAddHaarMeasure]
    (hg : LipschitzWith K g) (hH : ConvexOn ℝ univ H)
    (hHs : Tendsto (fun p ↦ H p / ‖p‖) (cocompact E) atTop) :
    ∀ᵐ p ∂μ, 0 < p.1 → deriv (fun s ↦ hopfLax (legendreTransformToReal H) g s p.2) p.1 +
      H (gradient (hopfLax (legendreTransformToReal H) g p.1) p.2) = 0 := by
  have hHc : Continuous H := continuousOn_univ.1 (hH.continuousOn isOpen_univ)
  have hfin := hHc.lowerSemicontinuous.fenchelConjugate_coe_ne_top_of_superlinear hHs
  obtain ⟨M, hM⟩ := (continuous_legendreTransformToReal hfin).lowerSemicontinuous
    |>.exists_forall_mul_norm_sub_le_of_superlinear
      (hHc.upperSemicontinuous.tendsto_legendreTransformToReal_div_norm_cocompact_atTop hfin) K
  filter_upwards [hg.ae_differentiableAt_uncurry_hopfLax (μ := μ) hM
    (convexOn_legendreTransformToReal hfin)] with p hp hp₀
  exact hg.deriv_hopfLax_legendreTransformToReal_add_eq_zero hH hHs hp₀ (hp hp₀)

end InnerProduct

end TauCeti
