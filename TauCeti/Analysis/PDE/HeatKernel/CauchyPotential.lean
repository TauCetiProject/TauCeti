/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import TauCeti.Analysis.PDE.HeatKernel.Derivatives
public import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
public import TauCeti.Analysis.PDE.Parabolic.SpaceTime.Basic
public import TauCeti.Topology.MetricSpace.Holder
import Mathlib.Analysis.Calculus.FDeriv.Extend
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.MeanValue.Pow
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling
import TauCeti.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Real.Sqrt

/-!
# The Cauchy heat potential, its derivatives and its parabolic Hölder estimate

For a suitable initial datum `g`, for instance a bounded continuous one, the classical solution of
the heat equation `∂ₜu = Δu` on `E × [0, ∞)` with initial datum `g` is the *Cauchy potential*
`u(t, x) = (K_t ⋆ g)(x)`, where `K_t` is the heat kernel. Substituting `z = √t • y` in the
convolution integral writes it as

`u(t, x) = ∫ K_1(y) g(x - √t • y) dy`,

an average of translates of `g` against the fixed probability density `K_1`. This formula is the
definition `TauCeti.heatCauchyPotential` used here. It makes sense for every real `t`:
`TauCeti.heatCauchyPotential_eq_convolution` identifies it with `K_t ⋆ g` for `t > 0`, and when `F`
is complete `TauCeti.heatCauchyPotential_of_nonpos` gives `u(t, ·) = g` for `t ≤ 0`, because `K_1`
has mass one. If the translates of `g` are not integrable against `K_1`, the Bochner integral takes
the junk value `0`, so the potential is meaningful only under integrability assumptions, such as
the continuity and Hölder hypotheses of the estimates below
(`TauCeti.integrable_heatKernel_one_smul_sub_smul`).

In this form the Hölder estimates are immediate. If `g` is `α`-Hölder with constant `H`, then for
all `t, s` and `x, x'`

`‖g(x - √t • y) - g(x' - √s • y)‖ ≤ H (‖x - x'‖ + |√t - √s| ‖y‖)^α`,

and `|√t - √s| ≤ √|t - s|`. Integrating against `K_1` shows that `u` is `α`-Hölder with respect to
the parabolic distance `‖x - x'‖ + √|t - s|`, with constant `H (1 + M_α)`, where
`M_α = ∫ ‖y‖^α K_1(y) dy` is `TauCeti.heatKernelMoment`. The constant depends only on `H`, `α` and
the dimension, and in particular not on the time. Separately, every time slice `u(t, ·)` is
`α`-Hölder with the constant `H` of the datum, and `u` is `α / 2`-Hölder in time with constant
`H M_α`; the latter bounds the rate `‖u(t, ·) - g‖ ≤ H M_α t^(α/2)` of attainment of the initial
datum.

These are the estimates behind the top-order seminorms of the Cauchy potential in the parabolic
space `C^{2+α,1+α/2}`, where they are applied to the second spatial derivatives and the Laplacian
of the datum. For this the derivatives pass under the integral sign: if `g` has a bounded
continuous derivative, then `D_x u` is the Cauchy potential of `Dg`, so for a `C²` datum with
bounded derivatives `Δu(t, ·)` is the Cauchy potential of `Δg`. If `g` is moreover bounded, then
`∂ₜu = Δu` for `t > 0`, and the one-sided time derivative at `t = 0` is the Cauchy potential of
`Δg` at time `0`, which is `Δg` when `F` is complete (for incomplete `F` the potential is `0`).

## Main declarations

* `TauCeti.heatCauchyPotential`: the Cauchy potential `∫ K_1(y) g(x - √t • y) dy`.
* `TauCeti.heatCauchyPotential_of_nonpos`, `TauCeti.heatCauchyPotential_zero`: the initial datum.
* `TauCeti.heatCauchyPotential_eq_convolution`, `TauCeti.heatCauchyPotential_eq_convolution_fun`:
  agreement with `K_t ⋆ g` for `t > 0`, pointwise and as functions.
* `TauCeti.heatCauchyPotential_cos_inner`: the heat flow of a cosine plane wave,
  `exp (-t ‖ξ‖²) cos ⟪ξ, ·⟫`.
* `TauCeti.norm_heatCauchyPotential_le`: the maximum principle `‖u‖ ≤ sup ‖g‖`.
* `TauCeti.holderWith_heatCauchyPotential`: the parabolic Hölder estimate.
* `HolderWith.heatCauchyPotential`: the spatial Hölder estimate of each time slice.
* `TauCeti.norm_heatCauchyPotential_sub_heatCauchyPotential_le`: the temporal Hölder estimate.
* `TauCeti.norm_heatCauchyPotential_sub_le`: the rate of attainment of the initial datum.
* `TauCeti.norm_heatCauchyPotential_sub_heatCauchyPotential_le_of_holderWith_fderiv`: the temporal
  `(1 + α)/2`-Hölder estimate for data with an `α`-Hölder derivative.
* `TauCeti.heatCauchyPotential_add`, `TauCeti.heatCauchyPotential_smul`: linearity in the datum,
  and `TauCeti.heatCauchyPotential_comp_continuousLinearEquiv`: equivariance under continuous
  linear equivalences of the values.
* `TauCeti.continuous_heatCauchyPotential`: joint continuity in time and space for bounded
  continuous data.
* `TauCeti.hasFDerivAt_heatCauchyPotential`, `TauCeti.fderiv_heatCauchyPotential`: the spatial
  derivative is the Cauchy potential of the derivative.
* `TauCeti.laplacian_heatCauchyPotential`: the Laplacian is the Cauchy potential of the Laplacian.
* `TauCeti.hasDerivAt_heatCauchyPotential`: **the heat equation** `∂ₜu = Δu` for `t > 0`, and
  `TauCeti.hasDerivAt_heatCauchyPotential_of_ae_norm_le`, its form for essentially
  bounded data.
* `TauCeti.hasDerivWithinAt_heatCauchyPotential`: the time derivative within `[0, ∞)`, including
  the one-sided derivative at the initial time, which is `Δg` when `F` is complete.
* `TauCeti.exists_norm_laplacian_heatCauchyPotential_le`: for Hölder data, the Laplacian at
  time `t > 0`, hence the time derivative, is `O(H t^(α/2 - 1))`.
* `TauCeti.exists_norm_heatCauchyPotential_sub_heatCauchyPotential_le_mul`: for Hölder data, the
  potential is Lipschitz in time away from `t = 0`, with constant `O(|t|^(α/2 - 1))`.
* `TauCeti.contDiff_heatCauchyPotential`: for bounded data, every time slice `u(τ)`, `τ > 0`, is
  smooth.
* `TauCeti.exists_norm_iteratedFDeriv_heatCauchyPotential_le`: for `β`-Hölder data with constant
  `H`, the derivatives of order `m ≥ 1` of `u(τ)` are `O(H τ^((β - m) / 2))`.
* `TauCeti.exists_holderWith_iteratedFDeriv_two_heatCauchyPotential`: for `β`-Hölder data, the
  Hessian of `u(τ)` is `α`-Hölder with constant `O(H τ^((β - 2 - α) / 2))`, for `α ≤ 1`.

## References

* A. Friedman, *Partial Differential Equations of Parabolic Type*, Chapter 1 (the Cauchy problem
  for the heat equation).
* A. Lunardi, *Linear and nonlinear diffusion problems*, lecture notes, Cortona, 2004, Chapter 4
  (the heat equation in parabolic Hölder spaces).
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace Laplacian MeasureTheory Real ParabolicSpaceTime Set
open scoped Convolution NNReal RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The **Cauchy heat potential** of `g`, `u(t, x) = ∫ K_1(y) g(x - √t • y) dy`. For `t > 0` it is
the heat convolution `(K_t ⋆ g)(x)` (`TauCeti.heatCauchyPotential_eq_convolution`), which for
suitable data is the classical solution of the heat equation with initial datum `g`
(`TauCeti.hasDerivAt_heatCauchyPotential`). When `F` is complete it is `g(x)` for `t ≤ 0`
(`TauCeti.heatCauchyPotential_of_nonpos`). If the translates of `g` are not integrable against
`K_1`, the integral takes the junk value `0`. -/
def heatCauchyPotential (g : E → F) (t : ℝ) (x : E) : F :=
  ∫ y, heatKernel 1 y • g (x - √t • y)

/-- The defining formula of the Cauchy heat potential. -/
theorem heatCauchyPotential_def (g : E → F) (t : ℝ) (x : E) :
    heatCauchyPotential g t x = ∫ y, heatKernel 1 y • g (x - √t • y) :=
  (rfl)

/-- If `F` is not complete, the Cauchy heat potential vanishes, by the junk value of the Bochner
integral. -/
theorem heatCauchyPotential_eq_zero_of_not_completeSpace (hF : ¬CompleteSpace F) (g : E → F)
    (t : ℝ) :
    heatCauchyPotential g t = 0 :=
  funext fun x => by rw [heatCauchyPotential_def]; exact integral_of_not_completeSpace hF

/-- **The initial datum.** For `t ≤ 0` the Cauchy heat potential of `g` is `g`. -/
theorem heatCauchyPotential_of_nonpos [CompleteSpace F] (g : E → F) {t : ℝ} (ht : t ≤ 0)
    (x : E) :
    heatCauchyPotential g t x = g x := by
  rw [heatCauchyPotential_def, sqrt_eq_zero'.2 ht]
  simp only [zero_smul, sub_zero]
  rw [integral_smul_const, integral_heatKernel one_pos, one_smul]

/-- **The initial datum.** At time zero the Cauchy heat potential of `g` is `g`. -/
@[simp]
theorem heatCauchyPotential_zero [CompleteSpace F] (g : E → F) : heatCauchyPotential g 0 = g :=
  funext <| heatCauchyPotential_of_nonpos g le_rfl

/-- For `t > 0` the Cauchy heat potential is the heat convolution `K_t ⋆ g`. -/
theorem heatCauchyPotential_eq_convolution (g : E → F) {t : ℝ} (ht : 0 < t) (x : E) :
    heatCauchyPotential g t x = (heatKernel t ⋆ g) x := by
  have hst : 0 < √t := sqrt_pos.2 ht
  -- Substitute `z = √t • y` in the convolution integral, using the parabolic scaling of `K_t`.
  have hsub := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure E)
    (fun y => heatKernel 1 y • g (x - √t • y)) hst.le
  simp only [smul_inv_smul₀ hst.ne'] at hsub
  simp_rw [convolution_def, ContinuousLinearMap.lsmul_apply,
    heatKernel_eq_mul_heatKernel_one_smul ht.le, mul_smul]
  rw [integral_smul, hsub, smul_smul, ← mul_pow, inv_mul_cancel₀ hst.ne', one_pow, one_smul,
    heatCauchyPotential_def]

/-- For `t > 0` the time slice `u(t, ·)` of the Cauchy heat potential is the heat convolution
`K_t ⋆ g`, as a function. -/
theorem heatCauchyPotential_eq_convolution_fun (g : E → F) {t : ℝ} (ht : 0 < t) :
    heatCauchyPotential g t = heatKernel t ⋆ g :=
  funext <| heatCauchyPotential_eq_convolution g ht

/-- **The heat flow of a cosine plane wave.** For `t ≥ 0`, the Cauchy heat potential of
`cos ⟪ξ, ·⟫` is `exp (-t ‖ξ‖²) cos ⟪ξ, ·⟫`. -/
theorem heatCauchyPotential_cos_inner (ξ : E) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    heatCauchyPotential (fun y ↦ cos ⟪ξ, y⟫) t x = exp (-(t * ‖ξ‖ ^ 2)) * cos ⟪ξ, x⟫ := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [heatCauchyPotential_of_nonpos _ le_rfl]
    simp
  · rw [heatCauchyPotential_eq_convolution _ ht, heatKernel_convolution_cos_inner ht]

/-- **The maximum principle.** If `‖g‖ ≤ M` everywhere, then `‖u(t, x)‖ ≤ M` for the Cauchy heat
potential `u` of `g`, at every time `t` and point `x`. -/
theorem norm_heatCauchyPotential_le {g : E → F} {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M) (t : ℝ) (x : E) :
    ‖heatCauchyPotential g t x‖ ≤ M := by
  -- `u(t, x)` is the heat convolution at time one and position zero of `z ↦ g (x + √t • z)`.
  have h := norm_heatKernel_convolution_le one_pos (g := fun z => g (x + √t • z))
    (ae_of_all _ fun z => hM _) 0
  simpa only [convolution_def, ContinuousLinearMap.lsmul_apply, zero_sub, smul_neg,
    ← sub_eq_add_neg, ← heatCauchyPotential_def] using h

variable {g : E → F} {H α : ℝ≥0}

/-- A Hölder function grows at most like `‖y‖^α` along each line through `x`, so its translates
are integrable against `K_1`. -/
theorem integrable_heatKernel_one_smul_sub_smul (hg : HolderWith H α g) (hgc : Continuous g)
    (x : E) (c : ℝ) :
    Integrable fun y : E => heatKernel 1 y • g (x - c • y) := by
  have hK := integrable_heatKernel (E := E) one_pos
  have hw := integrable_norm_rpow_mul_heatKernel (E := E) one_pos α.coe_nonneg
  refine ((hK.mul_const ‖g x‖).add (hw.const_mul (H * |c| ^ (α : ℝ)))).mono'
    (((contDiff_heatKernel (k := 0) 1).continuous.smul
      (hgc.comp (by fun_prop))).aestronglyMeasurable)
    (ae_of_all _ fun y => ?_)
  have hgy : ‖g (x - c • y)‖ ≤ ‖g x‖ + H * |c| ^ (α : ℝ) * ‖y‖ ^ (α : ℝ) := by
    have h := hg.dist_le (x - c • y) x
    rw [dist_eq_norm (x - c • y) x, sub_sub_cancel_left, norm_neg, norm_smul, norm_eq_abs,
      mul_rpow (abs_nonneg c) (norm_nonneg y)] at h
    linarith [norm_sub_norm_le (g (x - c • y)) (g x), dist_eq_norm (g (x - c • y)) (g x)]
  rw [norm_smul, norm_of_nonneg (heatKernel_pos one_pos y).le]
  calc heatKernel 1 y * ‖g (x - c • y)‖
      ≤ heatKernel 1 y * (‖g x‖ + H * |c| ^ (α : ℝ) * ‖y‖ ^ (α : ℝ)) :=
        mul_le_mul_of_nonneg_left hgy (heatKernel_pos one_pos y).le
    _ = heatKernel 1 y * ‖g x‖ + H * |c| ^ (α : ℝ) * (‖y‖ ^ (α : ℝ) * heatKernel 1 y) := by ring

/-- The difference of two values of the Cauchy potential is bounded by integrating a pointwise
bound `A + B ‖y‖^α` on the difference of the integrands against `K_1`. -/
private theorem norm_heatCauchyPotential_sub_le_of_le (hg : HolderWith H α g)
    (hgc : Continuous g) {t s : ℝ} {x x' : E} {A B : ℝ}
    (hAB : ∀ y, ‖g (x - √t • y) - g (x' - √s • y)‖ ≤ A + B * ‖y‖ ^ (α : ℝ)) :
    ‖heatCauchyPotential g t x - heatCauchyPotential g s x'‖ ≤ A + B * heatKernelMoment E α := by
  have hK := integrable_heatKernel (E := E) one_pos
  have hw := integrable_norm_rpow_mul_heatKernel (E := E) one_pos α.coe_nonneg
  rw [heatCauchyPotential_def, heatCauchyPotential_def,
    ← integral_sub (integrable_heatKernel_one_smul_sub_smul hg hgc x _)
      (integrable_heatKernel_one_smul_sub_smul hg hgc x' _)]
  calc ‖∫ y, (heatKernel 1 y • g (x - √t • y) - heatKernel 1 y • g (x' - √s • y))‖
      ≤ ∫ y : E, (heatKernel 1 y * A + B * (‖y‖ ^ (α : ℝ) * heatKernel 1 y)) := by
        refine norm_integral_le_of_norm_le ((hK.mul_const A).add (hw.const_mul B))
          (ae_of_all _ fun y => ?_)
        rw [← smul_sub, norm_smul, norm_of_nonneg (heatKernel_pos one_pos y).le]
        calc heatKernel 1 y * ‖g (x - √t • y) - g (x' - √s • y)‖
            ≤ heatKernel 1 y * (A + B * ‖y‖ ^ (α : ℝ)) :=
              mul_le_mul_of_nonneg_left (hAB y) (heatKernel_pos one_pos y).le
          _ = heatKernel 1 y * A + B * (‖y‖ ^ (α : ℝ) * heatKernel 1 y) := by ring
    _ = A + B * heatKernelMoment E α := by
        rw [integral_add (hK.mul_const A) (hw.const_mul B), integral_mul_const,
          integral_heatKernel one_pos, one_mul, integral_const_mul,
          coe_heatKernelMoment]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ F] in
/-- The pointwise Hölder bound on the integrand of the Cauchy potential: the arguments of `g`
differ by `(x - x') - (√t - √s) • y`. -/
private theorem norm_sub_le_of_holderWith (hg : HolderWith H α g) (t s : ℝ) (x x' y : E) :
    ‖g (x - √t • y) - g (x' - √s • y)‖ ≤ H * ‖(x - x') - (√t - √s) • y‖ ^ (α : ℝ) := by
  have h := hg.dist_le (x - √t • y) (x' - √s • y)
  have hxy : (x - x') - (√t - √s) • y = (x - √t • y) - (x' - √s • y) := by
    rw [sub_smul]
    abel
  rwa [dist_eq_norm, dist_eq_norm, ← hxy] at h

/-- **The parabolic Hölder estimate of the Cauchy heat potential.** If `g` is continuous and
`α`-Hölder with constant `H`, its Cauchy potential is `α`-Hölder on parabolic space-time, whose
distance is `‖x - x'‖ + √|t - s|`, with constant `H (1 + M_α)`. Here
`M_α = ∫ ‖y‖^α K_1(y) dy` is `TauCeti.heatKernelMoment`, which depends only on `α` and the
dimension. Continuity is automatic when `α > 0` (`HolderWith.continuous`). -/
theorem holderWith_heatCauchyPotential (hg : HolderWith H α g) (hgc : Continuous g) :
    HolderWith (H * (1 + heatKernelMoment E α)) α
      fun p : ParabolicSpaceTime E => heatCauchyPotential g p.time p.space := by
  rw [← holderOnWith_univ]
  refine HolderOnWith.of_dist_le fun p _ q _ => ?_
  set d := dist p.space q.space + √|p.time - q.time| with hd_def
  have hd : 0 ≤ d := by positivity
  rw [dist_eq_norm, dist_eq p q, ← hd_def]
  -- The arguments of `g` differ by at most `d * max 1 ‖y‖`, and `max 1 ‖y‖ ^ α ≤ 1 + ‖y‖ ^ α`.
  have hAB : ∀ y, ‖g (p.space - √p.time • y) - g (q.space - √q.time • y)‖ ≤
      H * d ^ (α : ℝ) + H * d ^ (α : ℝ) * ‖y‖ ^ (α : ℝ) := fun y => by
    refine (norm_sub_le_of_holderWith hg _ _ _ _ y).trans ?_
    have hy : ‖(p.space - q.space) - (√p.time - √q.time) • y‖ ≤ d * max 1 ‖y‖ := by
      calc ‖(p.space - q.space) - (√p.time - √q.time) • y‖
          ≤ ‖p.space - q.space‖ + |√p.time - √q.time| * ‖y‖ := by
            rw [← norm_eq_abs, ← norm_smul]
            exact norm_sub_le _ _
        _ ≤ dist p.space q.space * max 1 ‖y‖ + √|p.time - q.time| * max 1 ‖y‖ := by
            rw [← dist_eq_norm]
            gcongr
            · exact le_mul_of_one_le_right dist_nonneg (le_max_left _ _)
            · exact abs_sqrt_sub_sqrt_le _ _
            · exact le_max_right _ _
        _ = d * max 1 ‖y‖ := by rw [hd_def, add_mul]
    have hmax : max 1 ‖y‖ ^ (α : ℝ) ≤ 1 + ‖y‖ ^ (α : ℝ) := by
      rcases le_total 1 ‖y‖ with h | h
      · rw [max_eq_right h]
        linarith
      · rw [max_eq_left h, one_rpow]
        linarith [rpow_nonneg (norm_nonneg y) (α : ℝ)]
    calc (H : ℝ) * ‖(p.space - q.space) - (√p.time - √q.time) • y‖ ^ (α : ℝ)
        ≤ H * (d * max 1 ‖y‖) ^ (α : ℝ) := by gcongr
      _ = H * d ^ (α : ℝ) * max 1 ‖y‖ ^ (α : ℝ) := by
          rw [mul_rpow hd (by positivity), mul_assoc]
      _ ≤ H * d ^ (α : ℝ) * (1 + ‖y‖ ^ (α : ℝ)) := by gcongr
      _ = H * d ^ (α : ℝ) + H * d ^ (α : ℝ) * ‖y‖ ^ (α : ℝ) := by ring
  refine (norm_heatCauchyPotential_sub_le_of_le hg hgc hAB).trans_eq ?_
  push_cast
  ring

/-- **The spatial Hölder estimate of the Cauchy heat potential.** If `g` is continuous and
`α`-Hölder with constant `H`, then so is every time slice of its Cauchy potential, with the same
constant. -/
theorem _root_.HolderWith.heatCauchyPotential (hg : HolderWith H α g) (hgc : Continuous g)
    (t : ℝ) : HolderWith H α (heatCauchyPotential g t) := by
  rw [← holderOnWith_univ]
  refine HolderOnWith.of_dist_le fun x _ x' _ => ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine (norm_heatCauchyPotential_sub_le_of_le (B := 0) hg hgc fun y => ?_).trans_eq
    (by rw [zero_mul, add_zero])
  simpa using norm_sub_le_of_holderWith hg t t x x' y

/-- **The temporal Hölder estimate of the Cauchy heat potential.** If `g` is continuous and
`α`-Hölder with constant `H`, its Cauchy potential `u` satisfies
`‖u(t, x) - u(s, x)‖ ≤ H M_α |t - s|^(α/2)`, where `M_α = ∫ ‖y‖^α K_1(y) dy` is
`TauCeti.heatKernelMoment`. -/
theorem norm_heatCauchyPotential_sub_heatCauchyPotential_le (hg : HolderWith H α g)
    (hgc : Continuous g) (t s : ℝ) (x : E) :
    ‖heatCauchyPotential g t x - heatCauchyPotential g s x‖ ≤
      H * heatKernelMoment E α * |t - s| ^ ((α : ℝ) / 2) := by
  rw [rpow_div_two_eq_sqrt _ (abs_nonneg _)]
  refine (norm_heatCauchyPotential_sub_le_of_le (A := 0)
    (B := H * √|t - s| ^ (α : ℝ)) hg hgc fun y => ?_).trans_eq (by ring)
  refine (norm_sub_le_of_holderWith hg t s x x y).trans ?_
  rw [sub_self, zero_sub, norm_neg, norm_smul, norm_eq_abs, mul_rpow (abs_nonneg _) (norm_nonneg y),
    zero_add, ← mul_assoc]
  gcongr
  exact abs_sqrt_sub_sqrt_le t s

/-- **Attainment of the initial datum at a rate.** If `g` is continuous and `α`-Hölder with
constant `H`, its Cauchy potential `u` satisfies `‖u(t, x) - g(x)‖ ≤ H M_α t^(α/2)` for `t ≥ 0`,
where `M_α = ∫ ‖y‖^α K_1(y) dy` is `TauCeti.heatKernelMoment`. -/
theorem norm_heatCauchyPotential_sub_le [CompleteSpace F] (hg : HolderWith H α g)
    (hgc : Continuous g) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    ‖heatCauchyPotential g t x - g x‖ ≤ H * heatKernelMoment E α * t ^ ((α : ℝ) / 2) := by
  simpa [abs_of_nonneg ht] using norm_heatCauchyPotential_sub_heatCauchyPotential_le hg hgc t 0 x

/-! ### Linearity, continuity and derivatives -/

variable {M M₀ M₁ M₂ : ℝ}

/-- The translates of a bounded continuous function are integrable against `K_1`. -/
theorem integrable_heatKernel_one_smul_sub_smul_of_norm_le (hgc : Continuous g)
    (hM : ∀ y, ‖g y‖ ≤ M) (x : E) (c : ℝ) :
    Integrable fun y : E => heatKernel 1 y • g (x - c • y) := by
  refine ((integrable_heatKernel (E := E) one_pos).mul_const M).mono'
    (((contDiff_heatKernel (k := 0) 1).continuous.smul
      (hgc.comp (by fun_prop))).aestronglyMeasurable)
    (ae_of_all _ fun y => ?_)
  rw [norm_smul, norm_of_nonneg (heatKernel_pos one_pos y).le]
  exact mul_le_mul_of_nonneg_left (hM _) (heatKernel_pos one_pos y).le

/-- The Cauchy heat potential is additive on bounded continuous data. -/
theorem heatCauchyPotential_add {g₁ g₂ : E → F} (hg₁ : Continuous g₁) (hM₁ : ∀ y, ‖g₁ y‖ ≤ M₁)
    (hg₂ : Continuous g₂) (hM₂ : ∀ y, ‖g₂ y‖ ≤ M₂) (t : ℝ) (x : E) :
    heatCauchyPotential (g₁ + g₂) t x =
      heatCauchyPotential g₁ t x + heatCauchyPotential g₂ t x := by
  simp only [heatCauchyPotential_def, Pi.add_apply, smul_add]
  exact integral_add (integrable_heatKernel_one_smul_sub_smul_of_norm_le hg₁ hM₁ x _)
    (integrable_heatKernel_one_smul_sub_smul_of_norm_le hg₂ hM₂ x _)

/-- The Cauchy heat potential commutes with scalar multiplication. -/
theorem heatCauchyPotential_smul (c : ℝ) (g : E → F) (t : ℝ) (x : E) :
    heatCauchyPotential (c • g) t x = c • heatCauchyPotential g t x := by
  simp only [heatCauchyPotential_def, Pi.smul_apply, smul_comm (heatKernel 1 _) c]
  exact integral_smul c _

/-- The Cauchy heat potential commutes with continuous linear equivalences of the values:
`L ∘ g` has Cauchy potential `L u`. No integrability is needed: a continuous linear equivalence
commutes with the Bochner integral. -/
theorem heatCauchyPotential_comp_continuousLinearEquiv {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (L : F ≃L[ℝ] G) (g : E → F) (t : ℝ) (x : E) :
    heatCauchyPotential (L ∘ g) t x = L (heatCauchyPotential g t x) := by
  simp only [heatCauchyPotential_def, Function.comp_apply, ← map_smul,
    ContinuousLinearEquiv.integral_comp_comm]

/-- The Cauchy heat potential of a bounded continuous function is jointly continuous in time and
space, including across `t = 0`. -/
theorem continuous_heatCauchyPotential (hgc : Continuous g) (hM : ∀ y, ‖g y‖ ≤ M) :
    Continuous fun z : ℝ × E => heatCauchyPotential g z.1 z.2 := by
  refine continuous_of_dominated (bound := fun y => heatKernel 1 y * M)
    (fun z => ((contDiff_heatKernel (k := 0) 1).continuous.smul
      (hgc.comp (by fun_prop))).aestronglyMeasurable)
    (fun z => ae_of_all _ fun y => ?_) ((integrable_heatKernel one_pos).mul_const M)
    (ae_of_all _ fun y => continuous_const.smul
      (hgc.comp (continuous_snd.sub ((continuous_sqrt.comp continuous_fst).smul continuous_const))))
  rw [norm_smul, norm_of_nonneg (heatKernel_pos one_pos y).le]
  exact mul_le_mul_of_nonneg_left (hM _) (heatKernel_pos one_pos y).le

/-- **Spatial derivative of the Cauchy heat potential.** If `g` has a continuous bounded derivative
`g'`, then the spatial derivative of its Cauchy potential is the Cauchy potential of `g'`. -/
theorem hasFDerivAt_heatCauchyPotential {g' : E → E →L[ℝ] F} (hg : ∀ y, HasFDerivAt g (g' y) y)
    (hg' : Continuous g') (hM : ∀ y, ‖g' y‖ ≤ M) (t : ℝ) (x : E) :
    HasFDerivAt (heatCauchyPotential g t) (heatCauchyPotential g' t x) x := by
  -- A bounded derivative makes `g` Lipschitz, hence `1`-Hölder, so its translates are integrable.
  have hlip : LipschitzWith M.toNNReal g := lipschitzOnWith_univ.1 <|
    convex_univ.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun y _ => (hg y).hasFDerivWithinAt) fun y _ => by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (hM y).trans (Real.le_coe_toNNReal M)
  have hderiv : ∀ x' y, HasFDerivAt (fun x'' => heatKernel 1 y • g (x'' - √t • y))
      (heatKernel 1 y • g' (x' - √t • y)) x' := fun x' y => by
    simpa [Function.comp_def, Pi.smul_def] using
      ((hg (x' - √t • y)).comp x' ((hasFDerivAt_id x').sub_const (√t • y))).const_smul
        (heatKernel 1 y)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun y => heatKernel 1 y * M)
    Filter.univ_mem (Filter.Eventually.of_forall fun x' =>
      ((contDiff_heatKernel (k := 0) 1).continuous.smul
        (hlip.continuous.comp (by fun_prop))).aestronglyMeasurable)
    (integrable_heatKernel_one_smul_sub_smul hlip.holderWith hlip.continuous x _)
    ((contDiff_heatKernel (k := 0) 1).continuous.smul (hg'.comp (by fun_prop))).aestronglyMeasurable
    (ae_of_all _ fun y x' _ => ?_) ((integrable_heatKernel one_pos).mul_const M)
    (ae_of_all _ fun y x' _ => hderiv x' y)
  rw [norm_smul, norm_of_nonneg (heatKernel_pos one_pos y).le]
  exact mul_le_mul_of_nonneg_left (hM _) (heatKernel_pos one_pos y).le

/-- The spatial derivative of the Cauchy potential of a `C¹` function with bounded derivative is
the Cauchy potential of its derivative. -/
theorem fderiv_heatCauchyPotential (hg : ContDiff ℝ 1 g) (hM : ∀ y, ‖fderiv ℝ g y‖ ≤ M) (t : ℝ) :
    fderiv ℝ (heatCauchyPotential g t) = heatCauchyPotential (fderiv ℝ g) t :=
  funext fun x => (hasFDerivAt_heatCauchyPotential
    (fun y => (hg.differentiable one_ne_zero y).hasFDerivAt) (hg.continuous_fderiv one_ne_zero) hM t
    x).fderiv

/-- **The Laplacian of the Cauchy heat potential.** For a `C²` function with bounded first and
second derivatives, the Laplacian of each time slice of the Cauchy potential is the Cauchy
potential of the Laplacian. -/
theorem laplacian_heatCauchyPotential (hg : ContDiff ℝ 2 g)
    (h₁ : ∀ y, ‖fderiv ℝ g y‖ ≤ M₁) (h₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ M₂) (t : ℝ) :
    Δ (heatCauchyPotential g t) = heatCauchyPotential (Δ g) t := by
  by_cases hF : CompleteSpace F
  swap
  · rw [heatCauchyPotential_eq_zero_of_not_completeSpace hF,
      heatCauchyPotential_eq_zero_of_not_completeSpace hF]
    exact laplacian_const
  have hg' : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  funext x
  rw [laplacian_eq_traceL, fderiv_heatCauchyPotential (hg.of_le one_le_two) h₁,
    fderiv_heatCauchyPotential hg' h₂, heatCauchyPotential_def, heatCauchyPotential_def,
    ← ContinuousLinearMap.integral_comp_comm _
      (integrable_heatKernel_one_smul_sub_smul_of_norm_le (hg'.continuous_fderiv one_ne_zero) h₂
        x _)]
  simp only [map_smul, laplacian_eq_traceL]

/-- **The heat equation for rough data.** For `g` essentially bounded and `t > 0`, the time
derivative of the Cauchy potential is the Laplacian of its time slice,
`∂ₜu(t, x) = Δ (u(t, ·)) x`. No regularity of the datum is needed at positive times. -/
theorem hasDerivAt_heatCauchyPotential_of_ae_norm_le
    (hM : ∀ᵐ y, ‖g y‖ ≤ M) {t : ℝ} (ht : 0 < t) (x : E) :
    HasDerivAt (fun s => heatCauchyPotential g s x) (Δ (heatCauchyPotential g t) x) t := by
  have h := hasDerivAt_heatKernel_convolution ht hM x
  -- The derivative `Δ (heatKernel t ⋆ g) x` applies `Δ` to the whole time slice, so rewriting it
  -- needs the slices to agree as functions, not pointwise.
  rw [← heatCauchyPotential_eq_convolution_fun g ht] at h
  exact h.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds ht)
    fun s hs => heatCauchyPotential_eq_convolution g hs x)

/-- **The Cauchy heat potential solves the heat equation.** For a bounded `C²` function with
bounded first and second derivatives and `t > 0`, the time derivative of the Cauchy potential is
the Cauchy potential of the Laplacian, which is also its spatial Laplacian
(`TauCeti.laplacian_heatCauchyPotential`). -/
theorem hasDerivAt_heatCauchyPotential (hg : ContDiff ℝ 2 g)
    (h₀ : ∀ y, ‖g y‖ ≤ M₀) (h₁ : ∀ y, ‖fderiv ℝ g y‖ ≤ M₁)
    (h₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ M₂) {t : ℝ} (ht : 0 < t) (x : E) :
    HasDerivAt (fun s => heatCauchyPotential g s x) (heatCauchyPotential (Δ g) t x) t := by
  have h := hasDerivAt_heatCauchyPotential_of_ae_norm_le
    (ae_of_all _ h₀) ht x
  rwa [laplacian_heatCauchyPotential hg h₁ h₂] at h

/-- **The heat equation up to the initial time.** For a bounded `C²` function with bounded first
and second derivatives, the Cauchy potential has time derivative `heatCauchyPotential (Δ g) t x`
within `[0, ∞)` at every `t ≥ 0`. At `t = 0` this is the one-sided derivative `Δ g x` when `F` is
complete; for incomplete `F` the potential, and so its derivative, is `0`. -/
theorem hasDerivWithinAt_heatCauchyPotential (hg : ContDiff ℝ 2 g)
    (h₀ : ∀ y, ‖g y‖ ≤ M₀) (h₁ : ∀ y, ‖fderiv ℝ g y‖ ≤ M₁)
    (h₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ M₂) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    HasDerivWithinAt (fun s => heatCauchyPotential g s x) (heatCauchyPotential (Δ g) t x)
      (Ici 0) t := by
  rcases ht.lt_or_eq with ht | rfl
  · exact (hasDerivAt_heatCauchyPotential hg h₀ h₁ h₂ ht x).hasDerivWithinAt
  have hΔ : ∀ y, ‖Δ g y‖ ≤ Module.finrank ℝ E * M₂ := fun y =>
    (norm_laplacian_le g y).trans (mul_le_mul_of_nonneg_left (h₂ y) (Nat.cast_nonneg _))
  have hcont : ∀ {f : E → F} {C : ℝ}, Continuous f → (∀ y, ‖f y‖ ≤ C) →
      Continuous fun s => heatCauchyPotential f s x := fun hf hC =>
    (continuous_heatCauchyPotential hf hC).comp (continuous_id.prodMk continuous_const)
  refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
    (fun s hs => (hasDerivAt_heatCauchyPotential hg h₀ h₁ h₂ hs x).differentiableAt
      |>.differentiableWithinAt) (hcont hg.continuous h₀).continuousWithinAt
    self_mem_nhdsWithin ?_
  have hlim := (hcont hg.continuous_laplacian hΔ).tendsto 0
  exact (hlim.mono_left nhdsWithin_le_nhds).congr' <| eventually_nhdsWithin_of_forall
    fun s hs => (hasDerivAt_heatCauchyPotential hg h₀ h₁ h₂ hs x).deriv.symm

/-! ### The time-Lipschitz bound away from the initial time -/

/-- **The Laplacian of the Cauchy potential of Hölder data.** There is a constant `C ≥ 0`,
depending only on `α` and the dimension, with the following property. If `g` is
essentially bounded and `α`-Hölder with constant `H`, then for `t > 0`,
`‖Δu(t, ·)(x)‖ ≤ C H t^(α/2 - 1)`. By the heat equation
(`TauCeti.hasDerivAt_heatCauchyPotential_of_ae_norm_le`) this also bounds the time
derivative. The bound on `g` does not enter the estimate. -/
theorem exists_norm_laplacian_heatCauchyPotential_le :
    ∃ C ≥ 0, ∀ {g : E → F} {M : ℝ} {H : ℝ≥0}, (∀ᵐ y, ‖g y‖ ≤ M) →
      HolderWith H α g → ∀ {t : ℝ}, 0 < t → ∀ x : E,
        ‖Δ (heatCauchyPotential g t) x‖ ≤ C * H * t ^ ((α : ℝ) / 2 - 1) := by
  obtain ⟨C₂, hC₂₀, hC₂⟩ :=
    exists_integral_norm_iteratedFDeriv_heatKernel_mul_rpow_le (E := E) 2 α.coe_nonneg
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  refine ⟨n * C₂, by positivity, fun {g M H} hM hH {t} ht x => ?_⟩
  have h2 := norm_iteratedFDeriv_heatKernel_convolution_le_of_holderWith ht hM hH two_ne_zero x
  have h3 := mul_le_mul_of_nonneg_left (hC₂ t ht) H.coe_nonneg
  have hexp : ((α : ℝ) - (2 : ℕ)) / 2 = α / 2 - 1 := by push_cast; ring
  rw [hexp] at h3
  rw [heatCauchyPotential_eq_convolution_fun g ht]
  refine (norm_laplacian_le_norm_iteratedFDeriv_two _ x).trans ?_
  calc n * ‖iteratedFDeriv ℝ 2 (heatKernel t ⋆ g) x‖ ≤
        n * (H * (C₂ * t ^ ((α : ℝ) / 2 - 1))) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) hn
    _ = n * C₂ * H * t ^ ((α : ℝ) / 2 - 1) := by ring

/-- **The time-Lipschitz bound of the Cauchy potential at positive times.** If `g` is essentially
bounded, `0 ≤ β ≤ 1` and the norm of the Laplacian of `u(r, ·)` at `x` is at most `D r^(β - 1)`
for every `r > 0`, then `‖u(b, x) - u(a, x)‖ ≤ 2 D |b - a| a^(β - 1)` for `0 < a` and
`a / 2 ≤ b`. -/
private theorem norm_heatCauchyPotential_sub_le_of_half_le {D β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β ≤ 1) (hM : ∀ᵐ y, ‖g y‖ ≤ M) {x : E}
    (hΔ : ∀ r, 0 < r → ‖Δ (heatCauchyPotential g r) x‖ ≤ D * r ^ (β - 1)) {a b : ℝ} (ha : 0 < a)
    (hb : a / 2 ≤ b) :
    ‖heatCauchyPotential g b x - heatCauchyPotential g a x‖ ≤
      2 * D * (|b - a| * a ^ (β - 1)) := by
  have hb0 : 0 < b := (half_pos ha).trans_le hb
  have hpos : uIcc a b ⊆ Ioi 0 := ordConnected_Ioi.uIcc_subset ha hb0
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hΔ a ha))
    (rpow_pos_of_pos ha _)
  -- Both endpoints are at least `a / 2`, which costs a factor `2` in `r ^ (β - 1)`.
  have h2 : (a / 2) ^ (β - 1) ≤ 2 * a ^ (β - 1) := by
    simpa only [neg_sub] using
      Real.div_rpow_neg_le_mul_rpow_neg (by linarith : 1 - β ≤ 1) one_le_two ha.le
  have hmax : max (a ^ (β - 1)) (b ^ (β - 1)) ≤ 2 * a ^ (β - 1) :=
    max_le ((rpow_le_rpow_of_nonpos (half_pos ha) (half_le_self ha.le) (by linarith)).trans h2)
      ((rpow_le_rpow_of_nonpos (half_pos ha) hb (by linarith)).trans h2)
  calc ‖heatCauchyPotential g b x - heatCauchyPotential g a x‖
      ≤ D * (|b - a| * max (a ^ (β - 1)) (b ^ (β - 1))) :=
        norm_sub_le_mul_abs_sub_mul_max_rpow_of_hasDerivWithinAt
          (u := fun r ↦ heatCauchyPotential g r x) ha hb0
          (fun r hr ↦
            (hasDerivAt_heatCauchyPotential_of_ae_norm_le hM (hpos hr) x).hasDerivWithinAt)
          (fun r hr ↦ hΔ r (hpos hr))
    _ ≤ D * (|b - a| * (2 * a ^ (β - 1))) := by gcongr
    _ = 2 * D * (|b - a| * a ^ (β - 1)) := by ring

/-- **The time-Lipschitz bound of the Cauchy potential.** For `α ≤ 2` there is a constant `C`,
depending only on `α` and the dimension, with the following property. If `g` is bounded,
continuous and `α`-Hölder with constant `H`, then for every `a ≠ 0` and every `b`,
`‖u(b, x) - u(a, x)‖ ≤ C H |b - a| |a|^(α/2 - 1)`.

So the potential is Lipschitz in time near every `a ≠ 0`, with a constant that blows up at most
like `|a|^(α/2 - 1)` as `a → 0`; the time derivative at positive times is `O(H t^(α/2 - 1))`
(`TauCeti.exists_norm_laplacian_heatCauchyPotential_le`). The bound on `g` does not enter the
estimate. -/
theorem exists_norm_heatCauchyPotential_sub_heatCauchyPotential_le_mul
    (hα : α ≤ 2) :
    ∃ C, ∀ {g : E → F} {M : ℝ} {H : ℝ≥0}, HolderWith H α g → Continuous g →
      (∀ y, ‖g y‖ ≤ M) → ∀ {a : ℝ}, a ≠ 0 → ∀ (b : ℝ) (x : E),
        ‖heatCauchyPotential g b x - heatCauchyPotential g a x‖ ≤
          C * H * |b - a| * |a| ^ ((α : ℝ) / 2 - 1) := by
  obtain ⟨C₂, hC₂₀, hC₂⟩ :=
    exists_norm_laplacian_heatCauchyPotential_le (E := E) (F := F) (α := α)
  set Mα : ℝ := (heatKernelMoment E α : ℝ)
  have hMα : 0 ≤ Mα := (heatKernelMoment E α).coe_nonneg
  refine ⟨2 * C₂ + 4 * Mα, fun {g M H} hg hgc hM {a} ha b x => ?_⟩
  by_cases hF : CompleteSpace F
  swap
  · rw [heatCauchyPotential_eq_zero_of_not_completeSpace hF,
      heatCauchyPotential_eq_zero_of_not_completeSpace hF, sub_self, norm_zero]
    positivity
  set β : ℝ := (α : ℝ) / 2 with hβ
  have hβ₀ : 0 ≤ β := by positivity
  have hβ₁ : β - 1 ≤ 0 := by
    have : (α : ℝ) ≤ 2 := by exact_mod_cast hα
    linarith
  set u : ℝ → F := fun r => heatCauchyPotential g r x
  -- `set` does not fold the applications `heatCauchyPotential g r x` into `u r`.
  change ‖u b - u a‖ ≤ _
  have hneg : ∀ r ≤ 0, u r = g x := fun r hr => heatCauchyPotential_of_nonpos g hr x
  have hrate : ∀ r, 0 ≤ r → dist (u r) (g x) ≤ H * Mα * r ^ β := fun r hr =>
    (dist_eq_norm _ _).trans_le (norm_heatCauchyPotential_sub_le hg hgc hr x)
  -- Each case bounds the increment by `k H |b - a| P` with a coefficient `k ≤ 2 C₂ + 4 Mα`.
  have hweak : ∀ {k P : ℝ}, 0 ≤ P → k ≤ 2 * C₂ + 4 * Mα →
      ‖u b - u a‖ ≤ k * (H * (|b - a| * P)) →
      ‖u b - u a‖ ≤ (2 * C₂ + 4 * Mα) * H * |b - a| * P := fun hP hk h ↦
    (h.trans (mul_le_mul_of_nonneg_right hk
      (mul_nonneg H.coe_nonneg (mul_nonneg (abs_nonneg _) hP)))).trans_eq (by ring)
  rcases lt_or_gt_of_ne ha with ha | ha
  · rw [abs_of_neg ha]
    refine hweak (k := Mα) (rpow_nonneg (neg_nonneg.2 ha.le) _) (by linarith) ?_
    calc ‖u b - u a‖ = dist (u b) (u a) := (dist_eq_norm _ _).symm
      _ ≤ H * Mα * (|b - a| * (-a) ^ (β - 1)) :=
          dist_le_mul_abs_sub_mul_rpow_of_neg_right hβ₀ hβ₁ (mul_nonneg H.coe_nonneg hMα) ha
            (fun hb ↦ by rw [hneg b hb, hneg a ha.le, dist_self])
            (fun hb ↦ by rw [hneg a ha.le]; exact hrate b hb.le)
      _ = Mα * (H * (|b - a| * (-a) ^ (β - 1))) := by ring
  rw [abs_of_pos ha]
  rcases le_or_gt (a / 2) b with hb | hb
  · -- At positive times the time derivative is the Laplacian, of size `O(H r^(β - 1))`.
    refine hweak (k := 2 * C₂) (rpow_nonneg ha.le _) (by linarith) ?_
    exact (norm_heatCauchyPotential_sub_le_of_half_le hβ₀ (by linarith) (ae_of_all _ hM)
      (fun r hr ↦ hC₂ (ae_of_all _ hM) hg hr x) ha hb).trans_eq (by ring)
  · refine hweak (k := 4 * Mα) (rpow_nonneg ha.le _) (by linarith) ?_
    calc ‖u b - u a‖ = dist (u b) (u a) := (dist_eq_norm _ _).symm
      _ ≤ 2 * 2 * (H * Mα) * (|b - a| * a ^ (β - 1)) :=
          dist_le_mul_abs_sub_mul_rpow_of_le_mul_abs_sub ha
            (by rw [abs_of_neg (by linarith : b - a < 0)]; linarith) ?_ (hrate a ha.le)
      _ = 4 * Mα * (H * (|b - a| * a ^ (β - 1))) := by ring
    -- `u b` is within `H Mα b ^ β ≤ H Mα a ^ β` of `g x`, and equals it if `b ≤ 0`.
    rcases le_or_gt b 0 with hb0 | hb0
    · rw [hneg b hb0, dist_self]
      exact mul_nonneg (mul_nonneg H.coe_nonneg hMα) (rpow_nonneg ha.le β)
    · exact (hrate b hb0.le).trans (mul_le_mul_of_nonneg_left
        (rpow_le_rpow hb0.le (by linarith) hβ₀) (mul_nonneg H.coe_nonneg hMα))

/-! ### The temporal Hölder estimate for data with a Hölder derivative -/

/-- **The temporal Hölder estimate of the Cauchy heat potential of `C^{1,α}` data.** If `g` is
bounded and differentiable with an `α`-Hölder derivative of constant `H`, and `α ≤ 1`, its Cauchy
potential `u` satisfies `‖u(t, x) - u(s, x)‖ ≤ H M_{1+α} |t - s|^((1 + α)/2)`, where
`M_{1+α} = ∫ ‖y‖^(1+α) K_1(y) dy` is `TauCeti.heatKernelMoment`. The linear part of the increment
of `g` integrates to zero against the even kernel `K_1`, which is what gains the exponent
`(1 + α)/2` over the `α/2` of `TauCeti.norm_heatCauchyPotential_sub_heatCauchyPotential_le`. -/
theorem norm_heatCauchyPotential_sub_heatCauchyPotential_le_of_holderWith_fderiv
    {g' : E → E →L[ℝ] F} (hg : ∀ y, HasFDerivAt g (g' y) y) (hg' : HolderWith H α g')
    (hα : α ≤ 1) (hM : ∀ y, ‖g y‖ ≤ M) (t s : ℝ) (x : E) :
    ‖heatCauchyPotential g t x - heatCauchyPotential g s x‖ ≤
      H * heatKernelMoment E (1 + α) * |t - s| ^ ((1 + (α : ℝ)) / 2) := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun y ↦ (hg y).continuousAt
  set a := √t
  set b := √s
  -- The linear part `(b - a) g'(x) y` of `g (x - a y) - g (x - b y)` integrates to zero.
  set L : E →L[ℝ] F := (b - a) • g' x
  have hw := integrable_norm_rpow_mul_heatKernel (E := E) one_pos
    (by positivity : (0 : ℝ) ≤ 1 + α)
  -- The remainder is bounded by the linearization error at `x`, both points lying within
  -- `max a b ‖y‖` of `x`.
  have hpt : ∀ y, ‖g (x - a • y) - g (x - b • y) - L y‖ ≤
      H * |a - b| * max a b ^ (α : ℝ) * ‖y‖ ^ ((1 : ℝ) + α) := by
    intro y
    have hR : ∀ c, 0 ≤ c → c ≤ max a b → ‖(x - c • y) - x‖ ≤ max a b * ‖y‖ := fun c hc hcm ↦ by
      rw [sub_sub_cancel_left, norm_neg, norm_smul, norm_of_nonneg hc]
      gcongr
    have key := norm_sub_sub_le_of_holderOnWith (fun z _ ↦ (hg z).hasFDerivWithinAt)
      (hg'.holderOnWith _) (hR a (sqrt_nonneg _) (le_max_left _ _))
      (hR b (sqrt_nonneg _) (le_max_right _ _))
    rw [sub_sub_sub_cancel_left, ← sub_smul, map_smul, norm_smul, norm_eq_abs,
      abs_sub_comm] at key
    simp only [L, smul_apply]
    refine key.trans_eq ?_
    rw [mul_rpow (by positivity) (norm_nonneg _), rpow_one_add' (norm_nonneg _) (by positivity)]
    ring
  have hint₁ := integrable_heatKernel_one_smul_sub_smul_of_norm_le hgc hM x a
  have hint₂ := integrable_heatKernel_one_smul_sub_smul_of_norm_le hgc hM x b
  have hdiff : heatCauchyPotential g t x - heatCauchyPotential g s x =
      ∫ y, heatKernel 1 y • (g (x - a • y) - g (x - b • y) - L y) := by
    have h12 : Integrable fun y ↦ heatKernel 1 y • g (x - a • y) - heatKernel 1 y • g (x - b • y) :=
      hint₁.sub hint₂
    simp_rw [smul_sub]
    rw [integral_sub h12 (integrable_heatKernel_smul_apply one_pos L), integral_sub hint₁ hint₂,
      integral_heatKernel_smul_apply_eq_zero,
      sub_zero, heatCauchyPotential_def, heatCauchyPotential_def]
  rw [hdiff]
  calc ‖∫ y, heatKernel 1 y • (g (x - a • y) - g (x - b • y) - L y)‖
      ≤ ∫ y, (H * |a - b| * max a b ^ (α : ℝ)) * (‖y‖ ^ ((1 : ℝ) + α) * heatKernel 1 y) := by
        refine norm_integral_le_of_norm_le (hw.const_mul _) (ae_of_all _ fun y ↦ ?_)
        rw [norm_smul, norm_of_nonneg (heatKernel_pos one_pos y).le]
        calc heatKernel 1 y * ‖g (x - a • y) - g (x - b • y) - L y‖
            ≤ heatKernel 1 y * (H * |a - b| * max a b ^ (α : ℝ) * ‖y‖ ^ ((1 : ℝ) + α)) :=
              mul_le_mul_of_nonneg_left (hpt y) (heatKernel_pos one_pos y).le
          _ = _ := by ring
    _ = H * heatKernelMoment E (1 + α) * (|a - b| * max a b ^ (α : ℝ)) := by
        rw [integral_const_mul, coe_heatKernelMoment]
        push_cast
        ring
    _ ≤ H * heatKernelMoment E (1 + α) * |t - s| ^ ((1 + (α : ℝ)) / 2) := by
        gcongr
        exact abs_sqrt_sub_sqrt_mul_max_rpow_le t s α.coe_nonneg (by exact_mod_cast hα)

/-! ### Positive-time bounds for Hölder data

At a positive time `τ` the heat flow of a bounded `β`-Hölder datum is smooth, and its derivatives
of order `m ≥ 1` are `O(τ^((β - m) / 2))`, as for the heat kernel against the weight `‖z‖^β`.
Interpolating the bounds of orders two and three at the parabolic scale `√τ` makes the Hessian
`α`-Hölder with constant `O(τ^((β - 2 - α) / 2))`. -/

section HolderData

open scoped ContDiff

/-- The heat flow of a bounded datum is smooth at every positive time. -/
theorem contDiff_heatCauchyPotential {g : E → F} {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M) {τ : ℝ}
    (hτ : 0 < τ) : ContDiff ℝ ∞ (heatCauchyPotential g τ) := by
  rw [heatCauchyPotential_eq_convolution_fun g hτ]
  exact contDiff_heatKernel_convolution hτ (Filter.Eventually.of_forall hM)

/-- **Derivative bounds for the heat flow of a Hölder datum.** For a bounded `β`-Hölder datum `g`
with constant `H`, every spatial derivative of order `m ≥ 1` of `u(τ) = K_τ ⋆ g` satisfies
`‖D^m u(τ)‖ ≤ C H τ^((β - m) / 2)`, with `C` depending only on `m`, `β` and the dimension. -/
theorem exists_norm_iteratedFDeriv_heatCauchyPotential_le (β : ℝ≥0) {m : ℕ} (hm : m ≠ 0) :
    ∃ C ≥ 0, ∀ {g : E → F} {M : ℝ} {H : ℝ≥0}, (∀ y, ‖g y‖ ≤ M) → HolderWith H β g →
      ∀ {τ : ℝ}, 0 < τ → ∀ x,
        ‖iteratedFDeriv ℝ m (heatCauchyPotential g τ) x‖ ≤ C * H * τ ^ (((β : ℝ) - m) / 2) := by
  obtain ⟨C, hC₀, hC⟩ :=
    exists_integral_norm_iteratedFDeriv_heatKernel_mul_rpow_le (E := E) m β.coe_nonneg
  refine ⟨C, hC₀.le, fun {g M H} hM hH {τ} hτ x => ?_⟩
  rw [heatCauchyPotential_eq_convolution_fun g hτ]
  calc _ ≤ H * ∫ z, ‖iteratedFDeriv ℝ m (heatKernel τ : E → ℝ) z‖ * ‖z‖ ^ (β : ℝ) :=
        norm_iteratedFDeriv_heatKernel_convolution_le_of_holderWith hτ
          (Filter.Eventually.of_forall hM) hH hm x
    _ ≤ H * (C * τ ^ (((β : ℝ) - m) / 2)) := by gcongr; exact hC τ hτ
    _ = _ := by ring

/-- **The Hessian of the heat flow of a Hölder datum is Hölder.** For a bounded `β`-Hölder datum
`g` with constant `H` and `α ≤ 1`, the second derivative of `u(τ) = K_τ ⋆ g` is `α`-Hölder in
space with constant `C H τ^((β - 2 - α) / 2)`, with `C` depending only on `α`, `β` and the
dimension. -/
theorem exists_holderWith_iteratedFDeriv_two_heatCauchyPotential (α β : ℝ≥0) (hα : α ≤ 1) :
    ∃ C ≥ 0, ∀ {g : E → F} {M : ℝ} {H : ℝ≥0}, (∀ y, ‖g y‖ ≤ M) → HolderWith H β g →
      ∀ {τ : ℝ}, 0 < τ → HolderWith (C * H * τ ^ (((β : ℝ) - 2 - α) / 2)).toNNReal α
        (iteratedFDeriv ℝ 2 (heatCauchyPotential g τ)) := by
  obtain ⟨C₂, hC₂, h₂⟩ := exists_norm_iteratedFDeriv_heatCauchyPotential_le (E := E) (F := F) β
    two_ne_zero
  obtain ⟨C₃, hC₃, h₃⟩ := exists_norm_iteratedFDeriv_heatCauchyPotential_le (E := E) (F := F) β
    three_ne_zero
  refine ⟨C₃ + 2 * C₂, by positivity, fun {g M H} hM hH {τ} hτ => ?_⟩
  have hu := contDiff_heatCauchyPotential hM hτ
  set N₀ : ℝ := C₂ * H * τ ^ (((β : ℝ) - 2) / 2)
  set N₁ : ℝ := C₃ * H * τ ^ (((β : ℝ) - 3) / 2)
  -- The Hessian is `N₁`-Lipschitz, since its derivative is the third derivative.
  have hL : LipschitzWith N₁.toNNReal (iteratedFDeriv ℝ 2 (heatCauchyPotential g τ)) :=
    lipschitzWith_of_nnNorm_fderiv_le
      (hu.differentiable_iteratedFDeriv (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top 2)))
      fun x => by
        rw [← NNReal.coe_le_coe, coe_nnNorm, norm_fderiv_iteratedFDeriv]
        exact (h₃ hM hH hτ x).trans (Real.le_coe_toNNReal _)
  -- Interpolate between the Lipschitz bound and the bound `N₀` at the parabolic scale `√τ`.
  have hδ : 0 < (√τ).toNNReal := Real.toNNReal_pos.2 (Real.sqrt_pos.2 hτ)
  have h := (holderWith_one.2 hL).of_le_of_norm_le (D := N₀.toNNReal)
    (fun x => (h₂ hM hH hτ x).trans (Real.le_coe_toNNReal _)) hα hδ
  refine h.mono ?_
  rw [← NNReal.coe_le_coe]
  have hN₀ : 0 ≤ N₀ := by positivity
  have hN₁ : 0 ≤ N₁ := by positivity
  push_cast [NNReal.coe_rpow, Real.coe_toNNReal _ hN₀, Real.coe_toNNReal _ hN₁,
    Real.coe_toNNReal _ (Real.sqrt_nonneg τ)]
  rw [Real.coe_toNNReal _ (by positivity), ← Real.rpow_div_two_eq_sqrt _ hτ.le,
    ← Real.rpow_div_two_eq_sqrt _ hτ.le]
  have e₁ : τ ^ (((β : ℝ) - 3) / 2) * τ ^ ((1 - (α : ℝ)) / 2) = τ ^ (((β : ℝ) - 2 - α) / 2) := by
    rw [← Real.rpow_add hτ]; ring_nf
  have e₂ : τ ^ (((β : ℝ) - 2) / 2) * τ ^ (-(α : ℝ) / 2) = τ ^ (((β : ℝ) - 2 - α) / 2) := by
    rw [← Real.rpow_add hτ]; ring_nf
  refine le_of_eq ?_
  calc N₁ * τ ^ ((1 - (α : ℝ)) / 2) + 2 * N₀ * τ ^ (-(α : ℝ) / 2)
      = C₃ * H * (τ ^ (((β : ℝ) - 3) / 2) * τ ^ ((1 - (α : ℝ)) / 2)) +
          2 * C₂ * H * (τ ^ (((β : ℝ) - 2) / 2) * τ ^ (-(α : ℝ) / 2)) := by ring
    _ = _ := by rw [e₁, e₂]; ring

end HolderData

end TauCeti
