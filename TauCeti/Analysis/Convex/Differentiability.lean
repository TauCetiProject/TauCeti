/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Rademacher
public import TauCeti.Analysis.Convex.EffectiveDomain.Basic
public import TauCeti.Analysis.Convex.Subdifferential.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Convex.ContinuousFDeriv

/-!
# Differentiability of extended-real convex functions

A convex function `f : E → EReal` is one whose real epigraph `{(x, r) | f x ≤ r}` is convex, the
convention of `TauCeti.convex_epigraph_fenchelConjugate`; Legendre–Fenchel conjugates are the
basic examples. This file connects such functions to Mathlib's real-valued convexity and
differentiability theory.

The effective-domain and real-representative convexity bridges are in
`TauCeti.Analysis.Convex.EffectiveDomain.Basic`. In finite dimension, Rademacher's theorem for
convex functions applies: at almost every point of the effective domain, `f` is finite on a
neighbourhood and the real representative
is differentiable (`TauCeti.ae_eventually_ne_top_and_differentiableAt_toReal`). This is the
almost-everywhere differentiability of convex potentials used to turn optimal plans into
transport maps, as in Brenier's theorem.

At such a point the subdifferential of `f` for a pairing `B` reduces to the derivative:
every subgradient `y` satisfies `D f (x) v = B v y` for all `v`
(`TauCeti.hasFDerivAt_apply_eq_of_mem_subdifferential`). This needs neither convexity nor finite
dimension. On a real inner product space, with the inner product as pairing, the subgradient is
then the gradient (`TauCeti.hasGradientAt_toReal_of_mem_subdifferential`): this is how the
gradient of a convex potential becomes a transport map. Conversely, for a convex `f` the
derivative at any point of the effective domain where the real representative is differentiable
is a subgradient (`TauCeti.mem_subdifferential_of_hasFDerivAt`), since a convex function of one
variable lies above its tangent lines; this is how the gradient of a convex potential is shown to
be an optimal transport map. Near such a point every subgradient is close to the gradient
(`TauCeti.tendsto_snd_subdifferentialNhds`, along the filter `TauCeti.subdifferentialNhds` of
`TauCeti.Analysis.Convex.Subdifferential.Basic`): the subdifferential is outer
semicontinuous at points of differentiability, again with no convexity assumption.

## Main statements

* `TauCeti.ae_eventually_ne_top_and_differentiableAt_toReal` — **Rademacher's theorem for
  extended-real convex functions**: at almost every point of the effective domain, `f` is finite
  nearby and differentiable;
* `TauCeti.hasFDerivAt_apply_eq_of_mem_subdifferential` and
  `TauCeti.fderiv_apply_eq_of_mem_subdifferential` — at an interior point of the effective
  domain where `f` is differentiable, every subgradient is the derivative;
* `TauCeti.hasGradientAt_toReal_of_mem_subdifferential` and
  `TauCeti.gradient_toReal_eq_of_mem_subdifferential` — the same statement for the inner product,
  where every subgradient is the gradient;
* `TauCeti.subsingleton_subdifferential_of_differentiableAt` and
  `TauCeti.eq_of_forall_add_inner_le_of_differentiableAt` — at a point of differentiability
  there is at most one subgradient;
* `TauCeti.mem_subdifferential_of_hasFDerivAt` and `TauCeti.gradient_toReal_mem_subdifferential`
  — for a convex function, the derivative, respectively the gradient, at a point of
  differentiability in the effective domain is a subgradient;
* `TauCeti.subdifferential_eq_singleton_of_hasFDerivAt` — for a convex function finite near a
  point of differentiability, and a pairing that separates points, the subdifferential there is the
  singleton of the representative of the derivative;
* `TauCeti.subdifferential_topDualPairing_flip_eq_singleton_of_hasFDerivAt` and
  `TauCeti.subdifferential_eq_singleton_of_hasGradientAt` — the same for the evaluation pairing,
  where it is the singleton of the derivative, and for the inner product, where it is the singleton
  of the gradient;
* `TauCeti.continuousOn_gradient_toReal` — the gradient of a convex function is continuous on the
  set of interior points of the effective domain where the function is differentiable.
* `TauCeti.tendsto_snd_subdifferentialNhds` — near a point where `f` is finite nearby and
  differentiable, the subgradients tend to the gradient.
* `ConvexOn.inner_gradient_sub_le` — a real convex function lies above its tangent plane at
  any point of differentiability.
* `TauCeti.hasGradientAt_toReal_of_continuousAt_subgradient` — a continuous local selection
  of subgradients is the gradient, without a convexity assumption.

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series 28, 1970, §4 (effective
  domains), Theorem 25.1 (subgradients at points of differentiability) and Theorem 25.5
  (almost-everywhere differentiability).
* C. Villani, *Topics in Optimal Transportation*, Graduate Studies in Mathematics 58, 2003,
  §2.1, for the use of these facts in the proof of Brenier's theorem.
-/

public section

namespace TauCeti

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Topology

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal}

/-- **Rademacher's theorem for extended-real convex functions.** Let `f : E → EReal` have convex
real epigraph and never take the value `⊥`, on a finite-dimensional real normed space `E` with an
additive Haar measure `μ`. Then at `μ`-almost every point `x` of the effective domain, `f` is
finite on a neighbourhood of `x` and its real representative `x ↦ (f x).toReal` is
differentiable at `x`. -/
theorem ae_eventually_ne_top_and_differentiableAt_toReal [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ]
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥) :
    ∀ᵐ x ∂μ, f x ≠ ⊤ →
      (∀ᶠ x' in 𝓝 x, f x' ≠ ⊤) ∧ DifferentiableAt ℝ (fun x' => (f x').toReal) x := by
  filter_upwards [(convex_setOf_ne_top hf).ae_mem_interior,
    (convexOn_toReal hf hbot).ae_differentiableAt_of_mem_interior] with x h₁ h₂ hx
  exact ⟨mem_interior_iff_mem_nhds.1 (h₁ hx), h₂ (h₁ hx)⟩

variable {F : Type*} [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {x : E} {y : F}

/-- **Subgradients at a point of differentiability.** If `f : E → EReal` is finite near `x`, its
real representative has derivative `f'` at `x`, and `y` is a subgradient of `f` at `x` for the
pairing `B`, then `f' v = B v y` for every `v`: the subdifferential at `x` consists of
representatives of the derivative. -/
theorem hasFDerivAt_apply_eq_of_mem_subdifferential {f' : E →L[ℝ] ℝ}
    (hy : y ∈ subdifferential B f x) (hdom : ∀ᶠ x' in 𝓝 x, f x' ≠ ⊤)
    (hf : HasFDerivAt (fun x' => (f x').toReal) f' x) (v : E) : f' v = B v y := by
  -- Along the line `t ↦ x + t • v`, the function `t ↦ (f (x + t • v)).toReal - t * B v y`
  -- has a local minimum at `0`, by the subgradient inequality, and derivative `f' v - B v y`.
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r :=
    ⟨_, (EReal.coe_toReal (ne_top_of_mem_subdifferential B hy)
      (ne_bot_of_mem_subdifferential B hy)).symm⟩
  have hderiv : HasDerivAt (fun t : ℝ => (f (x + t • v)).toReal - t * B v y)
      (f' v - B v y) 0 := by
    have := (hf.hasLineDerivAt v).sub
      ((hasDerivAt_id (0 : ℝ)).mul_const (B v y))
    rw [one_mul] at this
    exact this
  have hmin : IsLocalMin (fun t : ℝ => (f (x + t • v)).toReal - t * B v y) 0 := by
    have hcont : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
      exact Continuous.tendsto' (by fun_prop) 0 x (by simp)
    filter_upwards [hcont.eventually hdom] with t ht
    have hle : ((r + t * B v y : ℝ) : EReal) ≤ f (x + t • v) := by
      have := add_le_of_mem_subdifferential B hy (x + t • v)
      have hpair : B (x + t • v - x) y = t * B v y := by simp
      simpa only [hr, hpair, EReal.coe_add, EReal.coe_mul] using this
    have := EReal.toReal_le_toReal hle (EReal.coe_ne_bot _) ht
    simp only [EReal.toReal_coe] at this
    simp only [zero_smul, add_zero, hr, EReal.toReal_coe, zero_mul, sub_zero]
    linarith
  exact sub_eq_zero.1 (hmin.hasDerivAt_eq_zero hderiv)

/-- The `fderiv` form of `TauCeti.hasFDerivAt_apply_eq_of_mem_subdifferential`: at a point where
`f` is finite nearby and differentiable, every subgradient `y` satisfies
`fderiv ℝ (fun x' => (f x').toReal) x v = B v y` for every `v`. -/
theorem fderiv_apply_eq_of_mem_subdifferential (hy : y ∈ subdifferential B f x)
    (hdom : ∀ᶠ x' in 𝓝 x, f x' ≠ ⊤) (hf : DifferentiableAt ℝ (fun x' => (f x').toReal) x)
    (v : E) : fderiv ℝ (fun x' => (f x').toReal) x v = B v y :=
  hasFDerivAt_apply_eq_of_mem_subdifferential B hy hdom hf.hasFDerivAt v

/-- **Derivatives of convex functions are subgradients.** Let `f : E → EReal` have convex real
epigraph and never take the value `⊥`, and let `x` be a point of the effective domain at which the
real representative `x' ↦ (f x').toReal` has derivative `f'`. If `y` represents `f'` for the
pairing `B`, that is `f' v = B v y` for every `v`, then `y` is a subgradient of `f` at `x`. -/
theorem mem_subdifferential_of_hasFDerivAt (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hbot : ∀ x, f x ≠ ⊥) (hx : f x ≠ ⊤) {f' : E →L[ℝ] ℝ}
    (hd : HasFDerivAt (fun x' => (f x').toReal) f' x) (hy : ∀ v, f' v = B v y) :
    y ∈ subdifferential B f x := by
  refine (mem_subdifferential_iff_forall_toReal_add_le B hbot hx).2 fun x' hx' => ?_
  -- On the segment from `x` to `x'`, which lies in the effective domain, the real representative
  -- is a convex function of one variable, with derivative `f' (x' - x)` at `0`.
  have hconv : ConvexOn ℝ (Icc 0 1) fun t : ℝ => (f (AffineMap.lineMap x x' t)).toReal :=
    ((convexOn_toReal hf hbot).comp_affineMap (AffineMap.lineMap x x')).subset
      (fun _ ht => (convex_setOf_ne_top hf).lineMap_mem hx hx' ht) (convex_Icc 0 1)
  have hderiv : HasDerivAt (fun t : ℝ => (f (AffineMap.lineMap x x' t)).toReal)
      (f' (x' - x)) 0 := by
    have hd' : HasFDerivAt (fun x' => (f x').toReal) f' (AffineMap.lineMap x x' (0 : ℝ)) := by
      rwa [AffineMap.lineMap_apply_zero]
    exact hd'.comp_hasDerivAt (0 : ℝ) AffineMap.hasDerivAt_lineMap
  have hslope := hconv.le_slope_of_hasDerivAt (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) zero_lt_one hderiv
  rw [slope_def_field, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, sub_zero,
    div_one, hy] at hslope
  linarith

/-- **The subdifferential at a point of differentiability is a singleton.** Let `f : E → EReal` have
convex real epigraph, never take the value `⊥`, and be finite near `x`, where its real
representative has derivative `f'`. If the pairing `B` separates the points of `F` and `y`
represents `f'`, that is `f' v = B v y` for every `v`, then `y` is the only subgradient of `f` at
`x` for `B`. -/
theorem subdifferential_eq_singleton_of_hasFDerivAt (hB : Function.Injective B.flip)
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥)
    (hdom : ∀ᶠ x' in 𝓝 x, f x' ≠ ⊤) {f' : E →L[ℝ] ℝ}
    (hd : HasFDerivAt (fun x' => (f x').toReal) f' x) (hy : ∀ v, f' v = B v y) :
    subdifferential B f x = {y} :=
  eq_singleton_iff_unique_mem.2
    ⟨mem_subdifferential_of_hasFDerivAt B hf hbot hdom.self_of_nhds hd hy,
      fun _ hu => hB <| LinearMap.ext fun v =>
        (hasFDerivAt_apply_eq_of_mem_subdifferential B hu hdom hd v).symm.trans (hy v)⟩

/-- Let `f : E → EReal` have convex real epigraph, never take the value `⊥`, and be finite near `x`.
If its real representative has derivative `f'` at `x`, then `f'` is the only continuous linear
subgradient of `f` at `x`. -/
theorem subdifferential_topDualPairing_flip_eq_singleton_of_hasFDerivAt
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥)
    (hdom : ∀ᶠ x' in 𝓝 x, f x' ≠ ⊤) {f' : StrongDual ℝ E}
    (hd : HasFDerivAt (fun x' => (f x').toReal) f' x) :
    subdifferential (topDualPairing ℝ E).flip f x = {f'} :=
  subdifferential_eq_singleton_of_hasFDerivAt _
    (by simpa only [LinearMap.flip_flip] using topDualPairing_injective) hf hbot hdom hd
    fun _ => by rw [LinearMap.flip_apply, topDualPairing_apply]

end Normed

section InnerProduct

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → EReal} {x y : E}

/-- **Subgradients at a point of differentiability are gradients.** If `f : E → EReal` is finite
near `x`, its real representative is differentiable at `x`, and `y` is a subgradient of `f` at `x`
for the inner product, then `y` is the gradient of the real representative at `x`. -/
theorem hasGradientAt_toReal_of_mem_subdifferential (hy : y ∈ subdifferential (innerₗ E) f x)
    (hdom : ∀ᶠ x' in 𝓝 x, f x' ≠ ⊤) (hf : DifferentiableAt ℝ (fun x' => (f x').toReal) x) :
    HasGradientAt (fun x' => (f x').toReal) y x := by
  have hderiv : toDual ℝ E y = fderiv ℝ (fun x' => (f x').toReal) x := by
    ext v
    rw [fderiv_apply_eq_of_mem_subdifferential (innerₗ E) hy hdom hf v, toDual_apply_apply,
      innerₗ_apply_apply, real_inner_comm]
  rw [hasGradientAt_iff_hasFDerivAt, hderiv]
  exact hf.hasFDerivAt

/-- The `gradient` form of `TauCeti.hasGradientAt_toReal_of_mem_subdifferential`: at a point where
`f` is finite nearby and differentiable, every subgradient for the inner product is the gradient of
the real representative. -/
theorem gradient_toReal_eq_of_mem_subdifferential (hy : y ∈ subdifferential (innerₗ E) f x)
    (hdom : ∀ᶠ x' in 𝓝 x, f x' ≠ ⊤) (hf : DifferentiableAt ℝ (fun x' => (f x').toReal) x) :
    gradient (fun x' => (f x').toReal) x = y :=
  (hasGradientAt_toReal_of_mem_subdifferential hy hdom hf).gradient

/-- At a point where `f : E → EReal` is finite nearby and its real representative is
differentiable, the subdifferential for the inner product has at most one element. -/
theorem subsingleton_subdifferential_of_differentiableAt (hdom : ∀ᶠ x' in 𝓝 x, f x' ≠ ⊤)
    (hf : DifferentiableAt ℝ (fun x' => (f x').toReal) x) :
    (subdifferential (innerₗ E) f x).Subsingleton := fun _ hy₁ _ hy₂ => by
  rw [← gradient_toReal_eq_of_mem_subdifferential hy₁ hdom hf,
    ← gradient_toReal_eq_of_mem_subdifferential hy₂ hdom hf]

/-- Two subgradients of a real function at a point where it is differentiable coincide. -/
theorem eq_of_forall_add_inner_le_of_differentiableAt {u : E → ℝ} {p q : E}
    (hd : DifferentiableAt ℝ u x) (hp : ∀ y, u x + inner ℝ (y - x) p ≤ u y)
    (hq : ∀ y, u x + inner ℝ (y - x) q ≤ u y) : p = q :=
  subsingleton_subdifferential_of_differentiableAt (f := fun x => (u x : EReal))
    (Eventually.of_forall fun _ => EReal.coe_ne_top _)
    (by simpa only [EReal.toReal_coe] using hd)
    ((mem_subdifferential_coe_iff (innerₗ E) u).2 hp)
    ((mem_subdifferential_coe_iff (innerₗ E) u).2 hq)

/-- **Gradients of convex functions are subgradients.** If `f : E → EReal` has convex real
epigraph, never takes the value `⊥`, and is finite at `x`, where its real representative is
differentiable, then the gradient of the real representative at `x` is a subgradient of `f` at
`x` for the inner product. -/
theorem gradient_toReal_mem_subdifferential (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hbot : ∀ x, f x ≠ ⊥) (hx : f x ≠ ⊤)
    (hd : DifferentiableAt ℝ (fun x' => (f x').toReal) x) :
    gradient (fun x' => (f x').toReal) x ∈ subdifferential (innerₗ E) f x :=
  mem_subdifferential_of_hasFDerivAt (innerₗ E) hf hbot hx hd.hasFDerivAt fun v => by
    rw [← toDual_gradient, toDual_apply_apply, innerₗ_apply_apply, real_inner_comm]

/-- Let `f : E → EReal` have convex real epigraph, never take the value `⊥`, and be finite near `x`.
If its real representative has gradient `y` at `x`, then `y` is the only subgradient of `f` at `x`
for the inner product. -/
theorem subdifferential_eq_singleton_of_hasGradientAt (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hbot : ∀ x, f x ≠ ⊥) (hdom : ∀ᶠ x' in 𝓝 x, f x' ≠ ⊤)
    (hd : HasGradientAt (fun x' => (f x').toReal) y x) :
    subdifferential (innerₗ E) f x = {y} :=
  subdifferential_eq_singleton_of_hasFDerivAt (innerₗ E)
    (fun _ _ h => ext_inner_left ℝ fun v => by
      simpa only [LinearMap.flip_apply, innerₗ_apply_apply] using LinearMap.congr_fun h v)
    hf hbot hdom hd.hasFDerivAt fun v => by
      rw [toDual_apply_apply, innerₗ_apply_apply, real_inner_comm]

/-- **The gradient of a convex function is continuous where it exists.** If `f : E → EReal` has
convex real epigraph and never takes the value `⊥`, then the gradient of its real representative is
continuous on the set of interior points of the effective domain at which the real representative is
differentiable. -/
theorem continuousOn_gradient_toReal (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hbot : ∀ x, f x ≠ ⊥) :
    ContinuousOn (gradient fun x' => (f x').toReal)
      (interior {x | f x ≠ ⊤} ∩ {x | DifferentiableAt ℝ (fun x' => (f x').toReal) x}) :=
  (convexOn_toReal hf hbot).continuousOn_gradient_interior_inter

/-- **Subgradients near a point of differentiability are close to the gradient.** If `f : E → EReal`
is finite near `x` and its real representative has gradient `y` at `x`, then the subgradients of
`f` at points near `x` tend to `y`. No convexity is needed. -/
theorem tendsto_snd_subdifferentialNhds
    (hdom : ∀ᶠ x' in 𝓝 x, f x' ≠ ⊤) (hd : HasGradientAt (fun x' => (f x').toReal) y x) :
    Tendsto Prod.snd (subdifferentialNhds (innerₗ E) f x) (𝓝 y) := by
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε =>
    eventually_subdifferentialNhds.2 ?_
  -- On a ball of radius `r` about `x`, `f` is finite and its real representative is within
  -- `ε / 3 ‖z - x‖` of its first-order expansion. A subgradient `y'` at a point of the ball of
  -- radius `r / 3` is then within `ε` of `y`, by
  -- `TauCeti.apply_sub_apply_le_of_forall_add_le` in the direction `y' - y`.
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hdom.and ((hasGradientAt_iff_isLittleO.1 hd).def (show 0 < ε / 3 by positivity)))
  have hexp : ∀ z ∈ Metric.ball x r,
      |(f z).toReal - (f x).toReal - innerSL ℝ y (z - x)| ≤ ε / 3 * ‖z - x‖ := fun z hz => by
    simpa only [innerSL_apply_apply, Real.norm_eq_abs] using (hball z hz).2
  filter_upwards [Metric.ball_mem_nhds x (show 0 < r / 3 by positivity)] with x' hx' y' hy'
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hsub : ∀ z ∈ Metric.ball x r, (f x').toReal + innerSL ℝ y' (z - x') ≤ (f z).toReal :=
    fun z hz => by
      simpa only [innerSL_apply_apply, innerₗ_apply_apply, real_inner_comm] using
        toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hy' (hball z hz).1
  have h := apply_sub_apply_le_of_forall_add_le hexp hx' hsub (y' - y)
  rw [innerSL_apply_apply, innerSL_apply_apply, ← inner_sub_left,
    real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (y' - y)]

/-- A subgradient selection continuous at `x` is the gradient at `x`. Only local existence
of the selection is needed; the function need not be convex. -/
theorem hasGradientAt_toReal_of_continuousAt_subgradient
    {T : E → E} (hT : ContinuousAt T x)
    (hmem : ∀ᶠ z in 𝓝 x, T z ∈ subdifferential (innerₗ E) f z) :
    HasGradientAt (fun z => (f z).toReal) (T x) x := by
  have hx := hmem.self_of_nhds
  rw [hasGradientAt_iff_hasFDerivAt]
  refine HasFDerivAt.of_isLittleO (Asymptotics.IsLittleO.of_bound fun ε hε => ?_)
  have hclose : ∀ᶠ z in 𝓝 x, ‖T z - T x‖ < ε :=
    (hT.sub continuousAt_const).norm.tendsto.eventually
      (gt_mem_nhds (by simpa using hε))
  filter_upwards [hmem, hclose] with z hz hεz
  have hlo := toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hx
    (ne_top_of_mem_subdifferential _ hz)
  have hhi := toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hz
    (ne_top_of_mem_subdifferential _ hx)
  have hb := norm_inner_le_norm (𝕜 := ℝ) (z - x) (T z - T x)
  have hb' : inner ℝ (z - x) (T z - T x) ≤ ε * ‖z - x‖ := by
    calc
      inner ℝ (z - x) (T z - T x) ≤ ‖inner ℝ (z - x) (T z - T x)‖ := le_abs_self _
      _ ≤ ‖z - x‖ * ‖T z - T x‖ := hb
      _ ≤ ε * ‖z - x‖ := by nlinarith [norm_nonneg (z - x)]
  simp only [innerₗ_apply_apply, inner_sub_left, inner_sub_right] at hlo hhi hb'
  rw [InnerProductSpace.toDual_apply_apply, real_inner_comm (z - x) (T x),
    inner_sub_left, Real.norm_eq_abs]
  exact abs_le.2 ⟨by linarith [norm_nonneg (z - x)], by linarith⟩

end InnerProduct

end TauCeti


open TauCeti in
/-- A convex real-valued function lies above its tangent plane at a point of differentiability. -/
theorem ConvexOn.inner_gradient_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {u : E → ℝ} (hu : ConvexOn ℝ Set.univ u)
    {x : E} (hd : DifferentiableAt ℝ u x) (y : E) :
    inner ℝ (gradient u x) (y - x) ≤ u y - u x := by
  have hepi : Convex ℝ {p : E × ℝ | (u p.1 : EReal) ≤ p.2} := hu.convex_epigraph_coe
  have hd' : DifferentiableAt ℝ (fun z ↦ (u z : EReal).toReal) x := by
    simpa only [EReal.toReal_coe] using hd
  have hgrad := gradient_toReal_mem_subdifferential hepi (fun z ↦ EReal.coe_ne_bot (u z))
    (EReal.coe_ne_top (u x)) hd'
  have hmem : gradient u x ∈ subdifferential (innerₗ E) (fun z ↦ (u z : EReal)) x := by
    simpa only [EReal.toReal_coe] using hgrad
  have hs := (mem_subdifferential_coe_iff (innerₗ E) u).1 hmem y
  simp only [innerₗ_apply_apply] at hs
  rw [real_inner_comm (gradient u x) (y - x)] at hs
  linarith only [hs]
