/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Derivatives in inner product spaces

## Complex derivatives of inner products

The inner product `⟪x, y⟫` of a complex inner product space is conjugate-linear in `x`, so the
inner product `⟪f w, g w⟫` of two holomorphic families is not holomorphic in general. It is
holomorphic when the first family is *antiholomorphic*, that is of the form `w ↦ f (conj w)` with
`f` holomorphic: the two conjugations cancel. This is the form in which inner products of analytic
families of vectors enter Stein's interpolation argument and the three-lines theorem.

## The radial map onto a ball

Mathlib's `OpenPartialHomeomorph.univUnitBall`, `x ↦ x / √(1 + ‖x‖²)`, maps a real inner product
space diffeomorphically onto its open unit ball, and `OpenPartialHomeomorph.univBall c r`,
`x ↦ c + r x / √(1 + ‖x‖²)`, is its rescaling onto the ball of radius `r` about `c`. Mathlib
proves that both are smooth; this file computes their derivatives. The first is
`v ↦ s v - s³ ⟪x, v⟫ x`, where `s = 1 / √(1 + ‖x‖²)`: a multiple `s` of the identity on the
orthogonal complement of `x`, multiplying `x` itself by `s³`. The second is `r` times the first.

## The derivatives of the squared norm

On a real inner product space the squared norm `x ↦ ‖x‖²` has derivative `v ↦ 2 ⟪x, v⟫`. Its kernel
is the orthogonal complement of the line through `x`, and it is a split surjection when `x ≠ 0`; the
level sets of the squared norm are the spheres centred at `0`. The second derivative is constant,
`2 • innerSL ℝ`, twice the inner product. For a subspace `K` with orthogonal projection `P`, the
squared norm `x ↦ ‖P x‖²` of the projection has derivative `v ↦ 2 ⟪P x, v⟫` and gradient `2 P x`.
For a symmetric `A`, the quadratic form `x ↦ ⟪A x, x⟫` has gradient `2 A x`.

## Scaled squared norms

On an inner product space over `ℝ` or `ℂ`, the functions `y ↦ (c / 2) ‖y‖²` are smooth, jointly in
`y` and a smooth coefficient `c`. They are the quadratic Hamiltonians of symplectic geometry.

## Phases of Fourier integrals under a change of variables

A change of variables `f` in a Fourier integral produces the phases `y ↦ ⟪f y, ζ⟫ - ⟪y, ξ⟫`. Their
derivative in a direction `v` is `⟪v, (Df(x))† ζ - ξ⟫`, and their derivatives of order at least one
are bounded by `‖ζ‖` times those of `f`, plus `‖ξ‖`.

## Differentiating a pulled-back metric

If a map `ψ` pulls a field of operators `G₂` back to `G₁`, in the sense that
`⟪G₁ y u, v⟫ = ⟪G₂ (ψ y) (Dψ(y) u), Dψ(y) v⟫` near `x`, then differentiating this identity expresses
`⟪DG₁(x) a b, c⟫` through `DG₂(ψ x)`, `Dψ(x)` and the second derivative `D²ψ(x)`. This is the
identity from which the second derivative of an isometry between two metrics is recovered.

## Main results

* `TauCeti.fderiv_inner_const_left`: the derivative of `y ↦ ⟪v, y⟫` is the constant map
  `innerSL 𝕜 v`.
* `DifferentiableAt.hasDerivAt_norm_sq_smul`: the squared norm derivative along a real ray.
* `TauCeti.iteratedDeriv_inner_const_left`: the iterated derivatives of `t ↦ ⟪v, u t⟫` are
  `⟪v, u⁽ʲ⁾(t)⟫`.
* `TauCeti.norm_fderiv_norm_sq`: the derivative of the squared norm at `x` has norm `2 ‖x‖`.
* `TauCeti.preimage_norm_sq_singleton`: the level set of the squared norm through `x` is the
  sphere of radius `‖x‖` centred at `0`.
* `TauCeti.ker_fderiv_norm_sq`: the kernel of the derivative of the squared norm at `x` is the
  orthogonal complement of the line through `x`.
* `TauCeti.hasRightInverse_fderiv_norm_sq`: at `x ≠ 0`, the derivative of the squared norm has a
  continuous linear right inverse.
* `TauCeti.not_bddAbove_range_norm_fderiv_norm_sq`: on a nontrivial space, the derivative of the
  squared norm is unbounded.
* `TauCeti.fderiv_fderiv_norm_sq`, `TauCeti.fderiv_fderiv_norm_sq_apply`: the second derivative
  of the squared norm is `2 • innerSL ℝ`, so it sends `(u, v)` to `2 ⟪u, v⟫`.
* `TauCeti.abs_fderiv_fderiv_norm_sq_apply_le`: hence `|D²(‖·‖²)(y)(u, v)| ≤ 2 ‖u‖ ‖v‖`.
* `Submodule.hasFDerivAt_norm_sq_starProjection`, `Submodule.hasGradientAt_norm_sq_starProjection`:
  the derivative `v ↦ 2 ⟪P x, v⟫` and the gradient `2 P x` of `x ↦ ‖P x‖²`.
* `ContinuousLinearMap.hasFDerivAt_norm_sq_div_two`: for a continuous linear map `ι` into a real
  inner product space, `‖ι ·‖ ^ 2 / 2` has derivative `⟪ι u, ι ·⟫` at `u`.
* `LinearMap.IsSymmetric.hasGradientAt_inner_apply_self`: the gradient `2 A x` of `x ↦ ⟪A x, x⟫`
  for a symmetric `A`.
* `LinearMap.IsSymmetric.hasGradientAt_inner_apply_self_div_two`,
  `LinearMap.IsSymmetric.gradient_inner_apply_self_div_two`: the gradient `A x` of
  `x ↦ ⟪A x, x⟫ / 2` for a symmetric `A`.
* `TauCeti.hasFDerivAt_one_sub_norm_sq`: the derivative of `1 - ‖·‖²` at `x` is
  `v ↦ -2 ⟪x, v⟫`.
* `TauCeti.hasFDerivAt_div_two_mul_norm_sq`: the derivative of `c / 2 * ‖·‖²` at `x` is
  `c • ⟪x, ·⟫`.
* `TauCeti.fderiv_fderiv_one_sub_norm_sq_apply`: the second derivative of `1 - ‖·‖²` sends
  `(u, v)` to `-2 ⟪u, v⟫`.
* `TauCeti.hasFDerivAt_inner_snd_div_fst`: the derivative of the similarity variable
  `(t, x) ↦ ⟪ν, x⟫ / t` is `(τ, y) ↦ (⟪ν, y⟫ - (⟪ν, x⟫ / t) τ) / t`.
* `TauCeti.contDiff_div_two_mul_norm_sq`, `TauCeti.contDiff_uncurry_div_two_mul_norm_sq`: the
  scaled squared norms `(c / 2) ‖y‖²` are smooth, jointly in `y` and a smooth coefficient `c`.
* `TauCeti.contDiff_uncurry_mul_norm_sq`: the time-constant Hamiltonian `(t, y) ↦ a ‖y‖²` is
  jointly smooth.
* `TauCeti.fderiv_inner_sub_inner_apply`: the derivative of `y ↦ ⟪f y, ζ⟫ - ⟪y, ξ⟫` in the
  direction `v` is `⟪v, (Df(x))† ζ - ξ⟫`.
* `TauCeti.norm_iteratedFDeriv_succ_inner_sub_inner_le`: the bound on the derivatives of order at
  least one of `y ↦ ⟪f y, ζ⟫ - ⟪y, ξ⟫`.
* `HasDerivAt.inner_comp_conj`: if `f` has derivative `f'` at `conj z` and `g` has derivative `g'`
  at `z`, then `w ↦ ⟪f (conj w), g w⟫` has derivative `⟪f', g z⟫ + ⟪f (conj z), g'⟫` at `z`.
* `OpenPartialHomeomorph.hasFDerivAt_univUnitBall`: the derivative of the radial map onto the
  unit ball.
* `OpenPartialHomeomorph.hasFDerivAt_univBall`: the derivative of the radial map onto a ball of
  radius `r > 0`.
* `OpenPartialHomeomorph.fderiv_univBall_zero`: at the centre of its source, that derivative is
  `r • id`.
* `TauCeti.inner_fderiv_apply_eq_of_pullback`: the derivative of the pullback identity
  `⟪G₁ y u, v⟫ = ⟪G₂ (ψ y) (Dψ(y) u), Dψ(y) v⟫`.
-/

public section

open scoped InnerProductSpace ComplexConjugate RealInnerProductSpace InnerProduct

/-- The derivative of the squared norm of a scalar-valued function along a real ray. -/
theorem DifferentiableAt.hasDerivAt_norm_sq_smul {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    {f : E → 𝕜} {v : E} {t : ℝ} (hf : DifferentiableAt 𝕜 f (t • v)) :
    HasDerivAt (fun s : ℝ ↦ ‖f (s • v)‖ ^ 2)
      (2 * RCLike.re (conj (f (t • v)) * fderiv 𝕜 f (t • v) v)) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ f (s • v)) (fderiv 𝕜 f (t • v) v) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s • v) v t := by
      simpa using (hasDerivAt_id t).smul_const v
    simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars'] using
      (hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h1
  convert hd.norm_sq using 2
  rw [real_inner_eq_re_inner 𝕜, RCLike.inner_apply, mul_comm]

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

/-- The inner product of an antiholomorphic and a holomorphic family is holomorphic: if `f` has
complex derivative `f'` at `conj z` and `g` has complex derivative `g'` at `z`, then
`w ↦ ⟪f (conj w), g w⟫` has complex derivative `⟪f', g z⟫ + ⟪f (conj z), g'⟫` at `z`. -/
theorem HasDerivAt.inner_comp_conj {f g : ℂ → X} {f' g' : X} {z : ℂ}
    (hf : HasDerivAt f f' (conj z)) (hg : HasDerivAt g g' z) :
    HasDerivAt (fun w ↦ ⟪f (conj w), g w⟫_ℂ) (⟪f', g z⟫_ℂ + ⟪f (conj z), g'⟫_ℂ) z := by
  -- Over `ℝ`, `w ↦ f (conj w)` is differentiable with derivative `h ↦ conj h • f'`.
  have hf₁ : HasFDerivAt f ((ContinuousLinearMap.toSpanSingleton ℂ f').restrictScalars ℝ)
      (Complex.conjCLE z) := by
    simpa using hf.hasFDerivAt.restrictScalars ℝ
  have hD := (hf₁.comp z Complex.conjCLE.hasFDerivAt).inner ℂ (hg.hasFDerivAt.restrictScalars ℝ)
  refine hasDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_of_restrictScalars ℝ hD ?_)
  ext1 h
  simp [fderivInnerCLM_apply, inner_smul_left, inner_smul_right, mul_add, add_comm]

/-- The derivative of the continuous linear functional `y ↦ ⟪v, y⟫` is the constant map
`innerSL 𝕜 v`. -/
@[simp]
theorem TauCeti.fderiv_inner_const_left {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] (v : F) :
    fderiv 𝕜 (fun y : F ↦ ⟪v, y⟫_𝕜) = fun _ ↦ innerSL 𝕜 v := by
  rw [← coe_innerSL_apply]
  exact funext fun _ ↦ (innerSL 𝕜 v).fderiv

/-- The iterated derivatives of a coordinate `⟪v, u⟫` of a curve `u` that is `C^n` at `t` are
the coordinates of its iterated derivatives at `t`, up to order `n`. -/
theorem TauCeti.iteratedDeriv_inner_const_left {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] {n : WithTop ℕ∞} {u : 𝕜 → F} {t : 𝕜} (hu : ContDiffAt 𝕜 n u t)
    (v : F) {j : ℕ} (hj : j ≤ n) :
    iteratedDeriv j (fun s ↦ ⟪v, u s⟫_𝕜) t = ⟪v, iteratedDeriv j u t⟫_𝕜 := by
  simpa only [Function.comp_def, innerSL_apply_apply] using
    (innerSL 𝕜 v).iteratedDeriv_comp_left hu hj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The derivative of the squared norm at `x` has norm `2 ‖x‖`. -/
theorem TauCeti.norm_fderiv_norm_sq (x : E) : ‖fderiv ℝ (fun y : E ↦ ‖y‖ ^ 2) x‖ = 2 * ‖x‖ := by
  rw [fderiv_norm_sq_apply, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, innerSL_apply_norm]
  norm_num

/-- The level set of `y ↦ ‖y‖²` through `x` is the sphere of radius `‖x‖` centred at `0`. -/
theorem TauCeti.preimage_norm_sq_singleton {V : Type*} [SeminormedAddGroup V] (x : V) :
    (fun y : V ↦ ‖y‖ ^ 2) ⁻¹' {‖x‖ ^ 2} = Metric.sphere 0 ‖x‖ := by
  ext y
  rw [Set.mem_preimage, Set.mem_singleton_iff, mem_sphere_zero_iff_norm,
    pow_left_inj₀ (norm_nonneg y) (norm_nonneg x) two_ne_zero]

/-- The kernel of the derivative of `y ↦ ‖y‖²` at `x` is the orthogonal complement of the line
through `x`. -/
theorem TauCeti.ker_fderiv_norm_sq (x : E) :
    (fderiv ℝ (fun y : E ↦ ‖y‖ ^ 2) x).ker = (ℝ ∙ x)ᗮ := by
  ext v
  simp [fderiv_norm_sq_apply, Submodule.mem_orthogonal_singleton_iff_inner_right]

/-- At `x ≠ 0`, the derivative of `y ↦ ‖y‖²` has a continuous linear right inverse. -/
theorem TauCeti.hasRightInverse_fderiv_norm_sq {x : E} (hx : x ≠ 0) :
    (fderiv ℝ (fun y : E ↦ ‖y‖ ^ 2) x).HasRightInverse := by
  refine .of_surjective_of_finiteDimensional fun c ↦ ⟨(c / (2 * ‖x‖ ^ 2)) • x, ?_⟩
  have : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  simp only [fderiv_norm_sq_apply, map_smul, smul_apply, innerSL_apply_apply,
    real_inner_self_eq_norm_sq, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp

/-- On a nontrivial real inner product space, the derivative `2 ⟪x, ·⟫` of the squared norm is
unbounded: its norm `2 ‖x‖` takes every nonnegative value. -/
theorem TauCeti.not_bddAbove_range_norm_fderiv_norm_sq [Nontrivial E] :
    ¬BddAbove (Set.range fun x : E ↦ ‖fderiv ℝ (fun y : E ↦ ‖y‖ ^ 2) x‖) := by
  rintro ⟨G, hG⟩
  obtain ⟨x, hx⟩ := exists_norm_eq E (by positivity : (0 : ℝ) ≤ |G| + 1)
  have h := hG (Set.mem_range_self x)
  rw [TauCeti.norm_fderiv_norm_sq, hx] at h
  linarith [le_abs_self G, abs_nonneg G]

/-- The second derivative of the squared norm is twice the inner product:
`D²(‖·‖²)(y) = 2 • innerSL ℝ` at every point `y`. -/
theorem TauCeti.fderiv_fderiv_norm_sq (y : E) :
    fderiv ℝ (fderiv ℝ fun z : E ↦ ‖z‖ ^ 2) y = 2 • innerSL ℝ := by
  rw [fderiv_norm_sq]
  exact (2 • innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).fderiv

/-- The second derivative of the squared norm is twice the inner product, evaluated:
`D²(‖·‖²)(y)(u, v) = 2 ⟪u, v⟫`. -/
theorem TauCeti.fderiv_fderiv_norm_sq_apply (y u v : E) :
    fderiv ℝ (fderiv ℝ (fun z : E ↦ ‖z‖ ^ 2)) y u v = 2 * inner ℝ u v := by
  rw [TauCeti.fderiv_fderiv_norm_sq]
  simp only [two_smul, add_apply]
  rw [innerSL_apply_apply]
  ring

/-- The second derivative of the squared norm is bounded by twice the product of the norms:
`|D²(‖·‖²)(y)(u, v)| ≤ 2 ‖u‖ ‖v‖`. -/
theorem TauCeti.abs_fderiv_fderiv_norm_sq_apply_le (y u v : E) :
    |fderiv ℝ (fderiv ℝ (fun z : E ↦ ‖z‖ ^ 2)) y u v| ≤ 2 * (‖u‖ * ‖v‖) := by
  rw [TauCeti.fderiv_fderiv_norm_sq_apply, abs_mul, abs_two]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u v) zero_le_two

/-- The derivative of `x ↦ 1 - ‖x‖²` is `v ↦ -2 ⟪x, v⟫`. -/
theorem TauCeti.hasFDerivAt_one_sub_norm_sq (x : E) :
    HasFDerivAt (fun y : E ↦ 1 - ‖y‖ ^ 2) (-(2 • innerSL ℝ x)) x :=
  (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub 1

/-- The derivative of the scaled squared norm `y ↦ c / 2 * ‖y‖ ^ 2` at `x` is `c • ⟪x, ·⟫`. -/
theorem TauCeti.hasFDerivAt_div_two_mul_norm_sq (c : ℝ) (x : E) :
    HasFDerivAt (fun y : E ↦ c / 2 * ‖y‖ ^ 2) (c • innerSL ℝ x) x := by
  convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (c / 2) using 1
  ext
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

/-- The second derivative of `1 - ‖·‖²` is minus twice the inner product, evaluated:
`D²(1 - ‖·‖²)(y)(u, v) = -2 ⟪u, v⟫`. -/
theorem TauCeti.fderiv_fderiv_one_sub_norm_sq_apply (y u v : E) :
    fderiv ℝ (fderiv ℝ fun z : E ↦ 1 - ‖z‖ ^ 2) y u v = -(2 * ⟪u, v⟫) := by
  have hf : fderiv ℝ (fun z : E ↦ 1 - ‖z‖ ^ 2) = -fderiv ℝ (fun z : E ↦ ‖z‖ ^ 2) :=
    funext fun _ ↦ fderiv_const_sub 1
  rw [hf, fderiv_neg, neg_apply, neg_apply, TauCeti.fderiv_fderiv_norm_sq_apply]

/-- The similarity variable `(t, x) ↦ ⟪ν, x⟫ / t` of a self-similar field has derivative
`(τ, y) ↦ (⟪ν, y⟫ - (⟪ν, x⟫ / t) τ) / t` at every point with `t ≠ 0`. -/
theorem TauCeti.hasFDerivAt_inner_snd_div_fst (ν : E) {q : ℝ × E} (ht : q.1 ≠ 0) :
    HasFDerivAt (fun r : ℝ × E ↦ ⟪ν, r.2⟫ / r.1)
      (q.1⁻¹ • ((innerSL ℝ ν).comp (ContinuousLinearMap.snd ℝ ℝ E) -
        (⟪ν, q.2⟫ / q.1) • ContinuousLinearMap.fst ℝ ℝ E)) q := by
  have h := ((innerSL ℝ ν).hasFDerivAt.comp q hasFDerivAt_snd).mul
    ((hasDerivAt_inv ht).comp_hasFDerivAt q hasFDerivAt_fst)
  refine (h.congr_of_eventuallyEq (.of_forall fun r ↦ by simp [div_eq_mul_inv])).congr_fderiv
    (ContinuousLinearMap.ext fun y ↦ ?_)
  simp only [Function.comp_apply, innerSL_apply_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
    sub_apply, smul_eq_mul]
  field_simp
  ring

/-- The squared norm of the orthogonal projection onto `K` has derivative `v ↦ 2 ⟪P x, v⟫`. -/
theorem Submodule.hasFDerivAt_norm_sq_starProjection (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] (x : E) :
    HasFDerivAt (fun y : E ↦ ‖K.starProjection y‖ ^ (2 : ℕ))
      ((2 : ℝ) • innerSL ℝ (K.starProjection x)) x := by
  convert (K.starProjection.hasFDerivAt (x := x)).norm_sq using 1
  ext v
  simp [K.inner_starProjection_left_eq_right, K.starProjection_starProjection_apply, two_mul]

/-- The squared norm of the orthogonal projection onto `K` has gradient `2 P x`. -/
theorem Submodule.hasGradientAt_norm_sq_starProjection [CompleteSpace E] (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] (x : E) :
    HasGradientAt (fun y : E ↦ ‖K.starProjection y‖ ^ (2 : ℕ)) ((2 : ℝ) • K.starProjection x)
      x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert K.hasFDerivAt_norm_sq_starProjection x using 1
  ext v
  simp

/-- For a continuous linear map `ι` into a real inner product space, `‖ι ·‖ ^ 2 / 2` has derivative
`⟪ι u, ι ·⟫` at `u`. -/
theorem ContinuousLinearMap.hasFDerivAt_norm_sq_div_two {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (ι : X →L[ℝ] E) (u : X) :
    HasFDerivAt (fun v ↦ ‖ι v‖ ^ 2 / 2) ((innerSL ℝ).bilinearComp ι ι u) u := by
  convert (ι.hasFDerivAt (x := u)).norm_sq.mul_const (2⁻¹ : ℝ) using 1
  · ext v
    simp [div_eq_mul_inv]
  · ext v
    simp

/-- For a symmetric `A`, the quadratic form `x ↦ ⟪A x, x⟫` has gradient `2 A x`. -/
theorem LinearMap.IsSymmetric.hasGradientAt_inner_apply_self [CompleteSpace E] {A : E →L[ℝ] E}
    (hA : (A : E →ₗ[ℝ] E).IsSymmetric) (x : E) :
    HasGradientAt (fun y : E ↦ ⟪A y, y⟫) ((2 : ℝ) • A x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert (hA.hasStrictFDerivAt_reApplyInnerSelf x).hasFDerivAt using 1
  · ext y
    simp [ContinuousLinearMap.reApplyInnerSelf_apply]
  · ext v
    simp [two_smul]

/-- For a symmetric `A`, the halved quadratic form `x ↦ ⟪A x, x⟫ / 2` has gradient `A x`. -/
theorem LinearMap.IsSymmetric.hasGradientAt_inner_apply_self_div_two [CompleteSpace E]
    {A : E →L[ℝ] E} (hA : (A : E →ₗ[ℝ] E).IsSymmetric) (x : E) :
    HasGradientAt (fun y : E ↦ ⟪A y, y⟫ / 2) (A x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert (hA.hasGradientAt_inner_apply_self x).hasFDerivAt.mul_const (2⁻¹ : ℝ) using 1
  · simp only [div_eq_mul_inv]
  · rw [map_smul, inv_smul_smul₀ two_ne_zero]

/-- For a symmetric `A`, the gradient of the halved quadratic form `x ↦ ⟪A x, x⟫ / 2` at `x` is
`A x`. -/
theorem LinearMap.IsSymmetric.gradient_inner_apply_self_div_two [CompleteSpace E]
    {A : E →L[ℝ] E} (hA : (A : E →ₗ[ℝ] E).IsSymmetric) (x : E) :
    gradient (fun y : E ↦ ⟪A y, y⟫ / 2) x = A x :=
  (hA.hasGradientAt_inner_apply_self_div_two x).gradient

section UnitBall

/-- **The derivative of the radial map onto the unit ball.** Mathlib's
`OpenPartialHomeomorph.univUnitBall`, `x ↦ (√(1 + ‖x‖²))⁻¹ • x`, has derivative
`v ↦ s • v - (s³ ⟪x, v⟫) • x` at `x`, where `s = (√(1 + ‖x‖²))⁻¹`. -/
theorem OpenPartialHomeomorph.hasFDerivAt_univUnitBall (x : E) :
    HasFDerivAt (univUnitBall : E → E)
      ((√(1 + ‖x‖ ^ 2))⁻¹ • ContinuousLinearMap.id ℝ E -
        (√(1 + ‖x‖ ^ 2))⁻¹ ^ 3 • (innerSL ℝ x).smulRight x) x := by
  have hpos : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have h₁ : HasFDerivAt (fun y : E ↦ 1 + ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1
  have h₂ : HasFDerivAt (fun y : E ↦ √(1 + ‖y‖ ^ 2)) _ x := h₁.sqrt hpos.ne'
  have h₃ := HasFDerivAt.smul
    ((hasFDerivAt_inv (Real.sqrt_ne_zero'.2 hpos)).comp x h₂) (hasFDerivAt_id x)
  convert h₃ using 1
  · funext y
    exact univUnitBall_apply y
  · ext v
    have hs : √(1 + ‖x‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    simp only [sub_apply, smul_apply, add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      Function.comp_apply, id, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      nsmul_eq_mul]
    match_scalars <;> field_simp

/-- **The derivative of the radial map onto a ball.** For `r > 0`, Mathlib's
`OpenPartialHomeomorph.univBall c r`, `x ↦ c + r x / √(1 + ‖x‖²)`, has derivative
`v ↦ (r / √(1 + ‖x‖²)) • v - (r / √(1 + ‖x‖²)³ * ⟪x, v⟫) • x` at `x`. -/
theorem OpenPartialHomeomorph.hasFDerivAt_univBall {r : ℝ} (hr : 0 < r) (c x : E) :
    HasFDerivAt (univBall c r)
      ((r / √(1 + ‖x‖ ^ 2)) • ContinuousLinearMap.id ℝ E -
        (r / √(1 + ‖x‖ ^ 2) ^ 3) • (innerSL ℝ x).smulRight x) x := by
  convert ((hasFDerivAt_univUnitBall x).const_smul r).add_const c using 1
  · funext y
    rw [univBall_apply hr, vadd_eq_add, Pi.smul_apply, univUnitBall_apply, smul_smul,
      div_eq_mul_inv]
  · rw [smul_sub, smul_smul, smul_smul, div_eq_mul_inv, div_eq_mul_inv, inv_pow]

/-- At the centre `0` of its source, the radial map `OpenPartialHomeomorph.univBall c r` onto a
ball of radius `r > 0` has derivative `r • id`. -/
theorem OpenPartialHomeomorph.fderiv_univBall_zero {r : ℝ} (hr : 0 < r) (c : E) :
    fderiv ℝ (univBall c r) 0 = r • ContinuousLinearMap.id ℝ E := by
  simpa using (hasFDerivAt_univBall hr c 0).fderiv

end UnitBall

section NormSq

namespace TauCeti

variable (𝕜 : Type*) {G X : Type*} [RCLike 𝕜] [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
  [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞}

include 𝕜

/-- The scaled squared norm `y ↦ (c / 2) ‖y‖²` on an inner product space is smooth. -/
theorem contDiff_div_two_mul_norm_sq (c : ℝ) : ContDiff ℝ n fun y : G ↦ c / 2 * ‖y‖ ^ 2 :=
  contDiff_const.mul (contDiff_norm_sq 𝕜)

/-- For a `Cⁿ` coefficient `c`, the scaled squared norms `(x, y) ↦ (c(x) / 2) ‖y‖²` are jointly
`Cⁿ`. -/
theorem contDiff_uncurry_div_two_mul_norm_sq {c : X → ℝ} (hc : ContDiff ℝ n c) :
    ContDiff ℝ n (Function.uncurry fun x (y : G) ↦ c x / 2 * ‖y‖ ^ 2) :=
  ((hc.comp contDiff_fst).div_const 2).mul ((contDiff_norm_sq 𝕜).comp contDiff_snd)

/-- The time-constant quadratic Hamiltonian `(t, y) ↦ a ‖y‖²` on an inner product space over
`𝕜 = ℝ` or `ℂ` is jointly smooth of every order. -/
theorem contDiff_uncurry_mul_norm_sq (a : ℝ) :
    ContDiff ℝ n (Function.uncurry fun (_ : ℝ) (y : G) ↦ a * ‖y‖ ^ 2) :=
  contDiff_const.mul ((contDiff_norm_sq 𝕜).comp contDiff_snd)

end TauCeti

end NormSq

section Phase

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The derivatives of order at least one of the phase `y ↦ ⟪f y, ζ⟫ - ⟪y, ξ⟫` are bounded by
`‖ζ‖` times those of `f`, plus `‖ξ‖`. -/
theorem norm_iteratedFDeriv_succ_inner_sub_inner_le {f : E → F} {x : E} {k : ℕ}
    (hf : ContDiffAt ℝ (k + 1 : ℕ) f x) (ξ : E) (ζ : F) :
    ‖iteratedFDeriv ℝ (k + 1) (fun y ↦ ⟪f y, ζ⟫ - ⟪y, ξ⟫) x‖ ≤
      ‖ζ‖ * ‖iteratedFDeriv ℝ (k + 1) f x‖ + ‖ξ‖ := by
  have hζ : (fun y ↦ ⟪f y, ζ⟫) = innerSL ℝ ζ ∘ f := by
    ext y
    simp [real_inner_comm]
  have hξ : (fun y : E ↦ ⟪y, ξ⟫) = innerSL ℝ ξ := by
    ext y
    simp [real_inner_comm]
  rw [fun_iteratedFDeriv_sub_apply (hf.inner ℝ contDiffAt_const)
    (contDiffAt_fun_id.inner ℝ contDiffAt_const), hζ, hξ]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [← innerSL_apply_norm ℝ ζ]
    exact (innerSL ℝ ζ).norm_iteratedFDeriv_comp_left hf le_rfl
  · rw [← innerSL_apply_norm ℝ ξ]
    exact (innerSL ℝ ξ).norm_iteratedFDeriv_le_norm k.succ_pos x

/-- The derivative of the phase `y ↦ ⟪f y, ζ⟫ - ⟪y, ξ⟫` at `x` in the direction `v` is
`⟪v, (Df(x))† ζ - ξ⟫`. -/
theorem fderiv_inner_sub_inner_apply [CompleteSpace E] [CompleteSpace F] {f : E → F} {x : E}
    (hf : DifferentiableAt ℝ f x) (ξ : E) (ζ : F) (v : E) :
    fderiv ℝ (fun y ↦ ⟪f y, ζ⟫ - ⟪y, ξ⟫) x v = ⟪v, ((fderiv ℝ f x)†) ζ - ξ⟫ := by
  rw [fderiv_fun_sub (hf.inner ℝ (differentiableAt_const ζ))
      (differentiableAt_fun_id.inner ℝ (differentiableAt_const ξ)),
    sub_apply, fderiv_inner_apply ℝ hf (differentiableAt_const ζ),
    fderiv_inner_apply ℝ differentiableAt_fun_id (differentiableAt_const ξ)]
  simp [inner_sub_right, ContinuousLinearMap.adjoint_inner_right]

end TauCeti

end Phase

section Pullback

namespace TauCeti

open Filter Topology

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Differentiating the pullback identity.** If `⟪G₁ y u, v⟫ = ⟪G₂ (ψ y) (Dψ(y) u), Dψ(y) v⟫`
for all `y` near `x`, then
`⟪DG₁(x) a b, c⟫ = ⟪DG₂(ψ x)(Dψ a)(Dψ b), Dψ c⟫ + ⟪G₂(ψ x)(D²ψ(a, b)), Dψ c⟫
  + ⟪G₂(ψ x)(Dψ b), D²ψ(a, c)⟫`. -/
theorem inner_fderiv_apply_eq_of_pullback {G₁ : E → E →L[ℝ] E} {G₂ : F → F →L[ℝ] F} {ψ : E → F}
    {x : E} (hG₁ : DifferentiableAt ℝ G₁ x) (hG₂ : DifferentiableAt ℝ G₂ (ψ x))
    (hψ : DifferentiableAt ℝ ψ x) (hDψ : DifferentiableAt ℝ (fderiv ℝ ψ) x)
    (h : ∀ᶠ y in 𝓝 x, ∀ u v, ⟪G₁ y u, v⟫ = ⟪G₂ (ψ y) (fderiv ℝ ψ y u), fderiv ℝ ψ y v⟫)
    (a b c : E) :
    ⟪fderiv ℝ G₁ x a b, c⟫ =
      ⟪fderiv ℝ G₂ (ψ x) (fderiv ℝ ψ x a) (fderiv ℝ ψ x b), fderiv ℝ ψ x c⟫ +
        ⟪G₂ (ψ x) (fderiv ℝ (fderiv ℝ ψ) x a b), fderiv ℝ ψ x c⟫ +
        ⟪G₂ (ψ x) (fderiv ℝ ψ x b), fderiv ℝ (fderiv ℝ ψ) x a c⟫ := by
  replace hDψ := hDψ.hasFDerivAt
  have hG₂ψ := hG₂.hasFDerivAt.comp x hψ.hasFDerivAt
  -- The two sides of the pullback identity, evaluated at `b` and `c`, have the same derivative.
  have hleft := (hG₁.hasFDerivAt.clm_apply (hasFDerivAt_const b x)).inner ℝ (hasFDerivAt_const c x)
  have hright := (hG₂ψ.clm_apply (hDψ.clm_apply (hasFDerivAt_const b x))).inner ℝ
    (hDψ.clm_apply (hasFDerivAt_const c x))
  have heq := hleft.unique (hright.congr_of_eventuallyEq
    (h.mono fun y hy ↦ by simpa only [Function.comp_apply] using hy b c))
  have := congrArg (fun T ↦ T a) heq
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.flip_apply, zero_apply,
    fderivInnerCLM_apply, inner_zero_right, Function.comp_apply, add_apply] at this
  rw [this, inner_add_left]
  ring

end TauCeti

end Pullback
