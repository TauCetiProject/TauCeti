/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Calculus.EulerHomogeneous
import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# First- and second-order conditions for signed strong convexity

A function `f` on a real normed space that is `m`-strongly convex on a set `s`, in Mathlib's sense
`StrongConvexOn s m f`, lies above each of its tangent paraboloids: if `f` has derivative `f'`
within `s` at `x ∈ s`, then for every `y ∈ s`

`f x + f' (y - x) + m / 2 * ‖y - x‖ ^ 2 ≤ f y`.

Only the derivative of `f` at `x` along the direction `y - x` enters, so the inequality is proved
for a line derivative first and the Fréchet version is deduced from it.

For `m = 0` this is the familiar statement that a differentiable convex function lies above its
tangent hyperplanes; it holds on an arbitrary convex set, with no interior or openness assumption
on the base point, and its concave counterpart follows by negation. For a concave function that is
positively homogeneous of degree one, Euler's identity `f' x = f x` moves the tangent hyperplane at
`x` through the origin, which gives the tangent inequality `f y ≤ f' y`. The parameter `m` may be
negative, in which case the paraboloid opens downwards. In an inner product space, with `f'` given
by the gradient, this is the inequality that makes the gradient of a strongly convex potential a
subgradient of its potential energy on the Wasserstein space.

Adding a convex function preserves strong convexity; more generally the signed moduli of a sum
add, a nonnegative multiple scales the modulus, and the pointwise infimum of a family of uniformly
concave functions with a common modulus keeps that modulus, provided the infimum is finite at
every point of the set. With a
nonpositive modulus `-C` these are the closure properties of functions that are semiconcave with
constant `C`. Uniform concavity is preserved by
translation. Restriction to an affine line rescales a signed strong modulus by the squared
direction norm. At a point where the derivative is differentiable,
strong concavity and convexity bound the diagonal second derivative, so that a convex function has
nonnegative second derivative in every direction; differentiability of the original function is
needed only in a neighbourhood, not continuity of its second derivative. Conversely, a function
that is twice differentiable on an open convex set and whose second derivative satisfies these
bounds is strongly concave or convex there, by the one-dimensional second-derivative test along
each segment.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture

## Main results

* `StrongConvexOn.add_add_le_of_hasLineDerivWithinAt`: the first-order condition for strong
  convexity, for a line derivative.
* `StrongConvexOn.add_add_le_of_hasFDerivWithinAt`: the first-order condition for strong convexity,
  for a Fréchet derivative.
* `StrongConvexOn.le_sub_apply_of_hasFDerivWithinAt`: for derivatives within the domain at two
  points, the difference of derivatives evaluated on their displacement is at least
  `m * ‖x - y‖ ^ 2`.
* `StrongConvexOn.le_inner_gradient_sub_of_differentiableAt`: at two differentiable points of the
  domain, the inner product of the gradient difference with their displacement is at least
  `m * ‖x - y‖ ^ 2`.
* `StrongConvexOn.add_convexOn`: a strongly convex function plus a convex function is strongly
  convex with the same modulus.
* `StrongConcaveOn.add`, `StrongConcaveOn.smul`: the moduli of a sum add, and a nonnegative
  multiple scales the modulus.
* `UniformConcaveOn.ciInf`: a pointwise infimum of uniformly concave functions with a common
  modulus, finite at every point of the set, is uniformly concave with that modulus.
* `TauCeti.strongConcaveOn_iff_fderiv_fderiv_self_le`: a function twice differentiable on an open
  convex set is `m`-strongly concave exactly when `D²f(x)(v, v) ≤ -m * ‖v‖ ^ 2` everywhere.
* `ConvexOn.add_le_of_hasFDerivWithinAt`: a convex function lies above its tangent hyperplanes.
* `ConcaveOn.le_add_of_hasFDerivWithinAt`: a concave function lies below its tangent hyperplanes.
* `ConcaveOn.le_apply_of_hasFDerivAt_of_homogeneous`: for a concave function that is positively
  homogeneous of degree one along a ray, the tangent hyperplane at a point of that ray passes
  through the origin, so `f y ≤ f' y`.
-/

public section

open Filter Set
open scoped Gradient InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {m d : ℝ} {f : E → ℝ}
  {f' : E →L[ℝ] ℝ} {x y : E}

/-- Signed strong concavity is uniform concavity with the quadratic modulus. -/
theorem TauCeti.strongConcaveOn_iff_uniformConcaveOn :
    StrongConcaveOn s m f ↔ UniformConcaveOn s (fun r ↦ m / 2 * r ^ 2) f := Iff.rfl

/-- Negation turns signed strong convexity into signed strong concavity. -/
nonrec theorem StrongConvexOn.neg (hf : StrongConvexOn s m f) : StrongConcaveOn s m (-f) :=
  hf.neg

/-- Negation turns signed strong concavity into signed strong convexity. -/
nonrec theorem StrongConcaveOn.neg (hf : StrongConcaveOn s m f) : StrongConvexOn s m (-f) :=
  hf.neg

/-- A strongly convex function plus a convex function is strongly convex with the same
modulus. -/
theorem StrongConvexOn.add_convexOn {g : E → ℝ} (hf : StrongConvexOn s m f)
    (hg : ConvexOn ℝ s g) : StrongConvexOn s m (f + g) := by
  -- `StrongConvexOn` is uniform convexity with a quadratic modulus, and a convex function is
  -- uniformly convex with modulus zero.
  have h := UniformConvexOn.add hf hg.uniformConvexOn_zero
  rwa [add_zero] at h

/-- A convex function plus a strongly convex function is strongly convex with the same
modulus. -/
theorem ConvexOn.add_strongConvexOn {g : E → ℝ} (hf : ConvexOn ℝ s f)
    (hg : StrongConvexOn s m g) : StrongConvexOn s m (f + g) :=
  add_comm g f ▸ hg.add_convexOn hf

/-- Signed strong concavity is additive: the moduli of the summands add. -/
theorem StrongConcaveOn.add {n : ℝ} {g : E → ℝ} (hf : StrongConcaveOn s m f)
    (hg : StrongConcaveOn s n g) : StrongConcaveOn s (m + n) (f + g) :=
  (UniformConcaveOn.add hf hg).mono fun r ↦ le_of_eq <| by simp only [Pi.add_apply]; ring

/-- Signed strong convexity is additive: the moduli of the summands add. -/
theorem StrongConvexOn.add {n : ℝ} {g : E → ℝ} (hf : StrongConvexOn s m f)
    (hg : StrongConvexOn s n g) : StrongConvexOn s (m + n) (f + g) :=
  (UniformConvexOn.add hf hg).mono fun r ↦ le_of_eq <| by simp only [Pi.add_apply]; ring

/-- Multiplying a signed strongly concave function by a nonnegative constant multiplies its
modulus by that constant. -/
theorem StrongConcaveOn.smul {c : ℝ} (hc : 0 ≤ c) (hf : StrongConcaveOn s m f) :
    StrongConcaveOn s (c * m) (c • f) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := mul_le_mul_of_nonneg_left (hf.2 hx hy ha hb hab) hc
  simp only [Pi.smul_apply, smul_eq_mul] at h ⊢
  linarith

/-- Multiplying a signed strongly convex function by a nonnegative constant multiplies its
modulus by that constant. -/
theorem StrongConvexOn.smul {c : ℝ} (hc : 0 ≤ c) (hf : StrongConvexOn s m f) :
    StrongConvexOn s (c * m) (c • f) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := mul_le_mul_of_nonneg_left (hf.2 hx hy ha hb hab) hc
  simp only [Pi.smul_apply, smul_eq_mul] at h ⊢
  linarith

/-- The pointwise infimum of a nonempty family of uniformly concave functions with a common
modulus is uniformly concave with that modulus, provided the infimum is finite at every point
of `s`. -/
theorem UniformConcaveOn.ciInf {ι : Sort*} [Nonempty ι] {φ : ℝ → ℝ} {f : ι → E → ℝ}
    (hf : ∀ i, UniformConcaveOn s φ (f i)) (hbdd : ∀ x ∈ s, BddBelow (range fun i ↦ f i x)) :
    UniformConcaveOn s φ fun x ↦ ⨅ i, f i x := by
  refine ⟨(hf (Classical.arbitrary ι)).1, fun x hx y hy a b ha hb hab ↦ le_ciInf fun i ↦ ?_⟩
  have h := (hf i).2 hx hy ha hb hab
  have hx' := mul_le_mul_of_nonneg_left (ciInf_le (hbdd x hx) i) ha
  have hy' := mul_le_mul_of_nonneg_left (ciInf_le (hbdd y hy) i) hb
  simp only [smul_eq_mul] at h ⊢
  linarith

/-- The pointwise supremum of a nonempty family of uniformly convex functions with a common
modulus is uniformly convex with that modulus, provided the supremum is finite at every point
of `s`. -/
theorem UniformConvexOn.ciSup {ι : Sort*} [Nonempty ι] {φ : ℝ → ℝ} {f : ι → E → ℝ}
    (hf : ∀ i, UniformConvexOn s φ (f i)) (hbdd : ∀ x ∈ s, BddAbove (range fun i ↦ f i x)) :
    UniformConvexOn s φ fun x ↦ ⨆ i, f i x := by
  refine ⟨(hf (Classical.arbitrary ι)).1, fun x hx y hy a b ha hb hab ↦ ciSup_le fun i ↦ ?_⟩
  have h := (hf i).2 hx hy ha hb hab
  have hx' := mul_le_mul_of_nonneg_left (le_ciSup (hbdd x hx) i) ha
  have hy' := mul_le_mul_of_nonneg_left (le_ciSup (hbdd y hy) i) hb
  simp only [smul_eq_mul] at h ⊢
  linarith

/-- **The first-order condition for strong convexity**, for a line derivative. If `f` is
`m`-strongly convex on `s` and has line derivative `d` within `s` at a point `x ∈ s` in the
direction `y - x` of a point `y ∈ s`, then `f x + d + m / 2 * ‖y - x‖ ^ 2 ≤ f y`. -/
theorem StrongConvexOn.add_add_le_of_hasLineDerivWithinAt (hf : StrongConvexOn s m f) (hx : x ∈ s)
    (hy : y ∈ s) (hd : HasLineDerivWithinAt ℝ f d s x (y - x)) :
    f x + d + m / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  -- Restrict `f` to the line through `x` and `y`; the segment between them lies in `s`.
  set g : ℝ → ℝ := fun t ↦ f (x + t • (y - x))
  have hg : HasDerivWithinAt g d (Ioi 0) 0 :=
    HasDerivWithinAt.mono_of_mem_nhdsWithin hd <| mem_of_superset (Ioo_mem_nhdsGT zero_lt_one)
      fun _ ht ↦ hf.1.add_smul_sub_mem hx hy (Ioo_subset_Icc_self ht)
  have hgs : Tendsto (slope g 0) (𝓝[>] 0) (𝓝 d) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hg
  -- On `(0, 1)`, strong convexity bounds the slopes of `g` at `0`.
  have hslope : ∀ t ∈ Ioo (0 : ℝ) 1, slope g 0 t ≤
      f y - f x - (1 - t) * (m / 2 * ‖y - x‖ ^ 2) := by
    intro t ht
    have hconv := hf.2 hx hy (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hxy : (1 - t) • x + t • y = x + t • (y - x) := by module
    simp only [hxy, smul_eq_mul, norm_sub_rev x y] at hconv
    simp only [slope_def_field, g, sub_zero, zero_smul, add_zero]
    rw [div_le_iff₀ ht.1]
    nlinarith
  have hlim : Tendsto (fun t : ℝ ↦ f y - f x - (1 - t) * (m / 2 * ‖y - x‖ ^ 2)) (𝓝[>] 0)
      (𝓝 (f y - f x - (1 - 0) * (m / 2 * ‖y - x‖ ^ 2))) :=
    (by fun_prop : Continuous _).continuousWithinAt
  have := le_of_tendsto_of_tendsto hgs hlim (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hslope)
  linarith

/-- **The first-order condition for strong convexity.** If `f` is `m`-strongly convex on `s` and
has derivative `f'` within `s` at a point `x ∈ s`, then `f` lies above its tangent paraboloid at `x`
on `s`: `f x + f' (y - x) + m / 2 * ‖y - x‖ ^ 2 ≤ f y` for every `y ∈ s`. -/
theorem StrongConvexOn.add_add_le_of_hasFDerivWithinAt (hf : StrongConvexOn s m f) (hx : x ∈ s)
    (hy : y ∈ s) (hd : HasFDerivWithinAt f f' s x) :
    f x + f' (y - x) + m / 2 * ‖y - x‖ ^ 2 ≤ f y :=
  hf.add_add_le_of_hasLineDerivWithinAt hx hy (hd.hasLineDerivWithinAt _)

/-- Applying the difference of two derivatives of a strongly convex function to
`x - y` bounds `m * ‖x - y‖ ^ 2` from below. Both derivatives may be taken within `s`. -/
theorem StrongConvexOn.le_sub_apply_of_hasFDerivWithinAt {g' : E →L[ℝ] ℝ}
    (hf : StrongConvexOn s m f) (hx : x ∈ s) (hy : y ∈ s)
    (hdx : HasFDerivWithinAt f f' s x) (hdy : HasFDerivWithinAt f g' s y) :
    m * ‖x - y‖ ^ 2 ≤ (f' - g') (x - y) := by
  have hxy : f x + f' (y - x) + m / 2 * ‖y - x‖ ^ 2 ≤ f y :=
    hf.add_add_le_of_hasFDerivWithinAt hx hy hdx
  have hyx : f y + g' (x - y) + m / 2 * ‖x - y‖ ^ 2 ≤ f x :=
    hf.add_add_le_of_hasFDerivWithinAt hy hx hdy
  rw [← neg_sub x y, map_neg, norm_neg] at hxy
  simp only [sub_apply]
  linarith only [hxy, hyx]

/-- At two differentiable points in the domain, the inner product of the gradient difference with
their displacement is at least `m * ‖x - y‖ ^ 2`. -/
theorem StrongConvexOn.le_inner_gradient_sub_of_differentiableAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {s : Set H} {f : H → ℝ} {x y : H}
    (hf : StrongConvexOn s m f) (hx : x ∈ s) (hy : y ∈ s)
    (hdx : DifferentiableAt ℝ f x) (hdy : DifferentiableAt ℝ f y) :
    m * ‖x - y‖ ^ 2 ≤ ⟪∇ f x - ∇ f y, x - y⟫_ℝ := by
  have h : m * ‖x - y‖ ^ 2 ≤ (fderiv ℝ f x - fderiv ℝ f y) (x - y) :=
    hf.le_sub_apply_of_hasFDerivWithinAt hx hy hdx.hasFDerivAt.hasFDerivWithinAt
      hdy.hasFDerivAt.hasFDerivWithinAt
  rw [← InnerProductSpace.toDual_apply_apply]
  simpa only [map_sub, toDual_gradient] using h

/-- The squared dual norm of a derivative within the domain bounds the value gap
of a strongly convex function to any comparison point in the domain. -/
theorem StrongConvexOn.mul_sub_le_norm_sq_of_hasFDerivWithinAt (hf : StrongConvexOn s m f)
    (hm : 0 ≤ m) (hx : x ∈ s) (hy : y ∈ s) (hd : HasFDerivWithinAt f f' s x) :
    2 * m * (f x - f y) ≤ ‖f'‖ ^ 2 := by
  have ht := hf.add_add_le_of_hasFDerivWithinAt hx hy hd
  have hb : -(‖f'‖ * ‖y - x‖) ≤ f' (y - x) :=
    (neg_le_neg (f'.le_opNorm _)).trans (neg_abs_le _)
  nlinarith [mul_nonneg hm (sub_nonneg.mpr ht), mul_nonneg hm (sub_nonneg.mpr hb),
    sq_nonneg (‖f'‖ - m * ‖y - x‖)]

/-- **Tangent support for convex functions.** If `f` is convex on `s` and has derivative `f'`
within `s` at a point `x ∈ s`, then `f` lies above its tangent hyperplane at `x` on `s`:
`f x + f' (y - x) ≤ f y` for every `y ∈ s`. -/
theorem ConvexOn.add_le_of_hasFDerivWithinAt (hf : ConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    (hd : HasFDerivWithinAt f f' s x) : f x + f' (y - x) ≤ f y := by
  simpa using (strongConvexOn_zero.2 hf).add_add_le_of_hasFDerivWithinAt hx hy hd

/-- **Tangent support for concave functions.** If `f` is concave on `s` and has derivative `f'`
within `s` at a point `x ∈ s`, then `f` lies below its tangent hyperplane at `x` on `s`:
`f y ≤ f x + f' (y - x)` for every `y ∈ s`. -/
theorem ConcaveOn.le_add_of_hasFDerivWithinAt (hf : ConcaveOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    (hd : HasFDerivWithinAt f f' s x) : f y ≤ f x + f' (y - x) := by
  have h := hf.neg.add_le_of_hasFDerivWithinAt hx hy hd.neg
  simp only [Pi.neg_apply, neg_apply] at h
  linarith

/-- **The tangent inequality for positively homogeneous concave functions.** Let `f` be concave on
`s` and differentiable at `x ∈ s` with derivative `f'`, and suppose that `f (t • x) = t * f x` for
`t` near `1`. Then the tangent hyperplane at `x` passes through the origin, and `f y ≤ f' y` for
every `y ∈ s`. -/
theorem ConcaveOn.le_apply_of_hasFDerivAt_of_homogeneous (hf : ConcaveOn ℝ s f) (hx : x ∈ s)
    (hy : y ∈ s) (hd : HasFDerivAt f f' x) (hhom : ∀ᶠ t in 𝓝 (1 : ℝ), f (t • x) = t * f x) :
    f y ≤ f' y := by
  have hsupp := hf.le_add_of_hasFDerivWithinAt hx hy hd.hasFDerivWithinAt
  rw [map_sub, hd.apply_self_eq_of_eventually_homogeneous hhom] at hsupp
  linarith

/-- Uniform concavity depends only on the values of the function on its domain. -/
theorem UniformConcaveOn.congr {f g : E → ℝ} {ψ : ℝ → ℝ} {s : Set E}
    (hf : UniformConcaveOn s ψ f) (hfg : EqOn f g s) : UniformConcaveOn s ψ g := by
  refine ⟨hf.1, ?_⟩
  intro x hx y hy a b ha hb hab
  simpa only [hfg hx, hfg hy, hfg (hf.1 hx hy ha hb hab)] using hf.2 hx hy ha hb hab

/-- Restricting to a convex subset preserves the uniform concavity modulus. -/
theorem UniformConcaveOn.subset {f : E → ℝ} {ψ : ℝ → ℝ} {s T : Set E}
    (hf : UniformConcaveOn T ψ f) (hst : s ⊆ T) (hs : Convex ℝ s) :
    UniformConcaveOn s ψ f :=
  ⟨hs, fun _ hx _ hy _ _ ha hb hab ↦ hf.2 (hst hx) (hst hy) ha hb hab⟩

/-- Signed strong concavity depends only on values on the domain. -/
nonrec theorem StrongConcaveOn.congr {g : E → ℝ} (hf : StrongConcaveOn s m f)
    (hfg : EqOn f g s) : StrongConcaveOn s m g :=
  hf.congr hfg

/-- Restriction to a convex subset preserves signed strong concavity. -/
nonrec theorem StrongConcaveOn.subset {T : Set E} (hf : StrongConcaveOn T m f)
    (hst : s ⊆ T) (hs : Convex ℝ s) : StrongConcaveOn s m f :=
  hf.subset hst hs

/-- Translating arguments preserves a uniform concavity modulus on any convex subset
whose translated points belong to the original domain. -/
theorem UniformConcaveOn.comp_sub {f : E → ℝ} {ψ : ℝ → ℝ} {s T : Set E}
    (hf : UniformConcaveOn T ψ f) (hs : Convex ℝ s) (t : E)
    (hsub : ∀ x ∈ s, x - t ∈ T) : UniformConcaveOn s ψ (fun x ↦ f (x - t)) := by
  refine ⟨hs, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := hf.2 (hsub x hx) (hsub y hy) ha hb hab
  have ht : a • (x - t) + b • (y - t) = (a • x + b • y) - t := by
    have hb : b = 1 - a := by linarith
    rw [hb]
    module
  simpa only [ht, sub_sub_sub_cancel_right] using h

/-- Restriction to an affine line rescales the signed strong concavity modulus by `‖v‖²`. -/
theorem StrongConcaveOn.comp_add_smul {f : E → ℝ} {U : Set E} {m : ℝ}
    (hconc : StrongConcaveOn U m f) (x v : E) :
    StrongConcaveOn ((fun t : ℝ ↦ x + t • v) ⁻¹' U) (m * ‖v‖ ^ 2)
      (fun t : ℝ ↦ f (x + t • v)) := by
  rw [TauCeti.strongConcaveOn_iff_uniformConcaveOn] at hconc ⊢
  have hA (s t a b : ℝ) (hab : a + b = 1) :
      a • (x + s • v) + b • (x + t • v) = x + (a * s + b * t) • v := by
    have hb : b = 1 - a := by linarith
    rw [hb]
    module
  refine ⟨?_, ?_⟩
  · intro s hs t ht a b ha hb hab
    simpa only [mem_preimage, smul_eq_mul, ← hA s t a b hab] using
      hconc.1 hs ht ha hb hab
  · intro s hs t ht a b ha hb hab
    have h := hconc.2 hs ht ha hb hab
    have hd : x + s • v - (x + t • v) = (s - t) • v := by module
    simp only [hA s t a b hab, hd, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, smul_eq_mul] at h
    simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
    convert h using 1; ring

/-- Restriction to an affine line rescales the signed strong convexity modulus by `‖v‖²`. -/
theorem StrongConvexOn.comp_add_smul {f : E → ℝ} {U : Set E} {m : ℝ}
    (hconv : StrongConvexOn U m f) (x v : E) :
    StrongConvexOn ((fun t : ℝ ↦ x + t • v) ⁻¹' U) (m * ‖v‖ ^ 2)
      (fun t : ℝ ↦ f (x + t • v)) := by
  simpa only [Pi.neg_def, neg_neg] using
    (StrongConcaveOn.comp_add_smul hconv.neg x v).neg

/-- Signed strong concavity bounds the second derivative at an interior point where the
first derivative is differentiable; the original function need only be differentiable nearby. -/
theorem StrongConcaveOn.fderiv_fderiv_self_le {f : E → ℝ} {U : Set E} {m : ℝ}
    (hconc : StrongConcaveOn U m f) {x : E} (hx : U ∈ 𝓝 x)
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hf' : DifferentiableAt ℝ (fderiv ℝ f) x) (v : E) :
    fderiv ℝ (fderiv ℝ f) x v v ≤ -m * ‖v‖ ^ 2 := by
  let A : ℝ → E := fun t ↦ x + t • v
  let q : ℝ → ℝ := fun t ↦ f (A t) + (m * ‖v‖ ^ 2) / 2 * t ^ 2
  have htend : Tendsto A (𝓝 0) (𝓝 x) :=
    Continuous.tendsto' (by fun_prop) 0 x (by simp [A])
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), A t ∈ U ∧ DifferentiableAt ℝ f (A t) :=
    (htend.eventually_mem hx).and (htend.eventually hf)
  obtain ⟨r, hr, hrsub⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  have hq : ConcaveOn ℝ (Metric.ball (0 : ℝ) r) q := by
    have hc := strongConcaveOn_iff_convex.mp (hconc.comp_add_smul x v)
    simpa only [q, A, Real.norm_eq_abs, sq_abs] using
      hc.subset (fun t ht ↦ mem_preimage.2 (hrsub t ht).1) (convex_ball _ _)
  have hd (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) r) : DifferentiableAt ℝ q t :=
    ((hrsub t ht).2.comp t (by fun_prop : DifferentiableAt ℝ A t)).add (by fun_prop)
  have hn : deriv (deriv q) 0 ≤ 0 := by
    rw [← derivWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hr)]
    exact (hq.antitoneOn_deriv hd).derivWithin_nonpos
  rw [TauCeti.deriv_deriv_quadratic_add_line hf hf' v (m * ‖v‖ ^ 2)] at hn
  linarith

/-- Signed strong convexity bounds the second derivative at an interior point where the
first derivative is differentiable; the original function need only be differentiable nearby. -/
theorem StrongConvexOn.le_fderiv_fderiv_self {f : E → ℝ} {U : Set E} {m : ℝ}
    (hconv : StrongConvexOn U m f) {x : E} (hx : U ∈ 𝓝 x)
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hf' : DifferentiableAt ℝ (fderiv ℝ f) x) (v : E) :
    m * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) x v v := by
  have hneg : DifferentiableAt ℝ (fderiv ℝ (-f)) x := by
    have heq : fderiv ℝ (-f) = -(fderiv ℝ f) := funext fun _ ↦ fderiv_neg
    rw [heq]
    exact hf'.neg
  have h := StrongConcaveOn.fderiv_fderiv_self_le hconv.neg hx
    (hf.mono fun _ hy ↦ hy.neg) hneg v
  rw [TauCeti.fderiv_fderiv_neg] at h
  simpa only [neg_apply, neg_mul, neg_le_neg_iff] using h

/-- A convex function has nonnegative second derivative in every direction at an interior point
where the function is differentiable nearby. If its first derivative is not differentiable at the
point, the second derivative is zero by definition. -/
theorem ConvexOn.fderiv_fderiv_self_nonneg {f : E → ℝ} {U : Set E} (hconv : ConvexOn ℝ U f)
    {x : E} (hx : U ∈ 𝓝 x) (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (v : E) :
    0 ≤ fderiv ℝ (fderiv ℝ f) x v v := by
  by_cases hf' : DifferentiableAt ℝ (fderiv ℝ f) x
  · simpa using (strongConvexOn_zero.2 hconv).le_fderiv_fderiv_self hx hf hf' v
  · simp [fderiv_zero_of_not_differentiableAt hf']

/-- **The second-order condition for signed strong concavity.** A function that is twice
differentiable on an open convex set is `m`-strongly concave there exactly when its second
derivative satisfies `D²f(x)(v, v) ≤ -m * ‖v‖ ^ 2` at every point `x` of the
set and in every direction `v`. -/
theorem TauCeti.strongConcaveOn_iff_fderiv_fderiv_self_le {f : E → ℝ} {U : Set E} {m : ℝ}
    (hU : IsOpen U) (hconv : Convex ℝ U) (hf : DifferentiableOn ℝ f U)
    (hf' : DifferentiableOn ℝ (fderiv ℝ f) U) :
    StrongConcaveOn U m f ↔ ∀ x ∈ U, ∀ v, fderiv ℝ (fderiv ℝ f) x v v ≤ -m * ‖v‖ ^ 2 := by
  have hfx (x : E) (hx : x ∈ U) : DifferentiableAt ℝ f x :=
    hf.differentiableAt (hU.mem_nhds hx)
  have hd (x : E) (hx : x ∈ U) : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z :=
    (hU.eventually_mem hx).mono hfx
  have hd' (x : E) (hx : x ∈ U) : DifferentiableAt ℝ (fderiv ℝ f) x :=
    hf'.differentiableAt (hU.mem_nhds hx)
  refine ⟨fun h x hx v ↦ h.fderiv_fderiv_self_le (hU.mem_nhds hx) (hd x hx) (hd' x hx) v,
    fun h ↦ ⟨hconv, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
  -- Along the line `t ↦ x + t • (y - x)`, the function `f` plus `m * ‖y - x‖ ^ 2 / 2 * t ^ 2`
  -- has nonpositive second derivative, hence is concave; compare its values at `0`, `1`, `b`.
  set v := y - x
  set c := m * ‖v‖ ^ 2
  let A : ℝ → E := fun t ↦ x + t • v
  let D : Set ℝ := A ⁻¹' U
  let g : ℝ → ℝ := fun t ↦ f (A t) + c / 2 * t ^ 2
  have hA : A = AffineMap.lineMap x y :=
    funext fun t ↦ by rw [AffineMap.lineMap_apply_module', add_comm]
  have hDc : Convex ℝ D := by
    simpa only [D, hA] using hconv.affine_preimage (AffineMap.lineMap x y)
  have hg' (t : ℝ) (ht : t ∈ D) :
      HasDerivAt g (deriv (fun s : ℝ ↦ f (x + s • v)) t + c * t) t := by
    have hl : DifferentiableAt ℝ (fun s : ℝ ↦ f (x + s • v)) t :=
      (hfx _ ht).comp t (by fun_prop)
    convert hl.hasDerivAt.add ((hasDerivAt_pow 2 t).const_mul (c / 2)) using 1
    ring
  have hg'' (t : ℝ) (ht : t ∈ D) :
      HasDerivAt (fun t ↦ deriv (fun s : ℝ ↦ f (x + s • v)) t + c * t)
        (fderiv ℝ (fderiv ℝ f) (A t) v v + c) t := by
    have := ((hd' _ ht).hasDerivAt_deriv_comp_add_smul (hd _ ht)).add
      ((hasDerivAt_id t).const_mul c)
    convert this using 1
    · ext s; simp
    · simp [A]
  have hgc : ConcaveOn ℝ D g := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos hDc
      (fun t ht ↦ (hg' t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg' t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ (hg'' t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
    have := h (A t) (interior_subset ht : t ∈ D) v
    linarith
  have h0 : (0 : ℝ) ∈ D := by simpa [D, A] using hx
  have h1 : (1 : ℝ) ∈ D := by simpa [D, A, v] using hy
  have key := hgc.2 h0 h1 ha hb hab
  simp only [g, A, v, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero, zero_smul, one_smul,
    add_sub_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, one_pow] at key
  have hAb : x + b • (y - x) = a • x + b • y := by rw [show a = 1 - b by linarith]; module
  rw [hAb] at key
  rw [norm_sub_rev, smul_eq_mul, smul_eq_mul]
  linear_combination key + (m * ‖y - x‖ ^ 2 * b / 2) * hab

/-- **The second-order condition for signed strong convexity.** A function that is twice
differentiable on an open convex set is `m`-strongly convex there exactly when its second
derivative satisfies `m * ‖v‖ ^ 2 ≤ D²f(x)(v, v)` at every point `x` of the
set and in every direction `v`. -/
theorem TauCeti.strongConvexOn_iff_le_fderiv_fderiv_self {f : E → ℝ} {U : Set E}
    {m : ℝ} (hU : IsOpen U) (hconv : Convex ℝ U) (hf : DifferentiableOn ℝ f U)
    (hf' : DifferentiableOn ℝ (fderiv ℝ f) U) :
    StrongConvexOn U m f ↔ ∀ x ∈ U, ∀ v, m * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) x v v := by
  have hn : fderiv ℝ (-f) = -fderiv ℝ f := funext fun _ ↦ fderiv_neg
  have h := TauCeti.strongConcaveOn_iff_fderiv_fderiv_self_le (f := -f) (m := m) hU hconv hf.neg
    (hn ▸ hf'.neg)
  simp only [TauCeti.fderiv_fderiv_neg, neg_apply, neg_mul, neg_le_neg_iff] at h
  rw [← h]
  exact ⟨StrongConvexOn.neg, fun h' ↦ by simpa only [neg_neg] using h'.neg⟩
