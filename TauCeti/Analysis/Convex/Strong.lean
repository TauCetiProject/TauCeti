/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Calculus.EulerHomogeneous
import TauCeti.Analysis.Convex.Function.Uniform
import TauCeti.Analysis.Normed.Module.Dual.Basic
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

Conversely, on a convex set a function lying above a paraboloid of curvature `m` that touches it at
each point is `m`-strongly convex. For a function differentiable within the set, this holds exactly
when the derivative is `m`-strongly monotone; for `m = 0`, a differentiable function is convex
exactly when its derivative, or its gradient in a Hilbert space, is monotone.

Adding a convex function preserves strong convexity; more generally the signed moduli of a sum add,
and a nonnegative multiple scales the modulus. Adding a constant or translating the argument
preserves a uniform concavity modulus, as does taking a nonempty pointwise infimum bounded below at
each point; dually a nonempty pointwise supremum bounded above preserves a uniform convexity
modulus. With a nonpositive modulus `-C`, the infimum, sum and multiple statements give the closure
properties of functions semiconcave with constant `C`, and the supremum statement those of functions
semiconvex with constant `C`. Rescaling `f` to `x ↦ c f (a • (x - y))` with `c ≥ 0` changes a
uniform modulus `ψ` to `r ↦ c ψ (|a| r)` on the preimage of the domain; in particular
`x ↦ t L (t⁻¹ • (x - y))` has modulus `r ↦ t ψ (t⁻¹ r)` for `t ≥ 0`, and
`x ↦ t² f (t⁻¹ • (x - y))` with `t ≠ 0` keeps a strong concavity or convexity modulus. On the
whole space, a Lipschitz function cannot have a positive modulus at any distance between two
points. Restriction to an affine line rescales a signed strong modulus by the squared direction
norm. At a point where the derivative is differentiable, strong concavity and convexity bound the
diagonal second derivative, so that a convex function has nonnegative second derivative in every
direction; differentiability of the original function is needed only in a neighbourhood, not
continuity of its second derivative.
Conversely, a function on a convex set whose derivative within the set has a derivative within the
set satisfying these bounds is strongly concave or convex there, by the one-dimensional
second-derivative test along each segment; the set need not be open. In particular, a function that
is twice differentiable on an open convex set is strongly concave or convex there exactly when its
second derivative satisfies these bounds.

## References

* J. M. Borwein and J. D. Vanderwerff, *Convex Functions: Constructions, Characterizations and
  Counterexamples*, Cambridge University Press, 2010, Theorem 2.2.6 (monotone gradients).
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture

## Main results

* `Convex.uniformConcaveOn_const_zero`, `Convex.strongConcaveOn_const_zero`: the zero function
  admits any modulus nonpositive at distances in the set, in particular any nonpositive strong
  concavity parameter.
* `Convex.strongConvexOn_div_two_mul_norm_sq`: on a convex subset of a real inner product space,
  `x ↦ m / 2 * ‖x‖ ^ 2` is `m`-strongly convex.
* `TauCeti.uniformConcaveOn_ciInf`: a pointwise infimum preserves a common concavity modulus
  wherever the family is bounded below on the domain.
* `TauCeti.uniformConvexOn_ciSup`: a pointwise supremum preserves a common convexity modulus
  wherever the family is bounded above on the domain.
* `UniformConcaveOn.apply_norm_sub_nonpos_of_lipschitzWith`: a uniform concavity modulus `ψ` of a
  globally Lipschitz function satisfies `ψ ‖x - y‖ ≤ 0` for every `x` and `y`.
* `UniformConcaveOn.mul_comp_smul_sub`, `UniformConvexOn.mul_comp_smul_sub`: the modulus
  `r ↦ c ψ (|a| r)` of `x ↦ c f (a • (x - y))` for `c ≥ 0`.
* `StrongConcaveOn.sq_mul_comp_inv_smul_sub`, `StrongConvexOn.sq_mul_comp_inv_smul_sub`: for
  `t ≠ 0`, `x ↦ t² f (t⁻¹ • (x - y))` keeps the strong concavity or convexity modulus.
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
* `StrongConvexOn.mul_norm_sub_le_norm_gradient_sub`: at two differentiable points of the domain,
  the norm of the gradient difference is at least `m * ‖x - y‖`.
* `StrongConvexOn.mul_norm_sub_le_of_isMinOn`: `m` times the distance from a point to a minimizer
  is at most the norm of the derivative at the point.
* `Convex.strongConvexOn_of_forall_exists_add_add_le`: a function with a supporting paraboloid of
  curvature `m` at every point of a convex set is `m`-strongly convex there.
* `Convex.strongConvexOn_iff_le_sub_apply`, `Convex.convexOn_iff_sub_apply_nonneg`: a function
  differentiable within a convex set is `m`-strongly convex, respectively convex, exactly when its
  derivative is `m`-strongly monotone, respectively monotone.
* `Convex.strongConvexOn_iff_le_inner_gradient_sub`,
  `Convex.convexOn_iff_inner_gradient_sub_nonneg`: the same criteria for the gradient.
* `StrongConvexOn.add_convexOn`: a strongly convex function plus a convex function is strongly
  convex with the same modulus.
* `StrongConcaveOn.add`, `StrongConcaveOn.smul`: the moduli of a sum add, and a nonnegative
  multiple scales the modulus.
* `TauCeti.strongConvexOn_sum`: the moduli of a finite sum of strongly convex functions add.
* `Convex.strongConcaveOn_of_hasFDerivWithinAt`, `Convex.strongConvexOn_of_hasFDerivWithinAt`:
  second-order sufficient conditions for signed strong concavity and convexity on a convex set,
  for derivatives within the set.
* `TauCeti.strongConcaveOn_iff_fderiv_fderiv_self_le`: a function twice differentiable on an open
  convex set is `m`-strongly concave exactly when `D²f(x)(v, v) ≤ -m * ‖v‖ ^ 2` everywhere.
* `ConvexOn.add_le_of_hasFDerivWithinAt`: a convex function lies above its tangent hyperplanes.
* `ConvexOn.fderiv_ne_zero_of_lt`: a differentiable convex function has nonzero derivative at a
  point where it exceeds its value at another point of the domain.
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

open scoped NNReal

variable {ψ : ℝ → ℝ} {u L : E → ℝ} {t : ℝ}

/-- On a convex set the zero function has any concavity modulus nonpositive at the distances
between points of the set. -/
theorem Convex.uniformConcaveOn_const_zero (hs : Convex ℝ s)
    (hψ : ∀ x ∈ s, ∀ y ∈ s, ψ ‖x - y‖ ≤ 0) : UniformConcaveOn s ψ 0 := by
  refine ⟨hs, fun x hx y hy a b ha hb _ ↦ ?_⟩
  simpa only [Pi.zero_apply, smul_zero, zero_add] using
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha hb) (hψ x hx y hy)

/-- On a convex set the zero function is strongly concave with any nonpositive parameter. -/
theorem Convex.strongConcaveOn_const_zero (hs : Convex ℝ s) (hm : m ≤ 0) :
    StrongConcaveOn s m 0 :=
  StrongConcaveOn.mono hm (strongConcaveOn_zero.mpr (concaveOn_const 0 hs))

/-- On a convex subset of a real inner product space, `x ↦ m / 2 * ‖x‖ ^ 2` is `m`-strongly
convex. -/
theorem Convex.strongConvexOn_div_two_mul_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {s : Set H} (hs : Convex ℝ s) (m : ℝ) :
    StrongConvexOn s m fun x : H ↦ m / 2 * ‖x‖ ^ 2 :=
  strongConvexOn_iff_convex.2 (by simpa using convexOn_const (0 : ℝ) hs)

/-- Adding a constant preserves a uniform concavity modulus. -/
theorem UniformConcaveOn.const_add {f : E → ℝ}
    (hf : UniformConcaveOn s ψ f) (c : ℝ) : UniformConcaveOn s ψ fun x ↦ c + f x := by
  simpa only [zero_add, Pi.add_def] using
    (concaveOn_const c hf.1).uniformConcaveOn_zero.add hf

/-- Every uniform concavity modulus `ψ` of a Lipschitz function on the whole space satisfies
`ψ ‖x - y‖ ≤ 0` for all `x` and `y`. -/
theorem UniformConcaveOn.apply_norm_sub_nonpos_of_lipschitzWith {K : ℝ≥0}
    (hgc : UniformConcaveOn univ ψ u) (hg : LipschitzWith K u) (x y : E) : ψ ‖x - y‖ ≤ 0 := by
  set w : E := (2⁻¹ : ℝ) • (y - x) with hw
  let φ (k : ℕ) := u (x + (k : ℝ) • w)
  -- A positive modulus would force the first differences to decrease without bound.
  have hgap (k : ℕ) : φ (k + 1 + 1) - 2 * φ (k + 1) + φ k ≤ -(ψ ‖x - y‖ / 2) := by
    have h := hgc.2 (mem_univ (x + (k : ℝ) • w)) (mem_univ (x + ((k + 1 + 1 : ℕ) : ℝ) • w))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hm : (1 / 2 : ℝ) • (x + (k : ℝ) • w) + (1 / 2 : ℝ) • (x + ((k + 1 + 1 : ℕ) : ℝ) • w) =
        x + ((k + 1 : ℕ) : ℝ) • w := by
      push_cast
      module
    have hd : x + (k : ℝ) • w - (x + ((k + 1 + 1 : ℕ) : ℝ) • w) = x - y := by
      rw [hw]
      push_cast
      module
    rw [hm, hd] at h
    simp only [smul_eq_mul] at h
    dsimp only [φ]
    linarith
  have hdiff (n : ℕ) : φ (n + 1) - φ n ≤ φ 1 - φ 0 - n * (ψ ‖x - y‖ / 2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      linarith [hgap n]
  have hlip (k : ℕ) : |φ (k + 1) - φ k| ≤ K * ‖w‖ := by
    have hstep : x + ((k + 1 : ℕ) : ℝ) • w - (x + (k : ℝ) • w) = w := by
      push_cast
      module
    simpa only [φ, dist_eq_norm, Real.norm_eq_abs, hstep] using
      hg.dist_le_mul (x + ((k + 1 : ℕ) : ℝ) • w) (x + (k : ℝ) • w)
  have h₀ := hlip 0
  rw [zero_add] at h₀
  by_contra! hpos
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * K * ‖w‖ / ψ ‖x - y‖)
  rw [div_lt_iff₀ hpos] at hn
  linarith [hdiff n, (abs_le.1 (hlip n)).1, (abs_le.1 h₀).2]

open scoped BigOperators in
/-- The average of a nonempty finite family of functions that are uniformly convex on `s` with
modulus `ψ` is uniformly convex on `s` with modulus `ψ`. -/
theorem TauCeti.uniformConvexOn_expect {ι : Type*} {t : Finset ι} (ht : t.Nonempty) {f : ι → E → ℝ}
    (hf : ∀ i ∈ t, UniformConvexOn s ψ (f i)) : UniformConvexOn s ψ fun x ↦ 𝔼 i ∈ t, f i x := by
  obtain ⟨i₀, hi₀⟩ := ht
  refine ⟨(hf i₀ hi₀).1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  refine (Finset.expect_le_expect fun i hi ↦ (hf i hi).2 hx hy ha hb hab).trans_eq ?_
  rw [Finset.expect_sub_distrib, Finset.expect_add_distrib, Finset.expect_const ⟨i₀, hi₀⟩,
    ← Finset.smul_expect, ← Finset.smul_expect]

/-- A pointwise infimum of functions with a common uniform concavity modulus, bounded below at
each point of the domain, has the same modulus. -/
theorem TauCeti.uniformConcaveOn_ciInf {ι : Type*} [Nonempty ι] {f : ι → E → ℝ}
    (hf : ∀ i, UniformConcaveOn s ψ (f i)) (hbdd : ∀ x ∈ s, BddBelow (range fun i ↦ f i x)) :
    UniformConcaveOn s ψ fun x ↦ ⨅ i, f i x := by
  refine ⟨(hf (Classical.arbitrary ι)).1, fun x hx y hy a b ha hb hab ↦ le_ciInf fun i ↦ ?_⟩
  have h := (hf i).2 hx hy ha hb hab
  simp only [smul_eq_mul] at h ⊢
  linarith [mul_le_mul_of_nonneg_left (ciInf_le (hbdd x hx) i) ha,
    mul_le_mul_of_nonneg_left (ciInf_le (hbdd y hy) i) hb]

/-- The pointwise supremum of a nonempty family of uniformly convex functions with a common
modulus is uniformly convex with that modulus, provided the supremum is finite at every point
of `s`. -/
theorem TauCeti.uniformConvexOn_ciSup {ι : Type*} [Nonempty ι] {f : ι → E → ℝ}
    (hf : ∀ i, UniformConvexOn s ψ (f i)) (hbdd : ∀ x ∈ s, BddAbove (range fun i ↦ f i x)) :
    UniformConvexOn s ψ fun x ↦ ⨆ i, f i x := by
  refine ⟨(hf (Classical.arbitrary ι)).1, fun x hx y hy a b ha hb hab ↦ ciSup_le fun i ↦ ?_⟩
  have h := (hf i).2 hx hy ha hb hab
  have hx' := mul_le_mul_of_nonneg_left (le_ciSup (hbdd x hx) i) ha
  have hy' := mul_le_mul_of_nonneg_left (le_ciSup (hbdd y hy) i) hb
  simp only [smul_eq_mul] at h ⊢
  linarith

/-- Translating, dilating and scaling a function with uniform concavity modulus `ψ` on `s` to
`x ↦ c f (a • (x - y))`, `c ≥ 0`, gives modulus `r ↦ c ψ (|a| r)` on the preimage of `s`. -/
theorem UniformConcaveOn.mul_comp_smul_sub (hf : UniformConcaveOn s ψ f) {c : ℝ} (hc : 0 ≤ c)
    (a : ℝ) (y : E) :
    UniformConcaveOn ((fun x ↦ a • (x - y)) ⁻¹' s) (fun r ↦ c * ψ (|a| * r))
      fun x ↦ c * f (a • (x - y)) := by
  have hcomb (x x' : E) {α β : ℝ} (h : α + β = 1) :
      a • (α • x + β • x' - y) = α • a • (x - y) + β • a • (x' - y) := by
    obtain rfl : β = 1 - α := by linarith
    module
  refine ⟨fun x hx x' hx' α β hα hβ hαβ ↦ ?_, fun x hx x' hx' α β hα hβ hαβ ↦ ?_⟩
  · simpa only [mem_preimage, hcomb x x' hαβ] using hf.1 hx hx' hα hβ hαβ
  have h := hf.2 hx hx' hα hβ hαβ
  have hnorm : ‖a • (x - y) - a • (x' - y)‖ = |a| * ‖x - x'‖ := by
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs]
  rw [← hcomb x x' hαβ, hnorm] at h
  have h' := mul_le_mul_of_nonneg_left h hc
  simp only [smul_eq_mul] at h' ⊢
  linarith

/-- Translating, dilating and scaling a function with uniform convexity modulus `ψ` on `s` to
`x ↦ c f (a • (x - y))`, `c ≥ 0`, gives modulus `r ↦ c ψ (|a| r)` on the preimage of `s`. -/
theorem UniformConvexOn.mul_comp_smul_sub (hf : UniformConvexOn s ψ f) {c : ℝ} (hc : 0 ≤ c)
    (a : ℝ) (y : E) :
    UniformConvexOn ((fun x ↦ a • (x - y)) ⁻¹' s) (fun r ↦ c * ψ (|a| * r))
      fun x ↦ c * f (a • (x - y)) := by
  simpa only [Pi.neg_apply, mul_neg, neg_neg, Pi.neg_def] using
    (hf.neg.mul_comp_smul_sub hc a y).neg

/-- Translating and rescaling a function with modulus `ψ` gives modulus
`r ↦ t ψ (t⁻¹ r)` for `t ≥ 0`. -/
theorem UniformConcaveOn.mul_comp_inv_smul_sub (hL : UniformConcaveOn univ ψ L)
    (ht : 0 ≤ t) (y : E) :
    UniformConcaveOn univ (fun r ↦ t * ψ (t⁻¹ * r)) fun x ↦ t * L (t⁻¹ • (x - y)) := by
  simpa only [abs_of_nonneg (inv_nonneg.2 ht), preimage_univ] using
    hL.mul_comp_smul_sub ht t⁻¹ y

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

/-- A finite sum of signed strongly convex functions on a convex set is strongly convex: the moduli
of the summands add. -/
theorem TauCeti.strongConvexOn_sum {ι : Type*} {t : Finset ι} {μ : ι → ℝ} {F : ι → E → ℝ}
    (hs : Convex ℝ s) (hF : ∀ i ∈ t, StrongConvexOn s (μ i) (F i)) :
    StrongConvexOn s (∑ i ∈ t, μ i) fun x ↦ ∑ i ∈ t, F i x := by
  induction t using Finset.cons_induction with
  | empty => simpa only [Finset.sum_empty] using strongConvexOn_zero.2 (convexOn_const 0 hs)
  | cons a t ha ih =>
    simp only [Finset.sum_cons]
    exact (hF a (Finset.mem_cons_self a t)).add
      (ih fun i hi ↦ hF i (Finset.mem_cons_of_mem hi))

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
  simpa only [smul_neg, neg_neg] using (hf.neg.smul hc).neg

/-- Translating and rescaling a signed strongly concave function on `s` to
`x ↦ t² f (t⁻¹ • (x - y))`, `t ≠ 0`, keeps its modulus on the preimage of `s`. -/
theorem StrongConcaveOn.sq_mul_comp_inv_smul_sub (hf : StrongConcaveOn s m f) (ht : t ≠ 0)
    (y : E) :
    StrongConcaveOn ((fun x ↦ t⁻¹ • (x - y)) ⁻¹' s) m fun x ↦ t ^ 2 * f (t⁻¹ • (x - y)) :=
  (UniformConcaveOn.mul_comp_smul_sub hf (sq_nonneg t) t⁻¹ y).mono fun r ↦ le_of_eq <| by
    rw [mul_pow, abs_inv, inv_pow, sq_abs]
    field_simp

/-- Translating and rescaling a signed strongly convex function on `s` to
`x ↦ t² f (t⁻¹ • (x - y))`, `t ≠ 0`, keeps its modulus on the preimage of `s`. -/
theorem StrongConvexOn.sq_mul_comp_inv_smul_sub (hf : StrongConvexOn s m f) (ht : t ≠ 0)
    (y : E) :
    StrongConvexOn ((fun x ↦ t⁻¹ • (x - y)) ⁻¹' s) m fun x ↦ t ^ 2 * f (t⁻¹ • (x - y)) := by
  simpa only [Pi.neg_apply, mul_neg, neg_neg, Pi.neg_def] using
    (hf.neg.sq_mul_comp_inv_smul_sub ht y).neg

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

/-- **Strong monotonicity of the gradient in norm.** At two differentiable points in the domain, the
norm of the gradient difference is at least `m * ‖x - y‖`. -/
theorem StrongConvexOn.mul_norm_sub_le_norm_gradient_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {s : Set H} {f : H → ℝ} {x y : H}
    (hf : StrongConvexOn s m f) (hx : x ∈ s) (hy : y ∈ s)
    (hdx : DifferentiableAt ℝ f x) (hdy : DifferentiableAt ℝ f y) :
    m * ‖x - y‖ ≤ ‖∇ f x - ∇ f y‖ := by
  rcases (norm_nonneg (x - y)).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact norm_nonneg _
  refine le_of_mul_le_mul_right ?_ h0
  rw [mul_assoc, ← sq]
  exact (hf.le_inner_gradient_sub_of_differentiableAt hx hy hdx hdy).trans
    (real_inner_le_norm _ _)

/-- **Supporting paraboloids imply strong convexity.** Let `s` be a convex set such that at every
point `x ∈ s` some linear functional `L` satisfies `f x + L (y - x) + m / 2 * ‖y - x‖ ^ 2 ≤ f y`
for all `y ∈ s`. Then `f` is `m`-strongly convex on `s`. The functionals need not be continuous,
and `m` may be negative. -/
theorem Convex.strongConvexOn_of_forall_exists_add_add_le (hs : Convex ℝ s)
    (h : ∀ x ∈ s, ∃ L : E →ₗ[ℝ] ℝ, ∀ y ∈ s, f x + L (y - x) + m / 2 * ‖y - x‖ ^ 2 ≤ f y) :
    StrongConvexOn s m f := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  -- Average the inequalities at `z = a • x + b • y` for the points `x` and `y`.
  obtain ⟨L, hL⟩ := h _ (hs hx hy ha hb hab)
  have hxz : x - (a • x + b • y) = b • (x - y) := by
    rw [← eq_sub_iff_add_eq] at hab
    rw [hab]
    module
  have hyz : y - (a • x + b • y) = -(a • (x - y)) := by
    rw [← eq_sub_iff_add_eq'] at hab
    rw [hab]
    module
  have h₁ := hL x hx
  have h₂ := hL y hy
  rw [hxz, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, smul_eq_mul] at h₁
  rw [hyz, map_neg, map_smul, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    smul_eq_mul] at h₂
  obtain rfl : b = 1 - a := by linarith
  simp only [smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb]

/-- If the derivative of `f` within a convex set `s` satisfies
`m * ‖x - y‖ ^ 2 ≤ (f' x - f' y) (x - y)` for all `x, y ∈ s`, then `f` lies above its tangent
paraboloids on `s`. -/
private theorem Convex.add_add_le_of_forall_le_sub_apply (hs : Convex ℝ s) {f' : E → E →L[ℝ] ℝ}
    (hf : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (h : ∀ x ∈ s, ∀ y ∈ s, m * ‖x - y‖ ^ 2 ≤ (f' x - f' y) (x - y)) (hx : x ∈ s) (hy : y ∈ s) :
    f x + f' x (y - x) + m / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  -- On the segment from `x` to `y`, `f` minus the tangent paraboloid has nonnegative derivative.
  let A : ℝ → E := AffineMap.lineMap x y
  let φ : ℝ → ℝ := fun t ↦ f (A t) - (t * f' x (y - x) + m / 2 * ‖y - x‖ ^ 2 * t ^ 2)
  have hA : MapsTo A (Icc 0 1) s := fun t ht ↦ hs.lineMap_mem hx hy ht
  have hφ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt φ
      (f' (A t) (y - x) - (f' x (y - x) + m * ‖y - x‖ ^ 2 * t)) (Icc 0 1) t := by
    have h₁ : HasDerivWithinAt (fun t ↦ f (A t)) (f' (A t) (y - x)) (Icc 0 1) t :=
      (hf _ (hA ht)).comp_hasDerivWithinAt t AffineMap.hasDerivWithinAt_lineMap hA
    have h₂ : HasDerivAt (fun t : ℝ ↦ t * f' x (y - x) + m / 2 * ‖y - x‖ ^ 2 * t ^ 2)
        (f' x (y - x) + m * ‖y - x‖ ^ 2 * t) t :=
      (((hasDerivAt_id t).mul_const _).add ((hasDerivAt_pow 2 t).const_mul _)).congr_deriv
        (by simp only [Nat.cast_ofNat]; ring)
    exact h₁.sub h₂.hasDerivWithinAt
  have hmono : MonotoneOn φ (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hφ t ht).continuousWithinAt)
      (fun t ht ↦ (hφ t (interior_subset ht)).mono interior_subset) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hAx : A t - x = t • (y - x) := by
      simp only [A, AffineMap.lineMap_apply_module', add_sub_cancel_right]
    have hle := h _ (hA (Ioo_subset_Icc_self ht)) x hx
    rw [hAx, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, map_smul, smul_eq_mul, sub_apply]
      at hle
    have hle' : t * (m * ‖y - x‖ ^ 2 * t) ≤ t * (f' (A t) (y - x) - f' x (y - x)) := by
      linarith
    linarith [le_of_mul_le_mul_left hle' ht.1]
  have h01 := hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [φ, A, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at h01
  linarith

/-- **Strong convexity is strong monotonicity of the derivative.** Let `f` have derivative `f' x`
within a convex set `s` at every `x ∈ s`. Then `f` is `m`-strongly convex on `s` if and only if
`m * ‖x - y‖ ^ 2 ≤ (f' x - f' y) (x - y)` for all `x, y ∈ s`. The set need not be open, and `m`
may be negative. -/
theorem Convex.strongConvexOn_iff_le_sub_apply (hs : Convex ℝ s) {f' : E → E →L[ℝ] ℝ}
    (hf : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) :
    StrongConvexOn s m f ↔ ∀ x ∈ s, ∀ y ∈ s, m * ‖x - y‖ ^ 2 ≤ (f' x - f' y) (x - y) :=
  ⟨fun h x hx y hy ↦ h.le_sub_apply_of_hasFDerivWithinAt hx hy (hf x hx) (hf y hy),
    fun h ↦ hs.strongConvexOn_of_forall_exists_add_add_le fun x hx ↦
      ⟨f' x, fun _ hy ↦ hs.add_add_le_of_forall_le_sub_apply hf h hx hy⟩⟩

/-- **Convexity is monotonicity of the derivative.** Let `f` have derivative `f' x` within a convex
set `s` at every `x ∈ s`. Then `f` is convex on `s` if and only if `0 ≤ (f' x - f' y) (x - y)` for
all `x, y ∈ s`. -/
theorem Convex.convexOn_iff_sub_apply_nonneg (hs : Convex ℝ s) {f' : E → E →L[ℝ] ℝ}
    (hf : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) :
    ConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, 0 ≤ (f' x - f' y) (x - y) := by
  rw [← strongConvexOn_zero, hs.strongConvexOn_iff_le_sub_apply hf]
  simp only [zero_mul]

/-- **Strong convexity is strong monotonicity of the gradient.** A function differentiable at
every point of a convex set `s` in a real Hilbert space is `m`-strongly convex on `s` if and only
if `m * ‖x - y‖ ^ 2 ≤ ⟪∇ f x - ∇ f y, x - y⟫` for all `x, y ∈ s`. -/
theorem Convex.strongConvexOn_iff_le_inner_gradient_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {s : Set H} {f : H → ℝ} (hs : Convex ℝ s)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x) :
    StrongConvexOn s m f ↔ ∀ x ∈ s, ∀ y ∈ s, m * ‖x - y‖ ^ 2 ≤ ⟪∇ f x - ∇ f y, x - y⟫_ℝ := by
  rw [hs.strongConvexOn_iff_le_sub_apply fun x hx ↦ (hd x hx).hasFDerivAt.hasFDerivWithinAt]
  simp only [← toDual_gradient, ← map_sub, InnerProductSpace.toDual_apply_apply]

/-- **Convexity is monotonicity of the gradient.** A function differentiable at every point of a
convex set `s` in a real Hilbert space is convex on `s` if and only if
`0 ≤ ⟪∇ f x - ∇ f y, x - y⟫` for all `x, y ∈ s`. -/
theorem Convex.convexOn_iff_inner_gradient_sub_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {s : Set H} {f : H → ℝ} (hs : Convex ℝ s)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x) :
    ConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, 0 ≤ ⟪∇ f x - ∇ f y, x - y⟫_ℝ := by
  rw [← strongConvexOn_zero, hs.strongConvexOn_iff_le_inner_gradient_sub hd]
  simp only [zero_mul]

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

/-- **Distance to a minimizer.** If `f` is `m`-strongly convex on `s`, has derivative `f'` within
`s` at `x ∈ s`, and attains its minimum on `s` at `y ∈ s`, then `m * ‖y - x‖ ≤ ‖f'‖`. No
differentiability is needed at the minimizer. -/
theorem StrongConvexOn.mul_norm_sub_le_of_isMinOn (hf : StrongConvexOn s m f) (hx : x ∈ s)
    (hy : y ∈ s) (hmin : IsMinOn f s y) (hd : HasFDerivWithinAt f f' s x) :
    m * ‖y - x‖ ≤ ‖f'‖ := by
  have ht := hf.add_add_le_of_hasFDerivWithinAt hx hy hd
  have hq := hf.mul_norm_sub_sq_le_sub_of_isMinOn hy hmin hx
  have h : m * ‖y - x‖ ^ 2 ≤ (-f') (y - x) := by
    rw [neg_apply]
    linarith
  simpa only [norm_neg] using ContinuousLinearMap.mul_norm_le_norm_of_mul_sq_le h

/-- **Tangent support for convex functions.** If `f` is convex on `s` and has derivative `f'`
within `s` at a point `x ∈ s`, then `f` lies above its tangent hyperplane at `x` on `s`:
`f x + f' (y - x) ≤ f y` for every `y ∈ s`. -/
theorem ConvexOn.add_le_of_hasFDerivWithinAt (hf : ConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    (hd : HasFDerivWithinAt f f' s x) : f x + f' (y - x) ≤ f y := by
  simpa using (strongConvexOn_zero.2 hf).add_add_le_of_hasFDerivWithinAt hx hy hd

/-- A convex function differentiable at a point `x` of its domain has nonzero derivative at `x` if
it takes a smaller value at another point `y` of the domain; equivalently, a point of the domain
where the derivative vanishes is a minimum on the domain. -/
theorem ConvexOn.fderiv_ne_zero_of_lt (hf : ConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    (hd : DifferentiableAt ℝ f x) (hlt : f y < f x) : fderiv ℝ f x ≠ 0 := by
  intro h0
  have htan := hf.add_le_of_hasFDerivWithinAt hx hy hd.hasFDerivAt.hasFDerivWithinAt
  rw [h0] at htan
  have : f x ≤ f y := by simpa using htan
  exact this.not_gt hlt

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
  have h := hf.mul_comp_smul_sub zero_le_one 1 t
  simp only [one_smul, one_mul, abs_one] at h
  exact h.subset hsub hs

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

/-- **A second-order sufficient condition for signed strong concavity.** Let `U` be a convex set,
and let `f` have derivative `D x` within `U` at every `x ∈ U`, where `D` in turn has derivative
`B x` within `U`. If `B x v v ≤ -m * ‖v‖ ^ 2` at every `x ∈ U` and in every direction `v`, then `f`
is `m`-strongly concave on `U`. The set need not be open. -/
theorem Convex.strongConcaveOn_of_hasFDerivWithinAt {f : E → ℝ} {U : Set E} {m : ℝ}
    {D : E → StrongDual ℝ E} {B : E → E →L[ℝ] StrongDual ℝ E} (hconv : Convex ℝ U)
    (hf : ∀ x ∈ U, HasFDerivWithinAt f (D x) U x) (hD : ∀ x ∈ U, HasFDerivWithinAt D (B x) U x)
    (hB : ∀ x ∈ U, ∀ v, B x v v ≤ -m * ‖v‖ ^ 2) : StrongConcaveOn U m f := by
  refine ⟨hconv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  -- Along the line `t ↦ x + t • (y - x)`, the function `f` plus `m * ‖y - x‖ ^ 2 / 2 * t ^ 2`
  -- has nonpositive second derivative, hence is concave; compare its values at `0`, `1`, `b`.
  set v := y - x
  set c := m * ‖v‖ ^ 2
  let A : ℝ → E := AffineMap.lineMap x y
  let I : Set ℝ := A ⁻¹' U
  let g : ℝ → ℝ := fun t ↦ f (A t) + c / 2 * t ^ 2
  let g' : ℝ → ℝ := fun t ↦ D (A t) v + c * t
  have hIc : Convex ℝ I := hconv.affine_preimage (AffineMap.lineMap x y)
  have hAd (t : ℝ) : HasDerivWithinAt A v I t := AffineMap.hasDerivWithinAt_lineMap
  have hg (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt g (g' t) I t := by
    have h1 := (hf _ ht).comp_hasDerivWithinAt t (hAd t) (mapsTo_preimage A U)
    exact (h1.add ((hasDerivAt_pow 2 t).const_mul (c / 2)).hasDerivWithinAt).congr_deriv
      (by simp only [g']; ring)
  have hg' (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt g' (B (A t) v v + c) I t := by
    have h1 := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivWithinAt t
      ((hD _ ht).comp_hasDerivWithinAt t (hAd t) (mapsTo_preimage A U))
    exact (h1.add ((hasDerivAt_id t).const_mul c).hasDerivWithinAt).congr_deriv (by simp)
  have hgc : ConcaveOn ℝ I g := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos hIc
      (fun t ht ↦ (hg t ht).continuousWithinAt)
      (fun t ht ↦ (hg t (interior_subset ht)).mono interior_subset)
      (fun t ht ↦ (hg' t (interior_subset ht)).mono interior_subset) fun t ht ↦ ?_
    linarith [hB (A t) (interior_subset ht : t ∈ I) v]
  have h0 : (0 : ℝ) ∈ I := by simpa [I, A] using hx
  have h1 : (1 : ℝ) ∈ I := by simpa [I, A] using hy
  have key := hgc.2 h0 h1 ha hb hab
  have ha' : 1 - b = a := by linarith
  simp only [g, A, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, smul_eq_mul,
    mul_zero, mul_one, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, one_pow,
    add_zero] at key
  rw [AffineMap.lineMap_apply_module, ha'] at key
  rw [norm_sub_rev, smul_eq_mul, smul_eq_mul]
  linear_combination key + (m * ‖y - x‖ ^ 2 * b / 2) * hab

/-- **A second-order sufficient condition for signed strong convexity.** Let `U` be a convex set,
and let `f` have derivative `D x` within `U` at every `x ∈ U`, where `D` in turn has derivative
`B x` within `U`. If `m * ‖v‖ ^ 2 ≤ B x v v` at every `x ∈ U` and in every direction `v`, then `f`
is `m`-strongly convex on `U`. The set need not be open. -/
theorem Convex.strongConvexOn_of_hasFDerivWithinAt {f : E → ℝ} {U : Set E} {m : ℝ}
    {D : E → StrongDual ℝ E} {B : E → E →L[ℝ] StrongDual ℝ E} (hconv : Convex ℝ U)
    (hf : ∀ x ∈ U, HasFDerivWithinAt f (D x) U x) (hD : ∀ x ∈ U, HasFDerivWithinAt D (B x) U x)
    (hB : ∀ x ∈ U, ∀ v, m * ‖v‖ ^ 2 ≤ B x v v) : StrongConvexOn U m f := by
  have h := hconv.strongConcaveOn_of_hasFDerivWithinAt (f := -f) (m := m) (D := -D) (B := -B)
    (fun x hx ↦ (hf x hx).neg) (fun x hx ↦ (hD x hx).neg) fun x hx v ↦ by
      simpa only [Pi.neg_apply, neg_apply, neg_mul, neg_le_neg_iff] using
        hB x hx v
  simpa only [neg_neg] using h.neg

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
  have hd' (x : E) (hx : x ∈ U) : DifferentiableAt ℝ (fderiv ℝ f) x :=
    hf'.differentiableAt (hU.mem_nhds hx)
  refine ⟨fun h x hx v ↦ h.fderiv_fderiv_self_le (hU.mem_nhds hx)
    ((hU.eventually_mem hx).mono hfx) (hd' x hx) v, fun h ↦ ?_⟩
  exact hconv.strongConcaveOn_of_hasFDerivWithinAt
    (fun x hx ↦ (hfx x hx).hasFDerivAt.hasFDerivWithinAt)
    (fun x hx ↦ (hd' x hx).hasFDerivAt.hasFDerivWithinAt) h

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
