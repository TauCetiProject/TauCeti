/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Analysis.Convex.Subdifferential.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Fréchet superdifferentials and subdifferentials

For a real function `u` on a real seminormed space `V` and a point `x`, the *Fréchet
superdifferential* `D⁺u(x)` is the set of continuous linear functionals `p` such that for
every `ε > 0`, eventually near `x`,

`u y ≤ u x + p (y - x) + ε * ‖y - x‖`.

The *Fréchet subdifferential* `D⁻u(x)` uses the reverse inequality with `-ε * ‖y - x‖` in
place of `+ε * ‖y - x‖`. Both are pointwise notions that
assume nothing about `u`. They are the one-sided derivatives in which the viscosity inequalities
for first-order equations `F(x, u, Du) = 0` are written, and in which semiconcave functions are
differentiated: by Crandall–Evans–Lions, `u` is a viscosity subsolution exactly when
`F(x, u(x), p) ≤ 0` for every `p ∈ D⁺u(x)`.

When `V` is normed, the superdifferential condition is equivalent to
`limsup_{y → x, y ≠ x} (u y - u x - p (y - x)) / ‖y - x‖ ≤ 0`.
For the subdifferential the corresponding lower limit is nonnegative.

## Main definitions

* `TauCeti.frechetSuperdifferential u x` — the Fréchet superdifferential `D⁺u(x)`.
* `TauCeti.frechetSubdifferential u x` — the Fréchet subdifferential `D⁻u(x)`.

## Main statements

* `TauCeti.frechetSuperdifferential_neg`, `TauCeti.frechetSubdifferential_neg` —
  `D⁺(-u)(x) = -D⁻u(x)` and `D⁻(-u)(x) = -D⁺u(x)`;
* `TauCeti.convex_frechetSuperdifferential`, `TauCeti.isClosed_frechetSuperdifferential` and
  their subdifferential versions — both sets are closed and convex;
* `TauCeti.hasFDerivAt_iff_mem_frechetSuperdifferential_and_mem_frechetSubdifferential` — `p` is
  the derivative of `u` at `x` exactly when it lies in both sets, and
  `TauCeti.eq_of_mem_frechetSuperdifferential_of_mem_frechetSubdifferential` — the two sets have
  at most one common element, and any element of one equals any element of the other;
* differentiability criterion:
`TauCeti.differentiableAt_iff_nonempty_frechetSuperdifferential_and_nonempty_frechetSubdifferential`
  and `DifferentiableAt.frechetSuperdifferential_eq` — `u` is differentiable at `x` exactly when
  both sets are nonempty, and then both are `{fderiv ℝ u x}`;
* `TauCeti.mem_frechetSuperdifferential_iff_exists_isLocalMax` — **test-function
  characterization**: `p ∈ D⁺u(x)` exactly when `u - φ` has a local maximum at `x` for some `φ`
  with derivative `p` at `x`; and `IsLocalMax.frechetSuperdifferential_subset` — if `u - φ` has
  a local maximum at `x` then `D⁺φ(x) ⊆ D⁺u(x)`;
* `HasFDerivAt.mem_frechetSuperdifferential_add_iff` — adding a function differentiable at `x`
  translates the superdifferential by its derivative;
* `ConvexOn.add_le_of_mem_frechetSubdifferential` and
  `ConcaveOn.le_add_of_mem_frechetSuperdifferential` — for `u` convex (concave) on `s`, a Fréchet
  subgradient (supergradient) at a point `x ∈ s`, possibly on the boundary, supports `u` on `s`;
* `ConvexOn.mem_frechetSubdifferential_iff` — for `u` convex on a neighbourhood `s` of `x`, the
  Fréchet subdifferential is the set of subgradients of `u` on `s` at `x`;
  `ConvexOn.mem_frechetSubdifferential_iff_mem_subdifferential` — for `u` convex on all of `V`,
  it is the convex subdifferential `TauCeti.subdifferential` for the dual pairing; and
  `ConvexOn.innerSL_mem_frechetSubdifferential_iff` — for `u` convex on all of an inner product
  space, `innerSL ℝ p ∈ D⁻u(x)` exactly when `p` lies in `TauCeti.subdifferential` for the inner
  product pairing;
* `ContinuousOn.subset_closure_setOf_nonempty_frechetSuperdifferential` — for `u` continuous on
  an open subset `Ω` of a finite-dimensional normed space, the points of `Ω` where `D⁺u` is
  nonempty are dense in `Ω`, and likewise for `D⁻u`;
* `TauCeti.frechetSubdifferential_norm_zero` and `TauCeti.frechetSuperdifferential_norm_zero` —
  for the seminorm at `0`, `D⁻` is the closed unit ball of the dual space. In a nontrivial normed
  space, `D⁺` is empty.

The characterization by test functions that are `C¹` on all of a finite-dimensional normed space,
with `φ x = u x` and a strict local maximum of `u - φ` at `x`, is given by
`TauCeti.mem_frechetSuperdifferential_iff_exists_contDiff` in
`TauCeti.Analysis.Calculus.FrechetSubdifferential.ContDiff`.

## References

* M. G. Crandall, L. C. Evans and P.-L. Lions, *Some properties of viscosity solutions of
  Hamilton–Jacobi equations*, Trans. Amer. Math. Soc. 282 (1984), §1.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010, §10.1.2.
* M. Bardi and I. Capuzzo-Dolcetta, *Optimal Control and Viscosity Solutions of
  Hamilton–Jacobi–Bellman Equations*, Birkhäuser, 1997, §II.1.
-/

public section

open Filter Set
open scoped Topology InnerProductSpace Pointwise

namespace TauCeti

section Seminormed

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  {u v φ : V → ℝ} {x : V} {p q : V →L[ℝ] ℝ}

/-- The **Fréchet superdifferential** `D⁺u(x)` of `u : V → ℝ` at `x`: the continuous linear
functionals `p` such that `u y ≤ u x + p (y - x) + o(‖y - x‖)` as `y → x`, that is, for every
`ε > 0`, eventually `u y ≤ u x + p (y - x) + ε * ‖y - x‖`. -/
def frechetSuperdifferential (u : V → ℝ) (x : V) : Set (V →L[ℝ] ℝ) :=
  {p | ∀ ε > 0, ∀ᶠ y in 𝓝 x, u y ≤ u x + p (y - x) + ε * ‖y - x‖}

/-- The **Fréchet subdifferential** `D⁻u(x)` of `u : V → ℝ` at `x`: the continuous linear
functionals `p` such that `u x + p (y - x) - o(‖y - x‖) ≤ u y` as `y → x`, that is, for every
`ε > 0`, eventually `u x + p (y - x) - ε * ‖y - x‖ ≤ u y`. -/
def frechetSubdifferential (u : V → ℝ) (x : V) : Set (V →L[ℝ] ℝ) :=
  {p | ∀ ε > 0, ∀ᶠ y in 𝓝 x, u x + p (y - x) - ε * ‖y - x‖ ≤ u y}

/-- Membership in the superdifferential, unfolded. -/
theorem mem_frechetSuperdifferential_iff :
    p ∈ frechetSuperdifferential u x ↔
      ∀ ε > 0, ∀ᶠ y in 𝓝 x, u y ≤ u x + p (y - x) + ε * ‖y - x‖ :=
  Iff.rfl

/-- A Fréchet supergradient gives a one-sided first-order bound in any continuously linearly
equivalent coordinates. -/
theorem eventually_le_add_mul_norm_map_of_mem_frechetSuperdifferential
    {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W] (e : V ≃L[ℝ] W)
    (hp : p ∈ frechetSuperdifferential u x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, u y ≤ u x + p (y - x) + ε * ‖e (y - x)‖ := by
  let C := ‖(e.symm : W →L[ℝ] V)‖ + 1
  have hC : 0 < C := by positivity
  filter_upwards [mem_frechetSuperdifferential_iff.1 hp (ε / C) (by positivity)] with y hy
  have hn : ‖y - x‖ ≤ C * ‖e (y - x)‖ :=
    calc ‖y - x‖ = ‖e.symm (e (y - x))‖ := by rw [e.symm_apply_apply]
      _ ≤ ‖(e.symm : W →L[ℝ] V)‖ * ‖e (y - x)‖ := (e.symm : W →L[ℝ] V).le_opNorm _
      _ ≤ C * ‖e (y - x)‖ := by gcongr; exact le_add_of_nonneg_right zero_le_one
  refine hy.trans (add_le_add_right ?_ _)
  calc ε / C * ‖y - x‖ ≤ ε / C * (C * ‖e (y - x)‖) := by gcongr
    _ = ε * ‖e (y - x)‖ := by rw [← mul_assoc, div_mul_cancel₀ _ hC.ne']

/-- Membership in the subdifferential, unfolded. -/
theorem mem_frechetSubdifferential_iff :
    p ∈ frechetSubdifferential u x ↔
      ∀ ε > 0, ∀ᶠ y in 𝓝 x, u x + p (y - x) - ε * ‖y - x‖ ≤ u y :=
  Iff.rfl

/-! ### Negation, convexity and closedness -/

/-- The superdifferential of `-u` is the negative of the subdifferential of `u`. -/
@[simp]
theorem frechetSuperdifferential_neg (u : V → ℝ) (x : V) :
    frechetSuperdifferential (fun y ↦ -u y) x = -frechetSubdifferential u x := by
  ext p
  rw [Set.mem_neg, mem_frechetSuperdifferential_iff, mem_frechetSubdifferential_iff]
  refine forall₂_congr fun ε _ ↦ eventually_congr (Eventually.of_forall fun y ↦ ?_)
  rw [neg_apply]
  constructor <;> intro h <;> linarith

/-- The subdifferential of `-u` is the negative of the superdifferential of `u`. -/
@[simp]
theorem frechetSubdifferential_neg (u : V → ℝ) (x : V) :
    frechetSubdifferential (fun y ↦ -u y) x = -frechetSuperdifferential u x := by
  simpa using (congr_arg Neg.neg (frechetSuperdifferential_neg (fun y ↦ -u y) x)).symm

/-- A Fréchet subgradient gives a lower first-order bound in any continuously linearly
equivalent coordinates. -/
theorem eventually_add_mul_norm_map_le_of_mem_frechetSubdifferential
    {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W] (e : V ≃L[ℝ] W)
    (hp : p ∈ frechetSubdifferential u x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, u x + p (y - x) - ε * ‖e (y - x)‖ ≤ u y := by
  have hp' : -p ∈ frechetSuperdifferential (fun y ↦ -u y) x := by simpa using hp
  filter_upwards [eventually_le_add_mul_norm_map_of_mem_frechetSuperdifferential e hp' hε]
    with y hy
  simp only [neg_apply] at hy
  linarith

/-- The superdifferential is convex. -/
theorem convex_frechetSuperdifferential (u : V → ℝ) (x : V) :
    Convex ℝ (frechetSuperdifferential u x) := by
  intro p hp q hq a b ha hb hab ε hε
  filter_upwards [hp ε hε, hq ε hε] with y hpy hqy
  simp only [add_apply, smul_apply, smul_eq_mul]
  calc u y = a * u y + b * u y := by rw [← add_mul, hab, one_mul]
    _ ≤ a * (u x + p (y - x) + ε * ‖y - x‖) + b * (u x + q (y - x) + ε * ‖y - x‖) :=
      add_le_add (mul_le_mul_of_nonneg_left hpy ha) (mul_le_mul_of_nonneg_left hqy hb)
    _ = u x + (a * p (y - x) + b * q (y - x)) + ε * ‖y - x‖ := by
      linear_combination (u x + ε * ‖y - x‖) * hab

/-- The subdifferential is convex. -/
theorem convex_frechetSubdifferential (u : V → ℝ) (x : V) :
    Convex ℝ (frechetSubdifferential u x) := by
  simpa using (convex_frechetSuperdifferential (fun y ↦ -u y) x).neg

/-- The superdifferential is closed in the operator-norm topology. -/
theorem isClosed_frechetSuperdifferential (u : V → ℝ) (x : V) :
    IsClosed (frechetSuperdifferential u x) := by
  refine isClosed_of_closure_subset fun p hp ε hε ↦ ?_
  obtain ⟨q, hq, hpq⟩ := Metric.mem_closure_iff.1 hp (ε / 2) (half_pos hε)
  filter_upwards [hq (ε / 2) (half_pos hε)] with y hy
  have hqp : (q - p) (y - x) ≤ ε / 2 * ‖y - x‖ := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine ((q - p).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [← dist_eq_norm, dist_comm]
    exact hpq.le
  rw [sub_apply] at hqp
  linarith

/-- The subdifferential is closed in the operator-norm topology. -/
theorem isClosed_frechetSubdifferential (u : V → ℝ) (x : V) :
    IsClosed (frechetSubdifferential u x) := by
  simpa using (isClosed_frechetSuperdifferential (fun y ↦ -u y) x).neg

/-! ### Sums -/

/-- Superdifferentials add: `D⁺u(x) + D⁺v(x) ⊆ D⁺(u + v)(x)`. -/
theorem add_mem_frechetSuperdifferential (hp : p ∈ frechetSuperdifferential u x)
    (hq : q ∈ frechetSuperdifferential v x) :
    p + q ∈ frechetSuperdifferential (fun y ↦ u y + v y) x := fun ε hε ↦ by
  filter_upwards [hp (ε / 2) (half_pos hε), hq (ε / 2) (half_pos hε)] with y hu hv
  rw [add_apply]
  linarith

/-- Subdifferentials add: `D⁻u(x) + D⁻v(x) ⊆ D⁻(u + v)(x)`. -/
theorem add_mem_frechetSubdifferential (hp : p ∈ frechetSubdifferential u x)
    (hq : q ∈ frechetSubdifferential v x) :
    p + q ∈ frechetSubdifferential (fun y ↦ u y + v y) x := by
  have h := add_mem_frechetSuperdifferential (u := fun y ↦ -u y) (v := fun y ↦ -v y)
    (p := -p) (q := -q) (by simpa using hp) (by simpa using hq)
  simpa only [← neg_add, frechetSuperdifferential_neg, Set.neg_mem_neg] using h

/-! ### Convex and concave functions -/

/-- **Supporting inequality of a Fréchet subgradient.** For `u` convex on `s` and `x, y ∈ s`, a
Fréchet subgradient `p` of `u` at `x` satisfies `u x + p (y - x) ≤ u y`. No neighbourhood of `x` is
needed: `x` may lie on the boundary of `s`. -/
theorem _root_.ConvexOn.add_le_of_mem_frechetSubdifferential {s : Set V} (hu : ConvexOn ℝ s u)
    (hx : x ∈ s) (hp : p ∈ frechetSubdifferential u x) {y : V} (hy : y ∈ s) :
    u x + p (y - x) ≤ u y := by
  -- Compare `u` with its supporting estimate at a point `x + t • (y - x)` of the segment
  -- close to `x`, then let the error `ε` go to zero.
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hε : 0 < δ / (‖y - x‖ + 1) := by positivity
  have hline : Tendsto (fun t : ℝ ↦ x + t • (y - x)) (𝓝[>] 0) (𝓝 x) := by
    have hcont : Continuous fun t : ℝ ↦ x + t • (y - x) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0, ht1⟩ := ((hline.eventually (hp _ hε)).and
    (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  simp only [add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs,
    abs_of_pos ht0] at ht
  have hconv : u (x + t • (y - x)) ≤ (1 - t) * u x + t * u y := by
    have hpt : x + t • (y - x) = (1 - t) • x + t • y := by module
    simpa [hpt, smul_eq_mul] using
      hu.2 hx hy (sub_nonneg.2 ht1.le) ht0.le (sub_add_cancel 1 t)
  have hmul : t * (u x + p (y - x) - u y) ≤ t * (δ / (‖y - x‖ + 1) * ‖y - x‖) := by
    linear_combination ht + hconv
  have hle := le_of_mul_le_mul_left hmul ht0
  have hδ' : δ / (‖y - x‖ + 1) * ‖y - x‖ ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (y - x)]
  linarith

/-- **Supporting inequality of a Fréchet supergradient.** For `u` concave on `s` and `x, y ∈ s`, a
Fréchet supergradient `p` of `u` at `x` satisfies `u y ≤ u x + p (y - x)`. No neighbourhood of `x`
is needed: `x` may lie on the boundary of `s`. -/
theorem _root_.ConcaveOn.le_add_of_mem_frechetSuperdifferential {s : Set V} (hu : ConcaveOn ℝ s u)
    (hx : x ∈ s) (hp : p ∈ frechetSuperdifferential u x) {y : V} (hy : y ∈ s) :
    u y ≤ u x + p (y - x) := by
  have hu' : ConvexOn ℝ s fun y ↦ -u y := hu.neg
  have h := hu'.add_le_of_mem_frechetSubdifferential (p := -p) hx
    (by rwa [frechetSubdifferential_neg, Set.neg_mem_neg]) hy
  rw [neg_apply] at h
  linarith

/-- For `u` convex on a neighbourhood `s` of `x`, the Fréchet subdifferential at `x` consists of
the subgradients of `u` on `s` at `x`. -/
theorem _root_.ConvexOn.mem_frechetSubdifferential_iff {s : Set V} (hu : ConvexOn ℝ s u)
    (hs : s ∈ 𝓝 x) :
    p ∈ frechetSubdifferential u x ↔ ∀ y ∈ s, u x + p (y - x) ≤ u y := by
  refine ⟨fun hp y hy ↦ hu.add_le_of_mem_frechetSubdifferential (mem_of_mem_nhds hs) hp hy,
    fun h ε hε ↦ ?_⟩
  filter_upwards [hs] with y hy
  linarith [h y hy, mul_nonneg hε.le (norm_nonneg (y - x))]

/-- For `u` concave on a neighbourhood `s` of `x`, the Fréchet superdifferential at `x` consists of
the `p` with `u y ≤ u x + p (y - x)` for every `y ∈ s`. -/
theorem _root_.ConcaveOn.mem_frechetSuperdifferential_iff {s : Set V} (hu : ConcaveOn ℝ s u)
    (hs : s ∈ 𝓝 x) :
    p ∈ frechetSuperdifferential u x ↔ ∀ y ∈ s, u y ≤ u x + p (y - x) := by
  have hu' : ConvexOn ℝ s fun y ↦ -u y := hu.neg
  have h := hu'.mem_frechetSubdifferential_iff (p := -p) hs
  rw [frechetSubdifferential_neg, Set.mem_neg, neg_neg] at h
  rw [h]
  refine forall₂_congr fun y _ ↦ ?_
  rw [neg_apply]
  constructor <;> intro h <;> linarith

/-- For `u` convex on all of `V`, the Fréchet subdifferential of `u` at `x` is the convex
subdifferential `TauCeti.subdifferential` for the dual pairing `(v, p) ↦ p v`. -/
theorem _root_.ConvexOn.mem_frechetSubdifferential_iff_mem_subdifferential
    (hu : ConvexOn ℝ univ u) :
    p ∈ frechetSubdifferential u x ↔
      p ∈ subdifferential (topDualPairing ℝ V).flip (fun y ↦ (u y : EReal)) x := by
  rw [hu.mem_frechetSubdifferential_iff univ_mem, mem_subdifferential_coe_iff]
  simp

/-- On a real inner product space, for `u` convex on all of the space, the functional
`⟪p, ·⟫ = innerSL ℝ p` lies in the Fréchet subdifferential of `u` at `x` exactly when `p` lies
in the convex subdifferential `TauCeti.subdifferential` for the inner product pairing. This only
describes the functionals of the form `⟪p, ·⟫`; on an incomplete space `D⁻u(x)` may contain
others. -/
theorem _root_.ConvexOn.innerSL_mem_frechetSubdifferential_iff {E : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {u : E → ℝ} {x p : E}
    (hu : ConvexOn ℝ univ u) :
    innerSL ℝ p ∈ frechetSubdifferential u x ↔
      p ∈ subdifferential (innerₗ E) (fun y ↦ (u y : EReal)) x := by
  rw [hu.mem_frechetSubdifferential_iff univ_mem, mem_subdifferential_coe_iff]
  simp only [mem_univ, true_implies, innerSL_apply_apply, innerₗ_apply_apply, real_inner_comm p]

/-! ### Differentiability -/

/-- The derivative of `u` at `x` lies in the superdifferential. -/
theorem _root_.HasFDerivAt.mem_frechetSuperdifferential (h : HasFDerivAt u p x) :
    p ∈ frechetSuperdifferential u x := fun _ hε ↦
  (h.isLittleO.def hε).mono fun y hy ↦ by
    rw [Real.norm_eq_abs, abs_le] at hy
    linarith [hy.2]

/-- The derivative of `u` at `x` lies in the subdifferential. -/
theorem _root_.HasFDerivAt.mem_frechetSubdifferential (h : HasFDerivAt u p x) :
    p ∈ frechetSubdifferential u x := fun _ hε ↦
  (h.isLittleO.def hε).mono fun y hy ↦ by
    rw [Real.norm_eq_abs, abs_le] at hy
    linarith [hy.1]

/-- An element of the superdifferential and an element of the subdifferential at the same point
are equal. In particular each of the two sets has at most one element when the other is
nonempty, and both are singletons when both are nonempty. -/
theorem eq_of_mem_frechetSuperdifferential_of_mem_frechetSubdifferential
    (hp : p ∈ frechetSuperdifferential u x) (hq : q ∈ frechetSubdifferential u x) : p = q := by
  -- `q - p` is a subgradient at `x` of the convex function `u - u = 0`.
  have hp' : -p ∈ frechetSubdifferential (fun y ↦ -u y) x := by simpa using hp
  have h : q - p ∈ frechetSubdifferential (fun _ : V ↦ (0 : ℝ)) x := by
    simpa [sub_eq_add_neg] using add_mem_frechetSubdifferential hq hp'
  rw [(convexOn_const 0 convex_univ).mem_frechetSubdifferential_iff univ_mem] at h
  ext w
  have h₁ := h (x + w) (mem_univ _)
  have h₂ := h (x - w) (mem_univ _)
  simp only [add_sub_cancel_left, sub_sub_cancel_left, map_neg, sub_apply, zero_add] at h₁ h₂
  linarith

/-- `p` is the Fréchet derivative of `u` at `x` exactly when it lies in both the superdifferential
and the subdifferential of `u` at `x`. -/
theorem hasFDerivAt_iff_mem_frechetSuperdifferential_and_mem_frechetSubdifferential :
    HasFDerivAt u p x ↔ p ∈ frechetSuperdifferential u x ∧ p ∈ frechetSubdifferential u x := by
  refine ⟨fun h ↦ ⟨h.mem_frechetSuperdifferential, h.mem_frechetSubdifferential⟩,
    fun ⟨h₁, h₂⟩ ↦ hasFDerivAt_iff_isLittleO.2 (Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_)⟩
  filter_upwards [h₁ ε hε, h₂ ε hε] with y hy₁ hy₂
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- If `u` has derivative `p` at `x` then its superdifferential at `x` is `{p}`. -/
theorem _root_.HasFDerivAt.frechetSuperdifferential_eq (h : HasFDerivAt u p x) :
    frechetSuperdifferential u x = {p} :=
  eq_singleton_iff_unique_mem.2 ⟨h.mem_frechetSuperdifferential, fun _ hq ↦
    eq_of_mem_frechetSuperdifferential_of_mem_frechetSubdifferential hq
      h.mem_frechetSubdifferential⟩

/-- If `u` has derivative `p` at `x` then its subdifferential at `x` is `{p}`. -/
theorem _root_.HasFDerivAt.frechetSubdifferential_eq (h : HasFDerivAt u p x) :
    frechetSubdifferential u x = {p} :=
  eq_singleton_iff_unique_mem.2 ⟨h.mem_frechetSubdifferential, fun _ hq ↦
    (eq_of_mem_frechetSuperdifferential_of_mem_frechetSubdifferential
      h.mem_frechetSuperdifferential hq).symm⟩

/-- At a point of differentiability the superdifferential is `{fderiv ℝ u x}`. -/
theorem _root_.DifferentiableAt.frechetSuperdifferential_eq (h : DifferentiableAt ℝ u x) :
    frechetSuperdifferential u x = {fderiv ℝ u x} :=
  h.hasFDerivAt.frechetSuperdifferential_eq

/-- At a point of differentiability the subdifferential is `{fderiv ℝ u x}`. -/
theorem _root_.DifferentiableAt.frechetSubdifferential_eq (h : DifferentiableAt ℝ u x) :
    frechetSubdifferential u x = {fderiv ℝ u x} :=
  h.hasFDerivAt.frechetSubdifferential_eq

/-- `u` is differentiable at `x` exactly when both its superdifferential and its subdifferential
at `x` are nonempty. -/
theorem differentiableAt_iff_nonempty_frechetSuperdifferential_and_nonempty_frechetSubdifferential :
    DifferentiableAt ℝ u x ↔
      (frechetSuperdifferential u x).Nonempty ∧ (frechetSubdifferential u x).Nonempty := by
  refine ⟨fun h ↦ ⟨⟨_, h.hasFDerivAt.mem_frechetSuperdifferential⟩,
    ⟨_, h.hasFDerivAt.mem_frechetSubdifferential⟩⟩, fun ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ ↦ ?_⟩
  obtain rfl := eq_of_mem_frechetSuperdifferential_of_mem_frechetSubdifferential hp hq
  exact (hasFDerivAt_iff_mem_frechetSuperdifferential_and_mem_frechetSubdifferential.2
    ⟨hp, hq⟩).differentiableAt

/-- Adding a function with derivative `q` at `x` translates the superdifferential by `q`. -/
theorem _root_.HasFDerivAt.mem_frechetSuperdifferential_add_iff (hv : HasFDerivAt v q x) :
    p ∈ frechetSuperdifferential (fun y ↦ u y + v y) x ↔
      p - q ∈ frechetSuperdifferential u x := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ by
    simpa using add_mem_frechetSuperdifferential hp hv.mem_frechetSuperdifferential⟩
  rw [sub_eq_add_neg]
  simpa using add_mem_frechetSuperdifferential hp hv.neg.mem_frechetSuperdifferential

/-- Adding a function with derivative `q` at `x` translates the subdifferential by `q`. -/
theorem _root_.HasFDerivAt.mem_frechetSubdifferential_add_iff (hv : HasFDerivAt v q x) :
    p ∈ frechetSubdifferential (fun y ↦ u y + v y) x ↔
      p - q ∈ frechetSubdifferential u x := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ by
    simpa using add_mem_frechetSubdifferential hp hv.mem_frechetSubdifferential⟩
  rw [sub_eq_add_neg]
  simpa using add_mem_frechetSubdifferential hp hv.neg.mem_frechetSubdifferential

/-! ### Test functions -/

/-- If `u - φ` has a local maximum at `x`, every superdifferential of `φ` at `x` is a
superdifferential of `u` at `x`. -/
theorem _root_.IsLocalMax.frechetSuperdifferential_subset
    (h : IsLocalMax (fun y ↦ u y - φ y) x) :
    frechetSuperdifferential φ x ⊆ frechetSuperdifferential u x := fun _ hp ε hε ↦ by
  filter_upwards [h, hp ε hε] with y hy hφy
  linarith

/-- If `u - φ` has a local minimum at `x`, every subdifferential of `φ` at `x` is a
subdifferential of `u` at `x`. -/
theorem _root_.IsLocalMin.frechetSubdifferential_subset
    (h : IsLocalMin (fun y ↦ u y - φ y) x) :
    frechetSubdifferential φ x ⊆ frechetSubdifferential u x := fun _ hp ε hε ↦ by
  filter_upwards [h, hp ε hε] with y hy hφy
  linarith

/-- If `u - φ` has a local maximum at `x` and `φ` has derivative `p` at `x`, then `p` is a
superdifferential of `u` at `x`. -/
theorem _root_.IsLocalMax.mem_frechetSuperdifferential (h : IsLocalMax (fun y ↦ u y - φ y) x)
    (hφ : HasFDerivAt φ p x) : p ∈ frechetSuperdifferential u x :=
  h.frechetSuperdifferential_subset hφ.mem_frechetSuperdifferential

/-- If `u - φ` has a local minimum at `x` and `φ` has derivative `p` at `x`, then `p` is a
subdifferential of `u` at `x`. -/
theorem _root_.IsLocalMin.mem_frechetSubdifferential (h : IsLocalMin (fun y ↦ u y - φ y) x)
    (hφ : HasFDerivAt φ p x) : p ∈ frechetSubdifferential u x :=
  h.frechetSubdifferential_subset hφ.mem_frechetSubdifferential

/-- **Test-function characterization of the superdifferential.** `p ∈ D⁺u(x)` exactly when there
is a function `φ` with derivative `p` at `x` such that `u - φ` has a local maximum at `x`. One can
take `φ y = max (u y) (u x + p (y - x))`. -/
theorem mem_frechetSuperdifferential_iff_exists_isLocalMax :
    p ∈ frechetSuperdifferential u x ↔
      ∃ φ : V → ℝ, HasFDerivAt φ p x ∧ IsLocalMax (fun y ↦ u y - φ y) x := by
  refine ⟨fun hp ↦ ?_, fun ⟨φ, hφ, h⟩ ↦ h.mem_frechetSuperdifferential hφ⟩
  have hφx : max (u x) (u x + p (x - x)) = u x := by simp [sub_self, map_zero]
  refine ⟨fun y ↦ max (u y) (u x + p (y - x)), ?_, Eventually.of_forall fun y ↦ ?_⟩
  · refine hasFDerivAt_iff_isLittleO.2 (Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_)
    filter_upwards [hp ε hε] with y hy
    rw [hφx, Real.norm_eq_abs, abs_le]
    constructor
    · linarith [le_max_right (u y) (u x + p (y - x)), mul_nonneg hε.le (norm_nonneg (y - x))]
    · linarith [max_le hy (le_add_of_nonneg_right (mul_nonneg hε.le (norm_nonneg (y - x))))]
  · beta_reduce
    rw [hφx, sub_self, sub_nonpos]
    exact le_max_left _ _

/-- **Test-function characterization of the subdifferential.** `p ∈ D⁻u(x)` exactly when there
is a function `φ` with derivative `p` at `x` such that `u - φ` has a local minimum at `x`. One can
take `φ y = min (u y) (u x + p (y - x))`. -/
theorem mem_frechetSubdifferential_iff_exists_isLocalMin :
    p ∈ frechetSubdifferential u x ↔
      ∃ φ : V → ℝ, HasFDerivAt φ p x ∧ IsLocalMin (fun y ↦ u y - φ y) x := by
  rw [← Set.neg_mem_neg, ← frechetSuperdifferential_neg,
    mem_frechetSuperdifferential_iff_exists_isLocalMax]
  refine ⟨fun ⟨φ, hφ, h⟩ ↦ ⟨fun y ↦ -φ y, neg_neg p ▸ hφ.neg, h.mono fun y hy ↦ ?_⟩,
    fun ⟨φ, hφ, h⟩ ↦ ⟨fun y ↦ -φ y, hφ.neg, h.mono fun y hy ↦ ?_⟩⟩ <;>
  · dsimp only at hy ⊢
    linarith

/-! ### The subdifferential of the seminorm at the origin -/

/-- The subdifferential of the norm at the origin is the closed unit ball of the dual space. -/
@[simp]
theorem frechetSubdifferential_norm_zero :
    frechetSubdifferential (fun y : V ↦ ‖y‖) 0 = Metric.closedBall 0 1 := by
  ext p
  rw [convexOn_univ_norm.mem_frechetSubdifferential_iff univ_mem, mem_closedBall_zero_iff]
  simp only [norm_zero, sub_zero, zero_add, mem_univ, true_implies]
  refine ⟨fun h ↦ p.opNorm_le_bound zero_le_one fun y ↦ ?_, fun h y ↦ ?_⟩
  · have hy := h (-y)
    rw [map_neg, norm_neg] at hy
    rw [Real.norm_eq_abs, abs_le, one_mul]
    constructor <;> linarith [h y]
  · exact (le_abs_self _).trans <| (Real.norm_eq_abs (p y) ▸ p.le_opNorm y).trans <|
      mul_le_of_le_one_left (norm_nonneg y) h

end Seminormed

section Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {u : V → ℝ}

/-! ### Density -/

/-- For `u` continuous on an open subset `Ω` of a finite-dimensional space, the points of `Ω` at
which the superdifferential of `u` is nonempty are dense in `Ω`. -/
theorem _root_.ContinuousOn.subset_closure_setOf_nonempty_frechetSuperdifferential
    [FiniteDimensional ℝ V] {Ω : Set V} (hu : ContinuousOn u Ω) (hΩ : IsOpen Ω) :
    Ω ⊆ closure {x | x ∈ Ω ∧ (frechetSuperdifferential u x).Nonempty} := by
  -- Near `x₀`, maximize `u` minus a steep Euclidean paraboloid over a small closed Euclidean
  -- ball: the paraboloid makes the maximum interior, where it is a local maximum.
  intro x₀ hx₀
  refine mem_closure_iff_nhds.2 fun U hU ↦ ?_
  obtain ⟨r, hr, hrU⟩ :=
    Euclidean.nhds_basis_closedBall.mem_iff.1 (inter_mem hU (hΩ.mem_nhds hx₀))
  have hK : IsCompact (Euclidean.closedBall x₀ r) := Euclidean.isCompact_closedBall
  have hx₀K : x₀ ∈ Euclidean.closedBall x₀ r := by
    simp [Euclidean.closedBall, Euclidean.dist, hr.le]
  have huK : ContinuousOn u (Euclidean.closedBall x₀ r) :=
    hu.mono (hrU.trans inter_subset_right)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn huK
  set c := (2 * M + 1) / r ^ 2
  set φ : V → ℝ := fun z ↦ c * ‖toEuclidean z - toEuclidean x₀‖ ^ 2
  have hφ : Differentiable ℝ φ :=
    ((toEuclidean.differentiable.sub_const _).norm_sq ℝ).const_mul c
  have hφK (z : V) (hz : Euclidean.dist z x₀ = r) : φ z = 2 * M + 1 := by
    rw [Euclidean.dist, dist_eq_norm] at hz
    simp only [φ, c, hz]
    field_simp
  obtain ⟨y, hyK, hmax⟩ := hK.exists_isMaxOn ⟨x₀, hx₀K⟩
    (huK.sub hφ.continuous.continuousOn)
  have hyK' : Euclidean.dist y x₀ ≤ r := by simpa [Euclidean.closedBall] using hyK
  have hy : Euclidean.dist y x₀ < r := by
    refine hyK'.lt_of_ne fun hyr ↦ ?_
    have h₀ : u x₀ - φ x₀ ≤ u y - φ y := hmax hx₀K
    have hM₀ := abs_le.1 (Real.norm_eq_abs _ ▸ hM x₀ hx₀K)
    have hMy := abs_le.1 (Real.norm_eq_abs _ ▸ hM y hyK)
    have hφ₀ : φ x₀ = 0 := by simp [φ]
    rw [hφ₀, hφK y hyr] at h₀
    linarith
  have hloc : IsLocalMax (fun z ↦ u z - φ z) y := hmax.isLocalMax <|
    mem_of_superset (Euclidean.isOpen_ball.mem_nhds hy) Euclidean.ball_subset_closedBall
  exact ⟨y, hrU hyK |>.1, hrU hyK |>.2, _, hloc.mem_frechetSuperdifferential (hφ y).hasFDerivAt⟩

/-- For `u` continuous on an open subset `Ω` of a finite-dimensional space, the points of `Ω` at
which the subdifferential of `u` is nonempty are dense in `Ω`. -/
theorem _root_.ContinuousOn.subset_closure_setOf_nonempty_frechetSubdifferential
    [FiniteDimensional ℝ V] {Ω : Set V} (hu : ContinuousOn u Ω) (hΩ : IsOpen Ω) :
    Ω ⊆ closure {x | x ∈ Ω ∧ (frechetSubdifferential u x).Nonempty} := by
  have hu' : ContinuousOn (fun y ↦ -u y) Ω := hu.neg
  simpa using hu'.subset_closure_setOf_nonempty_frechetSuperdifferential hΩ

/-! ### The norm at the origin -/

/-- On a nontrivial space the superdifferential of the norm at the origin is empty. -/
@[simp]
theorem frechetSuperdifferential_norm_zero [Nontrivial V] :
    frechetSuperdifferential (fun y : V ↦ ‖y‖) 0 = ∅ :=
  eq_empty_of_forall_notMem fun p hp ↦ not_differentiableAt_norm_zero V <|
    differentiableAt_iff_nonempty_frechetSuperdifferential_and_nonempty_frechetSubdifferential.2
      ⟨⟨p, hp⟩, ⟨0, by simp⟩⟩

end Normed

end TauCeti
