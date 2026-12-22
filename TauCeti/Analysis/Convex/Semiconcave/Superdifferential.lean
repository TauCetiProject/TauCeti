/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Strong.Basic
public import TauCeti.Analysis.Calculus.FrechetSubdifferential
public import TauCeti.Analysis.Convex.Alexandrov
import Mathlib.Analysis.Convex.Strong.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.FrechetSubdifferential.Differentiability
import TauCeti.Analysis.Convex.Semiconcave.Basic
import TauCeti.Analysis.Convex.Subdifferential.Nonempty
import TauCeti.Analysis.InnerProductSpace.Calculus

/-!
# Superdifferentials and regularity of semiconcave functions

Semiconcavity with constant `C` on a convex set `s` of a real inner product space is
`StrongConcaveOn s (-C) u`, as in `TauCeti.Analysis.Convex.Semiconcave.Basic`; every statement
here is for an arbitrary modulus `m`, so it covers semiconcave (`m = -C`), concave (`m = 0`) and
strongly concave (`m > 0`) functions at once. Such a `u` is `v - m / 2 * ‖·‖ ^ 2` with `v`
concave, and the smooth correction shifts the Fréchet superdifferential `D⁺u(x)` by
`m • ⟪x, ·⟫`. This transfers to `u` the first-order regularity of concave functions:

* at a point `x ∈ s`, every `p ∈ D⁺u(x)` is the slope of a paraboloid
  `y ↦ u x + p (y - x) - m / 2 * ‖y - x‖ ^ 2` lying above `u` on `s`, and when `s` is a
  neighbourhood of `x` the slopes of such paraboloids are exactly the elements of `D⁺u(x)`;
* `D⁺u(x)` is nonempty when `s` is a neighbourhood of `x` and `u` is continuous at `x`, and in
  finite dimension that continuity is automatic (`StrongConcaveOn.locallyLipschitzOn_interior`);
* in finite dimension, `u` is differentiable at a point of which `s` is a neighbourhood exactly
  when `D⁺u(x)` has at most one element, by Rockafellar's criterion
  `ConcaveOn.differentiableAt_iff_subsingleton_frechetSuperdifferential`;
* the superdifferential is monotone up to the modulus: `m ‖x - y‖ ^ 2 ≤ (q - p) (x - y)` for
  `x, y ∈ s`, `p ∈ D⁺u(x)` and `q ∈ D⁺u(y)`.

It also transfers Alexandrov's theorem `ConvexOn.ae_existsUnique_isPositive_isLittleO`: on a
finite-dimensional space, a semiconcave function has, almost everywhere on `s`, a second-order
Taylor expansion whose Hessian `A` satisfies `A ≤ C`.

These are the properties through which semiconcavity enters the theory of Hamilton–Jacobi
equations: in finite dimension a semiconcave function has a supergradient at every interior point
of its domain, so wherever it can be touched from below by a differentiable function at such a
point it is differentiable there.

## Main results

* `StrongConcaveOn.le_of_mem_frechetSuperdifferential`: for `x, y ∈ s` and `p ∈ D⁺u(x)`,
  `u y ≤ u x + p (y - x) - m / 2 * ‖y - x‖ ^ 2`.
* `StrongConcaveOn.mem_frechetSuperdifferential_iff`: if `s` is a neighbourhood of `x`, then
  `p ∈ D⁺u(x)` exactly when this holds for every `y ∈ s`.
* `StrongConcaveOn.nonempty_frechetSuperdifferential_of_continuousAt`: `D⁺u(x)` is nonempty if `s`
  is a neighbourhood of `x` and `u` is continuous at `x`; and
  `StrongConcaveOn.nonempty_frechetSuperdifferential`: in finite dimension it is nonempty at every
  interior point of `s`.
* `StrongConcaveOn.differentiableAt_iff_subsingleton_frechetSuperdifferential`: in finite
  dimension, differentiability at an interior point of `s` is uniqueness of the supergradient.
* `StrongConcaveOn.le_apply_sub_of_mem_frechetSuperdifferential`: the monotonicity inequality at
  points of `s`.
* `StrongConcaveOn.ae_existsUnique_isPositive_isLittleO`: Alexandrov's theorem in finite
  dimension.

## References

* P. Cannarsa, C. Sinestrari, *Semiconcave Functions, Hamilton–Jacobi Equations, and Optimal
  Control*, Birkhäuser, 2004, Proposition 2.1.5 and §3.3 (Propositions 3.3.1 and 3.3.4,
  Theorem 2.3.1(d)).
* L. C. Evans, *Partial Differential Equations*, 2nd ed., §3.3.3 and §10.1.
-/

public section

open Filter Set MeasureTheory Asymptotics
open scoped Topology InnerProductSpace

namespace TauCeti

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : Set E} {u : E → ℝ}
  {m : ℝ} {x y : E} {p q : E →L[ℝ] ℝ}

/-- Adding `m / 2 * ‖·‖ ^ 2` shifts the superdifferential at `x` by `m • ⟪x, ·⟫`. -/
private theorem mem_frechetSuperdifferential_iff_add_mul_norm_sq :
    p ∈ frechetSuperdifferential u x ↔
      p + m • innerSL ℝ x ∈ frechetSuperdifferential (fun y ↦ u y + m / 2 * ‖y‖ ^ 2) x := by
  rw [(hasFDerivAt_div_two_mul_norm_sq m x).mem_frechetSuperdifferential_add_iff,
    add_sub_cancel_right]

/-- The paraboloid inequality for `u` is the supporting inequality for `u + m / 2 * ‖·‖ ^ 2` with
the slope shifted by `m • ⟪x, ·⟫`. -/
private theorem le_add_sub_iff_add_mul_norm_sq_le (u : E → ℝ) (m : ℝ) (x y : E) (p : E →L[ℝ] ℝ) :
    u y ≤ u x + p (y - x) - m / 2 * ‖y - x‖ ^ 2 ↔
      u y + m / 2 * ‖y‖ ^ 2 ≤ u x + m / 2 * ‖x‖ ^ 2 + (p + m • innerSL ℝ x) (y - x) := by
  have h : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have hx : ⟪x, x⟫_ℝ = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
  simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, inner_sub_right, hx]
  constructor <;> intro h'
  · linear_combination h' - m / 2 * h
  · linear_combination h' + m / 2 * h

/-- **Supporting paraboloids of a semiconcave function.** If `u` satisfies `StrongConcaveOn s m u`,
`x, y ∈ s` and `p ∈ D⁺u(x)`, then `u y ≤ u x + p (y - x) - m / 2 * ‖y - x‖ ^ 2`. No neighbourhood
of `x` is needed: `x` may lie on the boundary of `s`. For a semiconcave function with constant `C`,
that is `m = -C`, the paraboloid is `u x + p (y - x) + C / 2 * ‖y - x‖ ^ 2`. -/
theorem _root_.StrongConcaveOn.le_of_mem_frechetSuperdifferential (hu : StrongConcaveOn s m u)
    (hx : x ∈ s) (hp : p ∈ frechetSuperdifferential u x) (hy : y ∈ s) :
    u y ≤ u x + p (y - x) - m / 2 * ‖y - x‖ ^ 2 :=
  (le_add_sub_iff_add_mul_norm_sq_le u m x y p).2 <|
    (strongConcaveOn_iff_convex.1 hu).le_add_of_mem_frechetSuperdifferential hx
      (mem_frechetSuperdifferential_iff_add_mul_norm_sq.1 hp) hy

/-- **Supergradients of a semiconcave function.** If `u` satisfies `StrongConcaveOn s m u` on a
neighbourhood `s` of `x`, then `p ∈ D⁺u(x)` exactly when the paraboloid
`y ↦ u x + p (y - x) - m / 2 * ‖y - x‖ ^ 2` lies above `u` on `s`. For a semiconcave function with
constant `C`, that is `m = -C`, the paraboloid is `u x + p (y - x) + C / 2 * ‖y - x‖ ^ 2`. -/
theorem _root_.StrongConcaveOn.mem_frechetSuperdifferential_iff (hu : StrongConcaveOn s m u)
    (hs : s ∈ 𝓝 x) :
    p ∈ frechetSuperdifferential u x ↔
      ∀ y ∈ s, u y ≤ u x + p (y - x) - m / 2 * ‖y - x‖ ^ 2 := by
  rw [mem_frechetSuperdifferential_iff_add_mul_norm_sq,
    (strongConcaveOn_iff_convex.1 hu).mem_frechetSuperdifferential_iff hs]
  exact forall₂_congr fun y _ ↦ (le_add_sub_iff_add_mul_norm_sq_le u m x y p).symm

/-- The superdifferential of a function with `StrongConcaveOn s m u` is monotone up to the
modulus: if `x, y ∈ s`, `p ∈ D⁺u(x)` and `q ∈ D⁺u(y)`, then
`m * ‖x - y‖ ^ 2 ≤ q (x - y) - p (x - y)`. For a semiconcave function with constant `C` this is
`(p - q) (x - y) ≤ C * ‖x - y‖ ^ 2`. -/
theorem _root_.StrongConcaveOn.le_apply_sub_of_mem_frechetSuperdifferential
    (hu : StrongConcaveOn s m u) (hx : x ∈ s) (hy : y ∈ s)
    (hp : p ∈ frechetSuperdifferential u x) (hq : q ∈ frechetSuperdifferential u y) :
    m * ‖x - y‖ ^ 2 ≤ q (x - y) - p (x - y) := by
  have h₁ := hu.le_of_mem_frechetSuperdifferential hx hp hy
  have h₂ := hu.le_of_mem_frechetSuperdifferential hy hq hx
  rw [← neg_sub x y, map_neg, norm_neg] at h₁
  linarith

/-- A function with `StrongConcaveOn s m u` on a neighbourhood `s` of `x` has a supergradient at
`x` if it is continuous at `x`. In finite dimension the continuity is automatic, see
`StrongConcaveOn.nonempty_frechetSuperdifferential`. -/
theorem _root_.StrongConcaveOn.nonempty_frechetSuperdifferential_of_continuousAt
    (hu : StrongConcaveOn s m u) (hs : s ∈ 𝓝 x) (hc : ContinuousAt u x) :
    (frechetSuperdifferential u x).Nonempty := by
  have hv := strongConcaveOn_iff_convex.1 hu
  obtain ⟨ℓ, hℓ⟩ := hv.exists_continuousLinearMap_le_add hs (hc.add (by fun_prop))
  refine ⟨ℓ - m • innerSL ℝ x, mem_frechetSuperdifferential_iff_add_mul_norm_sq (m := m) |>.2 ?_⟩
  rw [sub_add_cancel]
  exact (hv.mem_frechetSuperdifferential_iff hs).2 hℓ

/-- The second-order remainder of `u` at `x` with Hessian `A` is minus that of
`w = -(u + m / 2 * ‖·‖ ^ 2)` with Hessian `-m • id - A`, once the derivatives match. -/
private theorem remainder_eq_neg {w : E → ℝ} (hw : ∀ y, w y = -(u y + m / 2 * ‖y‖ ^ 2))
    {g g' : E} (hg : ∀ h, ⟪g, h⟫_ℝ = -⟪g', h⟫_ℝ - m * ⟪x, h⟫_ℝ) (A : E →L[ℝ] E) (x' : E) :
    u x' - u x - ⟪g, x' - x⟫_ℝ - ⟪A (x' - x), x' - x⟫_ℝ / 2 =
      -(w x' - w x - ⟪g', x' - x⟫_ℝ -
        ⟪(-m • ContinuousLinearMap.id ℝ E - A) (x' - x), x' - x⟫_ℝ / 2) := by
  have hx : ⟪x, x⟫_ℝ = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
  have hx' : ⟪x', x'⟫_ℝ = ‖x'‖ ^ 2 := real_inner_self_eq_norm_sq x'
  simp only [hw, hg, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
    real_inner_smul_left, inner_sub_right, real_inner_comm x x', hx, hx']
  ring

end InnerProduct

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {s : Set E} {u : E → ℝ} {m : ℝ} {x : E}

/-- A function with `StrongConcaveOn s m u` on a finite-dimensional real inner product space has a
supergradient at every interior point of `s`. -/
theorem _root_.StrongConcaveOn.nonempty_frechetSuperdifferential (hu : StrongConcaveOn s m u)
    (hs : s ∈ 𝓝 x) : (frechetSuperdifferential u x).Nonempty :=
  hu.nonempty_frechetSuperdifferential_of_continuousAt hs
    (hu.locallyLipschitzOn_interior.continuousOn.continuousAt (interior_mem_nhds.2 hs))

/-- **Differentiability of semiconcave functions.** A function with `StrongConcaveOn s m u` on a
neighbourhood `s` of `x` in a finite-dimensional real inner product space is differentiable at `x`
exactly when it has at most one supergradient at `x`. Since `D⁺u(x)` is nonempty
(`StrongConcaveOn.nonempty_frechetSuperdifferential`), this says that `u` is differentiable at
`x` exactly when `D⁺u(x)` is a singleton, which is then `{fderiv ℝ u x}`. -/
theorem _root_.StrongConcaveOn.differentiableAt_iff_subsingleton_frechetSuperdifferential
    (hu : StrongConcaveOn s m u) (hs : s ∈ 𝓝 x) :
    DifferentiableAt ℝ u x ↔ (frechetSuperdifferential u x).Subsingleton := by
  refine ⟨fun h ↦ h.frechetSuperdifferential_eq ▸ subsingleton_singleton, fun h ↦ ?_⟩
  have hc : ConcaveOn ℝ s fun y ↦ u y + m / 2 * ‖y‖ ^ 2 := strongConcaveOn_iff_convex.1 hu
  have hv := (hc.differentiableAt_iff_subsingleton_frechetSuperdifferential hs).2
    fun a ha b hb ↦ by
      have ha' : a - m • innerSL ℝ x ∈ frechetSuperdifferential u x :=
        mem_frechetSuperdifferential_iff_add_mul_norm_sq.2 (by rwa [sub_add_cancel])
      have hb' : b - m • innerSL ℝ x ∈ frechetSuperdifferential u x :=
        mem_frechetSuperdifferential_iff_add_mul_norm_sq.2 (by rwa [sub_add_cancel])
      exact sub_left_inj.1 (h ha' hb')
  exact (hv.sub (hasFDerivAt_div_two_mul_norm_sq m x).differentiableAt).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by simp)

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Alexandrov's theorem for semiconcave functions.** Let `u` satisfy `StrongConcaveOn s m u` on
a set `s` of a finite-dimensional real inner product space with an additive Haar measure `μ`. At
`μ`-almost every point `x` of `s`, `u` is differentiable and has a second-order Taylor expansion
`u x' = u x + ⟪∇u x, x' - x⟫ + ⟪A (x' - x), x' - x⟫ / 2 + o(‖x' - x‖ ^ 2)` with `A ≤ -m`, that is
with `-m • id - A` positive; `A` is the only operator with both properties. For a semiconcave
function with constant `C` the bound is `A ≤ C`. -/
theorem _root_.StrongConcaveOn.ae_existsUnique_isPositive_isLittleO (hu : StrongConcaveOn s m u) :
    ∀ᵐ x ∂μ, x ∈ s → DifferentiableAt ℝ u x ∧ ∃! A : E →L[ℝ] E,
      (-m • ContinuousLinearMap.id ℝ E - A).IsPositive ∧
      (fun x' => u x' - u x - ⟪gradient u x, x' - x⟫_ℝ - ⟪A (x' - x), x' - x⟫_ℝ / 2)
        =o[𝓝 x] fun x' => ‖x' - x‖ ^ 2 := by
  set w : E → ℝ := fun y ↦ -(u y + m / 2 * ‖y‖ ^ 2)
  have hw : ∀ y, w y = -(u y + m / 2 * ‖y‖ ^ 2) := fun _ ↦ rfl
  have hwc : ConvexOn ℝ s w := (strongConcaveOn_iff_convex.1 hu).neg
  filter_upwards [hwc.ae_existsUnique_isPositive_isLittleO (μ := μ)] with x hx hxs
  obtain ⟨hwd, B, ⟨hB, hBT⟩, hBuniq⟩ := hx hxs
  -- `u = -w - m / 2 * ‖·‖ ^ 2`, so the derivative of `u` is `-Dw - m • ⟪x, ·⟫`.
  have hud : HasFDerivAt u (-fderiv ℝ w x - m • innerSL ℝ x) x :=
    (hwd.hasFDerivAt.neg.sub (hasFDerivAt_div_two_mul_norm_sq m x)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp only [Pi.neg_apply, Pi.sub_apply, hw]; ring)
  have hg : ∀ h, ⟪gradient u x, h⟫_ℝ = -⟪gradient w x, h⟫_ℝ - m * ⟪x, h⟫_ℝ := fun h ↦ by
    simp only [inner_gradient_left, hud.fderiv, sub_apply, neg_apply, smul_apply,
      innerSL_apply_apply, smul_eq_mul]
  refine ⟨hud.differentiableAt, -m • ContinuousLinearMap.id ℝ E - B, ⟨by simpa using hB, ?_⟩,
    fun A ⟨hA, hAT⟩ ↦ ?_⟩
  · simpa only [remainder_eq_neg hw hg, sub_sub_cancel] using hBT.neg_left
  · have hA' := hBuniq _ ⟨hA, by simpa only [remainder_eq_neg hw hg, neg_neg]
      using hAT.neg_left⟩
    rw [← hA', sub_sub_cancel]

end FiniteDimensional

end TauCeti
