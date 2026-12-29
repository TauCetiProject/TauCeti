/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.MulAction
import TauCeti.Topology.MetricSpace.Equicontinuity

/-!
# Lipschitz constants of multiplication and commutators in seminormed rings

In a nonunital seminormed ring `A`, left and right multiplication by a fixed element `a : A` are
`‖a‖₊`-Lipschitz (`TauCeti.lipschitzWith_mul_left` and `TauCeti.lipschitzWith_mul_right`),
specializing `lipschitzWith_smul` via `NonUnitalSeminormedRing.isBoundedSMul` and
`NonUnitalSeminormedRing.isBoundedSMulOpposite` (and dual to `antilipschitzWith_mul_left` and
`antilipschitzWith_mul_right` for strictly multiplicative norms). Subtracting the two gives a
`(2 * ‖a‖₊)`-Lipschitz bound for the commutator map `b ↦ a * b - b * a`
(`TauCeti.lipschitzWith_commutator_left`). Along any filter eventually contained in the closed unit
ball, and more generally along any filter eventually bounded in norm by `K`, left and right
multiplication are eventually `K`-Lipschitz (`TauCeti.eventually_lipschitzWith_mul_left` and
`TauCeti.eventually_lipschitzWith_mul_right`), and the commutator maps `a ↦ e * a - a * e` are
eventually `(2 * K)`-Lipschitz (`TauCeti.eventually_lipschitzWith_commutator_left`), so commutator
convergence to `0` extends from a subset `sA` to `closure sA`
(`TauCeti.tendsto_commutator_of_mem_closure`). Similarly, left and right approximate-unit
convergence `e * y → y` and `y * e → y` extend from a subset `s` to `closure s`
(`TauCeti.tendsto_mul_right_of_mem_closure` and `TauCeti.tendsto_mul_left_of_mem_closure`).
In particular, `e * h → h` extends to `e * x → x` for every `x ∈ closure (h * A)`, and
`h * e → h` to `x * e → x` for every `x ∈ closure (A * h)`
(`TauCeti.tendsto_mul_right_of_mem_closure_range_mul_left` and
`TauCeti.tendsto_mul_left_of_mem_closure_range_mul_right`); for a strictly positive element `h`
of a C⋆-algebra these closures are the whole algebra.

A positive norm lower bound makes left multiplication antilipschitz
(`TauCeti.antilipschitzWith_mul_left_of_bound`). On a complete normed ring this gives a closed
embedding (`TauCeti.isClosedEmbedding_mul_left_of_bound`). The corresponding right multiplication
results are `TauCeti.antilipschitzWith_mul_right_of_bound` and
`TauCeti.isClosedEmbedding_mul_right_of_bound`.
-/

public section

open Filter Topology
open scoped NNReal

namespace TauCeti

variable {A : Type*} [NonUnitalSeminormedRing A]

/-- Left multiplication `(a * ·)` in a seminormed ring is `‖a‖₊`-Lipschitz. -/
theorem lipschitzWith_mul_left (a : A) : LipschitzWith ‖a‖₊ (a * ·) := fun x y => by
  simpa only [smul_eq_mul] using lipschitzWith_smul a x y

/-- Right multiplication `(· * a)` in a seminormed ring is `‖a‖₊`-Lipschitz. -/
theorem lipschitzWith_mul_right (a : A) : LipschitzWith ‖a‖₊ (· * a) := fun x y => by
  simpa only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, MulOpposite.nnNorm_op] using
    lipschitzWith_smul (MulOpposite.op a) x y

/-- Taking the commutator `b ↦ a * b - b * a` with a fixed left factor `a` in a seminormed ring is
`(2 * ‖a‖₊)`-Lipschitz. -/
theorem lipschitzWith_commutator_left (a : A) :
    LipschitzWith (2 * ‖a‖₊) (fun b => a * b - b * a) :=
  two_mul ‖a‖₊ ▸ (lipschitzWith_mul_left a).sub (lipschitzWith_mul_right a)

/-- If elements along a filter `l` eventually satisfy `‖e‖₊ ≤ K`, then the left-multiplication
maps `(e * ·)` are eventually `K`-Lipschitz along `l`. -/
theorem eventually_lipschitzWith_mul_left {l : Filter A} {K : ℝ≥0} (hnorm : ∀ᶠ e in l, ‖e‖₊ ≤ K) :
    ∀ᶠ e in l, LipschitzWith K (e * ·) :=
  hnorm.mono fun e he => (lipschitzWith_mul_left e).weaken he

/-- If elements along a filter `l` eventually satisfy `‖e‖₊ ≤ K`, then the right-multiplication
maps `(· * e)` are eventually `K`-Lipschitz along `l`. -/
theorem eventually_lipschitzWith_mul_right {l : Filter A} {K : ℝ≥0}
    (hnorm : ∀ᶠ e in l, ‖e‖₊ ≤ K) :
    ∀ᶠ e in l, LipschitzWith K (· * e) :=
  hnorm.mono fun e he => (lipschitzWith_mul_right e).weaken he

/-- If elements along a filter `l` eventually satisfy `‖e‖₊ ≤ K`, then the commutator maps
`a ↦ e * a - a * e` are eventually `(2 * K)`-Lipschitz along `l`. -/
theorem eventually_lipschitzWith_commutator_left {l : Filter A} {K : ℝ≥0}
    (hnorm : ∀ᶠ e in l, ‖e‖₊ ≤ K) :
    ∀ᶠ e in l, LipschitzWith (2 * K) (fun a => e * a - a * e) :=
  hnorm.mono fun e he => (lipschitzWith_commutator_left e).weaken (by gcongr)

/-- If elements along a filter `l` eventually satisfy `‖e‖₊ ≤ K` and `e * y → y` for `y` in a
subset `s`, then `e * x → x` for every `x ∈ closure s`. -/
theorem tendsto_mul_right_of_mem_closure {l : Filter A} {K : ℝ≥0} (hnorm : ∀ᶠ e in l, ‖e‖₊ ≤ K)
    {s : Set A} (hs : ∀ y ∈ s, Tendsto (· * y) l (𝓝 y)) {x : A} (hx : x ∈ closure s) :
    Tendsto (· * x) l (𝓝 x) :=
  tendsto_of_mem_closure_of_lipschitzWith
    (eventually_lipschitzWith_mul_left hnorm) continuousWithinAt_id hs hx

/-- If elements along a filter `l` eventually satisfy `‖e‖₊ ≤ K` and `y * e → y` for `y` in a
subset `s`, then `x * e → x` for every `x ∈ closure s`. -/
theorem tendsto_mul_left_of_mem_closure {l : Filter A} {K : ℝ≥0} (hnorm : ∀ᶠ e in l, ‖e‖₊ ≤ K)
    {s : Set A} (hs : ∀ y ∈ s, Tendsto (y * ·) l (𝓝 y)) {x : A} (hx : x ∈ closure s) :
    Tendsto (x * ·) l (𝓝 x) :=
  tendsto_of_mem_closure_of_lipschitzWith
    (eventually_lipschitzWith_mul_right hnorm) continuousWithinAt_id hs hx

/-- If elements along a filter `l` eventually satisfy `‖e‖₊ ≤ K` and `e * h → h`, then
`e * x → x` for every `x ∈ closure (h * A)`. -/
theorem tendsto_mul_right_of_mem_closure_range_mul_left {l : Filter A} {K : ℝ≥0}
    (hnorm : ∀ᶠ e in l, ‖e‖₊ ≤ K) {h : A} (hh : Tendsto (· * h) l (𝓝 h)) {x : A}
    (hx : x ∈ closure (Set.range (h * ·))) :
    Tendsto (· * x) l (𝓝 x) :=
  tendsto_mul_right_of_mem_closure hnorm (by
    rintro _ ⟨b, rfl⟩
    simpa only [mul_assoc] using hh.mul_const b) hx

/-- If elements along a filter `l` eventually satisfy `‖e‖₊ ≤ K` and `h * e → h`, then
`x * e → x` for every `x ∈ closure (A * h)`. -/
theorem tendsto_mul_left_of_mem_closure_range_mul_right {l : Filter A} {K : ℝ≥0}
    (hnorm : ∀ᶠ e in l, ‖e‖₊ ≤ K) {h : A} (hh : Tendsto (h * ·) l (𝓝 h)) {x : A}
    (hx : x ∈ closure (Set.range (· * h))) :
    Tendsto (x * ·) l (𝓝 x) :=
  tendsto_mul_left_of_mem_closure hnorm (by
    rintro _ ⟨b, rfl⟩
    simpa only [mul_assoc] using hh.const_mul b) hx

/-- If elements along a filter `l` eventually satisfy `‖e‖₊ ≤ K` and commutators `e * b - b * e`
tend to `0` for `b` in a subset `sA`, then `e * a - a * e → 0` for every `a ∈ closure sA`. -/
theorem tendsto_commutator_of_mem_closure {l : Filter A} {K : ℝ≥0} (hnorm : ∀ᶠ e in l, ‖e‖₊ ≤ K)
    {sA : Set A} (hcomm : ∀ b ∈ sA, Tendsto (fun e => e * b - b * e) l (𝓝 0))
    {a : A} (ha : a ∈ closure sA) :
    Tendsto (fun e => e * a - a * e) l (𝓝 0) :=
  tendsto_of_mem_closure_of_lipschitzWith
    (eventually_lipschitzWith_commutator_left hnorm)
    continuousWithinAt_const hcomm ha

/-- A positive lower bound for left multiplication gives the reciprocal distance bound. -/
theorem antilipschitzWith_mul_left_of_bound {ξ : A} {c : ℝ} (hc : 0 < c)
    (h : ∀ a, c * ‖a‖ ≤ ‖ξ * a‖) :
    AntilipschitzWith ⟨c⁻¹, inv_nonneg.mpr hc.le⟩ (ξ * ·) :=
  AddMonoidHomClass.antilipschitz_of_bound (AddMonoidHom.mulLeft ξ)
    fun a ↦ (le_inv_mul_iff₀ hc).mpr (h a)

/-- A positive norm lower bound makes left multiplication a closed embedding. -/
theorem isClosedEmbedding_mul_left_of_bound {R : Type*} [NonUnitalNormedRing R] [CompleteSpace R]
    {ξ : R} {c : ℝ} (hc : 0 < c) (h : ∀ a, c * ‖a‖ ≤ ‖ξ * a‖) :
    IsClosedEmbedding (ξ * ·) :=
  (antilipschitzWith_mul_left_of_bound hc h).isClosedEmbedding
    (lipschitzWith_mul_left ξ).uniformContinuous

/-- A positive lower bound for right multiplication gives the reciprocal distance bound. -/
theorem antilipschitzWith_mul_right_of_bound {ξ : A} {c : ℝ} (hc : 0 < c)
    (h : ∀ a, c * ‖a‖ ≤ ‖a * ξ‖) :
    AntilipschitzWith ⟨c⁻¹, inv_nonneg.mpr hc.le⟩ (· * ξ) :=
  AddMonoidHomClass.antilipschitz_of_bound (AddMonoidHom.mulRight ξ)
    fun a ↦ (le_inv_mul_iff₀ hc).mpr (h a)

/-- A positive norm lower bound makes right multiplication a closed embedding. -/
theorem isClosedEmbedding_mul_right_of_bound {R : Type*} [NonUnitalNormedRing R] [CompleteSpace R]
    {ξ : R} {c : ℝ} (hc : 0 < c) (h : ∀ a, c * ‖a‖ ≤ ‖a * ξ‖) :
    IsClosedEmbedding (· * ξ) :=
  (antilipschitzWith_mul_right_of_bound hc h).isClosedEmbedding
    (lipschitzWith_mul_right ξ).uniformContinuous

end TauCeti
