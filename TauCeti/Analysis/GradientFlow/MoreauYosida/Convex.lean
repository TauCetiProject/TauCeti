/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.GradientFlow.GeodesicConvex
public import TauCeti.Analysis.GradientFlow.MoreauYosida.Existence
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Topology.MetricSpace.Pseudo.LowerBound
import TauCeti.Topology.MetricSpace.Pseudo.Cauchy

/-!
# The discrete variational inequality and resolvent existence for convex energies

Let `φ : X → EReal` be an energy on a pseudometric space, `m : ℝ` and `τ > 0` a time step. The
convexity hypothesis under which Ambrosio–Gigli–Savaré prove that minimizing movements converge to
the `EVI_m` gradient flow (their Assumption 4.0.1) is that the penalized energies of the resolvent
are uniformly convex along some curve: for every base point `w` and any two points `v₀`, `v₁` of
the effective domain `{x | φ x ≠ ⊤}` there is a curve `γ` from `v₀` to `v₁` along which

`z ↦ φ z + d(w, z)² / (2τ)` is `(m + 1 / τ)`-convex

This condition at a single base point `w` is `TauCeti.PenalizedConvexAt m τ φ w`, and
`TauCeti.PenalizedConvex m τ φ` asks it at every `w : X`, in the effective domain or not. The
results below ask it only at the base points of the resolvent steps that they concern, so that the
convergence theorems of `TauCeti.Analysis.GradientFlow.EVI.MinimizingMovement` need it only in the
effective domain. Penalized convexity at every base point holds when `φ` is `m`-geodesically convex
on a CAT(0) space, where the squared distance from `w` is `2`-convex along every geodesic
(`TauCeti.GeodesicallyConvex.penalizedConvex`). On the quadratic Wasserstein space it holds at the
base point `w` when `φ` is `m`-convex along generalized geodesics based at `w` and `1 + m τ ≥ 0`
(`TauCeti.GeneralizedGeodesicallyConvex.penalizedConvexAt`). Ordinary geodesic convexity is not
enough in general, because the squared distance from a point need not be convex along geodesics.

If `φ` is penalized convex at the base point `x`, then a resolvent step `y ∈ J_τ x` satisfies the
*discrete variational inequality*
(`TauCeti.PenalizedConvexAt.apply_add_le_of_mem_moreauYosidaResolvent`): for every `v`,

`φ y + d(x, y)² / (2τ) + d(y, v)² / (2τ) + (m / 2) d(y, v)² ≤ φ v + d(x, v)² / (2τ)`.

The penalized energy at `x` is smallest at `y`, so it grows at least quadratically along the curve
from `y` to `v` (`TauCeti.ConvexAlong.apply_add_le_of_forall_le`). Read as
`(d(y, v)² - d(x, v)²) / (2τ) + (m / 2) d(y, v)² ≤ φ v - φ y - d(x, y)² / (2τ)`, this is the
implicit Euler discretization of the evolution variational inequality
`(1/2) d/dt d(u t, v)² + (m / 2) d(u t, v)² ≤ φ v - φ (u t)` (`TauCeti.IsEVISolution`). On a
metric space, when `1 + m τ > 0` and `φ` never takes the value `⊥` and is finite somewhere, the
resolvent has at most one point (`TauCeti.PenalizedConvexAt.subsingleton_moreauYosidaResolvent`).

Along a minimizing movement sequence `U` with `U (n + 1) ∈ J_τ (U n)`, for an energy which is
penalized convex at the points `U n`, the discrete variational inequality reads
`r d(U (n + 1), v)² - d(U n, v)² ≤ 2τ (φ v - φ (U (n + 1)))` with `r = 1 + m τ`. When `r ≥ 0`,
multiplying by `r ^ n` and summing, with the energy nonincreasing, gives the discrete integrated
inequality (`TauCeti.pow_mul_dist_sq_sub_le_of_penalizedConvexAt`)

`r ^ N d(U N, v)² / 2 - d(U 0, v)² / 2 ≤ τ (∑_{n < N} r ^ n) (φ v - φ (U N))`.

This is the discrete form of the integrated evolution variational inequality
`TauCeti.IsEVISolution.exp_mul_dist_sq_sub_le`: `r ^ N` replaces `e^{m N τ}` and
`τ ∑_{n < N} r ^ n` replaces `∫₀^{Nτ} e^{m s} ds`. Still for `r ≥ 0`, it gives the energy
regularization estimate
`φ (U N) ≤ φ v + (d(U 0, v)² - r ^ N d(U N, v)²) / (2τ ∑_{n < N} r ^ n)` for `N ≥ 1`
(`TauCeti.apply_le_of_penalizedConvexAt`), which for `m = 0` is the rate
`φ (U N) ≤ φ v + d(U 0, v)² / (2 N τ)`, and the weighted distance estimate
`r ^ N d(U N, v)² ≤ d(U 0, v)²` towards a point `v` of smaller energy, such as a minimizer of `φ`
(`TauCeti.pow_mul_dist_sq_le_of_penalizedConvexAt`). For `m > 0` and a fixed minimizer `v` of finite
energy, this is geometric convergence of the scheme to `v`. These are the a priori estimates on
which the convergence of minimizing movements to the `EVI_m` flow rests.

In a complete pseudometric space, lower semicontinuity, `(m + 1 / τ)`-convexity of the penalized
energy, `1 + m τ > 0`, and `φ_τ(x) ≠ ⊥` give existence of a resolvent step at `x` without compact
sublevels (`TauCeti.PenalizedConvexAt.moreauYosidaResolvent_nonempty`). Boundedness below of the
penalized energy at one base point for a larger time step gives existence of minimizing movement
sequences (`TauCeti.exists_forall_mem_moreauYosidaResolvent_of_penalizedConvexAt`). On a complete
metric space, an individual resolvent step is unique under the existence hypotheses if `φ` takes a
finite value somewhere (`TauCeti.PenalizedConvexAt.existsUnique_mem_moreauYosidaResolvent`).

An `m`-geodesically convex energy that is lower semicontinuous and finite at a point `x₀`
has `φ_τ(x) ≠ ⊥` at every base point `x` when `1 + m τ > 0`
(`TauCeti.GeodesicallyConvex.moreauYosida_ne_bot`,
`TauCeti.GeodesicallyConvex.exists_moreauYosida_ne_bot`). This follows from the lower-bound criteria
`TauCeti.iInf_ne_bot_of_eventually_le` and
`TauCeti.moreauYosida_ne_bot_of_lowerSemicontinuousAt`.

## Main definitions

* `TauCeti.PenalizedConvexAt m τ φ w`: the penalized energy `φ + d(w, ·)² / (2τ)` is
  `(m + 1 / τ)`-convex along some curve between any two points of finite energy.
* `TauCeti.PenalizedConvex m τ φ`: the same at every base point `w`.

## Main results

* `TauCeti.PenalizedConvexAt.apply_add_le_of_mem_moreauYosidaResolvent`: the discrete variational
  inequality.
* `TauCeti.PenalizedConvexAt.eq_of_mem_moreauYosidaResolvent` and
  `TauCeti.PenalizedConvexAt.subsingleton_moreauYosidaResolvent`: uniqueness of the resolvent step
  when `1 + m τ > 0`, for a resolvent step of finite energy, respectively for an energy that
  never takes the value `⊥` and is finite somewhere.
* `TauCeti.pow_mul_dist_sq_sub_le_of_penalizedConvexAt`: the discrete integrated evolution
  variational inequality along a minimizing movement sequence, when `1 + m τ ≥ 0`.
* `TauCeti.apply_le_of_penalizedConvexAt`: the discrete energy regularization estimate, when
  `1 + m τ ≥ 0`.
* `TauCeti.pow_mul_dist_sq_le_of_penalizedConvexAt`: the weighted distance estimate of a minimizing
  movement sequence towards points of smaller energy, when `1 + m τ ≥ 0`.
* `TauCeti.PenalizedConvexAt.moreauYosidaResolvent_nonempty`: existence of resolvent steps in
  complete pseudometric spaces under lower semicontinuity and `φ_τ(x) ≠ ⊥`.
* `TauCeti.PenalizedConvexAt.existsUnique_mem_moreauYosidaResolvent`: existence and uniqueness of
  an individual resolvent step in a complete metric space when the energy is finite somewhere.
* `TauCeti.exists_forall_mem_moreauYosidaResolvent_of_penalizedConvexAt`: existence of minimizing
  movement sequences given boundedness below of the penalized energy at a larger time step.
* `TauCeti.moreauYosida_ne_bot_of_lowerSemicontinuousAt`: coercivity (`φ_τ(x) ≠ ⊥` for
  `1 + m τ > 0`) from lower semicontinuity at a point of finite energy and positively convex
  interpolation of the penalized energy.
* `TauCeti.GeodesicallyConvex.penalizedConvex`: penalized convexity of `m`-geodesically convex
  energies on CAT(0) spaces.
* `TauCeti.GeodesicallyConvex.moreauYosida_ne_bot` and
  `TauCeti.GeodesicallyConvex.exists_moreauYosida_ne_bot`: coercivity of geodesically convex
  energies.
* `TauCeti.GeodesicallyConvex.moreauYosidaResolvent_nonempty` and
  `TauCeti.GeodesicallyConvex.exists_forall_mem_moreauYosidaResolvent`: existence of resolvent
  steps and minimizing movement sequences on complete CAT(0) pseudometric spaces for lower
  semicontinuous energies that never take the value `⊥`.
* `TauCeti.GeodesicallyConvex.existsUnique_mem_moreauYosidaResolvent`: existence and uniqueness
  of an individual resolvent step on a complete CAT(0) metric space under lower semicontinuity
  and finiteness at one point.

## References

* L. Ambrosio, N. Gigli, G. Savaré, *Gradient Flows in Metric Spaces and in the Space of
  Probability Measures*, 2nd ed., Birkhäuser 2008, Lemma 2.4.8, Assumption 4.0.1, Theorem 4.1.2,
  and Section 4.1.
-/

public section

open Filter Finset Set Topology
open scoped NNReal ENNReal

namespace TauCeti

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X] {m m' : ℝ} {τ : ℝ≥0} {φ : X → EReal} {x y v : X}

/-- The energy `φ` is *penalized convex at the base point `w`* with parameter `m` and time step
`τ`: for any two points `v₀`, `v₁` with `φ v₀ ≠ ⊤` and `φ v₁ ≠ ⊤` (energy `⊥` is allowed), some
curve `γ` from `v₀` to `v₁` makes the penalized energy `z ↦ φ z + d(w, z)² / (2τ)` of the resolvent
`(m + 1 / τ)`-convex along it. Assumption 4.0.1 of Ambrosio–Gigli–Savaré at the time step `τ` is
this condition at every `w` with `φ w ≠ ⊤`, stated there with the coefficient
`(1 + m τ) / τ = m + 1 / τ`. -/
def PenalizedConvexAt (m : ℝ) (τ : ℝ≥0) (φ : X → EReal) (w : X) : Prop :=
  ∀ ⦃v₀ v₁ : X⦄, φ v₀ ≠ ⊤ → φ v₁ ≠ ⊤ → ∃ γ : ℝ → X, γ 0 = v₀ ∧ γ 1 = v₁ ∧
    ConvexAlong (m + (τ : ℝ)⁻¹) (fun z ↦ φ z + ((dist w z ^ 2 / (2 * τ) : ℝ) : EReal)) γ

/-- The defining condition of penalized convexity at a base point. -/
theorem penalizedConvexAt_def {w : X} :
    PenalizedConvexAt m τ φ w ↔ ∀ ⦃v₀ v₁ : X⦄, φ v₀ ≠ ⊤ → φ v₁ ≠ ⊤ → ∃ γ : ℝ → X, γ 0 = v₀ ∧
      γ 1 = v₁ ∧
        ConvexAlong (m + (τ : ℝ)⁻¹) (fun z ↦ φ z + ((dist w z ^ 2 / (2 * τ) : ℝ) : EReal)) γ :=
  Iff.rfl

/-- The energy `φ` is *penalized convex* with parameter `m` and time step `τ`: for every base point
`w` and any two points `v₀`, `v₁` with `φ v₀ ≠ ⊤` and `φ v₁ ≠ ⊤` (energy `⊥` is allowed), some
curve `γ` from `v₀` to `v₁` makes the penalized energy `z ↦ φ z + d(w, z)² / (2τ)` of the resolvent
`(m + 1 / τ)`-convex along it. That is `TauCeti.PenalizedConvexAt` at every base point; Assumption
4.0.1 of Ambrosio–Gigli–Savaré asks it only at those with `φ w ≠ ⊤`. -/
def PenalizedConvex (m : ℝ) (τ : ℝ≥0) (φ : X → EReal) : Prop :=
  ∀ ⦃w v₀ v₁ : X⦄, φ v₀ ≠ ⊤ → φ v₁ ≠ ⊤ → ∃ γ : ℝ → X, γ 0 = v₀ ∧ γ 1 = v₁ ∧
    ConvexAlong (m + (τ : ℝ)⁻¹) (fun z ↦ φ z + ((dist w z ^ 2 / (2 * τ) : ℝ) : EReal)) γ

/-- The defining condition of penalized convexity. -/
theorem penalizedConvex_def :
    PenalizedConvex m τ φ ↔ ∀ ⦃w v₀ v₁ : X⦄, φ v₀ ≠ ⊤ → φ v₁ ≠ ⊤ → ∃ γ : ℝ → X, γ 0 = v₀ ∧
      γ 1 = v₁ ∧
        ConvexAlong (m + (τ : ℝ)⁻¹) (fun z ↦ φ z + ((dist w z ^ 2 / (2 * τ) : ℝ) : EReal)) γ :=
  Iff.rfl

/-- Penalized convexity is penalized convexity at every base point. -/
theorem penalizedConvex_iff_forall_penalizedConvexAt :
    PenalizedConvex m τ φ ↔ ∀ w, PenalizedConvexAt m τ φ w :=
  Iff.rfl

/-- A penalized convex energy is penalized convex at each base point. -/
theorem PenalizedConvex.penalizedConvexAt (h : PenalizedConvex m τ φ) (w : X) :
    PenalizedConvexAt m τ φ w :=
  penalizedConvex_iff_forall_penalizedConvexAt.1 h w

/-- Penalized convexity at a base point with a parameter `m` implies it for every smaller
parameter. -/
theorem PenalizedConvexAt.mono {w : X} (h : PenalizedConvexAt m τ φ w) (hm : m' ≤ m) :
    PenalizedConvexAt m' τ φ w := fun _ _ h₀ h₁ ↦
  (h h₀ h₁).imp fun _ hγ ↦ ⟨hγ.1, hγ.2.1, hγ.2.2.mono (by linarith)⟩

/-- Penalized convexity with a parameter `m` implies it for every smaller parameter. -/
theorem PenalizedConvex.mono (h : PenalizedConvex m τ φ) (hm : m' ≤ m) :
    PenalizedConvex m' τ φ :=
  penalizedConvex_iff_forall_penalizedConvexAt.2 fun w ↦ (h.penalizedConvexAt w).mono hm

/-- On a CAT(0) space, an `m`-geodesically convex energy is penalized convex with parameter `m`
for every time step, along the geodesics that witness its convexity: the squared distance from a
point is `2`-convex along every geodesic. -/
theorem GeodesicallyConvex.penalizedConvex [IsCATZeroSpace X] (h : GeodesicallyConvex m φ) :
    PenalizedConvex m τ φ := by
  intro w v₀ v₁ h₀ h₁
  obtain ⟨γ, hγ, hφγ⟩ := geodesicallyConvex_def.1 h h₀ h₁
  refine ⟨γ, hγ.source, hγ.target, ?_⟩
  have hd := (convexAlongGeodesics_def.1 (convexAlongGeodesics_dist_sq w) (EReal.coe_ne_top _)
    (EReal.coe_ne_top _) hγ).const_mul (c := 1 / (2 * τ)) (by positivity)
  convert hφγ.add hd using 1
  · ring
  · funext z
    rw [Pi.add_apply, ← EReal.coe_mul, dist_comm]
    congr 2
    ring

/-- **The discrete variational inequality.** If `φ` is penalized convex at the base point `x`
with parameter `m` and time step `τ > 0`, then a resolvent step `y ∈ J_τ x` satisfies, for every
`v`,

`φ y + d(x, y)² / (2τ) + d(y, v)² / (2τ) + (m / 2) d(y, v)² ≤ φ v + d(x, v)² / (2τ)`.

This is the implicit Euler form of the evolution variational inequality `EVI_m`. -/
theorem PenalizedConvexAt.apply_add_le_of_mem_moreauYosidaResolvent
    (h : PenalizedConvexAt m τ φ x) (hτ : 0 < τ) (hy : y ∈ moreauYosidaResolvent φ τ x) :
    φ y + ((dist x y ^ 2 / (2 * τ) + dist y v ^ 2 / (2 * τ) + m / 2 * dist y v ^ 2 : ℝ) : EReal) ≤
      φ v + ((dist x v ^ 2 / (2 * τ) : ℝ) : EReal) := by
  rcases eq_or_ne (φ v) ⊤ with hv | hv
  · rw [hv, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top
  have hmin := apply_add_le_apply_add_of_mem_moreauYosidaResolvent hτ hy
  have hy' : φ y ≠ ⊤ := apply_ne_top_of_mem_moreauYosidaResolvent hy
    (moreauYosida_ne_top hτ (edist_ne_top x v) hv)
  obtain ⟨γ, h₀, h₁, hγ⟩ := h hy' hv
  have key := hγ.apply_add_le_of_forall_le fun t _ ↦ h₀ ▸ hmin (γ t)
  simp only [h₀, h₁] at key
  rw [add_assoc, ← EReal.coe_add] at key
  have hτ' : (τ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hτ).ne'
  have hc : dist x y ^ 2 / (2 * τ) + dist y v ^ 2 / (2 * τ) + m / 2 * dist y v ^ 2 =
      dist x y ^ 2 / (2 * τ) + (m + (τ : ℝ)⁻¹) / 2 * dist y v ^ 2 := by
    field_simp
    ring
  rwa [hc]

end PseudoMetricSpace

section MetricSpace

variable {X : Type*} [MetricSpace X] {m : ℝ} {τ : ℝ≥0} {φ : X → EReal} {x y y' : X}

/-- **Uniqueness of the resolvent step.** If `φ` is penalized convex at the base point `x`
with parameter `m` and time step `τ > 0` with `1 + m τ > 0`, then two resolvent steps
`y, y' ∈ J_τ x`, the first of finite energy, are equal. -/
theorem PenalizedConvexAt.eq_of_mem_moreauYosidaResolvent (h : PenalizedConvexAt m τ φ x)
    (hτ : 0 < τ) (hmτ : 0 < 1 + m * τ) (hy : y ∈ moreauYosidaResolvent φ τ x)
    (hy' : y' ∈ moreauYosidaResolvent φ τ x) (htop : φ y ≠ ⊤) (hbot : φ y ≠ ⊥) : y = y' := by
  have heq := le_antisymm (apply_add_le_apply_add_of_mem_moreauYosidaResolvent hτ hy y')
    (apply_add_le_apply_add_of_mem_moreauYosidaResolvent hτ hy' y)
  have hvi := h.apply_add_le_of_mem_moreauYosidaResolvent (v := y') hτ hy
  rw [← heq] at hvi
  lift φ y to ℝ using ⟨htop, hbot⟩ with a
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hvi
  -- The discrete variational inequality at `v = y'` leaves `(1 + m τ) / (2τ) d(y, y')² ≤ 0`.
  have hd : (1 + m * τ) / (2 * τ) * dist y y' ^ 2 ≤ 0 := by
    have : (1 + m * τ) / (2 * τ) * dist y y' ^ 2 =
        dist y y' ^ 2 / (2 * τ) + m / 2 * dist y y' ^ 2 := by
      field_simp
    linarith
  have hk : 0 < (1 + m * τ) / (2 * τ) := by positivity
  have hd' : dist y y' ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hd hk
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := y) (y := y')])

/-- **Uniqueness of the resolvent step.** If `φ` never takes the value `⊥`, is finite somewhere,
and is penalized convex at the base point `x` with parameter `m` and time step `τ > 0` with
`1 + m τ > 0`, then the resolvent `J_τ x` has at most one point. -/
theorem PenalizedConvexAt.subsingleton_moreauYosidaResolvent (h : PenalizedConvexAt m τ φ x)
    (hτ : 0 < τ) (hmτ : 0 < 1 + m * τ) (hbot : ∀ z, φ z ≠ ⊥) (hdom : ∃ z, φ z ≠ ⊤) :
    (moreauYosidaResolvent φ τ x).Subsingleton := by
  obtain ⟨z, hz⟩ := hdom
  intro y hy y' hy'
  exact h.eq_of_mem_moreauYosidaResolvent hτ hmτ hy hy' (apply_ne_top_of_mem_moreauYosidaResolvent
    hy (moreauYosida_ne_top hτ (edist_ne_top x z) hz)) (hbot y)

end MetricSpace

section MinimizingMovement

variable {X : Type*} [PseudoMetricSpace X] {m : ℝ} {τ : ℝ≥0} {φ : X → EReal} {v : X}
  {U : ℕ → X}

/-- One step of a minimizing movement sequence in the discrete variational inequality, with the
energy of the step bounded below by the energy `φ (U N)` reached later. -/
private theorem PenalizedConvexAt.mul_dist_sq_sub_le {n : ℕ} (h : PenalizedConvexAt m τ φ (U n))
    (hτ : 0 < τ) {N : ℕ} (hU : ∀ n < N, U (n + 1) ∈ moreauYosidaResolvent φ τ (U n))
    (hv : φ v ≠ ⊤) (hN : φ (U N) ≠ ⊥) {c : ℝ} (hc : φ v - φ (U N) ≤ c) (hn : n < N) :
    (1 + m * τ) * dist (U (n + 1)) v ^ 2 - dist (U n) v ^ 2 ≤ 2 * τ * c := by
  have hvi := h.apply_add_le_of_mem_moreauYosidaResolvent (v := v) hτ (hU n hn)
  have hmono : φ (U N) ≤ φ (U (n + 1)) :=
    Nat.decreasingInduction' (motive := fun k ↦ φ (U N) ≤ φ (U k))
      (fun k hk _ ih ↦ ih.trans (apply_le_of_mem_moreauYosidaResolvent (hU k hk))) hn le_rfl
  have hp_bot : φ (U (n + 1)) ≠ ⊥ := ne_bot_of_le_ne_bot hN hmono
  have hp_top : φ (U (n + 1)) ≠ ⊤ := apply_ne_top_of_mem_moreauYosidaResolvent (hU n hn)
    (moreauYosida_ne_top hτ (edist_ne_top (U n) v) hv)
  have hq_top : φ (U N) ≠ ⊤ := ne_top_of_le_ne_top hp_top hmono
  have hv_bot : φ v ≠ ⊥ := by
    intro hv'
    rw [hv', EReal.bot_add, le_bot_iff] at hvi
    exact hp_bot ((EReal.add_eq_bot_iff.1 hvi).resolve_right (EReal.coe_ne_bot _))
  lift φ (U (n + 1)) to ℝ using ⟨hp_top, hp_bot⟩ with p
  lift φ (U N) to ℝ using ⟨hq_top, hN⟩ with q
  lift φ v to ℝ using ⟨hv, hv_bot⟩ with w
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hvi
  rw [← EReal.coe_sub, EReal.coe_le_coe_iff] at hc
  rw [EReal.coe_le_coe_iff] at hmono
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have h2τ := mul_le_mul_of_nonneg_left hvi (by positivity : (0 : ℝ) ≤ 2 * τ)
  field_simp at h2τ
  nlinarith [sq_nonneg (dist (U n) (U (n + 1)))]

/-- **The discrete integrated evolution variational inequality.** Let `τ > 0` and let
`U (n + 1) ∈ J_τ (U n)` for `n < N` be `N` steps of a minimizing movement sequence. Let `φ` be
penalized convex with parameter `m`, `1 + m τ ≥ 0`, at the base points `U n` for `n < N`. For a
point `v` with `φ v ≠ ⊤`, if `φ (U N) ≠ ⊥`, and for a real bound `φ v - φ (U N) ≤ c`, with
`r = 1 + m τ`,

`r ^ N d(U N, v)² / 2 - d(U 0, v)² / 2 ≤ τ (∑_{n < N} r ^ n) c`.

This is the discrete form of `TauCeti.IsEVISolution.exp_mul_dist_sq_sub_le`. -/
theorem pow_mul_dist_sq_sub_le_of_penalizedConvexAt {N : ℕ}
    (h : ∀ n < N, PenalizedConvexAt m τ φ (U n)) (hτ : 0 < τ) (hmτ : 0 ≤ 1 + m * τ)
    (hU : ∀ n < N, U (n + 1) ∈ moreauYosidaResolvent φ τ (U n)) (hv : φ v ≠ ⊤)
    (hN : φ (U N) ≠ ⊥) {c : ℝ} (hc : φ v - φ (U N) ≤ c) :
    (1 + m * τ) ^ N * (dist (U N) v ^ 2 / 2) - dist (U 0) v ^ 2 / 2 ≤
      (τ * ∑ n ∈ range N, (1 + m * τ) ^ n) * c := by
  -- Multiply the one-step inequalities by `r ^ n` and telescope.
  suffices ∀ k ≤ N, (1 + m * τ) ^ k * (dist (U k) v ^ 2 / 2) - dist (U 0) v ^ 2 / 2 ≤
      (τ * ∑ n ∈ range k, (1 + m * τ) ^ n) * c from this N le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := mul_le_mul_of_nonneg_left ((h k hk).mul_dist_sq_sub_le hτ hU hv hN hc hk)
      (pow_nonneg hmτ k)
    have ih := ih (Nat.le_of_succ_le hk)
    rw [sum_range_succ, pow_succ]
    nlinarith

/-- **The discrete energy regularization estimate.** Let `τ > 0`, `N ≥ 1`, and let
`U (n + 1) ∈ J_τ (U n)` for `n < N` be `N` steps of a minimizing movement sequence. Let `φ` be
penalized convex with parameter `m`, `1 + m τ ≥ 0`, at the base points `U n` for `n < N`. For every
point `v`, with `r = 1 + m τ`,

`φ (U N) ≤ φ v + (d(U 0, v)² - r ^ N d(U N, v)²) / (2τ ∑_{n < N} r ^ n)`.

For `m = 0` this is `φ (U N) ≤ φ v + (d(U 0, v)² - d(U N, v)²) / (2 N τ)`. This is the discrete
form of `TauCeti.IsEVISolution.apply_le`. -/
theorem apply_le_of_penalizedConvexAt {N : ℕ} (h : ∀ n < N, PenalizedConvexAt m τ φ (U n))
    (hτ : 0 < τ) (hmτ : 0 ≤ 1 + m * τ)
    (hU : ∀ n < N, U (n + 1) ∈ moreauYosidaResolvent φ τ (U n)) (hN : 0 < N) :
    φ (U N) ≤ φ v + (((dist (U 0) v ^ 2 - (1 + m * τ) ^ N * dist (U N) v ^ 2) /
      (2 * τ * ∑ n ∈ range N, (1 + m * τ) ^ n) : ℝ) : EReal) := by
  rcases eq_or_ne (φ v) ⊤ with hv | hv
  · rw [hv, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hN.ne'
  have hy := hU k k.lt_succ_self
  have hvi := (h k k.lt_succ_self).apply_add_le_of_mem_moreauYosidaResolvent (v := v) hτ hy
  induction hp : φ (U (k + 1)) using EReal.rec with
  | bot => exact bot_le
  | top =>
    exact absurd hp (apply_ne_top_of_mem_moreauYosidaResolvent hy
      (moreauYosida_ne_top hτ (edist_ne_top (U k) v) hv))
  | coe p =>
    induction hw : φ v using EReal.rec with
    | bot =>
      rw [hp, hw, EReal.bot_add, le_bot_iff, ← EReal.coe_add] at hvi
      exact absurd hvi (EReal.coe_ne_bot _)
    | top => exact absurd hw hv
    | coe w =>
      have hS : 0 < ∑ n ∈ range (k + 1), (1 + m * τ) ^ n :=
        sum_pos' (fun n _ ↦ pow_nonneg hmτ n) ⟨0, by simp⟩
      have hint := pow_mul_dist_sq_sub_le_of_penalizedConvexAt h hτ hmτ hU hv
        (hp ▸ EReal.coe_ne_bot p) (c := w - p) (by rw [hp, hw, EReal.coe_sub])
      rw [← EReal.coe_add, EReal.coe_le_coe_iff, ← sub_le_iff_le_add',
        le_div_iff₀ (by positivity)]
      nlinarith

/-- **Weighted distance estimate towards points of smaller energy.** Let `τ > 0` and let
`U (n + 1) ∈ J_τ (U n)` for `n < N` be `N` steps of a minimizing movement sequence. Let `φ` be
penalized convex with parameter `m`, `1 + m τ ≥ 0`, at the base points `U n` for `n < N`. If `v` has
finite energy `φ v ≤ φ (U N)`, for instance if `v` minimizes `φ`, then

`(1 + m τ) ^ N d(U N, v)² ≤ d(U 0, v)²`.

For `m > 0` and a fixed minimizer `v` of finite energy, the scheme therefore converges
geometrically to `v`; this is the discrete form of the contraction of the `EVI_m` flow. -/
theorem pow_mul_dist_sq_le_of_penalizedConvexAt {N : ℕ}
    (h : ∀ n < N, PenalizedConvexAt m τ φ (U n)) (hτ : 0 < τ) (hmτ : 0 ≤ 1 + m * τ)
    (hU : ∀ n < N, U (n + 1) ∈ moreauYosidaResolvent φ τ (U n))
    (hv : φ v ≠ ⊤) (hv' : φ v ≠ ⊥) (hvN : φ v ≤ φ (U N)) :
    (1 + m * τ) ^ N * dist (U N) v ^ 2 ≤ dist (U 0) v ^ 2 := by
  have hc : φ v - φ (U N) ≤ ((0 : ℝ) : EReal) := by
    rw [EReal.coe_zero]
    exact EReal.sub_nonpos.2 hvN
  have := pow_mul_dist_sq_sub_le_of_penalizedConvexAt h hτ hmτ hU hv
    (ne_bot_of_le_ne_bot hv' hvN) hc
  rw [mul_zero] at this
  linarith

end MinimizingMovement

section Existence

variable {X : Type*} [PseudoMetricSpace X] {m : ℝ} {τ τ₀ : ℝ≥0} {φ : X → EReal} {x x₀ : X}

/-- A sequence with penalized energies below `M + 1 / (n + 1)`, where `M` is the infimum, is
Cauchy when the penalized energy is positively convex along connecting curves. -/
private lemma cauchySeq_of_penalizedConvexAt {v : ℕ → X} {M : ℝ}
    (hτ : 0 < τ) (hmτ : 0 < 1 + m * τ)
    (h : PenalizedConvexAt m τ φ x)
    (hM : moreauYosida φ τ x = M)
    (hv : ∀ n, φ (v n) + (edist x (v n) ^ 2 / (2 * τ) : ℝ≥0∞) <
      ((M + 1 / (n + 1) : ℝ) : EReal)) : CauchySeq v := by
  have hbot : moreauYosida φ τ x ≠ ⊥ := hM ▸ EReal.coe_ne_bot M
  let energy (n : ℕ) : ℝ := (φ (v n)).toReal + dist x (v n) ^ 2 / (2 * τ)
  have htop (n : ℕ) : φ (v n) ≠ ⊤ := by
    intro hn
    have := hv n
    rw [hn, coe_edist_sq_div_eq_coe_dist_sq_div hτ,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at this
    exact not_top_lt this
  have henergy (n : ℕ) :
      φ (v n) + ((dist x (v n) ^ 2 / (2 * τ) : ℝ) : EReal) = (energy n : EReal) := by
    dsimp only [energy]
    rw [EReal.coe_add, EReal.coe_toReal (htop n)
      (apply_ne_bot_of_moreauYosida_ne_bot (edist_ne_top x (v n)) hbot)]
  have hupper (n : ℕ) : energy n < M + 1 / (n + 1) := by
    simpa only [coe_edist_sq_div_eq_coe_dist_sq_div hτ, henergy n,
      EReal.coe_lt_coe_iff] using hv n
  have hlow (y : X) : (M : EReal) ≤ φ y + ((dist x y ^ 2 / (2 * τ) : ℝ) : EReal) := by
    rw [← coe_edist_sq_div_eq_coe_dist_sq_div hτ, ← hM]
    exact moreauYosida_le φ τ (edist_ne_top x y)
  have hκ : 0 < m + (τ : ℝ)⁻¹ := by
    convert div_pos hmτ (NNReal.coe_pos.2 hτ) using 1
    field_simp
    ring
  refine cauchySeq_of_le_max_sub (g := fun n ↦ 1 / ((n : ℝ) + 1)) (a := 0)
    (fun ε hε ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨(m + (τ : ℝ)⁻¹) / 8 * ε ^ 2, by positivity, fun n k hdist ↦ ?_⟩
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := h (htop n) (htop k)
  have hgap := hγ.mul_dist_sq_div_four_le_sub (by rw [hγ0, henergy n]) (by rw [hγ1, henergy k])
    (hlow (γ (1 / 2)))
  rw [hγ0, hγ1] at hgap
  have hsq : ε ^ 2 ≤ dist (v n) (v k) ^ 2 := by gcongr
  have hpenalty := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (m + (τ : ℝ)⁻¹) / 8)
  nlinarith [hupper n, hupper k, le_max_left (1 / ((n : ℝ) + 1)) (1 / ((k : ℝ) + 1)),
    le_max_right (1 / ((n : ℝ) + 1)) (1 / ((k : ℝ) + 1))]

/-- **Existence of resolvent steps under penalized convexity** (Ambrosio–Gigli–Savaré, Theorem
4.1.2). In a complete pseudometric space, if `φ` is lower semicontinuous and penalized convex at the
base point `x` with parameter `m` and time step `τ ≥ 0` satisfying `1 + m τ > 0`, and if
`φ_τ(x) ≠ ⊥`, then the resolvent `J_τ x` is nonempty. No compactness of sublevels is needed. -/
theorem PenalizedConvexAt.moreauYosidaResolvent_nonempty [CompleteSpace X]
    (hφ : LowerSemicontinuous φ) (h : PenalizedConvexAt m τ φ x) (hmτ : 0 < 1 + m * τ)
    (hbot : moreauYosida φ τ x ≠ ⊥) : (moreauYosidaResolvent φ τ x).Nonempty := by
  rcases eq_zero_or_pos τ with rfl | hτ
  · exact ⟨x, self_mem_moreauYosidaResolvent_zero (hφ x) hbot⟩
  rcases eq_or_ne (moreauYosida φ τ x) ⊤ with htop | htop
  · exact ⟨x, self_mem_moreauYosidaResolvent_of_eq_top htop⟩
  set M : ℝ := (moreauYosida φ τ x).toReal
  have hM : moreauYosida φ τ x = M := (EReal.coe_toReal htop hbot).symm
  have hseq : ∀ n : ℕ, ∃ v : X,
      φ v + (edist x v ^ 2 / (2 * τ) : ℝ≥0∞) < ((M + 1 / (n + 1) : ℝ) : EReal) := fun n ↦ by
    have hlt : moreauYosida φ τ x < ((M + 1 / (n + 1) : ℝ) : EReal) := by
      rw [hM, EReal.coe_lt_coe_iff]
      linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)]
    simpa only [moreauYosida_eq_iInf, iInf_lt_iff] using hlt
  choose v hv using hseq
  have hcauchy := cauchySeq_of_penalizedConvexAt hτ hmτ h hM hv
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hliminf := le_liminf_apply_add_edist_sq_div (φ := φ) (τ := τ) (x := x)
    ((((continuous_const.edist continuous_id).tendsto y).comp hy).liminf_eq.ge)
    ((hφ.le_liminf y).trans hy.liminf_le_liminf_comp)
  have hlim : Tendsto (fun n : ℕ ↦ ((M + 1 / (n + 1) : ℝ) : EReal)) atTop (𝓝 (M : EReal)) :=
    EReal.tendsto_coe.2 (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add M)
  refine ⟨y, mem_moreauYosidaResolvent_iff_eq_moreauYosida.2
    ⟨edist_ne_top x y, le_antisymm ?_ (moreauYosida_le φ τ (edist_ne_top x y))⟩⟩
  rw [hM, ← hlim.liminf_eq]
  exact hliminf.trans (liminf_le_liminf (Eventually.of_forall fun n ↦ (hv n).le))

/-- **Existence and uniqueness of the resolvent step under penalized convexity.** In a complete
metric space, if `φ` is lower semicontinuous, finite somewhere (`∃ z, φ z ≠ ⊤`), and penalized
convex at the base point `x` with parameter `m` and time step `τ > 0` satisfying `1 + m τ > 0`, and
if `φ_τ(x) ≠ ⊥`, then `J_τ x` contains a unique point. -/
theorem PenalizedConvexAt.existsUnique_mem_moreauYosidaResolvent {X : Type*} [MetricSpace X]
    [CompleteSpace X] {φ : X → EReal} {x : X} (hφ : LowerSemicontinuous φ)
    (h : PenalizedConvexAt m τ φ x) (hτ : 0 < τ) (hmτ : 0 < 1 + m * τ)
    (hmoreau : moreauYosida φ τ x ≠ ⊥) (hdom : ∃ z, φ z ≠ ⊤) :
    ∃! y, y ∈ moreauYosidaResolvent φ τ x := by
  have hbot : ∀ z, φ z ≠ ⊥ := fun z ↦
    apply_ne_bot_of_moreauYosida_ne_bot (edist_ne_top x z) hmoreau
  obtain ⟨y, hy⟩ := h.moreauYosidaResolvent_nonempty hφ hmτ hmoreau
  exact ⟨y, hy, fun y' hy' ↦ h.subsingleton_moreauYosidaResolvent hτ hmτ hbot hdom hy' hy⟩

/-- **Existence of minimizing movement sequences under penalized convexity.** In a complete
pseudometric space, let `φ` be lower semicontinuous and coercive (`φ_{τ₀}(x₀) ≠ ⊥`) at a time step
`τ₀ > τ ≥ 0`, and let `1 + m τ > 0`. If `φ` is penalized convex with parameter `m` and time step `τ`
at the base point `x` and at every base point `w` with `φ w ≠ ⊤`, then `x` starts a minimizing
movement sequence `u` with `u 0 = x` and `u (n + 1) ∈ J_τ (u n)` for all `n`. -/
theorem exists_forall_mem_moreauYosidaResolvent_of_penalizedConvexAt [CompleteSpace X]
    (hφ : LowerSemicontinuous φ) (hx : PenalizedConvexAt m τ φ x)
    (h : ∀ w, φ w ≠ ⊤ → PenalizedConvexAt m τ φ w) (hmτ : 0 < 1 + m * τ)
    (hττ₀ : τ < τ₀) (h₀ : moreauYosida φ τ₀ x₀ ≠ ⊥) :
    ∃ u : ℕ → X, u 0 = x ∧ ∀ n, u (n + 1) ∈ moreauYosidaResolvent φ τ (u n) :=
  exists_forall_mem_moreauYosidaResolvent_of_nonempty
    (hx.moreauYosidaResolvent_nonempty hφ hmτ
      (moreauYosida_ne_bot_of_lt hττ₀ (edist_ne_top x x₀) h₀))
    fun w _ hw ↦ (h w hw).moreauYosidaResolvent_nonempty hφ hmτ
      (moreauYosida_ne_bot_of_lt hττ₀ (edist_ne_top w x₀) h₀)

/-- **Coercivity of `φ_τ` from local lower semicontinuity and penalized `(m + 1 / σ)`-convex
interpolation** (Ambrosio–Gigli–Savaré, Lemma 2.4.8). Let `φ` be lower semicontinuous and finite at
a point `x₀`, let `x₁` be a base point, and suppose that for every `σ > 0` with `1 + m σ > 0` and
every `z` with `φ z ≠ ⊤`, the penalized energy `w ↦ φ w + d(x₁, w)² / (2σ)` admits an
`(m + 1 / σ)`-convex interpolation from `x₀` to `z` at some scale `R : ℝ`. Then `φ_τ(x) ≠ ⊥` for
every `τ ≥ 0` with `1 + m τ > 0` and every `x : X`. -/
theorem moreauYosida_ne_bot_of_lowerSemicontinuousAt {x₀ x₁ : X}
    (hx₀ : LowerSemicontinuousAt φ x₀) (hx₀top : φ x₀ ≠ ⊤) (hx₀bot : φ x₀ ≠ ⊥)
    (hmτ : 0 < 1 + m * τ)
    (hinterp : ∀ {σ : ℝ≥0}, 0 < σ → 0 < 1 + m * σ → ∀ z, φ z ≠ ⊤ →
      ∃ R : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ∃ y, dist x₀ y ≤ t * R ∧
        φ y + ((dist x₁ y ^ 2 / (2 * σ) : ℝ) : EReal) ≤
          ((1 - t : ℝ) : EReal) * (φ x₀ + ((dist x₁ x₀ ^ 2 / (2 * σ) : ℝ) : EReal)) +
            (t : EReal) * (φ z + ((dist x₁ z ^ 2 / (2 * σ) : ℝ) : EReal)) -
            (((m + (σ : ℝ)⁻¹) / 2 * t * (1 - t) * R ^ 2 : ℝ) : EReal))
    (x : X) :
    moreauYosida φ τ x ≠ ⊥ := by
  refine moreauYosida_ne_bot_of_forall_one_add_mul_pos hmτ (edist_ne_top x x₁)
    fun {σ} hσ hmσ ↦ ?_
  set Ψ : X → EReal := fun z ↦ φ z + ((dist x₁ z ^ 2 / (2 * σ) : ℝ) : EReal)
  have hΨ_eq : moreauYosida φ σ x₁ = ⨅ z, Ψ z := by
    rw [moreauYosida_eq_iInf]
    exact iInf_congr fun z ↦ congr_arg (φ z + ·) (coe_edist_sq_div_eq_coe_dist_sq_div hσ x₁ z)
  rw [hΨ_eq]
  have hΨtop : Ψ x₀ ≠ ⊤ := EReal.add_ne_top hx₀top (EReal.coe_ne_top _)
  have hcont : Continuous (fun z : X ↦ ((dist x₁ z ^ 2 / (2 * σ) : ℝ) : EReal)) :=
    EReal.continuous_coe_iff.2 (((continuous_const.dist continuous_id).pow 2).div_const _)
  have hΨlsc : LowerSemicontinuousAt Ψ x₀ :=
    hx₀.add' hcont.continuousAt.lowerSemicontinuousAt
      (EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _)))
  have hΨbot : Ψ x₀ ≠ ⊥ := EReal.add_ne_bot_iff.2 ⟨hx₀bot, EReal.coe_ne_bot _⟩
  have hlocal : ∀ᶠ y in 𝓝 x₀, (((Ψ x₀).toReal - 1 : ℝ) : EReal) ≤ Ψ y :=
    (hΨlsc _ ((EReal.coe_lt_coe_iff.2 (sub_one_lt _)).trans_eq
      (EReal.coe_toReal hΨtop hΨbot))).mono
      fun _ hy ↦ hy.le
  refine iInf_ne_bot_of_eventually_le (x₀ := x₀) (κ := m + (σ : ℝ)⁻¹)
    hlocal hΨtop ?_ fun z hz ↦ ?_
  · have : m + (σ : ℝ)⁻¹ = (1 + m * σ) / σ := by field_simp; ring
    rw [this]
    positivity
  · exact hinterp hσ hmσ z
      ((EReal.add_ne_top_iff_ne_top_left (EReal.coe_ne_bot _) (EReal.coe_ne_top _)).1 hz)

/-- **Coercivity of geodesically convex energies** (Ambrosio–Gigli–Savaré, Lemma 2.4.8). Let `φ` be
`m`-geodesically convex on a pseudometric space, and lower semicontinuous and finite at some point
`x₀`. Then for every time step `τ ≥ 0` with `1 + m τ > 0` and every point `x : X`,
`φ_τ(x) ≠ ⊥`. -/
theorem GeodesicallyConvex.moreauYosida_ne_bot (h : GeodesicallyConvex m φ)
    (hx₀ : LowerSemicontinuousAt φ x₀) (hx₀top : φ x₀ ≠ ⊤) (hx₀bot : φ x₀ ≠ ⊥)
    (hmτ : 0 < 1 + m * τ) (x : X) :
    moreauYosida φ τ x ≠ ⊥ :=
  moreauYosida_ne_bot_of_lowerSemicontinuousAt (x₁ := x₀) hx₀ hx₀top hx₀bot hmτ
    (fun {σ} hσ _ z hztop ↦ by
      obtain ⟨γ, hγ, hconv⟩ := geodesicallyConvex_def.1 h hx₀top hztop
      have hd : ConvexAlong (σ : ℝ)⁻¹ (fun y ↦ ((dist x₀ y ^ 2 / (2 * σ) : ℝ) : EReal)) γ := by
        refine hγ.convexAlong_iff.2 fun t ht ↦ ?_
        rw [hγ.dist_source_apply ht, dist_self]
        push_cast
        exact EReal.coe_le_coe_iff.2 (le_of_eq (by field_simp; ring))
      have hΨγ := hγ.convexAlong_iff.1 (hconv.add hd)
      exact ⟨dist x₀ z, fun t ht ↦ ⟨γ t, (hγ.dist_source_apply ht).le, hΨγ t ht⟩⟩)
    x

/-- **Existence of a coercive time step for geodesically convex energies.** If `φ` is
`m`-geodesically convex on a pseudometric space, and is lower semicontinuous and finite at some
point `x₀`, then for every `x : X` there exists `τ₀ > 0` with `φ_{τ₀}(x) ≠ ⊥`. -/
theorem GeodesicallyConvex.exists_moreauYosida_ne_bot (h : GeodesicallyConvex m φ)
    (hx₀ : LowerSemicontinuousAt φ x₀) (hx₀top : φ x₀ ≠ ⊤) (hx₀bot : φ x₀ ≠ ⊥) (x : X) :
    ∃ τ₀ : ℝ≥0, 0 < τ₀ ∧ moreauYosida φ τ₀ x ≠ ⊥ := by
  rcases le_or_gt 0 m with hm | hm
  · exact ⟨1, one_pos, h.moreauYosida_ne_bot hx₀ hx₀top hx₀bot (by positivity) x⟩
  · have hr : 0 < (-2 * m)⁻¹ := inv_pos.2 (by linarith)
    refine ⟨((-2 * m)⁻¹).toNNReal, Real.toNNReal_pos.2 hr,
      h.moreauYosida_ne_bot hx₀ hx₀top hx₀bot ?_ x⟩
    rw [Real.coe_toNNReal _ hr.le]
    have : m * (-2 * m)⁻¹ = -(1 / 2) := by field_simp [hm.ne]
    linarith

/-- **Existence of resolvent steps for geodesically convex energies on CAT(0) spaces.** In a
complete CAT(0) pseudometric space, if `φ` is lower semicontinuous, `m`-geodesically convex, and
never takes the value `⊥`, then for every time step `τ ≥ 0` with `1 + m τ > 0` and every `x : X`,
the resolvent `J_τ x` is nonempty. -/
theorem GeodesicallyConvex.moreauYosidaResolvent_nonempty [CompleteSpace X] [IsCATZeroSpace X]
    (hφ : LowerSemicontinuous φ) (h : GeodesicallyConvex m φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hmτ : 0 < 1 + m * τ) (x : X) : (moreauYosidaResolvent φ τ x).Nonempty := by
  refine (h.penalizedConvex.penalizedConvexAt x).moreauYosidaResolvent_nonempty hφ hmτ ?_
  by_cases hdom : ∃ x₀, φ x₀ ≠ ⊤
  · obtain ⟨x₀, hx₀top⟩ := hdom
    exact h.moreauYosida_ne_bot (hφ.lowerSemicontinuousAt x₀) hx₀top (hbot x₀) hmτ x
  · rw [moreauYosida_eq_top_of_forall_eq_top fun z _ ↦ not_ne_iff.1 fun hz ↦ hdom ⟨z, hz⟩]
    exact top_ne_bot

/-- **Existence and uniqueness of the resolvent step for geodesically convex energies on CAT(0)
metric spaces.** In a complete CAT(0) metric space, if `φ` is lower semicontinuous,
`m`-geodesically convex, and finite at some point `x₀`, then for every time step `τ > 0` with
`1 + m τ > 0` and every `x : X`, the resolvent `J_τ x` contains a unique point. -/
theorem GeodesicallyConvex.existsUnique_mem_moreauYosidaResolvent {X : Type*} [MetricSpace X]
    [CompleteSpace X] [IsCATZeroSpace X] {φ : X → EReal} {x₀ : X} (hφ : LowerSemicontinuous φ)
    (h : GeodesicallyConvex m φ) (hx₀top : φ x₀ ≠ ⊤) (hx₀bot : φ x₀ ≠ ⊥)
    (hτ : 0 < τ) (hmτ : 0 < 1 + m * τ) (x : X) :
    ∃! y, y ∈ moreauYosidaResolvent φ τ x :=
  (h.penalizedConvex.penalizedConvexAt x).existsUnique_mem_moreauYosidaResolvent hφ hτ hmτ
    (h.moreauYosida_ne_bot (hφ.lowerSemicontinuousAt x₀) hx₀top hx₀bot hmτ x) ⟨x₀, hx₀top⟩

/-- **Existence of minimizing movement sequences for geodesically convex energies on CAT(0)
spaces.** In a complete CAT(0) pseudometric space, if `φ` is lower semicontinuous, `m`-geodesically
convex, and never takes the value `⊥`, then for every time step `τ ≥ 0` with `1 + m τ > 0` and
every `x : X`, there is a minimizing movement sequence starting at `x`. -/
theorem GeodesicallyConvex.exists_forall_mem_moreauYosidaResolvent [CompleteSpace X]
    [IsCATZeroSpace X] (hφ : LowerSemicontinuous φ) (h : GeodesicallyConvex m φ)
    (hbot : ∀ z, φ z ≠ ⊥) (hmτ : 0 < 1 + m * τ) (x : X) :
    ∃ u : ℕ → X, u 0 = x ∧ ∀ n, u (n + 1) ∈ moreauYosidaResolvent φ τ (u n) :=
  have hne := h.moreauYosidaResolvent_nonempty hφ hbot hmτ
  exists_forall_mem_moreauYosidaResolvent_of_nonempty (hne x) fun w _ _ ↦ hne w

end Existence

end TauCeti
