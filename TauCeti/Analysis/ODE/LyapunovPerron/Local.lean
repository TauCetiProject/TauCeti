/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Calculus.ContDiff.UniformOn
public import TauCeti.Analysis.Normed.Module.Ball.Retraction
public import TauCeti.Analysis.ODE.LyapunovPerron.Perturbation
import TauCeti.Analysis.ODE.LyapunovPerron.Smooth
import Mathlib.Analysis.ODE.Transform

/-!
# Local stable and unstable sets at a hyperbolic equilibrium

`TauCeti/Analysis/ODE/LyapunovPerron/Graph.lean` describes the stable set of the equilibrium `0`
of `y' = A y + N y` for a nonlinearity `N` that is **globally** Lipschitz with a constant small
compared to the spectral gap of `A`. A nonlinearity coming from a vector field with a hyperbolic
equilibrium is not of that form: it is only small near the equilibrium, where the field is close
to its linearization. This file bridges the two by **cutting the nonlinearity off** outside a
closed ball of radius `r`, using the radial retraction of
`TauCeti/Analysis/Normed/Module/Ball/Retraction.lean`.

Cutting off replaces `N` by `N ∘ radialRetraction r`, which agrees with `N` on the ball, preserves
the value of `N` at the origin, and is globally Lipschitz with twice the constant that `N` has on
the ball. Feeding it to the Lyapunov--Perron machinery produces
`ContinuousLinearMap.localStableGraphMap`, a Lipschitz map into the kernel of `P`. Under the stated
bound on `ρ`, the local stable set truncated by
`‖P x‖ ≤ ρ` is its graph over `range P ∩ closedBall 0 ρ`: these are the initial values of the
forward solutions of `y' = A y + N y` that never leave the ball of radius `r`. Confinement already
forces such a solution to tend to `0`, so the set deserves its name.

The two descriptions match exactly where the cutoff is invisible. A confined forward solution of
the original equation solves the cut-off equation as well, so it always lies on the graph; and
conversely a point of the graph whose `P`-component `v` is small enough that the uniform bound
`‖y t‖ ≤ K / (1 - 2 K (2 ε) / α) ‖v‖` on Lyapunov--Perron solutions keeps `y` inside the ball
carries a confined solution. If `N` has derivative zero at the equilibrium, the graph map does too:
although the radial cutoff need not be differentiable at the boundary sphere, it agrees with `N`
near zero, and the Lyapunov--Perron solutions tend uniformly to zero with their input parameter.
Together with `ContinuousLinearMap.apply_localStableGraphMap`, this makes the graph tangent to the
range of `P` at the equilibrium whenever `P` is the commuting projection of an exponential
dichotomy. If `N` is uniformly `C^n` (`TauCeti.UniformContDiffOn`) on the open ball, the graph
map is `C^n` at every parameter `v` small enough that the same uniform bound keeps the solution
strictly inside the ball: there the cut-off nonlinearity is `N` near every value of the solution,
and `ContinuousLinearMap.contDiffAt_lyapunovPerronGraphMap_of_uniformContDiffOn` applies. For
`n = 1` this is the case of a `C¹` remainder with uniformly continuous derivative.

Time reversal applies the same construction to `-A`, `-N`, and the complementary projection
`1 - P`, without duplicating the fixed-point argument. When `P` is idempotent this gives the local
unstable set as a Lipschitz graph over `range (1 - P)`, and when `P` moreover commutes with `A`
the graph map takes its values in `range P`. Its derivative also vanishes at the equilibrium when
the derivative of `N` does, and it is `C^n` near the equilibrium when `N` is uniformly `C^n`.

## Main declarations

* `ContinuousLinearMap.localStableGraphMap`: the Lyapunov--Perron graph map of the cut-off
  nonlinearity, with `ContinuousLinearMap.lipschitzWith_localStableGraphMap` and
  `ContinuousLinearMap.norm_localStableGraphMap_le` for its Lipschitz constant and cone bound.
* `ContinuousLinearMap.hasFDerivAt_localStableGraphMap_zero` and
  `ContinuousLinearMap.hasFDerivAt_localUnstableGraphMap_zero`: when the nonlinear remainder has
  derivative zero at the equilibrium, so do the local stable and unstable graph maps.
* `ContinuousLinearMap.contDiffAt_localStableGraphMap_of_uniformContDiffOn` and
  `ContinuousLinearMap.contDiffAt_localUnstableGraphMap_of_uniformContDiffOn`: when the nonlinear
  remainder is uniformly `C^n` (`TauCeti.UniformContDiffOn`) on the ball of confinement, the local
  stable and unstable graph maps are `C^n` at every parameter for which the Lyapunov--Perron
  upper bound is strictly less than the confinement radius `r`.
* `ContinuousLinearMap.contDiffAt_localStableGraphMap` and
  `ContinuousLinearMap.contDiffAt_localUnstableGraphMap`: the `C¹` case, when the
  nonlinear remainder is `C¹` on the ball of confinement, with uniformly continuous derivative.
* `ContinuousLinearMap.contDiffAt_localStableGraphMap_prod_of_uniformContDiffOn` and
  `ContinuousLinearMap.contDiffAt_localUnstableGraphMap_prod_of_uniformContDiffOn`: for a family
  of remainders `M c` depending on a parameter `c` in a Banach space, uniformly `C^n` in `(c, x)`
  on `U × ball 0 r`, the local stable and unstable graph maps are jointly `C^n` in the graph
  parameter and `c`.
* `ContinuousLinearMap.tendsto_of_isIntegralCurveOn_mapsTo_closedBall`: a forward solution that
  never leaves the ball of radius `r` tends to the equilibrium.
* `ContinuousLinearMap.setOf_exists_isIntegralCurveOn_mapsTo_closedBall_eq_image`: the local
  stable set, cut down to where the `P`-component has norm at most `ρ`, is the graph of that map
  over the closed ball of radius `ρ` in the range of `P`, for every `ρ` small enough.
* `ContinuousLinearMap.exists_setOf_exists_isIntegralCurveOn_mapsTo_closedBall_eq_image`: such a
  `ρ` exists as soon as the ball of confinement has positive radius, by the radius choice of
  `TauCeti.exists_pos_lyapunovPerronBound_mul_le`; the radius can also be chosen to keep the bound
  strictly below the radius of confinement for every parameter in the closed ball of radius `ρ`
  (`TauCeti.exists_pos_lyapunovPerronBound_mul_lt`). Under the smallness hypothesis the bound is
  nonnegative (`TauCeti.lyapunovPerronBound_nonneg`).
* `ContinuousLinearMap.localUnstableGraphMap`, with
  `ContinuousLinearMap.lipschitzWith_localUnstableGraphMap` and
  `ContinuousLinearMap.norm_localUnstableGraphMap_le`,
  `ContinuousLinearMap.setOf_exists_isIntegralCurveOn_Iic_mapsTo_closedBall_eq_image` and
  `ContinuousLinearMap.exists_setOf_exists_isIntegralCurveOn_Iic_mapsTo_closedBall_eq_image`:
  the corresponding graph and local-set characterizations for backward solutions, for a given
  small `ρ` and for some `ρ`.

Uniform perturbation bounds for both local graph maps require control of the remainder only
on their common ball of confinement. Uniform convergence of small remainders there implies
uniform convergence of the graph maps. These statements concern graph values; convergence of
derivatives on uniformly confined parameter pieces is proved in
`TauCeti.Analysis.ODE.LyapunovPerron.Convergence`.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 2.
* C. Chicone, *Ordinary Differential Equations with Applications*, 2nd ed., Springer, 2006,
  Section 4.3.
-/

public section

open Filter Metric NormedSpace Set Topology

open scoped NNReal

noncomputable section

namespace TauCeti

/-- A positive radius `ρ` satisfying `K / (1 - 2 K (2 ε) / α) * ρ ≤ r`. Nothing beyond `0 < r` is
assumed, so the coefficient is an arbitrary real number and may well be negative.

Under the smallness hypothesis `2 K (2 ε) < α` that every caller below supplies, that coefficient
is the Lyapunov--Perron bound on a solution in terms of its input parameter, and the inequality
then says that an input parameter of norm at most `ρ` keeps the solution inside the ball of
confinement of radius `r`. This is the bound on `ρ` that the local stable and unstable set
descriptions below, and the homeomorphisms built from them in
`TauCeti/Analysis/ODE/LyapunovPerron/Embedding.lean`, all assume. -/
theorem exists_pos_lyapunovPerronBound_mul_le (K α ε : ℝ≥0) {r : ℝ} (hr0 : 0 < r) :
    ∃ ρ > 0, (K : ℝ) / (1 - 2 * K * ((ε : ℝ) * 2) / α) * ρ ≤ r :=
  let ⟨ρ, hρ0, hρ⟩ := exists_pos_mul_lt hr0 ((K : ℝ) / (1 - 2 * K * ((ε : ℝ) * 2) / α))
  ⟨ρ, hρ0, hρ.le⟩

/-- Under the smallness hypothesis `2 K (2 ε) < α`, the constant `K / (1 - 2 K (2 ε) / α)`
bounding a Lyapunov--Perron solution in terms of its input parameter is nonnegative. -/
theorem lyapunovPerronBound_nonneg {K α ε : ℝ≥0} (hsmall : 2 * K * (ε * 2) < α) :
    0 ≤ (K : ℝ) / (1 - 2 * K * ((ε : ℝ) * 2) / α) := by
  have hαR : (0 : ℝ) < α := NNReal.coe_pos.2 (lt_of_le_of_lt zero_le hsmall)
  have hsmallR : 2 * (K : ℝ) * ((ε : ℝ) * 2) < α := by exact_mod_cast hsmall
  have := (div_lt_one hαR).2 hsmallR
  exact div_nonneg K.coe_nonneg (by linarith)

/-- A positive parameter radius `ρ` such that `K / (1 - 2 K (2 ε) / α) * ρ < r`, and the same
strict inequality holds with `ρ` replaced by the norm of any point of the closed ball of radius `ρ`.
As in `TauCeti.exists_pos_lyapunovPerronBound_mul_le`, only `0 < r` is assumed; under the smallness
hypothesis `2 K (2 ε) < α` the left-hand side is the Lyapunov--Perron bound on a solution in terms
of its input parameter, so such parameters keep the solution strictly inside the ball of
confinement of radius `r`. -/
theorem exists_pos_lyapunovPerronBound_mul_lt {E : Type*} [SeminormedAddCommGroup E]
    (K α ε : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    ∃ ρ > 0, (K : ℝ) / (1 - 2 * K * ((ε : ℝ) * 2) / α) * ρ < r ∧
      ∀ z ∈ closedBall (0 : E) ρ, (K : ℝ) / (1 - 2 * K * ((ε : ℝ) * 2) / α) * ‖z‖ < r := by
  obtain ⟨ρ, hρ, hρr⟩ := exists_pos_mul_lt hr |(K : ℝ) / (1 - 2 * K * ((ε : ℝ) * 2) / α)|
  exact ⟨ρ, hρ, (mul_le_mul_of_nonneg_right (le_abs_self _) hρ.le).trans_lt hρr, fun z hz ↦
    (mul_le_mul (le_abs_self _) (mem_closedBall_zero_iff.1 hz) (norm_nonneg z)
      (abs_nonneg _)).trans_lt hρr⟩

end TauCeti

namespace ContinuousLinearMap

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {K α ε : ℝ≥0} {N : X → X} {r : ℝ}

/-- The smallness hypothesis on the Lipschitz constant of the cut-off nonlinearity already forces
the decay rate `α` to be positive. -/
private theorem pos_of_two_mul_mul_lt (hsmall : 2 * K * (ε * 2) < α) : 0 < α :=
  lt_of_le_of_lt zero_le hsmall

variable (A P : X →L[ℝ] X) (N : X → X) (r : ℝ)
  (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : X, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
  (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : X, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
  (hr : 0 ≤ r) (hN : LipschitzOnWith ε N (closedBall 0 r))
  (hsmall : 2 * K * (ε * 2) < α)

/-- The **local stable graph map**: the Lyapunov--Perron graph map of the nonlinearity `N` cut off
outside the closed ball of radius `r`.

Under the bound on `ρ` in
`ContinuousLinearMap.setOf_exists_isIntegralCurveOn_mapsTo_closedBall_eq_image`, its graph over
`range P ∩ closedBall 0 ρ` is the local stable set of the equilibrium `0` of `y' = A y + N y`
truncated by `‖P x‖ ≤ ρ`. -/
def localStableGraphMap : X → X :=
  lyapunovPerronGraphMap A P (N ∘ TauCeti.radialRetraction r) hs hu
    (pos_of_two_mul_mul_lt hsmall) (hN.comp_radialRetraction hr) hsmall

/-- The local stable graph is the Lyapunov--Perron graph of the radially cut-off remainder. -/
theorem localStableGraphMap_def (hα : 0 < α) :
    localStableGraphMap A P N r hs hu hr hN hsmall =
      lyapunovPerronGraphMap A P (N ∘ TauCeti.radialRetraction r) hs hu hα
        (hN.comp_radialRetraction hr) hsmall :=
  (rfl)

variable {A P N r}

/-- The local stable graph map takes values in the kernel of `P`, so its graph over the range of
`P` really is a graph. -/
@[simp]
theorem apply_localStableGraphMap (hP : IsIdempotentElem P) (hAP : Commute A P) (ξ : X) :
    P (localStableGraphMap A P N r hs hu hr hN hsmall ξ) = 0 :=
  apply_lyapunovPerronGraphMap hs hu (pos_of_two_mul_mul_lt hsmall)
    (hN.comp_radialRetraction hr) hsmall hP hAP ξ

/-- The local stable graph map depends only on the `P`-component of its argument. -/
@[simp]
theorem localStableGraphMap_map (hP : IsIdempotentElem P) (ξ : X) :
    localStableGraphMap A P N r hs hu hr hN hsmall (P ξ) =
      localStableGraphMap A P N r hs hu hr hN hsmall ξ :=
  lyapunovPerronGraphMap_map hs hu (pos_of_two_mul_mul_lt hsmall)
    (hN.comp_radialRetraction hr) hsmall hP ξ

/-- If the nonlinearity fixes the equilibrium, so does the local stable graph map. -/
@[simp]
theorem localStableGraphMap_zero (hN0 : N 0 = 0) :
    localStableGraphMap A P N r hs hu hr hN hsmall 0 = 0 :=
  lyapunovPerronGraphMap_zero hs hu (pos_of_two_mul_mul_lt hsmall)
    (hN.comp_radialRetraction hr) hsmall (by simp [hN0])

/-- **The local stable graph map is Lipschitz**, with a constant that tends to `0` with the
Lipschitz constant of the nonlinearity on the ball of confinement. -/
theorem lipschitzWith_localStableGraphMap :
    LipschitzWith (2 * K * (ε * 2) / α * (K / (1 - 2 * K * (ε * 2) / α)))
      (localStableGraphMap A P N r hs hu hr hN hsmall) :=
  lipschitzWith_lyapunovPerronGraphMap hs hu (pos_of_two_mul_mul_lt hsmall)
    (hN.comp_radialRetraction hr) hsmall

/-- If the nonlinearity fixes the equilibrium, the local stable set lies in a cone around the
range of `P` whose opening tends to `0` with the Lipschitz constant of the nonlinearity. -/
theorem norm_localStableGraphMap_le (hN0 : N 0 = 0) (ξ : X) :
    ‖localStableGraphMap A P N r hs hu hr hN hsmall ξ‖ ≤
      ((2 * K * (ε * 2) / α * (K / (1 - 2 * K * (ε * 2) / α)) : ℝ≥0) : ℝ) * ‖ξ‖ :=
  norm_lyapunovPerronGraphMap_le hs hu (pos_of_two_mul_mul_lt hsmall)
    (hN.comp_radialRetraction hr) hsmall (by simp [hN0]) ξ

/-- **The local stable graph map is flat at the equilibrium.** If the nonlinear remainder fixes
the equilibrium and has derivative zero there, then the local stable graph map also has derivative
zero at the origin. When `P` is the commuting projection of an exponential dichotomy,
`ContinuousLinearMap.apply_localStableGraphMap` then identifies this as tangency of the graph to
`range P`. -/
theorem hasFDerivAt_localStableGraphMap_zero (hN0 : N 0 = 0)
    (hN' : HasFDerivAt N (0 : X →L[ℝ] X) 0) :
    HasFDerivAt (localStableGraphMap A P N r hs hu hr hN hsmall)
      (0 : X →L[ℝ] X) 0 := by
  refine hasFDerivAt_lyapunovPerronGraphMap_zero hs hu (pos_of_two_mul_mul_lt hsmall)
    (hN.comp_radialRetraction hr) hsmall (by simp [hN0]) ?_
  rcases hr.eq_or_lt with rfl | hr0
  · have hconst : N ∘ TauCeti.radialRetraction 0 = fun _ : X ↦ (0 : X) := by
      ext x
      simp [hN0]
    simpa [hconst] using hasFDerivAt_const (0 : X) (0 : X)
  · have hretract : TauCeti.radialRetraction r =ᶠ[𝓝 (0 : X)] id :=
      TauCeti.radialRetraction_eventuallyEq_id (by simpa using hr0)
    have hcutoff : N ∘ TauCeti.radialRetraction r =ᶠ[𝓝 (0 : X)] N := by
      simpa only [Function.comp_id] using hretract.fun_comp N
    exact hN'.congr_of_eventuallyEq hcutoff

/-- A ball around each cut-off solution value stays in the confinement ball, with radius
`r - B * ρ`, where `B` is the solution bound and the parameter has norm at most `ρ`.
A strict reserve `B * ρ < r` makes this radius positive. -/
theorem ball_lyapunovPerronSolution_comp_radialRetraction_subset (hα : 0 < α)
    (hN0 : N 0 = 0) {ξ : X} {ρ : ℝ} (hξ : ‖ξ‖ ≤ ρ) (t : ℝ≥0) :
    ball (lyapunovPerronSolution A P (N ∘ TauCeti.radialRetraction r)
      hs hu hα (hN.comp_radialRetraction hr) hsmall ξ t)
      (r - (K : ℝ) / (1 - 2 * K * ((ε : ℝ) * 2) / α) * ρ) ⊆ ball 0 r := by
  apply ball_subset_ball'
  rw [dist_zero_right]
  have hb := norm_lyapunovPerronSolution_le_mul_norm hs hu hα
    (hN.comp_radialRetraction hr) hsmall (by simp [hN0]) ξ t
  have hbound :=
    hb.trans (mul_le_mul_of_nonneg_left hξ (TauCeti.lyapunovPerronBound_nonneg hsmall))
  simp only [NNReal.coe_mul, NNReal.coe_ofNat] at hbound
  linarith only [hbound]

/-- **The local stable graph map is `C^n`.** Suppose that `N` vanishes at the equilibrium and is
uniformly `C^n` (`TauCeti.UniformContDiffOn`) on the open ball of radius `r`. Then
the local stable graph map is `C^n` at every `ξ₀` small enough that the uniform bound
`K / (1 - 2 K (2 ε) / α) ‖ξ₀‖` on the Lyapunov--Perron solution with parameter `ξ₀` is less than
`r`: the solution then stays strictly inside the ball, where the cutoff is invisible. -/
theorem contDiffAt_localStableGraphMap_of_uniformContDiffOn (hN0 : N 0 = 0) {n : ℕ}
    (hNn : TauCeti.UniformContDiffOn ℝ n N (ball (0 : X) r)) {ξ₀ : X}
    (hξ₀ : (K : ℝ) / (1 - 2 * K * ((ε : ℝ) * 2) / α) * ‖ξ₀‖ < r) :
    ContDiffAt ℝ n (localStableGraphMap A P N r hs hu hr hN hsmall) ξ₀ := by
  have hα : 0 < α := pos_of_two_mul_mul_lt hsmall
  have hMlip : LipschitzWith (ε * 2) (N ∘ TauCeti.radialRetraction r) :=
    hN.comp_radialRetraction hr
  -- Inside the open ball the cut-off nonlinearity agrees with `N`.
  have hMn : TauCeti.UniformContDiffOn ℝ n (N ∘ TauCeti.radialRetraction r) (ball (0 : X) r) :=
    hNn.congr <| eventuallyEq_of_mem isOpen_ball.mem_nhdsSet_self fun x hx ↦ by
      simp [TauCeti.radialRetraction_of_norm_le (mem_ball_zero_iff.1 hx).le]
  exact contDiffAt_lyapunovPerronGraphMap_of_uniformContDiffOn hs hu hα hMlip hsmall hMn
    (sub_pos.2 hξ₀) (ball_lyapunovPerronSolution_comp_radialRetraction_subset
      hs hu hr hN hsmall hα hN0 le_rfl)

/-- **The local stable graph map is `C¹`.** Suppose that `N` vanishes at the equilibrium and has
derivative `N' x` at every point `x` of the open ball of radius `r`, with `N'` uniformly continuous
there. Then the local stable graph map is continuously differentiable at every `ξ₀` small enough
that the uniform bound `K / (1 - 2 K (2 ε) / α) ‖ξ₀‖` on the Lyapunov--Perron solution with
parameter `ξ₀` is less than `r`: the solution then stays strictly inside the ball, where the
cutoff is invisible. -/
theorem contDiffAt_localStableGraphMap (hN0 : N 0 = 0) {N' : X → X →L[ℝ] X}
    (hNd : ∀ x ∈ ball (0 : X) r, HasFDerivAt N (N' x) x)
    (hN' : UniformContinuousOn N' (ball (0 : X) r)) {ξ₀ : X}
    (hξ₀ : (K : ℝ) / (1 - 2 * K * ((ε : ℝ) * 2) / α) * ‖ξ₀‖ < r) :
    ContDiffAt ℝ 1 (localStableGraphMap A P N r hs hu hr hN hsmall) ξ₀ :=
  contDiffAt_localStableGraphMap_of_uniformContDiffOn hs hu hr hN hsmall hN0
    (hN.uniformContDiffOn_one (mem_of_superset isOpen_ball.mem_nhdsSet_self ball_subset_closedBall)
      hNd hN') hξ₀

section Parametric

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
  {M : Λ → X → X} (hM : ∀ c, LipschitzOnWith ε (M c) (closedBall 0 r)) {U : Set Λ} {c₀ : Λ}

omit [NormedSpace ℝ Λ] [CompleteSpace Λ] in
/-- Continuous dependence on a parameter, the case `n = 0` of
`ContinuousLinearMap.contDiffAt_localStableGraphMap_prod_of_uniformContDiffOn`: if
`(c, x) ↦ M c x` is uniformly continuous on `U × ball 0 r`, with `0 < r`, then the local stable
graph map of `M c` at `ξ` is continuous in `(ξ, c)` on `univ × interior U`. It is Lipschitz in `ξ`
with a constant independent of `c`, and uniformly close remainders give uniformly close graph
maps. -/
private theorem continuousOn_localStableGraphMap_prod (hr0 : 0 < r)
    (hMu : UniformContinuousOn (fun p : Λ × X ↦ M p.1 p.2) (U ×ˢ ball (0 : X) r)) :
    ContinuousOn
      (fun p : X × Λ ↦ localStableGraphMap A P (M p.2) r hs hu hr (hM p.2) hsmall p.1)
      (univ ×ˢ interior U) := by
  have hα : 0 < α := pos_of_two_mul_mul_lt hsmall
  have hq : (0 : ℝ) < 1 - 2 * K * ((ε * 2 : ℝ≥0) : ℝ) / α := by
    have hsmallR : 2 * (K : ℝ) * ((ε * 2 : ℝ≥0) : ℝ) < α := by exact_mod_cast hsmall
    linarith [(div_lt_one (show (0 : ℝ) < α by exact_mod_cast hα)).2 hsmallR]
  set C : ℝ := 2 * K / α / (1 - 2 * K * ((ε * 2 : ℝ≥0) : ℝ) / α) with hCdef
  have hC : 0 ≤ C := div_nonneg (by positivity) hq.le
  have key (d : ℝ) : 2 * (K : ℝ) * d / α / (1 - 2 * K * ((ε * 2 : ℝ≥0) : ℝ) / α) = C * d := by
    rw [hCdef]
    ring
  refine continuousOn_prod_of_continuousOn_lipschitzOnWith _ _ (fun ξ _ ↦ ?_)
    fun c _ ↦ (lipschitzWith_localStableGraphMap hs hu hr (hM c) hsmall).lipschitzOnWith
  refine Metric.continuousOn_iff.2 fun c hc e he ↦ ?_
  have hd : 0 < e / (C + 1) := div_pos he (by linarith)
  obtain ⟨δ, hδ, hMδ⟩ := Metric.uniformContinuousOn_iff.1 hMu _ hd
  refine ⟨δ, hδ, fun c' hc' hcc' ↦ ?_⟩
  -- `M c'` and `M c` are `e / (C + 1)`-close on the open ball, hence on its closure.
  have hclose (z : X) (hz : z ∈ closedBall (0 : X) r) : ‖M c' z - M c z‖ ≤ e / (C + 1) := by
    have hcont : ContinuousOn (fun z ↦ ‖M c' z - M c z‖) (closedBall (0 : X) r) :=
      ((hM c').continuousOn.sub (hM c).continuousOn).norm
    have hz' : z ∈ closure (ball (0 : X) r) := by rwa [closure_ball (0 : X) hr0.ne']
    refine ContinuousWithinAt.closure_le hz' ((hcont z hz).mono ball_subset_closedBall)
      continuousWithinAt_const fun y hy ↦ ?_
    have h := hMδ (c', y) ⟨interior_subset hc', hy⟩ (c, y) ⟨interior_subset hc, hy⟩
      (by simpa [Prod.dist_eq, hδ] using hcc')
    rw [dist_eq_norm] at h
    exact h.le
  refine (dist_lyapunovPerronGraphMap_le_of_norm_sub_le hs hu hα
    ((hM c').comp_radialRetraction hr) ((hM c).comp_radialRetraction hr) hsmall hsmall
    (fun z ↦ hclose _ (TauCeti.radialRetraction_mem_closedBall hr z)) ξ).trans_lt ?_
  rw [key, mul_div_assoc', div_lt_iff₀ (by linarith)]
  nlinarith

/-- **The local stable graph map depends smoothly on a parameter.** Let `M c` be nonlinearities,
depending on a parameter `c` in a Banach space, that are `ε`-Lipschitz on the closed ball of
radius `r`, where `M c₀` vanishes at the equilibrium. Suppose that `(c, x) ↦ M c x` is
uniformly `C^n` (`TauCeti.UniformContDiffOn`) on `U × ball 0 r` for a neighborhood `U` of `c₀`
in the parameter space. Then the local stable graph map of `M c` at `ξ` is jointly `C^n` in
`(ξ, c)` at `(ξ₀, c₀)`, for every `ξ₀` small enough that the uniform bound
`K / (1 - 2 K (2 ε) / α) ‖ξ₀‖` on the Lyapunov--Perron solution is less than `r`. For `n = 0`
this is continuity near `(ξ₀, c₀)`. -/
theorem contDiffAt_localStableGraphMap_prod_of_uniformContDiffOn (hM0 : M c₀ 0 = 0)
    {n : ℕ} (hU : U ∈ 𝓝 c₀)
    (hMn : TauCeti.UniformContDiffOn ℝ n (fun p : Λ × X ↦ M p.1 p.2) (U ×ˢ ball (0 : X) r))
    {ξ₀ : X} (hξ₀ : (K : ℝ) / (1 - 2 * K * ((ε : ℝ) * 2) / α) * ‖ξ₀‖ < r) :
    ContDiffAt ℝ n
      (fun p : X × Λ ↦ localStableGraphMap A P (M p.2) r hs hu hr (hM p.2) hsmall p.1)
      (ξ₀, c₀) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hr0 : 0 < r :=
      (mul_nonneg (TauCeti.lyapunovPerronBound_nonneg hsmall) (norm_nonneg ξ₀)).trans_lt hξ₀
    rw [Nat.cast_zero, contDiffAt_zero]
    exact ⟨_, prod_mem_nhds univ_mem (interior_mem_nhds.2 hU),
      continuousOn_localStableGraphMap_prod hs hu hr hsmall hM hr0
        (TauCeti.uniformContDiffOn_zero_iff.1 hMn)⟩
  have hα : 0 < α := pos_of_two_mul_mul_lt hsmall
  obtain ⟨η, hη, hηU⟩ := Metric.mem_nhds_iff.1 (interior_mem_nhds.2 hU)
  have hδ : 0 < min η (r - (K : ℝ) / (1 - 2 * K * ((ε : ℝ) * 2) / α) * ‖ξ₀‖) :=
    lt_min hη (sub_pos.2 hξ₀)
  -- Inside the open set `interior U × ball 0 r` the cut-off family agrees with `M`.
  have hMn' : TauCeti.UniformContDiffOn ℝ n
      (fun p : Λ × X ↦ (M p.1 ∘ TauCeti.radialRetraction r) p.2)
      (interior U ×ˢ ball (0 : X) r) :=
    (hMn.mono (prod_mono interior_subset subset_rfl)).congr <|
      eventuallyEq_of_mem (isOpen_interior.prod isOpen_ball).mem_nhdsSet_self fun p hp ↦ by
        simp [TauCeti.radialRetraction_of_norm_le (mem_ball_zero_iff.1 hp.2).le]
  refine contDiffAt_lyapunovPerronGraphMap_prod_of_uniformContDiffOn hs hu hα hsmall
    (fun c ↦ (hM c).comp_radialRetraction hr) hn hMn' hδ fun t ↦ ?_
  rw [← ball_prod_same]
  exact prod_mono ((ball_subset_ball (min_le_left _ _)).trans hηU)
    ((ball_subset_ball (min_le_right _ _)).trans
      (ball_lyapunovPerronSolution_comp_radialRetraction_subset hs hu hr (hM c₀) hsmall hα
        hM0 le_rfl t))

end Parametric

omit [CompleteSpace X] in
/-- **Cutting off is invisible to a confined solution.** A forward curve that never leaves the
closed ball of radius `r` solves the original equation exactly when it solves the cut-off
equation. -/
theorem isIntegralCurveOn_comp_radialRetraction_iff {y : ℝ → X}
    (hmaps : MapsTo y (Ici 0) (closedBall 0 r)) :
    IsIntegralCurveOn y (fun _ z ↦ A z + N z) (Ici 0) ↔
      IsIntegralCurveOn y (fun _ z ↦ A z + (N ∘ TauCeti.radialRetraction r) z) (Ici 0) := by
  constructor <;> intro hy t ht
  · simpa only [Function.comp_apply,
      TauCeti.radialRetraction_of_norm_le (mem_closedBall_zero_iff.1 (hmaps ht))] using hy t ht
  · simpa only [Function.comp_apply,
      TauCeti.radialRetraction_of_norm_le (mem_closedBall_zero_iff.1 (hmaps ht))] using hy t ht

section LocalStable

variable (hN0 : N 0 = 0) (hP : IsIdempotentElem P) (hAP : Commute A P)

include hs hu hr hN hsmall hN0 hP hAP

omit hr in
/-- **A confined forward solution tends to the equilibrium.** The ball of confinement is where the
nonlinearity is small, so a solution that never leaves it is a Lyapunov--Perron solution of the
cut-off equation, and those decay. This is what makes the set below a *stable* set. -/
theorem tendsto_of_isIntegralCurveOn_mapsTo_closedBall {y : ℝ → X}
    (hy : IsIntegralCurveOn y (fun _ z ↦ A z + N z) (Ici 0))
    (hmaps : MapsTo y (Ici 0) (closedBall 0 r)) :
    Tendsto y atTop (𝓝 0) := by
  have hr : 0 ≤ r := (norm_nonneg _).trans (mem_closedBall_zero_iff.1 (hmaps (mem_Ici.2 le_rfl)))
  have hα : 0 < α := pos_of_two_mul_mul_lt hsmall
  have hMlip : LipschitzWith (ε * 2) (N ∘ TauCeti.radialRetraction r) :=
    hN.comp_radialRetraction hr
  refine (tendsto_lyapunovPerronSolution hs hu hα hMlip hsmall (by simp [hN0]) (y 0)).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (eqOn_lyapunovPerronSolution_of_isIntegralCurveOn hs hu hα hMlip hsmall hP hAP
    ((isIntegralCurveOn_comp_radialRetraction_iff hmaps).1 hy)
    (fun u hu' ↦ mem_closedBall_zero_iff.1 (hmaps hu')) (mem_Ici.2 ht)).symm

/-- **The local stable set at a hyperbolic equilibrium is a Lipschitz graph.** The initial values
of the solutions of `y' = A y + N y` on `[0, ∞)` that never leave the closed ball of radius `r`,
restricted to those whose `P`-component has norm at most `ρ`, are exactly the points
`v + localStableGraphMap v` with `v` in the range of `P` of norm at most `ρ`. Such solutions
automatically tend to the equilibrium, by
`ContinuousLinearMap.tendsto_of_isIntegralCurveOn_mapsTo_closedBall`.

The hypothesis on `ρ` is that the uniform bound `K / (1 - 2 K (2 ε) / α)` for Lyapunov--Perron
solutions carries the ball of radius `ρ` into the ball of radius `r`; it is what makes the cutoff
invisible to the solutions concerned. -/
theorem setOf_exists_isIntegralCurveOn_mapsTo_closedBall_eq_image {ρ : ℝ}
    (hρ : (K : ℝ) / (1 - 2 * K * ((ε : ℝ) * 2) / α) * ρ ≤ r) :
    {x : X | (∃ y : ℝ → X, IsIntegralCurveOn y (fun _ z ↦ A z + N z) (Ici 0) ∧ y 0 = x ∧
        MapsTo y (Ici 0) (closedBall 0 r)) ∧ ‖P x‖ ≤ ρ} =
      (fun v ↦ v + localStableGraphMap A P N r hs hu hr hN hsmall v) ''
        (range P ∩ closedBall 0 ρ) := by
  have hα : 0 < α := pos_of_two_mul_mul_lt hsmall
  have hMlip : LipschitzWith (ε * 2) (N ∘ TauCeti.radialRetraction r) :=
    hN.comp_radialRetraction hr
  have hM0 : (N ∘ TauCeti.radialRetraction r) 0 = 0 := by simp [hN0]
  -- The uniform bound on the Lyapunov--Perron solutions of the cut-off equation.
  have hbound : ∀ (ξ : X) (t : ℝ≥0),
      ‖lyapunovPerronSolution A P (N ∘ TauCeti.radialRetraction r) hs hu hα hMlip hsmall ξ t‖ ≤
        (K : ℝ) / (1 - 2 * K * ((ε : ℝ) * 2) / α) * ‖ξ‖ :=
    norm_lyapunovPerronSolution_le_mul_norm hs hu hα hMlip hsmall hM0
  ext x
  simp only [mem_ofPred_eq, mem_image, mem_inter_iff, mem_range, mem_closedBall_zero_iff]
  constructor
  · rintro ⟨⟨y, hy, rfl, hmaps⟩, hPx⟩
    have hfix := (exists_isIntegralCurveOn_bounded_iff hs hu hα hMlip hsmall hP hAP (y 0)).1
      ⟨y, (isIntegralCurveOn_comp_radialRetraction_iff hmaps).1 hy, rfl, r,
        fun t ht ↦ mem_closedBall_zero_iff.1 (hmaps ht)⟩
    exact ⟨P (y 0), ⟨⟨y 0, rfl⟩, hPx⟩,
      (invOn_add_lyapunovPerronGraphMap hs hu hα hMlip hsmall hP hAP).1 hfix⟩
  · rintro ⟨v, ⟨⟨w, rfl⟩, hv⟩, rfl⟩
    have hPP : P (P w) = P w :=
      (LinearMap.IsIdempotentElem.mem_range_iff
        (ContinuousLinearMap.IsIdempotentElem.toLinearMap hP)).mp
          (LinearMap.mem_range.mpr ⟨w, rfl⟩)
    set γ := lyapunovPerronSolution A P (N ∘ TauCeti.radialRetraction r) hs hu hα hMlip hsmall
      (P w) with hγ
    have hγ0 : γ 0 = P w + localStableGraphMap A P N r hs hu hr hN hsmall (P w) := by
      rw [hγ, lyapunovPerronSolution_zero_eq_add_lyapunovPerronGraphMap hs hu hα hMlip hsmall,
        hPP, localStableGraphMap]
    have hmaps : MapsTo (fun t : ℝ ↦ γ t.toNNReal) (Ici 0) (closedBall 0 r) := fun t _ ↦ by
      rw [mem_closedBall_zero_iff]
      calc ‖γ t.toNNReal‖ ≤ (K : ℝ) / (1 - 2 * K * ((ε : ℝ) * 2) / α) * ‖P w‖ := hbound _ _
        _ ≤ (K : ℝ) / (1 - 2 * K * ((ε : ℝ) * 2) / α) * ρ :=
            mul_le_mul_of_nonneg_left hv (TauCeti.lyapunovPerronBound_nonneg hsmall)
        _ ≤ r := hρ
    refine ⟨⟨fun t : ℝ ↦ γ t.toNNReal, ?_, by simpa using hγ0, hmaps⟩, ?_⟩
    · exact (isIntegralCurveOn_comp_radialRetraction_iff hmaps).2 fun t ht ↦
        isIntegralCurveOn_lyapunovPerronSolution hs hu hα hMlip hsmall (P w) t ht
    · rw [map_add, apply_localStableGraphMap hs hu hr hN hsmall hP hAP, add_zero, hPP]
      exact hv

omit hr in
/-- **The local stable-manifold theorem, Lipschitz form.** Near a hyperbolic equilibrium the
initial values of the forward solutions that stay in a fixed small ball, truncated by the condition
`‖P x‖ ≤ ρ`, form the graph of a Lipschitz map over a ball in the stable subspace `range P`. -/
theorem exists_setOf_exists_isIntegralCurveOn_mapsTo_closedBall_eq_image (hr0 : 0 < r) :
    ∃ ρ > 0,
      {x : X | (∃ y : ℝ → X, IsIntegralCurveOn y (fun _ z ↦ A z + N z) (Ici 0) ∧ y 0 = x ∧
          MapsTo y (Ici 0) (closedBall 0 r)) ∧ ‖P x‖ ≤ ρ} =
        (fun v ↦ v + localStableGraphMap A P N r hs hu hr0.le hN hsmall v) ''
          (range P ∩ closedBall 0 ρ) := by
  obtain ⟨ρ, hρ0, hρ⟩ := TauCeti.exists_pos_lyapunovPerronBound_mul_le K α ε hr0
  exact ⟨ρ, hρ0, setOf_exists_isIntegralCurveOn_mapsTo_closedBall_eq_image hs hu hr0.le hN
    hsmall hN0 hP hAP hρ⟩

end LocalStable

section LocalUnstable

variable (A P : X →L[ℝ] X) (N : X → X) (r : ℝ)
  (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : X, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
  (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : X, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
  (hr : 0 ≤ r) (hN : LipschitzOnWith ε N (closedBall 0 r))
  (hsmall : 2 * K * (ε * 2) < α)

omit [CompleteSpace X] in
/-- Time reversal turns the unstable dichotomy bound into the stable bound for `-A`
and the complementary projection. -/
theorem norm_exp_smul_neg_id_sub_apply_le (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : X,
    ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (t : ℝ) (ht : 0 ≤ t) (v : X) :
    ‖exp (t • (-A)) ((ContinuousLinearMap.id ℝ X - P) v)‖ ≤
      K * Real.exp (-α * t) * ‖v‖ := by
  simpa only [sub_apply, ContinuousLinearMap.id_apply, smul_neg, neg_smul, neg_neg, mul_neg,
    neg_mul] using hu (-t) (neg_nonpos.mpr ht) v

omit [CompleteSpace X] in
/-- Time reversal turns the stable dichotomy bound into the unstable bound for `-A`
and the complementary projection. -/
theorem norm_exp_smul_neg_sub_id_sub_apply_le (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : X,
    ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (t : ℝ) (ht : t ≤ 0) (v : X) :
    ‖exp (t • (-A)) (v - (ContinuousLinearMap.id ℝ X - P) v)‖ ≤
      K * Real.exp (α * t) * ‖v‖ := by
  simpa only [sub_apply, ContinuousLinearMap.id_apply, sub_sub_cancel, smul_neg, neg_smul,
    neg_neg, mul_neg, neg_mul] using hs (-t) (neg_nonneg.mpr ht) v

/-- The **local unstable graph map**, obtained by applying the local stable construction to the
time-reversed equation. When `P` is idempotent it depends only on the component in the range of
the complementary projection `1 - P`, by
`ContinuousLinearMap.localUnstableGraphMap_sub_map`; when `P` moreover commutes with `A` its
values lie in the range of `P`, by `ContinuousLinearMap.apply_localUnstableGraphMap`. -/
def localUnstableGraphMap : X → X :=
  localStableGraphMap (-A) (ContinuousLinearMap.id ℝ X - P) (-N) r
    (norm_exp_smul_neg_id_sub_apply_le A P hu)
    (norm_exp_smul_neg_sub_id_sub_apply_le A P hs) hr hN.neg hsmall

/-- Time reversal exchanges the local unstable graph with a local stable graph, using
the reversed dichotomy bounds for `-A` and the complementary projection. -/
theorem localUnstableGraphMap_def :
    localUnstableGraphMap A P N r hs hu hr hN hsmall =
      localStableGraphMap (-A) (ContinuousLinearMap.id ℝ X - P) (-N) r
        (norm_exp_smul_neg_id_sub_apply_le A P hu)
        (norm_exp_smul_neg_sub_id_sub_apply_le A P hs) hr hN.neg hsmall :=
  (rfl)

variable {A P N r}

/-- The local unstable graph map takes values in the kernel of the complementary projection,
that is, `P` fixes them. -/
@[simp]
theorem apply_localUnstableGraphMap (hP : IsIdempotentElem P) (hAP : Commute A P) (v : X) :
    P (localUnstableGraphMap A P N r hs hu hr hN hsmall v) =
      localUnstableGraphMap A P N r hs hu hr hN hsmall v := by
  have h0 := apply_localStableGraphMap (norm_exp_smul_neg_id_sub_apply_le A P hu)
    (norm_exp_smul_neg_sub_id_sub_apply_le A P hs) hr hN.neg hsmall hP.one_sub
      ((Commute.one_right (-A)).sub_right hAP.neg_left) v
  rw [sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero] at h0
  rw [localUnstableGraphMap]
  exact h0.symm

/-- The local unstable graph map depends only on the component in `range (1 - P)`. -/
@[simp]
theorem localUnstableGraphMap_sub_map (hP : IsIdempotentElem P) (v : X) :
    localUnstableGraphMap A P N r hs hu hr hN hsmall (v - P v) =
      localUnstableGraphMap A P N r hs hu hr hN hsmall v := by
  have h0 := localStableGraphMap_map (norm_exp_smul_neg_id_sub_apply_le A P hu)
    (norm_exp_smul_neg_sub_id_sub_apply_le A P hs) hr hN.neg hsmall hP.one_sub v
  rw [sub_apply, ContinuousLinearMap.id_apply] at h0
  rw [localUnstableGraphMap]
  exact h0

/-- If the nonlinearity fixes the equilibrium, so does the local unstable graph map. -/
@[simp]
theorem localUnstableGraphMap_zero (hN0 : N 0 = 0) :
    localUnstableGraphMap A P N r hs hu hr hN hsmall 0 = 0 := by
  exact localStableGraphMap_zero (norm_exp_smul_neg_id_sub_apply_le A P hu)
    (norm_exp_smul_neg_sub_id_sub_apply_le A P hs) hr hN.neg hsmall (by simp [hN0])

/-- **The local unstable graph map is flat at the equilibrium.** If the nonlinear remainder fixes
the equilibrium and has derivative zero there, then the local unstable graph map also has
derivative zero at the origin. -/
theorem hasFDerivAt_localUnstableGraphMap_zero (hN0 : N 0 = 0)
    (hN' : HasFDerivAt N (0 : X →L[ℝ] X) 0) :
    HasFDerivAt (localUnstableGraphMap A P N r hs hu hr hN hsmall)
      (0 : X →L[ℝ] X) 0 := by
  rw [localUnstableGraphMap]
  exact hasFDerivAt_localStableGraphMap_zero
    (norm_exp_smul_neg_id_sub_apply_le A P hu)
    (norm_exp_smul_neg_sub_id_sub_apply_le A P hs) hr hN.neg hsmall
    (by simp [hN0]) (by simpa using hN'.neg)

/-- **The local unstable graph map is `C^n`** under the hypotheses of
`ContinuousLinearMap.contDiffAt_localStableGraphMap_of_uniformContDiffOn`, by time reversal. -/
theorem contDiffAt_localUnstableGraphMap_of_uniformContDiffOn (hN0 : N 0 = 0) {n : ℕ}
    (hNn : TauCeti.UniformContDiffOn ℝ n N (ball (0 : X) r)) {ξ₀ : X}
    (hξ₀ : (K : ℝ) / (1 - 2 * K * ((ε : ℝ) * 2) / α) * ‖ξ₀‖ < r) :
    ContDiffAt ℝ n (localUnstableGraphMap A P N r hs hu hr hN hsmall) ξ₀ := by
  rw [localUnstableGraphMap]
  exact contDiffAt_localStableGraphMap_of_uniformContDiffOn
    (norm_exp_smul_neg_id_sub_apply_le A P hu)
    (norm_exp_smul_neg_sub_id_sub_apply_le A P hs) hr hN.neg hsmall (by simp [hN0])
    hNn.neg hξ₀

/-- **The local unstable graph map is `C¹`** under the hypotheses of
`ContinuousLinearMap.contDiffAt_localStableGraphMap`, by time reversal. -/
theorem contDiffAt_localUnstableGraphMap (hN0 : N 0 = 0) {N' : X → X →L[ℝ] X}
    (hNd : ∀ x ∈ ball (0 : X) r, HasFDerivAt N (N' x) x)
    (hN' : UniformContinuousOn N' (ball (0 : X) r)) {ξ₀ : X}
    (hξ₀ : (K : ℝ) / (1 - 2 * K * ((ε : ℝ) * 2) / α) * ‖ξ₀‖ < r) :
    ContDiffAt ℝ 1 (localUnstableGraphMap A P N r hs hu hr hN hsmall) ξ₀ := by
  rw [localUnstableGraphMap]
  exact contDiffAt_localStableGraphMap
    (norm_exp_smul_neg_id_sub_apply_le A P hu)
    (norm_exp_smul_neg_sub_id_sub_apply_le A P hs) hr hN.neg hsmall (by simp [hN0])
    (fun x hx ↦ (hNd x hx).neg) (uniformContinuous_neg.comp_uniformContinuousOn hN') hξ₀

/-- **The local unstable graph map depends smoothly on a parameter**, under the hypotheses of
`ContinuousLinearMap.contDiffAt_localStableGraphMap_prod_of_uniformContDiffOn`, by time
reversal. -/
theorem contDiffAt_localUnstableGraphMap_prod_of_uniformContDiffOn {Λ : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ] {M : Λ → X → X}
    (hM : ∀ c, LipschitzOnWith ε (M c) (closedBall 0 r)) {c₀ : Λ} (hM0 : M c₀ 0 = 0)
    {n : ℕ} {U : Set Λ} (hU : U ∈ 𝓝 c₀)
    (hMn : TauCeti.UniformContDiffOn ℝ n (fun p : Λ × X ↦ M p.1 p.2) (U ×ˢ ball (0 : X) r))
    {ξ₀ : X} (hξ₀ : (K : ℝ) / (1 - 2 * K * ((ε : ℝ) * 2) / α) * ‖ξ₀‖ < r) :
    ContDiffAt ℝ n
      (fun p : X × Λ ↦ localUnstableGraphMap A P (M p.2) r hs hu hr (hM p.2) hsmall p.1)
      (ξ₀, c₀) :=
  contDiffAt_localStableGraphMap_prod_of_uniformContDiffOn
    (norm_exp_smul_neg_id_sub_apply_le A P hu) (norm_exp_smul_neg_sub_id_sub_apply_le A P hs) hr
    hsmall (M := fun c ↦ -M c) (fun c ↦ (hM c).neg) (by simp [hM0]) hU hMn.neg hξ₀

/-- The local unstable graph map has the same Lipschitz bound as the stable graph map. -/
theorem lipschitzWith_localUnstableGraphMap :
    LipschitzWith (2 * K * (ε * 2) / α * (K / (1 - 2 * K * (ε * 2) / α)))
      (localUnstableGraphMap A P N r hs hu hr hN hsmall) := by
  exact lipschitzWith_localStableGraphMap (norm_exp_smul_neg_id_sub_apply_le A P hu)
    (norm_exp_smul_neg_sub_id_sub_apply_le A P hs) hr hN.neg hsmall

/-- If the nonlinearity fixes the equilibrium, the local unstable set lies in a cone around
`range (1 - P)` whose opening tends to `0` with the Lipschitz constant of the nonlinearity. This
is the unstable counterpart of `ContinuousLinearMap.norm_localStableGraphMap_le`. -/
theorem norm_localUnstableGraphMap_le (hN0 : N 0 = 0) (v : X) :
    ‖localUnstableGraphMap A P N r hs hu hr hN hsmall v‖ ≤
      ((2 * K * (ε * 2) / α * (K / (1 - 2 * K * (ε * 2) / α)) : ℝ≥0) : ℝ) * ‖v‖ :=
  norm_localStableGraphMap_le (norm_exp_smul_neg_id_sub_apply_le A P hu)
    (norm_exp_smul_neg_sub_id_sub_apply_le A P hs) hr hN.neg hsmall (by simp [hN0]) v

open scoped Pointwise

/-- A backward solution confined to the ball on which the nonlinearity is small tends to the
equilibrium in backward time. -/
theorem tendsto_atBot_of_isIntegralCurveOn_mapsTo_closedBall
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : X, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : X, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (hN : LipschitzOnWith ε N (closedBall 0 r))
    (hsmall : 2 * K * (ε * 2) < α) (hN0 : N 0 = 0)
    (hP : IsIdempotentElem P) (hAP : Commute A P) {y : ℝ → X}
    (hy : IsIntegralCurveOn y (fun _ z ↦ A z + N z) (Iic 0))
    (hmaps : MapsTo y (Iic 0) (closedBall 0 r)) :
    Tendsto y atBot (nhds 0) := by
  have hmaps' : MapsTo (fun t ↦ y (-t)) (Ici 0) (closedBall 0 r) := by
    intro t ht
    exact hmaps (by simpa using ht)
  have hy' :
      IsIntegralCurveOn (fun t ↦ y (-t)) (fun _ z ↦ (-A) z + (-N) z) (Ici 0) := by
    simpa [Function.comp_def, Pi.neg_def, one_smul, neg_add, add_comm] using
      (isIntegralCurveOn_comp_mul_ne_zero (γ := y) (v := fun _ z ↦ A z + N z)
        (s := Iic 0) (a := -1) (by norm_num)).mpr hy
  have hforward := tendsto_of_isIntegralCurveOn_mapsTo_closedBall
    (norm_exp_smul_neg_id_sub_apply_le A P hu)
    (norm_exp_smul_neg_sub_id_sub_apply_le A P hs) hN.neg hsmall
    (by simp [hN0]) hP.one_sub ((Commute.one_right (-A)).sub_right hAP.neg_left)
    hy' hmaps'
  simpa only [Function.comp_def, neg_neg] using hforward.comp tendsto_neg_atBot_atTop

/-- **The local unstable set at a hyperbolic equilibrium is a Lipschitz graph.** The initial
values of the solutions of `y' = A y + N y` on `(-∞, 0]` that never leave the closed ball of
radius `r`, restricted to those whose `1 - P` component has norm at most `ρ`, are exactly the
points `v + localUnstableGraphMap v` with `v` in the range of `1 - P` of norm at most `ρ`. Such
solutions automatically tend to the equilibrium in backward time, by
`ContinuousLinearMap.tendsto_atBot_of_isIntegralCurveOn_mapsTo_closedBall`.

The hypothesis on `ρ` is the one of
`ContinuousLinearMap.setOf_exists_isIntegralCurveOn_mapsTo_closedBall_eq_image`, read for the
time-reversed equation: time reversal changes neither the constants `K`, `α` nor the Lipschitz
constant `ε` of the nonlinearity. -/
theorem setOf_exists_isIntegralCurveOn_Iic_mapsTo_closedBall_eq_image
    (hN0 : N 0 = 0) (hP : IsIdempotentElem P) (hAP : Commute A P) {ρ : ℝ}
    (hρ : (K : ℝ) / (1 - 2 * K * ((ε : ℝ) * 2) / α) * ρ ≤ r) :
    {x : X | (∃ y : ℝ → X, IsIntegralCurveOn y (fun _ z ↦ A z + N z) (Iic 0) ∧ y 0 = x ∧
        MapsTo y (Iic 0) (closedBall 0 r)) ∧
        ‖(ContinuousLinearMap.id ℝ X - P) x‖ ≤ ρ} =
      (fun v ↦ v + localUnstableGraphMap A P N r hs hu hr hN hsmall v) ''
        (range (ContinuousLinearMap.id ℝ X - P) ∩ closedBall 0 ρ) := by
  rw [localUnstableGraphMap, ← setOf_exists_isIntegralCurveOn_mapsTo_closedBall_eq_image
    (norm_exp_smul_neg_id_sub_apply_le A P hu)
    (norm_exp_smul_neg_sub_id_sub_apply_le A P hs) hr hN.neg hsmall
    (by simp [hN0]) hP.one_sub ((Commute.one_right (-A)).sub_right hAP.neg_left) hρ]
  ext x
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨⟨y, hy, rfl, hmaps⟩, hx⟩
    have hy' :
        IsIntegralCurveOn (fun t ↦ y (-t)) (fun _ z ↦ (-A) z + (-N) z) (Ici 0) := by
      simpa [Function.comp_def, Pi.neg_def, one_smul, neg_add, add_comm] using
        (isIntegralCurveOn_comp_mul_ne_zero (γ := y) (v := fun _ z ↦ A z + N z)
          (s := Iic 0) (a := -1) (by norm_num)).mpr hy
    exact ⟨⟨fun t ↦ y (-t), hy', by simp, fun t ht ↦ hmaps (by simpa using ht)⟩, hx⟩
  · rintro ⟨⟨y, hy, rfl, hmaps⟩, hx⟩
    have hy' : IsIntegralCurveOn (fun t ↦ y (-t)) (fun _ z ↦ A z + N z) (Iic 0) := by
      apply (isIntegralCurveOn_comp_mul_ne_zero (γ := fun t ↦ y (-t))
        (v := fun _ z ↦ A z + N z) (s := Iic 0) (a := -1) (by norm_num)).mp
      simpa [Function.comp_def, Pi.neg_def, one_smul, neg_add, add_comm] using hy
    exact ⟨⟨fun t ↦ y (-t), hy', by simp, fun t ht ↦ hmaps (by simpa using ht)⟩, hx⟩

omit hr in
/-- **The local unstable-manifold theorem, Lipschitz form.** Near a hyperbolic equilibrium the
initial values of backward solutions confined to a fixed small ball, truncated by the norm of
their `1 - P` component, form a graph over a ball in `range (1 - P)`. -/
theorem exists_setOf_exists_isIntegralCurveOn_Iic_mapsTo_closedBall_eq_image
    (hN0 : N 0 = 0) (hP : IsIdempotentElem P) (hAP : Commute A P) (hr0 : 0 < r) :
    ∃ ρ > 0,
      {x : X | (∃ y : ℝ → X, IsIntegralCurveOn y (fun _ z ↦ A z + N z) (Iic 0) ∧ y 0 = x ∧
          MapsTo y (Iic 0) (closedBall 0 r)) ∧
          ‖(ContinuousLinearMap.id ℝ X - P) x‖ ≤ ρ} =
        (fun v ↦ v + localUnstableGraphMap A P N r hs hu hr0.le hN hsmall v) ''
          (range (ContinuousLinearMap.id ℝ X - P) ∩ closedBall 0 ρ) := by
  obtain ⟨ρ, hρ0, hρ⟩ := TauCeti.exists_pos_lyapunovPerronBound_mul_le K α ε hr0
  exact ⟨ρ, hρ0, setOf_exists_isIntegralCurveOn_Iic_mapsTo_closedBall_eq_image hs hu hr0.le hN
    hsmall hN0 hP hAP hρ⟩

end LocalUnstable

section Perturbation

variable {A P : X →L[ℝ] X} {K α ε η : ℝ≥0} {N M : X → X}
  (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : X,
    ‖NormedSpace.exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
  (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : X,
    ‖NormedSpace.exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)

section Local

variable {r : ℝ} (hr : 0 ≤ r)
  (hNr : LipschitzOnWith ε N (closedBall 0 r))
  (hMr : LipschitzOnWith η M (closedBall 0 r))
  (hsmallN : 2 * K * (ε * 2) < α) (hsmallM : 2 * K * (η * 2) < α)

/-- Uniformly close remainders on a common ball give uniformly close local stable graphs.
No bound outside the ball is required. -/
theorem dist_localStableGraphMap_le_of_norm_sub_le
    {d : ℝ} (hNM : ∀ z ∈ closedBall 0 r, ‖N z - M z‖ ≤ d) (ξ : X) :
    dist (localStableGraphMap A P N r hs hu hr hNr hsmallN ξ)
      (localStableGraphMap A P M r hs hu hr hMr hsmallM ξ) ≤
        (2 * K * d / α) / (1 - 2 * K * (ε * 2) / α) := by
  have hα' : 0 < α := lt_of_le_of_lt (by positivity) hsmallN
  exact dist_lyapunovPerronGraphMap_le_of_norm_sub_le hs hu hα'
    (hNr.comp_radialRetraction hr) (hMr.comp_radialRetraction hr) hsmallN hsmallM
    (fun z ↦ hNM _ (TauCeti.radialRetraction_mem_closedBall hr z)) ξ

/-- Uniformly close remainders on a common ball give uniformly close local unstable graphs,
by applying the stable estimate to the time-reversed vector fields. -/
theorem dist_localUnstableGraphMap_le_of_norm_sub_le
    {d : ℝ} (hNM : ∀ z ∈ closedBall 0 r, ‖N z - M z‖ ≤ d) (ξ : X) :
    dist (localUnstableGraphMap A P N r hs hu hr hNr hsmallN ξ)
      (localUnstableGraphMap A P M r hs hu hr hMr hsmallM ξ) ≤
        (2 * K * d / α) / (1 - 2 * K * (ε * 2) / α) := by
  unfold localUnstableGraphMap
  exact dist_localStableGraphMap_le_of_norm_sub_le _ _ hr hNr.neg hMr.neg
    hsmallN hsmallM (fun z hz ↦ by
      simpa only [Pi.neg_apply, neg_sub_neg, norm_sub_rev] using hNM z hz) ξ

end Local

section UniformConvergence

variable {ι : Type*} {l : Filter ι} {F : ι → X → X} {ηs : ι → ℝ≥0}
  {r : ℝ} (hr : 0 ≤ r) (hNr : LipschitzOnWith ε N (closedBall 0 r))
  (hF : ∀ i, LipschitzOnWith (ηs i) (F i) (closedBall 0 r))
  (hsmallN : 2 * K * (ε * 2) < α) (hsmallF : ∀ i, 2 * K * (ηs i * 2) < α)

/-- Uniform convergence on the confinement ball gives uniform convergence, in the sup norm
over the whole forward half-line, of the cut-off Lyapunov--Perron solutions. This convergence
is uniform over all stable parameters; approximating Lipschitz constants need not share a
uniform reserve below the contraction threshold. -/
theorem tendstoUniformly_lyapunovPerronSolution_comp_radialRetraction (hα : 0 < α)
    (hFN : TendstoUniformlyOn F N l (closedBall 0 r)) :
    TendstoUniformly
      (fun i ↦ lyapunovPerronSolution A P (F i ∘ TauCeti.radialRetraction r)
        hs hu hα ((hF i).comp_radialRetraction hr) (hsmallF i))
      (lyapunovPerronSolution A P (N ∘ TauCeti.radialRetraction r)
        hs hu hα (hNr.comp_radialRetraction hr) hsmallN) l := by
  let C : ℝ := (2 * K / α) / (1 - 2 * K * ((ε : ℝ) * 2) / α)
  refine Metric.tendstoUniformly_iff.2 fun e he ↦ ?_
  obtain ⟨d, hd, hCd⟩ := exists_pos_mul_lt he C
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hFN d hd] with i hi ξ
  have hb := dist_lyapunovPerronSolution_le_of_norm_sub_le hs hu hα
    (hNr.comp_radialRetraction hr) ((hF i).comp_radialRetraction hr) hsmallN (hsmallF i)
    (fun z ↦ by simpa only [dist_eq_norm, Function.comp_apply] using
      (hi _ (TauCeti.radialRetraction_mem_closedBall hr z)).le) ξ
  calc
    _ ≤ C * d := by convert hb using 1; dsimp [C]; ring
    _ < e := hCd

/-- Uniform convergence of small nonlinear remainders on the ball of confinement implies
uniform convergence of the local stable graph maps. The approximating Lipschitz constants
need not share a uniform reserve below the contraction threshold. -/
theorem tendstoUniformly_localStableGraphMap
    (hFN : TendstoUniformlyOn F N l (closedBall 0 r)) :
    TendstoUniformly
      (fun i ↦ localStableGraphMap A P (F i) r hs hu hr (hF i) (hsmallF i))
      (localStableGraphMap A P N r hs hu hr hNr hsmallN) l := by
  have hα : 0 < α := pos_of_two_mul_mul_lt hsmallN
  have hsolutions := tendstoUniformly_lyapunovPerronSolution_comp_radialRetraction
    hs hu hr hNr hF hsmallN hsmallF hα hFN
  refine Metric.tendstoUniformly_iff.2 fun e he ↦ ?_
  filter_upwards [Metric.tendstoUniformly_iff.1 hsolutions e he] with i hi ξ
  rw [localStableGraphMap_def A P N r hs hu hr hNr hsmallN hα,
    localStableGraphMap_def A P (F i) r hs hu hr (hF i) (hsmallF i) hα,
    ← dist_add_left (P ξ), ← lyapunovPerronSolution_zero_eq_add_lyapunovPerronGraphMap,
    ← lyapunovPerronSolution_zero_eq_add_lyapunovPerronGraphMap]
  exact (BoundedContinuousFunction.dist_coe_le_dist 0).trans_lt (hi ξ)

/-- Uniform convergence of small nonlinear remainders on the ball of confinement implies
uniform convergence of the local unstable graph maps. -/
theorem tendstoUniformly_localUnstableGraphMap
    (hFN : TendstoUniformlyOn F N l (closedBall 0 r)) :
    TendstoUniformly
      (fun i ↦ localUnstableGraphMap A P (F i) r hs hu hr (hF i) (hsmallF i))
      (localUnstableGraphMap A P N r hs hu hr hNr hsmallN) l := by
  unfold localUnstableGraphMap
  exact tendstoUniformly_localStableGraphMap _ _ hr hNr.neg (fun i ↦ (hF i).neg)
    hsmallN hsmallF hFN.neg

end UniformConvergence

end Perturbation

end ContinuousLinearMap

end
