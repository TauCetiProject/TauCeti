/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Calculus.ContDiff.UniformOn
public import TauCeti.Analysis.ODE.LyapunovPerron.Graph
public import TauCeti.Analysis.ODE.LyapunovPerron.Linear
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.FDeriv.BoundedContinuousFunction
import TauCeti.Analysis.Calculus.ImplicitFunction.FixedPoint

/-!
# Smooth dependence of Lyapunov--Perron solutions on the parameter

Let `A` and `P` be bounded operators on a real Banach space `X` satisfying the forward and
backward exponential estimates of the Lyapunov--Perron construction, with constant `K` and rate
`α`, and let the nonlinearity `N` be `ε`-Lipschitz with `2 K ε < α`. The Lyapunov--Perron
solution `ContinuousLinearMap.lyapunovPerronSolution ξ` is the fixed point of the operator

`T ξ γ = (t ↦ exp (t A) (P ξ)) + I (N ∘ γ)`

on bounded continuous curves on `[0, ∞)`, where `I` is the bounded linear integral operator
`ContinuousLinearMap.lyapunovPerronIntegralCLM`. It is Lipschitz in `ξ`.

This file shows that it is `C¹` in `ξ` wherever the nonlinearity is `C¹` along the solution.
Suppose that `N` has derivative `N' x` at every point `x` of a set `s`, that `N'` is uniformly
continuous on `s`, and that the values of the solution with parameter `ξ₀` stay a fixed distance
`δ > 0` inside `s`. The superposition operator `γ ↦ N ∘ γ` is then `C¹` near that solution
(`BoundedContinuousFunction.contDiffAt_comp`), with derivative pointwise multiplication by
`N' (γ t)`, of operator norm at most `ε`. So the partial derivative in `γ` of the equation
`γ - T ξ γ = 0` is the identity minus an operator of norm at most `2 K ε / α < 1`, hence
invertible, and the implicit function theorem (`ContDiffAt.implicitFunction`) gives a `C¹`
solution of the equation near `ξ₀`. Uniqueness of fixed points of the contraction `T ξ`
identifies it with the Lyapunov--Perron solution.

Differentiating the fixed-point equation then shows that the derivative `η` in the direction `v`
solves the *variational* Lyapunov--Perron equation, the linearization of the integral equation
along the solution `γ₀`:

`η t = exp (t A) (P v) + lyapunovPerronIntegral A P (s ↦ N' (γ₀ s) (η s)) t`.

The Lyapunov--Perron graph map, the value at time `0` minus `P ξ`, is therefore `C¹` as well.
If `N` is uniformly `C^n` on `s` (`TauCeti.UniformContDiffOn`), the same argument with
`BoundedContinuousFunction.contDiffAt_comp_of_uniformContDiffOn` gives a `C^n` solution and graph
map. After a cutoff, the graph map describes the local stable manifold at a hyperbolic equilibrium
(`TauCeti/Analysis/ODE/LyapunovPerron/Local.lean`), so these results upgrade that Lipschitz graph
to a `C¹` one.

The same implicit function argument applies to a family of nonlinearities `M c`, `ε`-Lipschitz for
every value of a parameter `c` in a Banach space. If `(c, x) ↦ M c x` is uniformly `C^n` near the
points `(c₀, γ₀ t)` of the solution `γ₀` with nonlinearity `M c₀`, the superposition
`(c, γ) ↦ M c ∘ γ` is jointly `C^n`
(`BoundedContinuousFunction.contDiffAt_prod_comp_of_uniformContDiffOn`), and the solution and the
graph map are jointly `C^n` in `ξ` and `c`. The partial derivative in `γ` is controlled by the
Lipschitz constant `ε` alone, through the bound on the derivative of a Lipschitz map.

## Main declarations

* `ContinuousLinearMap.contDiffAt_lyapunovPerronSolution_of_uniformContDiffOn`: the
  Lyapunov--Perron solution is `C^n` in its parameter when the nonlinearity is uniformly `C^n`
  near the solution.
* `ContinuousLinearMap.contDiffAt_lyapunovPerronSolution`: the Lyapunov--Perron solution is `C¹`
  in its parameter at every parameter whose solution stays a positive distance inside the region
  where the nonlinearity is `C¹` with uniformly continuous derivative.
* `ContinuousLinearMap.fderiv_lyapunovPerronSolution_apply`: its derivative solves the
  variational Lyapunov--Perron equation.
* `ContinuousLinearMap.contDiffAt_lyapunovPerronGraphMap_of_uniformContDiffOn`: the graph map is
  `C^n` at such parameters.
* `ContinuousLinearMap.contDiffAt_lyapunovPerronGraphMap`: the Lyapunov--Perron graph map is `C¹`
  at such parameters.
* `ContinuousLinearMap.contDiff_lyapunovPerronSolution` and
  `ContinuousLinearMap.contDiff_lyapunovPerronGraphMap`: on a proper space, a globally `C^n`
  nonlinearity, `n` finite or infinite, has a globally `C^n` solution map and graph map.
* `ContinuousLinearMap.contDiffAt_lyapunovPerronSolution_prod_of_uniformContDiffOn` and
  `ContinuousLinearMap.contDiffAt_lyapunovPerronGraphMap_prod_of_uniformContDiffOn`: the solution
  and the graph map of a family of nonlinearities `M c` are jointly `C^n` in `ξ` and `c`.

## References

* C. Chicone, *Ordinary Differential Equations with Applications*, 2nd ed., Springer, 2006,
  Section 4.3 (smoothness of the stable manifold via the fixed-point equation).
* W. A. Coppel, *Dichotomies in Stability Theory*, Lecture Notes in Mathematics 629, Springer,
  1978, Chapter 5.
-/

public section

open Metric NormedSpace Set Topology
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace ContinuousLinearMap

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {K α ε : ℝ≥0} {A P : X →L[ℝ] X} {N : X → X}
  (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : X, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
  (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : X, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
  (hα : 0 < α) (hN : LipschitzWith ε N) (hsmall : 2 * K * ε < α)

omit [CompleteSpace X] in
include hs in
/-- The homogeneous term of the Lyapunov--Perron equation is bounded by `K ‖ξ‖` in forward
time. -/
private theorem norm_exp_smul_apply_le (ξ : X) (t : ℝ≥0) :
    ‖exp ((t : ℝ) • A) (P ξ)‖ ≤ K * ‖ξ‖ :=
  calc ‖exp ((t : ℝ) • A) (P ξ)‖ ≤ K * Real.exp (-α * t) * ‖ξ‖ := hs t t.val_nonneg ξ
    _ ≤ K * 1 * ‖ξ‖ := by
      gcongr
      exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.2 α.coe_nonneg) t.val_nonneg)
    _ = K * ‖ξ‖ := by ring

/-- The homogeneous term `ξ ↦ (t ↦ exp (t A) (P ξ))` of the Lyapunov--Perron equation, as a
bounded linear map into bounded continuous curves on `[0, ∞)`. -/
private def lyapunovPerronHomogeneousCLM : X →L[ℝ] (ℝ≥0 →ᵇ X) :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ BoundedContinuousFunction.ofNormedAddCommGroup
        (fun t : ℝ≥0 ↦ exp ((t : ℝ) • A) (P ξ))
        (((differentiable_exp_smul_const ℝ A).continuous.comp NNReal.continuous_coe).clm_apply
          continuous_const)
        (K * ‖ξ‖) (norm_exp_smul_apply_le hs ξ)
      map_add' := fun ξ ζ ↦ by ext t; simp
      map_smul' := fun c ξ ↦ by ext t; simp }
    K fun ξ ↦ BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity)
      (norm_exp_smul_apply_le hs ξ)

private theorem lyapunovPerronHomogeneousCLM_apply (ξ : X) (t : ℝ≥0) :
    lyapunovPerronHomogeneousCLM hs ξ t = exp ((t : ℝ) • A) (P ξ) :=
  (rfl)

/-- The Lyapunov--Perron operator splits as the homogeneous term plus the integral operator
applied to the superposition `N ∘ γ`. -/
private theorem lyapunovPerronMap_eq_add (ξ : X) (γ : ℝ≥0 →ᵇ X) :
    lyapunovPerronMap A P N hs hu hα hN ξ γ =
      lyapunovPerronHomogeneousCLM hs ξ +
        lyapunovPerronIntegralCLM A P hs hu hα (γ.comp N hN) := by
  ext t
  simp [lyapunovPerronHomogeneousCLM_apply]

/-- The Lyapunov--Perron solution is the homogeneous term plus the integral operator applied to
the superposition of the nonlinearity with the solution. -/
private theorem lyapunovPerronSolution_eq_add (ξ : X) :
    lyapunovPerronSolution A P N hs hu hα hN hsmall ξ =
      lyapunovPerronHomogeneousCLM hs ξ + lyapunovPerronIntegralCLM A P hs hu hα
        ((lyapunovPerronSolution A P N hs hu hα hN hsmall ξ).comp N hN) := by
  rw [← lyapunovPerronMap_eq_add hs hu hα hN]
  exact (isFixedPt_lyapunovPerronSolution hs hu hα hN hsmall ξ).symm

include hsmall in
/-- Postcomposing an operator of norm at most `ε` with the Lyapunov--Perron integral operator gives
an operator of norm less than `1`. -/
private theorem norm_lyapunovPerronIntegralCLM_comp_lt_one {D : (ℝ≥0 →ᵇ X) →L[ℝ] ℝ≥0 →ᵇ X}
    (hD : ‖D‖ ≤ ε) : ‖lyapunovPerronIntegralCLM A P hs hu hα ∘L D‖ < 1 := by
  have hαR : (0 : ℝ) < α := by exact_mod_cast hα
  have hsmallR : 2 * (K : ℝ) * ε < α := by exact_mod_cast hsmall
  calc _ ≤ ‖lyapunovPerronIntegralCLM A P hs hu hα‖ * ‖D‖ := opNorm_comp_le _ _
    _ ≤ 2 * K / α * ε := mul_le_mul (norm_lyapunovPerronIntegralCLM_le hs hu hα) hD
        (norm_nonneg _) (by positivity)
    _ = 2 * K * ε / α := by ring
    _ < 1 := (div_lt_one hαR).2 hsmallR

/-- A solution of the Lyapunov--Perron equation `γ = E ξ + I (N ∘ γ)` is the Lyapunov--Perron
solution, by uniqueness of the fixed point of the contraction. -/
private theorem eq_lyapunovPerronSolution_of_eq_add {ξ : X} {γ : ℝ≥0 →ᵇ X}
    (hγ : γ = lyapunovPerronHomogeneousCLM hs ξ +
      lyapunovPerronIntegralCLM A P hs hu hα (γ.comp N hN)) :
    γ = lyapunovPerronSolution A P N hs hu hα hN hsmall ξ := by
  have hfix : γ = lyapunovPerronMap A P N hs hu hα hN ξ γ := by
    rw [lyapunovPerronMap_eq_add hs hu hα hN]
    exact hγ
  exact eq_lyapunovPerronSolution hs hu hα hN hsmall fun t ↦ by
    rw [← lyapunovPerronMap_apply hs hu hα hN, ← hfix]

include hsmall in
/-- **The implicit function argument.** Let the solutions `S q` of a family of equations
`γ = H q + I (Θ (q, γ))`, indexed by a normed space of parameters, be unique. If `H` and `Θ` are
`C^n` (`n ≥ 1`) and `γ ↦ Θ (q₀, γ)` is `ε`-Lipschitz, then `S` is `C^n` at `q₀`: the partial
derivative in `γ` of `γ - (H q + I (Θ (q, γ)))` is the identity minus an operator of norm at most
`2 K ε / α < 1`. -/
private theorem contDiffAt_of_eq_add_lyapunovPerronIntegralCLM {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q] {n : ℕ} (hn : 1 ≤ n)
    {H : Q → ℝ≥0 →ᵇ X} (hH : ContDiff ℝ n H) {Θ : Q × (ℝ≥0 →ᵇ X) → ℝ≥0 →ᵇ X} {q₀ : Q}
    {γ₀ : ℝ≥0 →ᵇ X}
    (hΘ : ContDiffAt ℝ n Θ (q₀, γ₀)) (hΘε : LipschitzWith ε fun γ ↦ Θ (q₀, γ))
    (hγ₀ : γ₀ = H q₀ + lyapunovPerronIntegralCLM A P hs hu hα (Θ (q₀, γ₀)))
    {S : Q → ℝ≥0 →ᵇ X}
    (hS : ∀ q γ, γ = H q + lyapunovPerronIntegralCLM A P hs hu hα (Θ (q, γ)) → γ = S q) :
    ContDiffAt ℝ n S q₀ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hn0 : ((m + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := Nat.cast_ne_zero.2 m.succ_ne_zero
  set I := lyapunovPerronIntegralCLM A P hs hu hα
  -- The solutions are the fixed points of `Φ (q, ·)`, where `Φ (q, γ) = H q + I (Θ (q, γ))`.
  set Φ : Q × (ℝ≥0 →ᵇ X) → ℝ≥0 →ᵇ X := fun p ↦ H p.1 + I (Θ p)
  have hΦ : ContDiffAt ℝ (m + 1 : ℕ) Φ (q₀, γ₀) :=
    (hH.contDiffAt.comp (q₀, γ₀) contDiffAt_fst).add (I.contDiff.contDiffAt.comp (q₀, γ₀) hΘ)
  have hΘd : HasFDerivAt Θ (fderiv ℝ Θ (q₀, γ₀)) (q₀, γ₀) :=
    (hΘ.differentiableAt hn0).hasFDerivAt
  have hΦ' : HasFDerivAt Φ (fderiv ℝ H q₀ ∘L fst ℝ Q (ℝ≥0 →ᵇ X) + I ∘L fderiv ℝ Θ (q₀, γ₀))
      (q₀, γ₀) :=
    (((hH.differentiable hn0) q₀).hasFDerivAt.comp (q₀, γ₀) hasFDerivAt_fst).add
      (I.hasFDerivAt.comp (q₀, γ₀) hΘd)
  -- The partial derivative of `Θ` in `γ` has norm at most the Lipschitz constant `ε`.
  set D := fderiv ℝ Θ (q₀, γ₀) ∘L inr ℝ Q (ℝ≥0 →ᵇ X)
  have hD : ‖D‖ ≤ ε := (hΘd.comp γ₀ (hasFDerivAt_prodMk_right q₀ γ₀)).le_of_lipschitz hΘε
  have hpartial : fderiv ℝ Φ (q₀, γ₀) ∘L inr ℝ Q (ℝ≥0 →ᵇ X) = I ∘L D := by
    rw [hΦ'.fderiv]
    ext h : 1
    simp [D]
  refine hΦ.contDiffAt_of_isFixedPt_of_norm_lt_one hn0 hγ₀.symm
    (hpartial ▸ norm_lyapunovPerronIntegralCLM_comp_lt_one hs hu hα hsmall hD)
    (Filter.Eventually.of_forall fun p hp ↦ (hS p.1 p.2 hp.symm).symm)

variable {N' : X → X →L[ℝ] X} {s : Set X} {δ : ℝ} {ξ₀ : X}

/-- **The Lyapunov--Perron solution is `C^n` in its parameter.** Suppose that the nonlinearity `N`
is uniformly `C^n` on a set `s` (`TauCeti.UniformContDiffOn`), and that the values
of the Lyapunov--Perron solution with parameter `ξ₀` stay a distance `δ > 0` inside `s`. Then the
solution, as a bounded continuous curve with the sup norm, is `C^n` in the parameter near `ξ₀`. -/
theorem contDiffAt_lyapunovPerronSolution_of_uniformContDiffOn {n : ℕ}
    (hNn : TauCeti.UniformContDiffOn ℝ n N s) (hδ : 0 < δ)
    (hξ₀ : ∀ t, ball (lyapunovPerronSolution A P N hs hu hα hN hsmall ξ₀ t) δ ⊆ s) :
    ContDiffAt ℝ n (lyapunovPerronSolution A P N hs hu hα hN hsmall) ξ₀ := by
  cases n with
  | zero =>
    exact (contDiff_zero.2 (lipschitzWith_lyapunovPerronSolution hs hu hα hN hsmall).continuous
      ).contDiffAt
  | succ m =>
    exact contDiffAt_of_eq_add_lyapunovPerronIntegralCLM hs hu hα hsmall le_add_self
      (lyapunovPerronHomogeneousCLM hs).contDiff (Θ := fun p ↦ p.2.comp N hN)
      ((BoundedContinuousFunction.contDiffAt_comp_of_uniformContDiffOn hN hNn hδ hξ₀).comp
        (ξ₀, lyapunovPerronSolution A P N hs hu hα hN hsmall ξ₀) contDiffAt_snd)
      (BoundedContinuousFunction.lipschitz_comp hN)
      (lyapunovPerronSolution_eq_add hs hu hα hN hsmall ξ₀)
      fun _ _ hγ ↦ eq_lyapunovPerronSolution_of_eq_add hs hu hα hN hsmall hγ

/-- **The Lyapunov--Perron solution is `C¹` in its parameter.** Suppose that the nonlinearity `N`
has derivative `N' x` at every point `x` of a set `s`, with `N'` uniformly continuous on `s`, and
that the values of the Lyapunov--Perron solution with parameter `ξ₀` stay a distance `δ > 0`
inside `s`. Then the solution, as a bounded continuous curve with the sup norm, depends
continuously differentiably on the parameter near `ξ₀`. -/
theorem contDiffAt_lyapunovPerronSolution
    (hNs : ∀ x ∈ s, HasFDerivAt N (N' x) x) (hN' : UniformContinuousOn N' s) (hδ : 0 < δ)
    (hξ₀ : ∀ t, ball (lyapunovPerronSolution A P N hs hu hα hN hsmall ξ₀ t) δ ⊆ s) :
    ContDiffAt ℝ 1 (lyapunovPerronSolution A P N hs hu hα hN hsmall) ξ₀ :=
  contDiffAt_lyapunovPerronSolution_of_uniformContDiffOn hs hu hα hN hsmall
    (hN.uniformContDiffOn_one hNs hN') hδ hξ₀

/-- **The derivative of the Lyapunov--Perron solution solves the variational equation.** Under
the hypotheses of `ContinuousLinearMap.contDiffAt_lyapunovPerronSolution`, the derivative `η` of
the solution `γ₀` at `ξ₀` in the direction `v` satisfies the Lyapunov--Perron equation of the
linearization along `γ₀`:

`η t = exp (t A) (P v) + lyapunovPerronIntegral A P (s ↦ N' (γ₀ s) (η s)) t`. -/
theorem fderiv_lyapunovPerronSolution_apply
    (hNs : ∀ x ∈ s, HasFDerivAt N (N' x) x) (hN' : UniformContinuousOn N' s) (hδ : 0 < δ)
    (hξ₀ : ∀ t, ball (lyapunovPerronSolution A P N hs hu hα hN hsmall ξ₀ t) δ ⊆ s)
    (v : X) (t : ℝ≥0) :
    fderiv ℝ (lyapunovPerronSolution A P N hs hu hα hN hsmall) ξ₀ v t =
      exp ((t : ℝ) • A) (P v) + lyapunovPerronIntegral A P
        (fun s ↦ N' (lyapunovPerronSolution A P N hs hu hα hN hsmall ξ₀ s.toNNReal)
          (fderiv ℝ (lyapunovPerronSolution A P N hs hu hα hN hsmall) ξ₀ v s.toNNReal)) t := by
  set S := lyapunovPerronSolution A P N hs hu hα hN hsmall
  set D := fderiv ℝ S ξ₀
  obtain ⟨Φ, hΦ⟩ := BoundedContinuousFunction.exists_eq_comp hN hNs hN'.continuousOn
    fun t ↦ hξ₀ t (mem_ball_self hδ)
  have hS : HasFDerivAt S D ξ₀ :=
    ((contDiffAt_lyapunovPerronSolution hs hu hα hN hsmall hNs hN' hδ hξ₀).differentiableAt
      one_ne_zero).hasFDerivAt
  -- Differentiate the fixed-point identity `S ξ = E ξ + I (N ∘ S ξ)` at `ξ₀`.
  have hrhs : HasFDerivAt S (lyapunovPerronHomogeneousCLM hs +
      lyapunovPerronIntegralCLM A P hs hu hα ∘L BoundedContinuousFunction.applyCLM Φ ∘L D) ξ₀ := by
    have h := (lyapunovPerronHomogeneousCLM hs).hasFDerivAt.add
      ((lyapunovPerronIntegralCLM A P hs hu hα).hasFDerivAt.comp ξ₀
        ((BoundedContinuousFunction.hasFDerivAt_comp hN hNs hN' hδ hξ₀ hΦ).comp ξ₀ hS))
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ξ ↦
      lyapunovPerronSolution_eq_add hs hu hα hN hsmall ξ)
  have hD := congrArg (fun L : X →L[ℝ] ℝ≥0 →ᵇ X ↦ L v t) (hS.unique hrhs)
  simpa [lyapunovPerronHomogeneousCLM_apply, hΦ] using hD

/-- **The Lyapunov--Perron graph map is `C^n`** at every parameter whose solution stays
a positive distance inside the region where the nonlinearity is uniformly `C^n`. -/
theorem contDiffAt_lyapunovPerronGraphMap_of_uniformContDiffOn {n : ℕ}
    (hNn : TauCeti.UniformContDiffOn ℝ n N s) (hδ : 0 < δ)
    (hξ₀ : ∀ t, ball (lyapunovPerronSolution A P N hs hu hα hN hsmall ξ₀ t) δ ⊆ s) :
    ContDiffAt ℝ n (lyapunovPerronGraphMap A P N hs hu hα hN hsmall) ξ₀ := by
  rw [lyapunovPerronGraphMap_eq_evalCLM_sub]
  exact ((BoundedContinuousFunction.evalCLM ℝ 0).contDiff.contDiffAt.comp ξ₀
    (contDiffAt_lyapunovPerronSolution_of_uniformContDiffOn hs hu hα hN hsmall hNn hδ hξ₀)).sub
    P.contDiff.contDiffAt

/-- **The Lyapunov--Perron graph map is `C¹`** at every parameter whose solution stays a
positive distance inside the region where the nonlinearity is `C¹` with uniformly continuous
derivative. -/
theorem contDiffAt_lyapunovPerronGraphMap
    (hNs : ∀ x ∈ s, HasFDerivAt N (N' x) x) (hN' : UniformContinuousOn N' s) (hδ : 0 < δ)
    (hξ₀ : ∀ t, ball (lyapunovPerronSolution A P N hs hu hα hN hsmall ξ₀ t) δ ⊆ s) :
    ContDiffAt ℝ 1 (lyapunovPerronGraphMap A P N hs hu hα hN hsmall) ξ₀ :=
  contDiffAt_lyapunovPerronGraphMap_of_uniformContDiffOn hs hu hα hN hsmall
    (hN.uniformContDiffOn_one hNs hN') hδ hξ₀

/-- The derivative of a Lyapunov--Perron graph is evaluation at zero of the derivative of
its bounded forward solution, minus the fixed stable projection. -/
theorem fderiv_lyapunovPerronGraphMap
    (hNs : ∀ x ∈ s, HasFDerivAt N (N' x) x) (hN' : UniformContinuousOn N' s) (hδ : 0 < δ)
    (hξ₀ : ∀ t, ball (lyapunovPerronSolution A P N hs hu hα hN hsmall ξ₀ t) δ ⊆ s) :
    fderiv ℝ (lyapunovPerronGraphMap A P N hs hu hα hN hsmall) ξ₀ =
      BoundedContinuousFunction.evalCLM ℝ 0 ∘L
        fderiv ℝ (lyapunovPerronSolution A P N hs hu hα hN hsmall) ξ₀ - P := by
  have hS := ((contDiffAt_lyapunovPerronSolution hs hu hα hN hsmall
    hNs hN' hδ hξ₀).differentiableAt one_ne_zero).hasFDerivAt
  have h := ((BoundedContinuousFunction.evalCLM ℝ 0).hasFDerivAt.comp ξ₀ hS).sub
    P.hasFDerivAt
  rw [lyapunovPerronGraphMap_eq_evalCLM_sub]
  exact h.fderiv

section Global

variable [ProperSpace X] {n : ℕ∞} (hNn : ContDiff ℝ n N)
include hNn

/-- **The Lyapunov--Perron solution of a globally `C^n` nonlinearity is globally `C^n`** in its
parameter, for finite or infinite `n`, as a bounded continuous curve with the sup norm. On a proper
space no uniformity is needed: each solution is bounded, so it stays inside a compact ball. -/
theorem contDiff_lyapunovPerronSolution :
    ContDiff ℝ n (lyapunovPerronSolution A P N hs hu hα hN hsmall) := by
  refine contDiff_iff_forall_nat_le.2 fun m hm ↦ contDiff_iff_contDiffAt.2 fun ξ ↦ ?_
  set γ := lyapunovPerronSolution A P N hs hu hα hN hsmall ξ
  refine contDiffAt_lyapunovPerronSolution_of_uniformContDiffOn hs hu hα hN hsmall
    (s := closedBall 0 (‖γ‖ + 1))
    (ContDiffOn.uniformContDiffOn Filter.univ_mem (isCompact_closedBall _ _)
      (hNn.of_le (by exact_mod_cast hm)).contDiffOn) one_pos fun t y hy ↦ ?_
  rw [mem_closedBall_zero_iff]
  linarith [norm_le_norm_add_norm_sub' y (γ t), mem_ball_iff_norm.1 hy, γ.norm_coe_le_norm t]

/-- **The Lyapunov--Perron graph map of a globally `C^n` nonlinearity is globally `C^n`**, for
finite or infinite `n`. -/
theorem contDiff_lyapunovPerronGraphMap :
    ContDiff ℝ n (lyapunovPerronGraphMap A P N hs hu hα hN hsmall) := by
  rw [lyapunovPerronGraphMap_eq_evalCLM_sub]
  exact ((BoundedContinuousFunction.evalCLM ℝ 0).contDiff.comp
    (contDiff_lyapunovPerronSolution hs hu hα hN hsmall hNn)).sub P.contDiff

end Global

section Parametric

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
  {M : Λ → X → X} (hM : ∀ c, LipschitzWith ε (M c)) {u : Set (Λ × X)} {c₀ : Λ}

/-- **The Lyapunov--Perron solution depends smoothly on a parameter of the nonlinearity.** Let
`M c` be `ε`-Lipschitz nonlinearities depending on a parameter `c` in a Banach space, with
`(c, x) ↦ M c x` uniformly `C^n` on a set `u` (`TauCeti.UniformContDiffOn`), for some `n ≥ 1`.
If the points `(c₀, γ₀ t)` of the Lyapunov--Perron solution `γ₀` with nonlinearity `M c₀` and
parameter `ξ₀` stay a distance `δ > 0` inside `u`, then the solution, as a bounded continuous curve
with the sup norm, is jointly `C^n` in the parameter `ξ` and the nonlinearity parameter `c` near
`(ξ₀, c₀)`. -/
theorem contDiffAt_lyapunovPerronSolution_prod_of_uniformContDiffOn {n : ℕ} (hn : 1 ≤ n)
    (hMn : TauCeti.UniformContDiffOn ℝ n (fun p : Λ × X ↦ M p.1 p.2) u) (hδ : 0 < δ)
    (hξ₀ : ∀ t, ball (c₀, lyapunovPerronSolution A P (M c₀) hs hu hα (hM c₀) hsmall ξ₀ t) δ ⊆ u) :
    ContDiffAt ℝ n
      (fun p : X × Λ ↦ lyapunovPerronSolution A P (M p.2) hs hu hα (hM p.2) hsmall p.1)
      (ξ₀, c₀) := by
  set γ₀ := lyapunovPerronSolution A P (M c₀) hs hu hα (hM c₀) hsmall ξ₀
  have hsup := BoundedContinuousFunction.contDiffAt_prod_comp_of_uniformContDiffOn hM hMn hδ hξ₀
  -- The superposition `((ξ, c), γ) ↦ M c ∘ γ`, read through `((ξ, c), γ) ↦ (c, γ)`.
  have hΘ : ContDiffAt ℝ n (fun p : (X × Λ) × (ℝ≥0 →ᵇ X) ↦ p.2.comp (M p.1.2) (hM p.1.2))
      ((ξ₀, c₀), γ₀) :=
    hsup.comp ((ξ₀, c₀), γ₀) ((contDiffAt_snd.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  exact contDiffAt_of_eq_add_lyapunovPerronIntegralCLM hs hu hα hsmall hn
    ((lyapunovPerronHomogeneousCLM hs).contDiff.comp (fst ℝ X Λ).contDiff) hΘ
    (BoundedContinuousFunction.lipschitz_comp (hM c₀))
    (lyapunovPerronSolution_eq_add hs hu hα (hM c₀) hsmall ξ₀)
    fun q _ hγ ↦ eq_lyapunovPerronSolution_of_eq_add hs hu hα (hM q.2) hsmall hγ

/-- **The Lyapunov--Perron graph map depends smoothly on a parameter of the nonlinearity**, under
the hypotheses of `ContinuousLinearMap.contDiffAt_lyapunovPerronSolution_prod_of_uniformContDiffOn`:
`(ξ, c) ↦ lyapunovPerronGraphMap A P (M c) … ξ` is `C^n` at `(ξ₀, c₀)`. -/
theorem contDiffAt_lyapunovPerronGraphMap_prod_of_uniformContDiffOn {n : ℕ} (hn : 1 ≤ n)
    (hMn : TauCeti.UniformContDiffOn ℝ n (fun p : Λ × X ↦ M p.1 p.2) u) (hδ : 0 < δ)
    (hξ₀ : ∀ t, ball (c₀, lyapunovPerronSolution A P (M c₀) hs hu hα (hM c₀) hsmall ξ₀ t) δ ⊆ u) :
    ContDiffAt ℝ n
      (fun p : X × Λ ↦ lyapunovPerronGraphMap A P (M p.2) hs hu hα (hM p.2) hsmall p.1)
      (ξ₀, c₀) := by
  simp only [lyapunovPerronGraphMap_eq_evalCLM_sub]
  exact ((BoundedContinuousFunction.evalCLM ℝ 0).contDiff.contDiffAt.comp (ξ₀, c₀)
    (contDiffAt_lyapunovPerronSolution_prod_of_uniformContDiffOn hs hu hα hsmall hM hn hMn hδ
      hξ₀)).sub (P.contDiff.comp contDiff_fst).contDiffAt

end Parametric

end ContinuousLinearMap

end
