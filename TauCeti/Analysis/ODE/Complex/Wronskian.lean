/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Complex.LinearEquation
import TauCeti.Analysis.ODE.Complex.ScalarLinear
import TauCeti.Analysis.ODE.Wronskian
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Data.Fin.SuccPred

/-!
# Wronskians of second-order analytic linear equations

For two solutions `y₁, y₂` of a monic second-order equation `y'' + a₁ y' + a₀ y = 0` with
holomorphic coefficients on an open set `U`, the Wronskian is `W = y₁ y₂' - y₁' y₂`. This file
proves Abel's identity `W' = -a₁ W` on `U`, and shows that on a preconnected domain two solutions
are linearly independent exactly when their Wronskian is nonzero at one, equivalently every,
point of the domain. The latter combines the initial-jet map, whose value at a point is the
pair `(y, y')`, with uniqueness of solutions with given initial jet.

For the second-order equation `P w'' + Q w' + R w = 0` on a preconnected open set `U ⊆ ℂ`, whose
leading coefficient `P` is nonzero on a dense subset of `U`, the Wronskians of any two solutions
satisfy Abel's identity there. Hence the Wronskian of any two solutions is a constant multiple of
any reference Wronskian that is nonzero at some point of `U`, and two solutions whose Wronskian is
nonzero at one point of `U` span all solutions on `U`
(`IsOpen.exists_eq_mul_add_mul_of_secondOrderLinearEquation`). The zeros of `P`, such as the
singular points `0` and `1` of the hypergeometric equation, may lie in `U`.

Unlike `TauCeti.wronskian_eq_of_hasDerivAt`, which treats solutions of `f'' = q f`, the
statements here allow a first-derivative term.

## Main results

* `TauCeti.LinearEquation.IsSolution.hasDerivAt_wronskian`: Abel's identity.
* `TauCeti.LinearEquation.IsSolution.wronskian_eq_of_coeff_one_eq_zero`: without a
  first-derivative term the Wronskian is constant on open preconnected subsets of the domain.
* `TauCeti.LinearEquation.linearIndependent_of_wronskian_ne_zero`: solutions whose Wronskian is
  nonzero at a point are linearly independent, and
  `TauCeti.LinearEquation.IsSolution.linearIndependent_of_wronskian_ne_zero` is the same statement
  for solutions given as functions.
* `TauCeti.LinearEquation.linearIndependent_iff_wronskian_ne_zero`: on a preconnected domain the
  converse holds as well.
* `IsOpen.differentiableOn_and_hasDerivAt_wronskian_of_secondOrderLinearEquation`: Abel's
  identity on an open set, with the holomorphy of the Wronskian.
* `IsOpen.exists_eq_mul_add_mul_of_secondOrderLinearEquation`: the span criterion for
  `P w'' + Q w' + R w = 0` on a preconnected open set.

The same module also proves that a linearly independent finite family of holomorphic
functions on a nonempty preconnected open subset of `ℂ` has a Wronskian nonzero at
some point.

## References

* Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, §3.7.
-/

public noncomputable section

open TopologicalSpace

namespace TauCeti

namespace LinearEquation

variable {U : Opens ℂ} {E : LinearEquation U 2} {y y₁ y₂ : ℂ → ℂ} {z : ℂ}

/-- Solutions of the second-order equation `y'' + a₁ y' + a₀ y = 0` are the functions analytic on
the domain that satisfy it there, written with `deriv` in place of `iteratedDeriv`. -/
theorem isSolution_iff_deriv_deriv :
    E.IsSolution y ↔ AnalyticOnNhd ℂ y U ∧ ∀ z ∈ U, deriv (deriv y) z +
      HolomorphicFunctions.extend (E.coeff 1) z * deriv y z +
        HolomorphicFunctions.extend (E.coeff 0) z * y z = 0 := by
  rw [isSolution_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ ?_
  simp only [Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one, iteratedDeriv_zero,
    iteratedDeriv_one]
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  constructor <;> intro h <;> linear_combination h

/-- A solution of the second-order equation `y'' + a₁ y' + a₀ y = 0` satisfies
`y'' = -(a₁ y') - a₀ y` at every point of the domain. -/
theorem IsSolution.deriv_deriv_eq (hy : E.IsSolution y) (hz : z ∈ U) :
    deriv (deriv y) z = -(HolomorphicFunctions.extend (E.coeff 1) z * deriv y z) -
      HolomorphicFunctions.extend (E.coeff 0) z * y z := by
  linear_combination (isSolution_iff_deriv_deriv.mp hy).2 z hz

/-- **Abel's identity.** The Wronskian `W = y₁ y₂' - y₁' y₂` of two solutions of
`y'' + a₁ y' + a₀ y = 0` satisfies `W' = -a₁ W` at every point of the domain. -/
theorem IsSolution.hasDerivAt_wronskian (hy₁ : E.IsSolution y₁) (hy₂ : E.IsSolution y₂)
    (hz : z ∈ U) :
    HasDerivAt (fun x ↦ y₁ x * deriv y₂ x - deriv y₁ x * y₂ x)
      (-HolomorphicFunctions.extend (E.coeff 1) z *
        (y₁ z * deriv y₂ z - deriv y₁ z * y₂ z)) z := by
  have h₁ := hy₁.analyticOnNhd z hz
  have h₂ := hy₂.analyticOnNhd z hz
  exact h₁.differentiableAt.hasDerivAt.wronskian_of_secondOrderLinearEquation
    h₁.deriv.differentiableAt.hasDerivAt h₂.differentiableAt.hasDerivAt
    h₂.deriv.differentiableAt.hasDerivAt ((isSolution_iff_deriv_deriv.mp hy₁).2 z hz)
    ((isSolution_iff_deriv_deriv.mp hy₂).2 z hz)

/-- For an equation `y'' + a₀ y = 0` without first-derivative term, the Wronskian
`y₁ y₂' - y₁' y₂` of two solutions is constant on every open preconnected subset of the domain. -/
theorem IsSolution.wronskian_eq_of_coeff_one_eq_zero (hy₁ : E.IsSolution y₁)
    (hy₂ : E.IsSolution y₂) (hE : E.coeff 1 = 0) {V : Set ℂ} (hVo : IsOpen V)
    (hVc : IsPreconnected V) (hVU : V ⊆ U) {x : ℂ} (hx : x ∈ V) (hz : z ∈ V) :
    y₁ x * deriv y₂ x - deriv y₁ x * y₂ x = y₁ z * deriv y₂ z - deriv y₁ z * y₂ z := by
  have hW (x : ℂ) (hx : x ∈ V) :
      HasDerivAt (fun x ↦ y₁ x * deriv y₂ x - deriv y₁ x * y₂ x) 0 x := by
    simpa [hE] using hy₁.hasDerivAt_wronskian hy₂ (hVU hx)
  exact hVo.is_const_of_deriv_eq_zero hVc
    (fun x hx ↦ (hW x hx).differentiableAt.differentiableWithinAt) (fun x hx ↦ (hW x hx).deriv)
    hx hz

/-- The initial jets of two solutions are linearly independent exactly when the determinant of
their values and first derivatives is nonzero. -/
private theorem linearIndependent_initialJet_iff {a : ℂ} (ha : a ∈ U) (f g : E.solutionSpace) :
    LinearIndependent ℂ (E.initialJet ha ∘ ![f, g]) ↔
      E.initialJet ha f 0 * E.initialJet ha g 1 -
        E.initialJet ha f 1 * E.initialJet ha g 0 ≠ 0 := by
  have hrow : E.initialJet ha ∘ ![f, g] =
      (Matrix.of ![E.initialJet ha f, E.initialJet ha g]).row := by
    ext i j
    fin_cases i <;> simp [Matrix.row, Matrix.of_apply]
  rw [hrow, Matrix.linearIndependent_row_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Two solutions of a second-order equation whose Wronskian is nonzero at some point of the
domain are linearly independent. -/
theorem linearIndependent_of_wronskian_ne_zero {a : ℂ} (ha : a ∈ U) {f g : E.solutionSpace}
    (hW : HolomorphicFunctions.extend f.val a * deriv (HolomorphicFunctions.extend g.val) a -
      deriv (HolomorphicFunctions.extend f.val) a * HolomorphicFunctions.extend g.val a ≠ 0) :
    LinearIndependent ℂ ![f, g] :=
  LinearIndependent.of_comp (E.initialJet ha)
    ((linearIndependent_initialJet_iff ha f g).mpr (by simpa [initialJet_apply] using hW))

/-- Two solutions `y₁, y₂` of a second-order equation whose Wronskian `y₁ y₂' - y₁' y₂` is nonzero
at some point of the domain are linearly independent as elements of the solution space. -/
theorem IsSolution.linearIndependent_of_wronskian_ne_zero (hy₁ : E.IsSolution y₁)
    (hy₂ : E.IsSolution y₂) {a : ℂ} (ha : a ∈ U)
    (hW : y₁ a * deriv y₂ a - deriv y₁ a * y₂ a ≠ 0) :
    LinearIndependent ℂ
      ![hy₁.isCompanionSolution.toSolutionSpace, hy₂.isCompanionSolution.toSolutionSpace] := by
  refine LinearIndependent.of_comp (E.initialJet ha)
    ((linearIndependent_initialJet_iff ha _ _).mpr ?_)
  simpa only [IsCompanionSolution.initialJet_toSolutionSpace, Fin.isValue, Fin.val_zero,
    Fin.val_one, iteratedDeriv_zero, iteratedDeriv_one] using hW

/-- On a preconnected domain, two solutions of a second-order equation are linearly independent
if and only if their Wronskian is nonzero at a given point of the domain. In particular the
Wronskian of two solutions vanishes either everywhere or nowhere on the domain. -/
theorem linearIndependent_iff_wronskian_ne_zero (hU : IsPreconnected (U : Set ℂ)) {a : ℂ}
    (ha : a ∈ U) (f g : E.solutionSpace) :
    LinearIndependent ℂ ![f, g] ↔
      HolomorphicFunctions.extend f.val a * deriv (HolomorphicFunctions.extend g.val) a -
        deriv (HolomorphicFunctions.extend f.val) a * HolomorphicFunctions.extend g.val a ≠ 0 := by
  rw [← LinearMap.linearIndependent_iff (E.initialJet ha)
      (LinearMap.ker_eq_bot.mpr (E.initialJet_injective_of_isPreconnected hU ha)),
    linearIndependent_initialJet_iff ha]
  simp [initialJet_apply]

end LinearEquation

/-- **Abel's identity on an open set**: if `f` and `g` are holomorphic on an open set `U ⊆ ℂ` and
solve `P w'' + Q w' + R w = 0` at the points of `U ∩ S`, where `P` has no zero, then their
Wronskian `𝒲{f, g} = f g' - f' g` is holomorphic on `U` and has derivative
`-(Q z / P z) 𝒲{f, g}(z)` at every `z ∈ U ∩ S`. -/
theorem _root_.IsOpen.differentiableOn_and_hasDerivAt_wronskian_of_secondOrderLinearEquation
    {U S : Set ℂ} (hU : IsOpen U) {P Q R f g : ℂ → ℂ} (hP : ∀ z ∈ U ∩ S, P z ≠ 0)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hf' : ∀ z ∈ U ∩ S, P z * deriv (deriv f) z + Q z * deriv f z + R z * f z = 0)
    (hg' : ∀ z ∈ U ∩ S, P z * deriv (deriv g) z + Q z * deriv g z + R z * g z = 0) :
    DifferentiableOn ℂ (fun z ↦ f z * deriv g z - deriv f z * g z) U ∧
      ∀ z ∈ U ∩ S, HasDerivAt (fun ζ ↦ f ζ * deriv g ζ - deriv f ζ * g ζ)
        (-(Q z / P z) * (f z * deriv g z - deriv f z * g z)) z :=
  ⟨(hf.fun_mul (hg.deriv hU)).fun_sub ((hf.deriv hU).fun_mul hg), fun z hz ↦
    (hf.differentiableAt (hU.mem_nhds hz.1)).hasDerivAt_wronskian_of_secondOrderLinearEquation
      (hP z hz) ((hf.deriv hU).differentiableAt (hU.mem_nhds hz.1))
      (hg.differentiableAt (hU.mem_nhds hz.1))
      ((hg.deriv hU).differentiableAt (hU.mem_nhds hz.1)) (hf' z hz) (hg' z hz)⟩

/-- **The span criterion** for a second-order linear equation `P w'' + Q w' + R w = 0` on a
preconnected open set `U ⊆ ℂ` whose leading coefficient `P` is nonzero on `U ∩ S` for a dense
set `S`: if `f₁` and `f₂` are holomorphic on `U`, solve the equation on `U ∩ S`, and have a
Wronskian `𝒲{f₁, f₂}` nonzero at a point `z₀ ∈ U`, then every function `w` holomorphic on `U`
that solves the equation on `U ∩ S` is `A f₁ + B f₂` on `U` with constants `A`, `B`. The
coefficients need not be continuous, and `U` may contain zeros of `P`. -/
theorem _root_.IsOpen.exists_eq_mul_add_mul_of_secondOrderLinearEquation {U S : Set ℂ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hS : Dense S) {P Q R f₁ f₂ w : ℂ → ℂ}
    (hP : ∀ z ∈ U ∩ S, P z ≠ 0)
    (hf₁ : DifferentiableOn ℂ f₁ U) (hf₂ : DifferentiableOn ℂ f₂ U)
    (hw : DifferentiableOn ℂ w U)
    (hf₁' : ∀ z ∈ U ∩ S, P z * deriv (deriv f₁) z + Q z * deriv f₁ z + R z * f₁ z = 0)
    (hf₂' : ∀ z ∈ U ∩ S, P z * deriv (deriv f₂) z + Q z * deriv f₂ z + R z * f₂ z = 0)
    (hw' : ∀ z ∈ U ∩ S, P z * deriv (deriv w) z + Q z * deriv w z + R z * w z = 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hW : f₁ z₀ * deriv f₂ z₀ - deriv f₁ z₀ * f₂ z₀ ≠ 0) :
    ∃ A B : ℂ, ∀ z ∈ U, w z = A * f₁ z + B * f₂ z := by
  -- On `U ∩ S` every Wronskian of two solutions satisfies Abel's identity, so it is a constant
  -- multiple of `𝒲{f₁, f₂}`, which is nonzero at `z₀`.
  have habel := hU.differentiableOn_and_hasDerivAt_wronskian_of_secondOrderLinearEquation hP
    hf₁ hf₂ hf₁' hf₂'
  have hratio {g₁ g₂ : ℂ → ℂ} (hg₁ : DifferentiableOn ℂ g₁ U) (hg₂ : DifferentiableOn ℂ g₂ U)
      (hg₁' : ∀ z ∈ U ∩ S, P z * deriv (deriv g₁) z + Q z * deriv g₁ z + R z * g₁ z = 0)
      (hg₂' : ∀ z ∈ U ∩ S, P z * deriv (deriv g₂) z + Q z * deriv g₂ z + R z * g₂ z = 0) :
      ∃ K : ℂ, ∀ z ∈ U, g₁ z * deriv g₂ z - deriv g₁ z * g₂ z =
        K * (f₁ z * deriv f₂ z - deriv f₁ z * f₂ z) :=
    have h := hU.differentiableOn_and_hasDerivAt_wronskian_of_secondOrderLinearEquation hP
      hg₁ hg₂ hg₁' hg₂'
    hU.exists_eq_const_mul_of_hasDerivAt_mul hUc hS h.1 habel.1 hz₀ hW h.2 habel.2
  obtain ⟨A, hA⟩ := hratio hw hf₂ hw' hf₂'
  obtain ⟨B, hB⟩ := hratio hf₁ hw hf₁' hw'
  -- `𝒲{f₁, f₂} w = 𝒲{f₁, f₂} (A f₁ + B f₂)` on `U`, so `w = A f₁ + B f₂` near `z₀`, where
  -- `𝒲{f₁, f₂}` has no zero; the identity theorem extends this to `U`.
  refine ⟨A, B, fun z hz ↦ (hw.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
    (((hf₁.const_mul A).fun_add (hf₂.const_mul B)).analyticOnNhd hU) hUc hz₀ ?_ hz⟩
  filter_upwards [((habel.1.differentiableAt (hU.mem_nhds hz₀)).continuousAt).eventually_ne hW,
    hU.mem_nhds hz₀] with z hWz hz
  apply mul_right_cancel₀ hWz
  linear_combination f₁ z * hA z hz + f₂ z * hB z hz

end TauCeti

open scoped BigOperators

namespace TauCeti.Analysis.ODE.Complex
private lemma quotientCombination_isConstant
    {n : ℕ} (U : Set ℂ)
    (F : Fin (n + 1) → ℂ → ℂ)
    (hF : ∀ i, DifferentiableOn ℂ (F i) U)
    (z0 : ℂ) (r : ℝ)
    (hballU : Metric.ball z0 r ⊆ U)
    (hpivot : ∀ z ∈ Metric.ball z0 r, F 0 z ≠ 0)
    (c : Fin n → ℂ)
    (hc : ∑ i, c i • (fun z : Metric.ball z0 r => deriv (F i.succ / F 0) z) = 0) :
    ∃ a : ℂ, (Metric.ball z0 r).EqOn
      (fun z => ∑ i, c i * (F i.succ / F 0) z) (fun _ => a) := by
  let B : Set ℂ := Metric.ball z0 r
  let q : Fin n → ℂ → ℂ := fun i => F i.succ / F 0
  have hq : ∀ i, DifferentiableOn ℂ (q i) B := by
    intro i
    exact ((hF i.succ).mono hballU).div ((hF 0).mono hballU) hpivot
  let Q : ℂ → ℂ := fun z => ∑ i, c i * q i z
  have hQdiff : DifferentiableOn ℂ Q B := by
    intro z hz
    exact (DifferentiableAt.fun_sum fun i _ =>
      differentiableAt_const (c i) |>.mul ((hq i z hz).differentiableAt
        (Metric.isOpen_ball.mem_nhds hz))).differentiableWithinAt
  have hQderiv : B.EqOn (deriv Q) 0 := by
    intro z hz
    have hdiff : ∀ i ∈ Finset.univ, DifferentiableAt ℂ (fun w => c i * q i w) z := by
      intro i _
      exact differentiableAt_const (c i) |>.mul
        ((hq i z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz))
    rw [show deriv Q z = ∑ i, deriv (fun w => c i * q i w) z by
      simpa [Q] using deriv_fun_sum hdiff]
    simp_rw [deriv_const_mul_field]
    have hzrel := congrFun hc ⟨z, hz⟩
    simpa [q, Pi.smul_apply, smul_eq_mul] using hzrel
  obtain ⟨a, ha⟩ := Metric.isOpen_ball.exists_is_const_of_deriv_eq_zero
    (convex_ball z0 r).isPreconnected hQdiff hQderiv
  exact ⟨a, fun z hz => by simpa [B, Q, q] using ha z hz⟩
private lemma quotientCombination_eqOn
    {n : ℕ} (U : Set ℂ) (hUopen : IsOpen U) (hUconn : IsPreconnected U)
    (F : Fin (n + 1) → ℂ → ℂ)
    (hF : ∀ i, DifferentiableOn ℂ (F i) U)
    (z0 : ℂ) (r : ℝ) (hr : 0 < r)
    (hballU : Metric.ball z0 r ⊆ U)
    (hpivot : ∀ z ∈ Metric.ball z0 r, F 0 z ≠ 0)
    (c : Fin n → ℂ) (a : ℂ)
    (ha : (Metric.ball z0 r).EqOn
      (fun z => ∑ i, c i * (F i.succ / F 0) z) (fun _ => a)) :
    U.EqOn (fun z => ∑ i, c i * F i.succ z) (fun z => a * F 0 z) := by
  let q : Fin n → ℂ → ℂ := fun i => F i.succ / F 0
  let L : ℂ → ℂ := fun z => ∑ i, c i * F i.succ z
  let R : ℂ → ℂ := fun z => a * F 0 z
  have hlocal : L =ᶠ[nhds z0] R := by
    filter_upwards [Metric.ball_mem_nhds z0 hr] with z hz
    have hz0 := hpivot z hz
    have hQa := ha hz
    change (∑ i, c i * F i.succ z) = a * F 0 z
    calc
      (∑ i, c i * F i.succ z) = (∑ i, c i * q i z) * F 0 z := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [q]
        field_simp
      _ = a * F 0 z := by rw [show (∑ i, c i * q i z) = a by simpa [q] using hQa]
  have hLdiff : DifferentiableOn ℂ L U := by
    intro z hz
    exact (DifferentiableAt.fun_sum fun i _ =>
      differentiableAt_const (c i) |>.mul
        ((hF i.succ z hz).differentiableAt (hUopen.mem_nhds hz))).differentiableWithinAt
  have hRdiff : DifferentiableOn ℂ R U :=
    (differentiableOn_const a).mul (hF 0)
  exact (hLdiff.analyticOnNhd hUopen).eqOn_of_preconnected_of_eventuallyEq
    (hRdiff.analyticOnNhd hUopen) hUconn (hballU (Metric.mem_ball_self hr)) hlocal

/-- The analytic quotient-independence step in the finite Wronskian induction. -/
private lemma quotientDerivs_linearIndependent
    {n : ℕ} (U : Set ℂ) (hUopen : IsOpen U) (hUconn : IsPreconnected U)
    (F : Fin (n + 1) → ℂ → ℂ)
    (hF : ∀ i, DifferentiableOn ℂ (F i) U)
    (hli : LinearIndependent ℂ (fun i => fun z : U => F i z))
    (z0 : ℂ) (r : ℝ) (hr : 0 < r)
    (hballU : Metric.ball z0 r ⊆ U)
    (hpivot : ∀ z ∈ Metric.ball z0 r, F 0 z ≠ 0) :
    LinearIndependent ℂ
      (fun i : Fin n => fun z : Metric.ball z0 r =>
        deriv (F i.succ / F 0) z) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  obtain ⟨a, ha⟩ := quotientCombination_isConstant U F hF z0 r
    hballU hpivot c hc
  have hglobal := quotientCombination_eqOn U hUopen hUconn F hF z0 r hr hballU
    hpivot c a ha
  have hrel : ∑ j : Fin (n + 1), ((Fin.cons (-a) c : Fin (n + 1) → ℂ) j) •
      (fun z : U => F j z) = 0 := by
    funext z
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hzrel : ∑ i, c i * F i.succ z = a * F 0 z := hglobal z.property
    rw [hzrel]
    ring
  have hcoeff := Fintype.linearIndependent_iff.mp hli (Fin.cons (-a) c) hrel
  intro i
  simpa using hcoeff i.succ

/-- The ordinary Wronskian, with rows indexed by functions and columns by
successive complex derivatives. -/
@[expose] public def ordinaryWronskian {s : ℕ} (F : Fin s → ℂ → ℂ) : ℂ → ℂ :=
  fun z => Matrix.det (fun i j : Fin s => iteratedDeriv j.val (F i) z)

@[simp] theorem ordinaryWronskian_apply {s : ℕ} (F : Fin s → ℂ → ℂ) (z : ℂ) :
    ordinaryWronskian F z =
      Matrix.det (fun i j : Fin s => iteratedDeriv j.val (F i) z) := rfl

private lemma deriv_const_add_sum_eq {n : ℕ} (B : Set ℂ) (hBopen : IsOpen B)
    (F : Fin (n + 1) → ℂ → ℂ) (z : ℂ) (hzB : z ∈ B)
    (hqdiff : ∀ i : Fin n, DifferentiableOn ℂ (F i.succ / F 0) B)
    (c : Fin (n + 1) → ℂ) :
    deriv (fun w => c 0 + ∑ i : Fin n, c i.succ * (F i.succ / F 0) w) =ᶠ[nhds z]
      fun w => ∑ i : Fin n, c i.succ * deriv (F i.succ / F 0) w := by
  filter_upwards [hBopen.mem_nhds hzB] with w hw
  have hdiff : ∀ (i : Fin n), i ∈ Finset.univ →
      DifferentiableAt ℂ (fun x => c i.succ * (F i.succ / F 0) x) w := by
    intro i _
    exact differentiableAt_const (c i.succ) |>.mul
      ((hqdiff i w hw).differentiableAt (hBopen.mem_nhds hw))
  rw [show deriv (fun x => c 0 + ∑ i : Fin n, c i.succ * (F i.succ / F 0) x) w =
      ∑ i : Fin n,
      deriv (fun x => c i.succ * (F i.succ / F 0) x) w by
    simpa using deriv_fun_sum hdiff]
  simp only [deriv_const_mul_field]
private lemma wronskianQuotient_deriv_order {n : ℕ} (B : Set ℂ) (hBopen : IsOpen B)
    (F : Fin (n + 1) → ℂ → ℂ) (z : ℂ) (hzB : z ∈ B)
    (hFanalytic : ∀ i : Fin (n + 1), AnalyticAt ℂ (F i) z)
    (hqdiff : ∀ i : Fin n, DifferentiableOn ℂ (F i.succ / F 0) B)
    (hpivot : ∀ w ∈ B, F 0 w ≠ 0) (c : Fin (n + 1) → ℂ)
    (hc : ∑ i, c i • (fun j : Fin (n + 1) => iteratedDeriv j.val (F i) z) = 0) :
    (n : ℕ∞) ≤ analyticOrderAt
        (deriv (fun w => c 0 + ∑ i : Fin n, c i.succ * (F i.succ / F 0) w)) z ∧
      deriv (fun w => c 0 + ∑ i : Fin n, c i.succ * (F i.succ / F 0) w) =ᶠ[nhds z]
        fun w => ∑ i : Fin n, c i.succ * deriv (F i.succ / F 0) w := by
  let H : ℂ → ℂ := fun w => ∑ i, c i * F i w
  have hqanalytic : ∀ i : Fin n, AnalyticAt ℂ (F i.succ / F 0) z :=
    fun i => ((hqdiff i).analyticOnNhd hBopen) z hzB
  have hHanalytic : AnalyticAt ℂ H z :=
    Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (hFanalytic i)
  have hHjet : ∀ j < n + 1, iteratedDeriv j H z = 0 := by
    intro j hj
    rw [show iteratedDeriv j H z = ∑ i, c i * iteratedDeriv j (F i) z by
      simpa [H] using iteratedDeriv_fun_sum
        (I := Finset.univ) (f := fun i w => c i * F i w)
        (fun i _ => (analyticAt_const.mul (hFanalytic i)).contDiffAt)]
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun hc ⟨j, hj⟩
  let K : ℂ → ℂ := fun w => c 0 + ∑ i : Fin n, c i.succ * (F i.succ / F 0) w
  have hKanalytic : AnalyticAt ℂ K z := analyticAt_const.add
    (Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (hqanalytic i))
  have hHK : H =ᶠ[nhds z] fun w => F 0 w * K w := by
    filter_upwards [hBopen.mem_nhds hzB] with w hw
    dsimp [H, K]
    rw [Fin.sum_univ_succ, mul_add, Finset.mul_sum, mul_comm (F 0 w) (c 0)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hw0 := hpivot w hw
    field_simp
  have hHorder : (n + 1 : ℕ∞) ≤ analyticOrderAt H z :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hHanalytic).2 hHjet
  have hmul : (fun w => F 0 w * K w) = F 0 * K := by
    funext w
    simp only [Pi.mul_apply]
  rw [hmul] at hHK
  have hKorder : (n + 1 : ℕ∞) ≤ analyticOrderAt K z := by
    rw [analyticOrderAt_congr hHK] at hHorder
    rw [analyticOrderAt_mul (hFanalytic 0) hKanalytic,
      analyticOrderAt_eq_zero.mpr (.inr (hpivot z hzB)), zero_add] at hHorder
    exact hHorder
  have hKzero : K z = 0 :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hKanalytic).1 hKorder 0
      (Nat.zero_lt_succ n)
  exact ⟨(analyticOrderAt_deriv_ge_iff hKanalytic hKzero).2 hKorder,
    deriv_const_add_sum_eq B hBopen F z hzB hqdiff c⟩
private lemma ordinaryWronskian_tail_coefficients_zero {n : ℕ} (B : Set ℂ)
    (hBopen : IsOpen B) (F : Fin (n + 1) → ℂ → ℂ) (z : ℂ) (hzB : z ∈ B)
    (hFanalytic : ∀ i : Fin (n + 1), AnalyticAt ℂ (F i) z)
    (hqdiff : ∀ i : Fin n, DifferentiableOn ℂ (F i.succ / F 0) B)
    (hpivot : ∀ w ∈ B, F 0 w ≠ 0)
    (hGW : Matrix.det (fun i j : Fin n =>
      iteratedDeriv j.val (deriv (F i.succ / F 0)) z) ≠ 0)
    (c : Fin (n + 1) → ℂ)
    (hc : ∑ i, c i • (fun j : Fin (n + 1) => iteratedDeriv j.val (F i) z) = 0) :
    ∀ i : Fin n, c i.succ = 0 := by
  obtain ⟨horder, hderiv⟩ := wronskianQuotient_deriv_order B hBopen F z hzB
    hFanalytic hqdiff hpivot c hc
  let d : Fin n → ℂ := fun i => c i.succ
  let K : ℂ → ℂ := fun w => c 0 + ∑ i : Fin n, c i.succ * (F i.succ / F 0) w
  have hqanalytic : ∀ i : Fin n, AnalyticAt ℂ (F i.succ / F 0) z :=
    fun i => ((hqdiff i).analyticOnNhd hBopen) z hzB
  have hGanalytic : ∀ i : Fin n, AnalyticAt ℂ (deriv (F i.succ / F 0)) z :=
    fun i => (hqanalytic i).deriv
  have hKanalytic : AnalyticAt ℂ K z := analyticAt_const.add
    (Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (hqanalytic i))
  have horder' : (n : ℕ∞) ≤ analyticOrderAt (deriv K) z := by simpa [K] using horder
  have hderiv' : deriv K =ᶠ[nhds z]
      fun w => ∑ i : Fin n, c i.succ * deriv (F i.succ / F 0) w := by
    simpa [K] using hderiv
  have hdrel : ∑ i, d i • (fun j : Fin n =>
      iteratedDeriv j.val (deriv (F i.succ / F 0)) z) = 0 := by
    funext j
    have hjzero := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
      hKanalytic.deriv).1 horder' j.val j.isLt
    rw [hderiv'.iteratedDeriv_eq j.val] at hjzero
    rw [show iteratedDeriv j.val
        (fun w => ∑ i : Fin n, c i.succ * deriv (F i.succ / F 0) w) z =
        ∑ i : Fin n, c i.succ * iteratedDeriv j.val (deriv (F i.succ / F 0)) z by
      simpa using iteratedDeriv_fun_sum
        (I := Finset.univ)
        (f := fun (i : Fin n) w => c i.succ * deriv (F i.succ / F 0) w)
        (fun i _ => (analyticAt_const.mul (hGanalytic i)).contDiffAt)] at hjzero
    simpa [d, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hjzero
  have hrowsG := Matrix.linearIndependent_rows_of_det_ne_zero hGW
  exact Fintype.linearIndependent_iff.mp hrowsG d hdrel
private lemma ordinaryWronskian_rows_linearIndependent {n : ℕ} (B : Set ℂ)
    (hBopen : IsOpen B) (F : Fin (n + 1) → ℂ → ℂ) (z : ℂ) (hzB : z ∈ B)
    (hFanalytic : ∀ i : Fin (n + 1), AnalyticAt ℂ (F i) z)
    (hqdiff : ∀ i : Fin n, DifferentiableOn ℂ (F i.succ / F 0) B)
    (hpivot : ∀ w ∈ B, F 0 w ≠ 0)
    (hGW : Matrix.det (fun i j : Fin n =>
      iteratedDeriv j.val (deriv (F i.succ / F 0)) z) ≠ 0) :
    LinearIndependent ℂ (Matrix.row fun i j : Fin (n + 1) => iteratedDeriv j.val (F i) z) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have htail := ordinaryWronskian_tail_coefficients_zero B hBopen F z hzB hFanalytic
    hqdiff hpivot hGW c hc
  intro i
  refine Fin.cases ?_ (fun j => htail j) i
  let H : ℂ → ℂ := fun w => ∑ i, c i * F i w
  have hzero0 : iteratedDeriv 0 H z = 0 := by
    rw [show iteratedDeriv 0 H z = ∑ i, c i * iteratedDeriv 0 (F i) z by simp [H]]
    simpa [Matrix.row, Pi.smul_apply, smul_eq_mul, iteratedDeriv_zero] using
      congrFun hc (0 : Fin (n + 1))
  simp only [H, iteratedDeriv_zero] at hzero0
  rw [Fin.sum_univ_succ] at hzero0
  simp only [htail, zero_mul, Finset.sum_const_zero, add_zero] at hzero0
  exact (mul_eq_zero.mp hzero0).resolve_right (hpivot z hzB)
private lemma ordinaryWronskian_succ_step {n : ℕ}
    (ih : ∀ (U : Set ℂ), IsOpen U → IsPreconnected U → U.Nonempty →
      ∀ (F : Fin n → ℂ → ℂ), (∀ i, DifferentiableOn ℂ (F i) U) →
        LinearIndependent ℂ (fun i => fun z : U => F i z) →
        ∃ z ∈ U, ordinaryWronskian F z ≠ 0)
    (U : Set ℂ) (hUopen : IsOpen U) (hUconn : IsPreconnected U)
    (F : Fin (n + 1) → ℂ → ℂ) (hF : ∀ i, DifferentiableOn ℂ (F i) U)
    (hli : LinearIndependent ℂ (fun i => fun z : U => F i z)) :
    ∃ z ∈ U, ordinaryWronskian F z ≠ 0 := by
      have hF0ne : (fun z : U => F 0 z) ≠ 0 := hli.ne_zero 0
      obtain ⟨z0, hz0⟩ := Function.ne_iff.mp hF0ne
      have hz0ne : F 0 z0 ≠ 0 := by simpa using hz0
      let O : Set ℂ := U ∩ (F 0) ⁻¹' ({0}ᶜ : Set ℂ)
      have hOopen : IsOpen O :=
        (hF 0).continuousOn.isOpen_inter_preimage hUopen isOpen_compl_singleton
      have hz0O : (z0 : ℂ) ∈ O := ⟨z0.property, by simpa using hz0ne⟩
      rw [Metric.isOpen_iff] at hOopen
      obtain ⟨r, hr, hball⟩ := hOopen z0 hz0O
      let B : Set ℂ := Metric.ball (z0 : ℂ) r
      have hBopen : IsOpen B := Metric.isOpen_ball
      have hBconn : IsPreconnected B := (convex_ball (z0 : ℂ) r).isPreconnected
      have hballU : B ⊆ U := hball.trans Set.inter_subset_left
      have hpivot : ∀ z ∈ B, F 0 z ≠ 0 := by
        intro z hz
        simpa using (hball hz).2
      let q : Fin n → ℂ → ℂ := fun i => F i.succ / F 0
      let G : Fin n → ℂ → ℂ := fun i => deriv (q i)
      have hGli : LinearIndependent ℂ (fun i => fun z : B => G i z) := by
        simpa [B, q, G] using quotientDerivs_linearIndependent U hUopen hUconn F hF hli
          z0 r hr hballU hpivot
      have hqdiff : ∀ i, DifferentiableOn ℂ (q i) B := by
        intro i
        exact ((hF i.succ).mono hballU).div ((hF 0).mono hballU) hpivot
      have hGdiff : ∀ i, DifferentiableOn ℂ (G i) B := by
        intro i
        exact ((hqdiff i).analyticOnNhd hBopen).deriv.differentiableOn
      obtain ⟨z, hzB, hGW⟩ := ih B hBopen hBconn ⟨z0, Metric.mem_ball_self hr⟩ G hGdiff hGli
      have hzU : z ∈ U := hballU hzB
      have hFanalytic : ∀ i, AnalyticAt ℂ (F i) z :=
        fun i => ((hF i).analyticOnNhd hUopen) z hzU
      let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
        fun i j => iteratedDeriv j.val (F i) z
      have hMrows : LinearIndependent ℂ M.row := by
        simpa [M, q, G] using ordinaryWronskian_rows_linearIndependent B hBopen F z hzB
          hFanalytic (by simpa [q] using hqdiff) hpivot hGW
      have hMunit : IsUnit M := Matrix.linearIndependent_row_iff_isUnit.mp hMrows
      have hMdet : Matrix.det M ≠ 0 := (M.isUnit_iff_isUnit_det.mp hMunit).ne_zero
      exact ⟨z, hzU, by simpa [ordinaryWronskian_apply, M] using hMdet⟩
/-- A linearly independent holomorphic family has a Wronskian nonzero at some point. -/
theorem exists_ordinaryWronskian_ne_zero :
    ∀ s : ℕ, ∀ (U : Set ℂ), IsOpen U → IsPreconnected U → U.Nonempty →
      ∀ (F : Fin s → ℂ → ℂ), (∀ i, DifferentiableOn ℂ (F i) U) →
        LinearIndependent ℂ (fun i => fun z : U => F i z) →
        ∃ z ∈ U, ordinaryWronskian F z ≠ 0 := by
  intro s
  induction s with
  | zero =>
      intro U _ _ hUne F _ _
      obtain ⟨z, hz⟩ := hUne
      refine ⟨z, hz, ?_⟩
      have h : ordinaryWronskian F z = 1 := Matrix.det_isEmpty
      intro hzero
      exact one_ne_zero (h.symm.trans hzero)
  | succ n ih =>
      intro U hUopen hUconn _ F hF hli
      exact ordinaryWronskian_succ_step ih U hUopen hUconn F hF hli

end TauCeti.Analysis.ODE.Complex
