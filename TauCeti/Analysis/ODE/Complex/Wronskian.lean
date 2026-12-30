/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.IteratedDeriv.Wronskian
public import TauCeti.Analysis.ODE.Complex.LinearEquation
import TauCeti.Analysis.Analytic.Wronskian
import TauCeti.Analysis.ODE.Complex.ScalarLinear
import TauCeti.Analysis.ODE.Wronskian
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Wronskians of analytic linear equations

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

For solutions `w₀, …, w_n` of a monic equation `y⁽ⁿ⁺¹⁾ + aₙ y⁽ⁿ⁾ + ⋯ + a₀ y = 0` of any order
`n + 1`, with holomorphic coefficients on `U`, the Wronskian `W = det (w_i^{(j)})` of
`TauCeti.derivWronskian` satisfies Abel's identity `W' = -aₙ W` on `U`. So `W` solves a
first-order equation, and on a preconnected domain it vanishes either everywhere or nowhere. If it
is nonzero at one point, every solution on the domain is a linear combination of `w₀, …, w_n` with
unique constant coefficients: these are determined by the initial jets at that point, whose matrix
has determinant `W`.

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
* `TauCeti.LinearEquation.IsSolution.exists_eq_const_mul_of_wronskian_eq_zero`: on a preconnected
  domain, two solutions whose Wronskian vanishes at a point are proportional.
* `IsOpen.differentiableOn_and_hasDerivAt_wronskian_of_secondOrderLinearEquation`: Abel's
  identity on an open set, with the holomorphy of the Wronskian.
* `IsOpen.mul_wronskian_eq_of_sturmLiouville`: Abel's identity for `(p w')' + q w = 0` on a
  preconnected open set, with the equation required only on a dense set.
* `IsOpen.mul_wronskian_ne_zero_of_sturmLiouville`: in the same setting, if `p` is nonzero at one
  point of `U` and the Wronskian is nonzero at one point, then `p` times the Wronskian is nowhere
  zero on `U`.
* `IsOpen.exists_eq_mul_add_mul_of_secondOrderLinearEquation`: the span criterion for
  `P w'' + Q w' + R w = 0` on a preconnected open set.
* `TauCeti.LinearEquation.hasDerivAt_derivWronskian`: Abel's identity for an equation of order
  `n + 1`.
* `TauCeti.LinearEquation.analyticOnNhd_derivWronskian`: the Wronskian is holomorphic on the
  domain.
* `TauCeti.LinearEquation.derivWronskian_eqOn_zero`,
  `TauCeti.LinearEquation.derivWronskian_ne_zero`: on a preconnected domain the Wronskian of
  solutions vanishes identically or nowhere.
* `TauCeti.LinearEquation.existsUnique_eqOn_sum_smul_of_derivWronskian_ne_zero`: the span
  criterion for an equation of order `n + 1`.
* `TauCeti.LinearEquation.derivWronskian_ne_zero_of_linearIndependent`,
  `TauCeti.LinearEquation.existsUnique_eqOn_sum_smul_of_linearIndependent`: on a preconnected
  domain, `n + 1` linearly independent solutions have a Wronskian without zeros and span all
  solutions.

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

/-- On a preconnected domain, if the Wronskian of two solutions of a second-order equation vanishes
at one point and `y₂` is not identically zero, then `y₁` is a constant multiple of `y₂`. -/
theorem IsSolution.exists_eq_const_mul_of_wronskian_eq_zero (hU : IsPreconnected (U : Set ℂ))
    (hy₁ : E.IsSolution y₁) (hy₂ : E.IsSolution y₂) {a : ℂ} (ha : a ∈ U)
    (hW : y₁ a * deriv y₂ a - deriv y₁ a * y₂ a = 0) (hne : ∃ x ∈ U, y₂ x ≠ 0) :
    ∃ c : ℂ, ∀ x ∈ U, y₁ x = c * y₂ x := by
  have hdep := mt (linearIndependent_iff_wronskian_ne_zero hU ha hy₁.toSolutionSpace
    hy₂.toSolutionSpace).1 (not_not.2 (by
      rwa [hy₁.eqOn_extend_toSolutionSpace ha, hy₂.eqOn_extend_toSolutionSpace ha,
        (hy₁.eqOn_extend_toSolutionSpace.eventuallyEq_of_mem (U.isOpen.mem_nhds ha)).deriv_eq,
        (hy₂.eqOn_extend_toSolutionSpace.eventuallyEq_of_mem (U.isOpen.mem_nhds ha)).deriv_eq]))
  simp only [linearIndependent_fin2, Matrix.cons_val_one, Matrix.cons_val_zero, not_and,
    not_forall, not_not] at hdep
  obtain ⟨x, hx, hx₀⟩ := hne
  obtain ⟨c, hc⟩ := hdep fun h ↦ hx₀ (by
    simpa using congrArg (fun f : E.solutionSpace ↦ f.val.val ⟨x, hx⟩) h)
  exact ⟨c, fun x hx ↦ by
    simpa using (congrArg (fun f : E.solutionSpace ↦ f.val.val ⟨x, hx⟩) hc).symm⟩

end LinearEquation

/-! ### Equations of order `n + 1` -/

namespace LinearEquation

open Matrix Set

variable {U : Opens ℂ} {n : ℕ} {E : LinearEquation U (n + 1)} {w : Fin (n + 1) → ℂ → ℂ}
  {y : ℂ → ℂ} {a z : ℂ}

/-- **Abel's identity.** The Wronskian `W = det (w_i^{(j)})` of solutions `w₀, …, w_n` of
`y⁽ⁿ⁺¹⁾ + aₙ y⁽ⁿ⁾ + ⋯ + a₀ y = 0` satisfies `W' = -aₙ W` at every point of the domain. -/
theorem hasDerivAt_derivWronskian (hw : ∀ i, E.IsSolution (w i)) (hz : z ∈ U) :
    HasDerivAt (derivWronskian w)
      (-HolomorphicFunctions.extend (E.coeff (Fin.last n)) z * derivWronskian w z) z := by
  refine hasDerivAt_derivWronskian_of_iteratedDeriv_add_sum_eq_zero
    (c := fun k ↦ HolomorphicFunctions.extend (E.coeff k) z) (fun i k _ ↦ ?_)
    fun i ↦ ((isSolution_iff _ _).mp (hw i)).2 z hz
  rw [iteratedDeriv_eq_iterate]
  exact (((hw i).analyticOnNhd z hz).iterated_deriv k).differentiableAt

/-- The Wronskian of solutions of a linear equation is holomorphic on the domain. -/
theorem analyticOnNhd_derivWronskian (hw : ∀ i, E.IsSolution (w i)) :
    AnalyticOnNhd ℂ (derivWronskian w) U :=
  DifferentiableOn.analyticOnNhd (fun _ hz ↦
    (hasDerivAt_derivWronskian hw hz).differentiableAt.differentiableWithinAt) U.isOpen

/-- On a preconnected domain, the Wronskian of solutions of a linear equation that vanishes at one
point of the domain vanishes on the whole domain. -/
theorem derivWronskian_eqOn_zero (hU : IsPreconnected (U : Set ℂ))
    (hw : ∀ i, E.IsSolution (w i)) (ha : a ∈ U) (h : derivWronskian w a = 0) :
    EqOn (derivWronskian w) 0 U := by
  -- By Abel's identity the Wronskian solves the first-order equation `W' + aₙ W = 0`, as does
  -- `0`, and the two solutions agree at `a`.
  let E₁ : LinearEquation U 1 := ⟨one_pos, fun _ ↦ E.coeff (Fin.last n)⟩
  have hW : E₁.IsSolution (derivWronskian w) := by
    refine (isSolution_iff _ _).mpr ⟨analyticOnNhd_derivWronskian hw, fun z hz ↦ ?_⟩
    simp only [Fin.sum_univ_one, Fin.val_zero, iteratedDeriv_one, iteratedDeriv_zero, E₁,
      (hasDerivAt_derivWronskian hw hz).deriv]
    ring
  exact hW.eqOn_of_isPreconnected_of_iteratedDeriv_eq hU isSolution_zero ha fun j ↦ by
    simpa [Fin.fin_one_eq_zero j] using h

/-- On a preconnected domain, the Wronskian of solutions of a linear equation that is nonzero at one
point of the domain has no zero in the domain. -/
theorem derivWronskian_ne_zero (hU : IsPreconnected (U : Set ℂ))
    (hw : ∀ i, E.IsSolution (w i)) (ha : a ∈ U) (h : derivWronskian w a ≠ 0) (hz : z ∈ U) :
    derivWronskian w z ≠ 0 := fun h' ↦ h (derivWronskian_eqOn_zero hU hw hz h' ha)

/-- **The spanning criterion.** On a preconnected domain, if the Wronskian of solutions
`w₀, …, w_n` of a linear equation of order `n + 1` is nonzero at one point of the domain, then
every solution is, on the domain, a linear combination of `w₀, …, w_n` with unique constant
coefficients. -/
theorem existsUnique_eqOn_sum_smul_of_derivWronskian_ne_zero (hU : IsPreconnected (U : Set ℂ))
    (hw : ∀ i, E.IsSolution (w i)) (ha : a ∈ U) (h : derivWronskian w a ≠ 0)
    (hy : E.IsSolution y) : ∃! c : Fin (n + 1) → ℂ, EqOn y (∑ i, c i • w i) U := by
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := of fun i j ↦ iteratedDeriv j (w i) a
  -- The coefficients solve `c M = (y(a), y'(a), …, y⁽ⁿ⁾(a))`, which is uniquely solvable since
  -- `det M = W(a) ≠ 0`.
  set c := (fun j : Fin (n + 1) ↦ iteratedDeriv j y a) ᵥ* M⁻¹
  have hc : c ᵥ* M = fun j : Fin (n + 1) ↦ iteratedDeriv j y a := by
    rw [derivWronskian_apply] at h
    rw [vecMul_vecMul, nonsing_inv_mul M (isUnit_iff_ne_zero.mpr h), vecMul_one]
  have hsol : E.IsSolution (∑ i, c i • w i) :=
    Finset.sum_induction _ E.IsSolution (fun _ _ hf hg ↦ hf.add hg) isSolution_zero
      fun i _ ↦ (hw i).const_smul (c i)
  -- `y` and `∑ cᵢ wᵢ` are solutions with the same initial jet at `a`.
  have hyc : EqOn y (∑ i, c i • w i) U :=
    hy.eqOn_of_isPreconnected_of_iteratedDeriv_eq hU hsol ha fun j ↦ by
      rw [iteratedDeriv_sum (I := Finset.univ) (f := fun i ↦ c i • w i) fun i _ ↦
        ((hw i).analyticOnNhd a ha).contDiffAt.const_smul (c i)]
      simp only [iteratedDeriv_const_smul_field, smul_eq_mul]
      rw [← congrFun hc j]
      simp [vecMul_eq_sum, M]
  refine ⟨c, hyc, fun d hdy ↦ ?_⟩
  -- A second coefficient vector gives a nontrivial linear relation among the `wᵢ` near `a`,
  -- which would make the Wronskian vanish at `a`.
  by_contra hne
  refine h (derivWronskian_eq_zero_of_sum_smul_eventuallyEq_zero
    (fun i ↦ ((hw i).analyticOnNhd a ha).contDiffAt) (sub_ne_zero.mpr hne) ?_)
  filter_upwards [U.isOpen.mem_nhds ha] with x hx
  have hx' := (hdy hx).symm.trans (hyc hx)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hx'
  simp [sub_smul, Finset.sum_sub_distrib, hx']

/-- On a preconnected domain, the Wronskian of linearly independent solutions `w₀, …, w_n` of a
linear equation of order `n + 1` has no zero. -/
theorem derivWronskian_ne_zero_of_linearIndependent (hU : IsPreconnected (U : Set ℂ))
    (hw : ∀ i, E.IsSolution (w i))
    (hli : LinearIndependent ℂ fun i ↦ (U : Set ℂ).domRestrict (w i)) (hz : z ∈ U) :
    derivWronskian w z ≠ 0 := by
  obtain ⟨a, ha, h⟩ := exists_derivWronskian_ne_zero U.isOpen ⟨⟨z, hz⟩, hU⟩
    (fun i ↦ (hw i).analyticOnNhd) hli
  exact derivWronskian_ne_zero hU hw ha h hz

/-- **The spanning criterion for linearly independent solutions.** On a preconnected domain, if the
solutions `w₀, …, w_n` of a linear equation of order `n + 1` are linearly independent, then every
solution is, on the domain, a linear combination of `w₀, …, w_n` with unique constant
coefficients. -/
theorem existsUnique_eqOn_sum_smul_of_linearIndependent (hU : IsPreconnected (U : Set ℂ))
    (hw : ∀ i, E.IsSolution (w i))
    (hli : LinearIndependent ℂ fun i ↦ (U : Set ℂ).domRestrict (w i)) (hy : E.IsSolution y) :
    ∃! c : Fin (n + 1) → ℂ, EqOn y (∑ i, c i • w i) U := by
  -- A linearly independent family of `n + 1` functions on the domain forces it to be nonempty.
  obtain ⟨⟨a, ha⟩, -⟩ := Function.ne_iff.1 (hli.ne_zero 0)
  exact existsUnique_eqOn_sum_smul_of_derivWronskian_ne_zero hU hw ha
    (derivWronskian_ne_zero_of_linearIndependent hU hw hli ha) hy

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

/-- **Abel's identity** for the Sturm–Liouville equation `p w'' + p' w' + q w = 0` on a preconnected
open set `U ⊆ ℂ`: if `f` and `g` are holomorphic on `U` and solve the equation on `U ∩ S` for a
dense set `S`, then the product `p 𝒲{f, g}` is constant on `U`. In
`TauCeti.mul_wronskian_eq_of_sturmLiouville` the equation is required on all of `U`; here `U` may
contain singular points of `q`. -/
theorem _root_.IsOpen.mul_wronskian_eq_of_sturmLiouville {U S : Set ℂ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hS : Dense S) {p p' q f g : ℂ → ℂ}
    (hp : ∀ z ∈ U, HasDerivAt p (p' z) z)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hf' : ∀ z ∈ U ∩ S, p z * deriv (deriv f) z + p' z * deriv f z + q z * f z = 0)
    (hg' : ∀ z ∈ U ∩ S, p z * deriv (deriv g) z + p' z * deriv g z + q z * g z = 0)
    {x z : ℂ} (hx : x ∈ U) (hz : z ∈ U) :
    p x * (f x * deriv g x - deriv f x * g x) = p z * (f z * deriv g z - deriv f z * g z) := by
  have hF : DifferentiableOn ℂ (fun x ↦ p x * (f x * deriv g x - deriv f x * g x)) U :=
    DifferentiableOn.fun_mul (fun y hy ↦ (hp y hy).differentiableAt.differentiableWithinAt)
      ((hf.fun_mul (hg.deriv hU)).fun_sub ((hf.deriv hU).fun_mul hg))
  -- By Lagrange's identity the product solves `y' = 0` on `U ∩ S`, as does the constant `1`.
  obtain ⟨C, hC⟩ := hU.exists_eq_const_mul_of_hasDerivAt_mul hUc hS (p := 0) (v := fun _ ↦ 1) hF
    (differentiableOn_const 1) hx one_ne_zero
    (fun y hy ↦ by
      have hy' := hU.mem_nhds hy.1
      simpa using hasDerivAt_mul_wronskian_of_sturmLiouville (hp y hy.1)
        (hf.differentiableAt hy') ((hf.deriv hU).differentiableAt hy')
        (hg.differentiableAt hy') ((hg.deriv hU).differentiableAt hy') (hf' y hy) (hg' y hy))
    fun y _ ↦ by simpa using hasDerivAt_const y (1 : ℂ)
  exact (hC x hx).trans (hC z hz).symm

/-- **Nonvanishing of the Wronskian from one point.** Under the hypotheses of
`IsOpen.mul_wronskian_eq_of_sturmLiouville`, if `p` is nonzero at one point of `U` and the
Wronskian of `f` and `g` is nonzero at one point of `U`, then `p` times the Wronskian vanishes
nowhere on `U`. In particular these hypotheses force `p` to have no zero in `U`: if `p` vanishes at
a point of `U` but not identically on `U`, the Wronskian of any two such solutions is identically
zero on `U`. -/
theorem _root_.IsOpen.mul_wronskian_ne_zero_of_sturmLiouville {U S : Set ℂ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hS : Dense S) {p p' q f g : ℂ → ℂ}
    (hp : ∀ z ∈ U, HasDerivAt p (p' z) z)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hf' : ∀ z ∈ U ∩ S, p z * deriv (deriv f) z + p' z * deriv f z + q z * f z = 0)
    (hg' : ∀ z ∈ U ∩ S, p z * deriv (deriv g) z + p' z * deriv g z + q z * g z = 0)
    {c z₀ z : ℂ} (hc : c ∈ U) (hpc : p c ≠ 0) (hz₀ : z₀ ∈ U)
    (hW : f z₀ * deriv g z₀ - deriv f z₀ * g z₀ ≠ 0) (hz : z ∈ U) :
    p z * (f z * deriv g z - deriv f z * g z) ≠ 0 := by
  intro h
  -- By Abel's identity the analytic functions `p` and `𝒲{f, g}` have product `0` on `U`, so one
  -- of them vanishes on `U`.
  have hWd : DifferentiableOn ℂ (fun y ↦ f y * deriv g y - deriv f y * g y) U :=
    (hf.fun_mul (hg.deriv hU)).fun_sub ((hf.deriv hU).fun_mul hg)
  have hpa : AnalyticOnNhd ℂ p U := DifferentiableOn.analyticOnNhd
    (fun y hy ↦ (hp y hy).differentiableAt.differentiableWithinAt) hU
  rcases hpa.eq_zero_or_eq_zero_of_mul_eq_zero (hWd.analyticOnNhd hU)
    (fun y hy ↦ (hU.mul_wronskian_eq_of_sturmLiouville hUc hS hp hf hg hf' hg' hy hz).trans h)
    hUc with h' | h'
  · exact hpc (h' c hc)
  · exact hW (h' z₀ hz₀)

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
