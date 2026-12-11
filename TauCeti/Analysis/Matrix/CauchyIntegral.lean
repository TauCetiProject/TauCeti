/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Matrix.MatrixFunction
public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import TauCeti.Analysis.Analytic.HermiteInterpolation
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Holomorphic calculus for the primary matrix function

The holomorphic functional calculus of a complex matrix evaluates a holomorphic germ by the same
Hermite interpolant as the primary matrix function. The difference between the germ and the
interpolant is divisible by the minimal polynomial, which the holomorphic calculus sends to zero.
On a disc containing the spectrum, this gives the Cauchy integral formula for the matrix function,
including when the scalar function is only continuous on the boundary.

## References

* N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008, Theorem 1.12.
-/

public section

open Complex Metric Polynomial Set
open scoped Matrix.Norms.L2Operator Real

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For a function holomorphic near the spectrum of a complex matrix, the primary matrix function
agrees with the holomorphic functional calculus. -/
theorem matrixFunction_eq_holomorphicCalculus {A : Matrix n n ℂ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (spectrum ℂ A)) :
    matrixFunction f A = holomorphicCalculus A (holomorphicGerms.ofFun f hf) := by
  let m := minpoly ℂ A
  have hA := Matrix.isIntegral A
  obtain ⟨p, U, q, hU, hspec, hq, hfactor, hjet⟩ :=
    hf.exists_polynomial_sub_eq_prod_pow_mul_and_iteratedDeriv_eq m.roots.toFinset
      (fun z ↦ m.rootMultiplicity z)
  have hp : IsHermiteInterpolant A (fun z j ↦ iteratedDeriv j f z) p := by
    rw [isHermiteInterpolant_iff]
    intro z _ j hj
    rw [jordanIndex_def] at hj
    have hz : z ∈ m.roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots (minpoly.ne_zero hA), ←
        rootMultiplicity_pos (minpoly.ne_zero hA)]
      exact (Nat.zero_le j).trans_lt hj
    simpa only [Polynomial.iteratedDeriv] using hjet z hz j hj
  have hm (z : ℂ) : m.eval z = ∏ w ∈ m.roots.toFinset, (z - w) ^ m.rootMultiplicity w := by
    have heq := (IsAlgClosed.splits m).eq_prod_roots_of_monic (minpoly.monic hA)
    rw [prod_multiset_root_eq_finset_root] at heq
    simpa only [eval_prod, eval_pow, eval_sub, eval_X, eval_C] using congrArg (eval z) heq
  have hp_an : AnalyticOnNhd ℂ (fun z ↦ p.eval z) (spectrum ℂ A) :=
    (AnalyticOnNhd.eval_polynomial p).mono (subset_univ _)
  have hm_an : AnalyticOnNhd ℂ (fun z ↦ m.eval z) (spectrum ℂ A) :=
    (AnalyticOnNhd.eval_polynomial m).mono (subset_univ _)
  have hq_an := hq.mono hspec
  have hgerm := holomorphicGerms.ofFun_eq_of_eqOn (f := f - (fun z ↦ p.eval z))
    (g := (fun z ↦ m.eval z) * q) (hf.sub hp_an) (hm_an.mul hq_an) hU hspec
    (fun z hz ↦ by simpa only [Pi.sub_apply, Pi.mul_apply, hm] using hfactor z hz)
  rw [holomorphicGerms.ofFun_sub f _ hf hp_an, holomorphicGerms.ofFun_mul _ q hm_an hq_an] at hgerm
  have hcalc := congrArg (holomorphicCalculus A) hgerm
  rw [map_sub, map_mul, holomorphicCalculus_polynomial, holomorphicCalculus_polynomial,
    minpoly.aeval, zero_mul, sub_eq_zero] at hcalc
  rw [matrixFunction_def, primaryFunction_eq_aeval hp, hcalc]

open Contour in
/-- The Cauchy integral formula for the primary matrix function, as a matrix-valued integral.
The resolvent is evaluated on a circle enclosing the spectrum. -/
theorem matrixFunction_eq_circleIntegral_resolvent (A : Matrix n n ℂ)
    {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hf : DiffContOnCl ℂ f (ball c R))
    (hA : spectrum ℂ A ⊆ ball c R) :
    matrixFunction f A = (2 * π * I)⁻¹ • ∮ z in C(c, R), f z • resolvent A z := by
  nontriviality Matrix n n ℂ
  obtain ⟨w, hw⟩ := spectrum.nonempty A
  have hR := nonempty_ball.mp ⟨w, hA hw⟩
  obtain ⟨r, ⟨hr, hrR⟩, hsmall⟩ := exists_pos_lt_subset_ball hR (spectrum.isClosed ℂ A) hA
  have htrace : (circleCycle c r).IsIn (ball c R \ spectrum ℂ A) := by
    rw [Cycle.isIn_iff, Cycle.trace_circleCycle, abs_of_pos hr]
    intro z hz
    have hdist := mem_sphere.mp hz
    exact ⟨mem_ball.mpr (hdist.trans_lt hrR), fun hz' ↦
      (mem_ball.mp (hsmall hz')).ne hdist⟩
  have hnull : (circleCycle c r).IsNullHomologous (ball c R) := by
    refine Cycle.isNullHomologous_iff.mpr fun z hz ↦
      Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hr.le ?_
    exact hrR.trans_le (not_lt.mp fun h ↦ hz (mem_ball.mpr h))
  have h_an := (hf.differentiableOn.analyticOnNhd isOpen_ball).mono hA
  rw [matrixFunction_eq_holomorphicCalculus h_an,
    holomorphicCalculus_ofFun_eq_integral A isOpen_ball hA f hf.differentiableOn
      (circleCycle c r) htrace hnull (fun z hz ↦
        Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (mem_ball.mp (hsmall hz))),
    Cycle.integral_circleCycle]
  congr 1
  symm
  have hres := spectrum.differentiableOn_resolvent (𝕜 := ℂ) A
  have hav : closedBall c R \ ball c r ⊆ resolventSet ℂ A := fun _ hz ↦
    spectrum.notMem_iff.mp fun hz' ↦ hz.2 (hsmall hz')
  refine circleIntegral_eq_of_differentiable_on_annulus_off_countable hr hrR.le
    countable_empty ?_ ?_
  · have hfc := hf.continuousOn
    rw [closure_ball _ hR.ne'] at hfc
    exact (hfc.mono sdiff_subset).smul (hres.continuousOn.mono hav)
  · intro z hz
    have hz' := hav ⟨ball_subset_closedBall hz.1.1, fun h ↦ hz.1.2 (ball_subset_closedBall h)⟩
    exact (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz.1.1)).smul
      (hres.differentiableAt ((isOpen_resolventSet ℂ A).mem_nhds hz'))

/-- The Cauchy integral formula for a matrix function, with the resolvent integrated entrywise
around a disc containing the spectrum. -/
theorem matrixFunction_eq_circleIntegral (A : Matrix n n ℂ) {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : DiffContOnCl ℂ f (ball c R)) (hA : spectrum ℂ A ⊆ ball c R) :
    matrixFunction f A = (2 * π * I)⁻¹ •
      Matrix.of fun i j ↦ ∮ z in C(c, R), f z * (z • (1 : Matrix n n ℂ) - A)⁻¹ i j := by
  rw [matrixFunction_eq_circleIntegral_resolvent A hf hA]
  congr 1
  ext i j
  have : Nonempty n := ⟨i⟩
  have hR := nonempty_ball.mp ((spectrum.nonempty A).mono hA)
  have hfc := hf.continuousOn
  rw [closure_ball _ hR.ne'] at hfc
  have hcont : ContinuousOn (fun z ↦ f z • resolvent A z) (sphere c R) :=
    (hfc.mono sphere_subset_closedBall).smul
      ((spectrum.differentiableOn_resolvent A).continuousOn.mono fun _ hz ↦
        spectrum.notMem_iff.mp fun hz' ↦ (mem_ball.mp (hA hz')).ne (mem_sphere.mp hz))
  let e := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  have h := e.intervalIntegral_comp_comm (hcont.circleIntegrable hR.le).out
  simp only [map_smul] at h
  simpa only [e, LinearMap.coe_toContinuousLinearMap', Matrix.entryLinearMap_apply,
    circleIntegral, Matrix.of_apply, resolvent, Algebra.algebraMap_eq_smul_one,
    ← Matrix.nonsing_inv_eq_ringInverse, Matrix.smul_apply, smul_eq_mul] using h.symm

end TauCeti
