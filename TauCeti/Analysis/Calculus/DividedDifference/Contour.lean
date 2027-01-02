/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.Calculus.DiffContOnCl
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Hermite's contour formula for the divided difference at distinct nodes

Let `b` be a finite nonempty family of distinct points of a disc, with nodal weights
`wᵢ = ∏_{j ≠ i} (bᵢ - bⱼ)⁻¹`. The partial fraction expansion `∏ᵢ (z - bᵢ)⁻¹ = ∑ᵢ wᵢ (z - bᵢ)⁻¹` and
Cauchy's integral formula give, for `f` holomorphic in the disc and continuous up to its boundary,

`(2πi)⁻¹ ∮ ∏ᵢ (z - bᵢ)⁻¹ f(z) dz = ∑ᵢ wᵢ f(bᵢ)`.

The right side is the divided difference of `f` at the nodes. The left side still makes sense when
nodes coincide, and it is an analytic function of the nodes, so identities proved for distinct nodes
extend to repeated ones.

## Main results

* `DiffContOnCl.two_pi_I_inv_smul_circleIntegral_prod_sub_inv_smul`: the formula, for functions with
  values in a complex Banach space.
* `AnalyticOnNhd.circleIntegral_prod_sub_inv_smul`: the contour integral is analytic in the nodes.

## References

* C. Hermite, *Sur la formule d'interpolation de Lagrange*, J. Reine Angew. Math. 84 (1878), 70–79.
-/

public section

open Complex Finset Metric
open scoped Real

/-- **Hermite's contour formula.** If `f` is holomorphic in a disc and continuous on its closure,
and the distinct points `bᵢ`, at least one in number, lie in the disc, then the integral of
`f(z) / ∏ᵢ (z - bᵢ)` over the boundary circle is `2πi ∑ᵢ wᵢ f(bᵢ)`, where
`wᵢ = ∏_{j ≠ i} (bᵢ - bⱼ)⁻¹` is the nodal weight. -/
theorem DiffContOnCl.two_pi_I_inv_smul_circleIntegral_prod_sub_inv_smul {ι E : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} {c : ℂ} {R : ℝ} {b : ι → ℂ} (hf : DiffContOnCl ℂ f (ball c R))
    (hb : Function.Injective b) (hbR : ∀ i, b i ∈ ball c R) :
    (2 * π * I : ℂ)⁻¹ • ∮ z in C(c, R), (∏ i, (z - b i))⁻¹ • f z =
      ∑ i, Lagrange.nodalWeight univ b i • f (b i) := by
  have hR : 0 < R := nonempty_ball.1 ⟨_, hbR (Classical.arbitrary ι)⟩
  have hne {z : ℂ} (hz : z ∈ sphere c R) (i : ι) : z ≠ b i := by
    rintro rfl
    exact (mem_ball.1 (hbR i)).ne (mem_sphere.1 hz)
  -- Partial fractions: interpolate the constant `1` at the nodes.
  have hpf : Set.EqOn (fun z ↦ (∏ i, (z - b i))⁻¹ • f z)
      (fun z ↦ ∑ i, Lagrange.nodalWeight univ b i • (z - b i)⁻¹ • f z) (sphere c R) := by
    intro z hz
    have h := Lagrange.eval_interpolate_not_at_node (s := univ) (v := b) (x := z) 1
      fun i _ ↦ hne hz i
    rw [Lagrange.interpolate_one hb.injOn univ_nonempty, Polynomial.eval_one, Lagrange.eval_nodal]
      at h
    simp only [smul_smul, ← sum_smul]
    congr 1
    simpa using (eq_inv_of_mul_eq_one_right h.symm).symm
  have hint (i : ι) : CircleIntegrable
      (fun z ↦ Lagrange.nodalWeight univ b i • (z - b i)⁻¹ • f z) c R := by
    refine ContinuousOn.circleIntegrable hR.le (ContinuousOn.const_smul (ContinuousOn.smul
      (ContinuousOn.inv₀ (by fun_prop) fun z hz ↦ sub_ne_zero.2 (hne hz i)) ?_) _)
    exact hf.continuousOn_ball.mono sphere_subset_closedBall
  rw [circleIntegral.integral_congr hR.le hpf, circleIntegral.integral_fun_sum fun i _ ↦ hint i,
    smul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [circleIntegral.integral_smul, smul_comm,
    hf.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (hbR i)]

/-- For `f` analytic near a circle, the contour integral `∮ ∏ᵢ (z - bᵢ)⁻¹ f(z) dz` of Hermite's
formula is an analytic function of the nodes `bᵢ`, as long as these stay in the open disc. The nodes
may coincide. -/
theorem AnalyticOnNhd.circleIntegral_prod_sub_inv_smul {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} {c : ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (sphere c |R|)) :
    AnalyticOnNhd ℂ (fun b : ι → ℂ ↦ ∮ z in C(c, R), (∏ i, (z - b i))⁻¹ • f z)
      {b | ∀ i, b i ∈ ball c R} := by
  refine TauCeti.analyticOnNhd_circleIntegral (f := fun p : (ι → ℂ) × ℂ ↦
    (∏ i, (p.2 - p.1 i))⁻¹ • f p.2) fun p hp ↦ ?_
  have h (i : ι) : AnalyticAt ℂ (fun p : (ι → ℂ) × ℂ ↦ p.1 i) p :=
    ((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.fst ℂ (ι → ℂ) ℂ)).analyticAt p
  refine ((Finset.analyticAt_fun_prod _ fun i _ ↦ analyticAt_snd.sub (h i)).inv
    (prod_ne_zero_iff.2 fun i _ ↦ ?_)).smul ((hf p.2 hp.2).comp analyticAt_snd)
  have hR : 0 < R := nonempty_ball.1 ⟨_, hp.1 i⟩
  have hz : dist p.2 c = R := by rw [mem_sphere.1 hp.2, abs_of_pos hR]
  exact sub_ne_zero.2 fun h : p.2 = p.1 i ↦ (mem_ball.1 (hp.1 i)).ne (h ▸ hz)
