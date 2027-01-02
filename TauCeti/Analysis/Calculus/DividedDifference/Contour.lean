/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.Calculus.DiffContOnCl
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy

/-!
# Hermite's contour formula for the divided difference at distinct nodes

Let `b` be a finite nonempty family of distinct points of a disc, with nodal weights
`wᵢ = ∏_{j ≠ i} (bᵢ - bⱼ)⁻¹`. The partial fraction expansion `∏ᵢ (z - bᵢ)⁻¹ = ∑ᵢ wᵢ (z - bᵢ)⁻¹` and
Cauchy's integral formula give, for `f` holomorphic in the disc and continuous up to its boundary,

`(2πi)⁻¹ ∮ ∏ᵢ (z - bᵢ)⁻¹ f(z) dz = ∑ᵢ wᵢ f(bᵢ)`.

The right side is the divided difference of `f` at the nodes. The left side still makes sense when
nodes coincide. For every function `f` on the circle it is an analytic function of the nodes, as
long as none of them lies on the circle. Hence an identity between the left side and a continuous
function of the nodes, once proved for distinct nodes in the disc, also holds for repeated ones.

## Main results

* `DiffContOnCl.two_pi_I_inv_smul_circleIntegral_prod_sub_inv_smul`: the formula, for functions with
  values in a complex Banach space.
* `TauCeti.analyticOnNhd_circleIntegral_prod_sub_inv_smul`: the contour integral is analytic in the
  nodes off the circle, for every `f`.

## References

* C. Hermite, *Sur la formule d'interpolation de Lagrange*, J. Reine Angew. Math. 84 (1878), 70–79.
-/

public section

open Complex Finset Metric
open scoped Real Topology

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

namespace TauCeti

/-- The contour integral `∮ ∏ᵢ (z - bᵢ)⁻¹ f(z) dz` of Hermite's formula is an analytic function of
the nodes `bᵢ`, as long as none of them lies on the circle. The nodes may coincide. Nothing is
assumed of `f`: if it is not integrable on the circle, then all these integrals are `0` by
convention. -/
theorem analyticOnNhd_circleIntegral_prod_sub_inv_smul {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℂ → E) (c : ℂ) (R : ℝ) :
    AnalyticOnNhd ℂ (fun b : ι → ℂ ↦ ∮ z in C(c, R), (∏ i, (z - b i))⁻¹ • f z)
      {b | ∀ i, b i ∉ sphere c |R|} := by
  have hU : IsOpen {b : ι → ℂ | ∀ i, b i ∉ sphere c |R|} := by
    have h : {b : ι → ℂ | ∀ i, b i ∉ sphere c |R|} = Set.univ.pi fun _ ↦ (sphere c |R|)ᶜ := by
      ext b
      simp
    exact h ▸ isOpen_set_pi Set.finite_univ fun _ _ ↦ isClosed_sphere.isOpen_compl
  have hne {b : ι → ℂ} (hb : ∀ i, b i ∉ sphere c |R|) {z : ℂ} (hz : z ∈ sphere c |R|) :
      ∏ i, (z - b i) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ ↦ sub_ne_zero.2 (ne_of_mem_of_not_mem hz (hb i))
  by_cases hf : CircleIntegrable f c R
  swap
  · -- The kernel has no zeros on the circle, so its product with `f` is not integrable either.
    refine (analyticOnNhd_const (v := (0 : E))).congr hU fun b hb ↦ ?_
    refine (circleIntegral.integral_undef fun h ↦ hf ?_).symm
    have hk : ContinuousOn (fun z ↦ ∏ i, (z - b i)) (sphere c |R|) := by fun_prop
    exact (circleIntegrable_congr fun z hz ↦ smul_inv_smul₀ (hne hb hz) (f z)).1
      (h.fun_continuousOn_smul hk)
  have hK : IsCompact (sphere c |R|) := isCompact_sphere c |R|
  have hcirc (θ : ℝ) : circleMap c R θ ∈ sphere c |R| := circleMap_mem_sphere' c R θ
  -- The kernel is jointly continuous, and holomorphic in the nodes, off the circle.
  have hcont {b : ι → ℂ} (hb : ∀ i, b i ∉ sphere c |R|) {z : ℂ} (hz : z ∈ sphere c |R|) :
      ContinuousAt (fun p : (ι → ℂ) × ℂ ↦ (∏ i, (p.2 - p.1 i))⁻¹) (b, z) :=
    ContinuousAt.inv₀ (by fun_prop) (hne hb hz)
  have hcontz {b : ι → ℂ} (hb : ∀ i, b i ∉ sphere c |R|) :
      ContinuousOn (fun z ↦ (∏ i, (z - b i))⁻¹) (sphere c |R|) :=
    ContinuousOn.inv₀ (by fun_prop) fun z hz ↦ hne hb hz
  have hg := (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).1 hf.out
  simp only [circleIntegral, smul_comm (deriv (circleMap c R) _),
    intervalIntegral.integral_of_le Real.two_pi_pos.le]
  refine analyticOnNhd_integral_of_dominated hU (fun b hb ↦ ?_) (fun b hb ↦ ?_)
    (.of_forall fun θ b hb ↦ ?_)
  · exact ((hcontz hb).comp_continuous (continuous_circleMap c R) hcirc).aestronglyMeasurable.smul
      hg.aestronglyMeasurable
  · -- On the compact circle the kernel is bounded, uniformly for nodes near `b`.
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hcontz hb)
    have ht : ∀ᶠ d in 𝓝 b, ∀ z ∈ sphere c |R|, ‖(∏ i, (z - d i))⁻¹‖ < M + 1 :=
      hK.eventually_forall_of_forall_eventually fun z hz ↦
        (hcont hb hz).norm.eventually_lt_const ((hM z hz).trans_lt (lt_add_one M))
    refine ⟨_, ht, _, hg.norm.const_mul (M + 1), .of_forall fun θ d hd ↦ ?_⟩
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hd _ (hcirc θ)).le (norm_nonneg _)
  · have hd : Differentiable ℂ fun d : ι → ℂ ↦ ∏ i, (circleMap c R θ - d i) := by fun_prop
    exact ((hd.differentiableAt.inv (hne hb (hcirc θ))).smul_const _).differentiableWithinAt

end TauCeti
