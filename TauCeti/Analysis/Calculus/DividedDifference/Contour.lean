/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import TauCeti.Analysis.Calculus.DividedDifference.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.LinearAlgebra.Lagrange

/-!
# Hermite's contour formula for the divided difference at distinct nodes

Let `bᵢ`, for `i` in a finite nonempty set `s`, be distinct points of a disc, with nodal weights
`wᵢ = ∏_{j ≠ i} (bᵢ - bⱼ)⁻¹`. The partial fraction expansion `∏ᵢ (z - bᵢ)⁻¹ = ∑ᵢ wᵢ (z - bᵢ)⁻¹` and
Cauchy's integral formula give, for `f` holomorphic in the disc and continuous up to its boundary,

`(2πi)⁻¹ ∮ ∏ᵢ (z - bᵢ)⁻¹ f(z) dz = ∑ᵢ wᵢ f(bᵢ)`.

The right side is the divided difference of `f` at the nodes. The left side still makes sense when
nodes coincide, and it is an analytic function of the nodes as long as none of them lies on the
circle (`TauCeti.Contour.analyticOnNhd_circleIntegral_prod_sub_inv_smul`). Hence an identity between
the left side and a continuous function of the nodes, once proved for distinct nodes in the disc,
also holds for repeated ones.

## Main results

* `DiffContOnCl.two_pi_I_inv_smul_circleIntegral_prod_sub_inv_smul`: the formula, for functions with
  values in a complex Banach space.
* `DiffContOnCl.dividedDifference_eq_circleIntegral`: the divided difference
  `TauCeti.dividedDifference` of a complex function at distinct nodes as a contour integral.

## References

* C. Hermite, *Sur la formule d'interpolation de Lagrange*, J. Reine Angew. Math. 84 (1878), 70–79.
-/

public section

open Complex Finset Metric
open scoped Real

namespace DiffContOnCl

/-- **Hermite's contour formula.** If `f` is holomorphic in a disc and continuous on its closure,
and the points `bᵢ`, for `i` in the finite nonempty set `s`, are distinct and lie in the disc, then
the integral of `f(z) / ∏ᵢ (z - bᵢ)` over the boundary circle is `2πi ∑ᵢ wᵢ f(bᵢ)`, where
`wᵢ = ∏_{j ≠ i} (bᵢ - bⱼ)⁻¹` is the nodal weight. -/
theorem two_pi_I_inv_smul_circleIntegral_prod_sub_inv_smul {ι E : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E} {c : ℂ} {R : ℝ}
    {s : Finset ι} {b : ι → ℂ} (hf : DiffContOnCl ℂ f (ball c R)) (hs : s.Nonempty)
    (hb : Set.InjOn b s) (hbR : ∀ i ∈ s, b i ∈ ball c R) :
    (2 * π * I : ℂ)⁻¹ • ∮ z in C(c, R), (∏ i ∈ s, (z - b i))⁻¹ • f z =
      ∑ i ∈ s, Lagrange.nodalWeight s b i • f (b i) := by
  obtain ⟨i₀, hi₀⟩ := hs
  have hR : 0 < R := nonempty_ball.1 ⟨_, hbR i₀ hi₀⟩
  have hne {z : ℂ} (hz : z ∈ sphere c R) {i : ι} (hi : i ∈ s) : z ≠ b i := by
    rintro rfl
    exact sphere_disjoint_ball.notMem_of_mem_left hz (hbR i hi)
  have hpf : Set.EqOn (fun z ↦ (∏ i ∈ s, (z - b i))⁻¹ • f z)
      (fun z ↦ ∑ i ∈ s, Lagrange.nodalWeight s b i • (z - b i)⁻¹ • f z) (sphere c R) := by
    intro z hz
    simp only [smul_smul, ← sum_smul]
    rw [Lagrange.sum_nodalWeight_mul_inv_sub hb ⟨i₀, hi₀⟩ fun i hi ↦ hne hz hi]
  have hf' : CircleIntegrable f c R :=
    (hf.continuousOn_ball.mono sphere_subset_closedBall).circleIntegrable hR.le
  have hint (i : ι) (hi : i ∈ s) : CircleIntegrable
      (fun z ↦ Lagrange.nodalWeight s b i • (z - b i)⁻¹ • f z) c R := by
    have h := hf'.sub_zpow_smul (w := b i) (-1) fun h ↦ hne (abs_of_pos hR ▸ h) hi rfl
    simpa only [zpow_neg_one] using h.const_fun_smul (a := Lagrange.nodalWeight s b i)
  rw [circleIntegral.integral_congr hR.le hpf, circleIntegral.integral_fun_sum hint, smul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [circleIntegral.integral_smul, smul_comm,
    hf.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (hbR i hi)]

/-- **The divided difference as a contour integral.** If `f` is holomorphic in a disc and continuous
on its closure, and the nodes `b₀, …, bₙ` are distinct and lie in the disc, then the divided
difference of `f` at the nodes is `(2πi)⁻¹ ∮ f(z) / ∏ᵢ (z - bᵢ) dz` over the boundary circle. -/
theorem dividedDifference_eq_circleIntegral {f : ℂ → ℂ} {c : ℂ} {R : ℝ} {n : ℕ}
    {b : Fin (n + 1) → ℂ} (hf : DiffContOnCl ℂ f (ball c R)) (hb : Function.Injective b)
    (hbR : ∀ i, b i ∈ ball c R) :
    TauCeti.dividedDifference f n b =
      (2 * π * I)⁻¹ * ∮ z in C(c, R), (∏ i, (z - b i))⁻¹ * f z := by
  have h := hf.two_pi_I_inv_smul_circleIntegral_prod_sub_inv_smul univ_nonempty hb.injOn
    fun i _ ↦ hbR i
  simp only [smul_eq_mul] at h
  rw [h, TauCeti.dividedDifference_eq_sum_nodalWeight f n hb]
  exact sum_congr rfl fun i _ ↦ mul_comm _ _

end DiffContOnCl
