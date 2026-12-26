/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.MeasureTheory.Integral.ContinuousMap
public import TauCeti.MeasureTheory.Integral.Kernel.ContinuousMap
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.Algebra.Module.LinearMap.FiniteRank
import TauCeti.Analysis.Fredholm.FiniteRank
import TauCeti.MeasureTheory.Integral.Kernel.FredholmAlternative

/-!
# Integral equations with degenerate kernels on spaces of continuous functions

Let `G` be a compact space with a measure `μ` for which open sets are measurable. A **degenerate**
(or separable) kernel is a finite sum `k(x, y) = ∑ⱼ aⱼ(x) bⱼ(y)`. For continuous `aⱼ` and
integrable `bⱼ`, its integral operator

`(K u)(x) = ∫ k(x, y) u(y) dμ(y) = ∑ⱼ (∫ bⱼ u dμ) aⱼ(x)`

acts on `C(G, 𝕜)` with the sup norm (`MeasureTheory.Measure.degenerateKernelOperator`). It is
bounded, with `‖K‖ ≤ ∑ⱼ ‖aⱼ‖ ∫ |bⱼ| dμ`, and its range lies in the span of the `aⱼ`, so it has
finite rank.
The kernel is paired with `u` bilinearly, without complex conjugation, over `𝕜 = ℝ` or `ℂ` alike.
The operator `u ↦ ∑ⱼ ⟪gⱼ, u⟫ fⱼ` on `L²` of `TauCeti.Analysis.Fredholm.DegenerateKernel`, whose
inner product is conjugate-linear in its first argument, has the kernel
`∑ⱼ fⱼ(x) conj (gⱼ(y))`: it is of this form with `aⱼ = fⱼ` and `bⱼ = conj gⱼ`.

The equation of the second kind `u + K u = h` reduces to a linear system of size `#ι`, as for every
finite-rank perturbation of the identity (`TauCeti.one_add_sum_smulRight_apply_eq_and_iff`).
Writing `cᵢ = ∫ bᵢ u dμ`, a function `u` solves it exactly when `c` solves

`cᵢ + ∑ⱼ (∫ bᵢ aⱼ dμ) cⱼ = ∫ bᵢ h dμ`,

and then `u = h - ∑ⱼ cⱼ aⱼ`. Hence the equation is solvable exactly when the system is, its
homogeneous solutions correspond to those of the system, and `1 + K` is bijective exactly when
`det (1 + G) ≠ 0` for `Gᵢⱼ = ∫ bᵢ aⱼ dμ`. The operator `1 + K` is Fredholm of index zero.

When `μ` is finite and the `bⱼ` are continuous as well, the kernel is continuous, and Fredholm's
alternative for continuous kernels (`TauCeti.fredholm_alternative_continuousKernel`) gives the
compatibility conditions: `u + K u = h` is solvable exactly when `∫ h ψ dμ = 0` for every
continuous solution `ψ` of the transposed homogeneous equation
`ψ(x) + ∑ⱼ (∫ aⱼ ψ dμ) bⱼ(x) = 0`, whose kernel is `k(y, x)`. No support condition on `μ` is
needed.

## Main definitions

* `MeasureTheory.Measure.degenerateKernelOperator μ a hb`: the operator
  `u ↦ ∑ⱼ (∫ bⱼ u dμ) aⱼ` on `C(G, 𝕜)`.

## Main results

* `MeasureTheory.Measure.isKernelOperator_degenerateKernelOperator`: it is the integral operator
  of the kernel `∑ⱼ aⱼ(x) bⱼ(y)`.
* `MeasureTheory.Measure.norm_degenerateKernelOperator_le`,
  `MeasureTheory.Measure.hasFiniteRange_degenerateKernelOperator`: it is bounded and has finite
  rank.
* `MeasureTheory.Measure.one_add_degenerateKernelOperator_apply_eq_and_iff`: the reduction of
  `u + K u = h` to the linear system `(1 + G) c = (∫ bᵢ h dμ)ᵢ`.
* `MeasureTheory.Measure.mem_range_one_add_degenerateKernelOperator_iff`,
  `MeasureTheory.Measure.finrank_ker_one_add_degenerateKernelOperator`,
  `MeasureTheory.Measure.bijective_one_add_degenerateKernelOperator_iff`: solvability, the
  homogeneous solutions and unique solvability, read from the system.
* `MeasureTheory.Measure.isFredholm_one_add_degenerateKernelOperator`,
  `MeasureTheory.Measure.index_one_add_degenerateKernelOperator`: `1 + K` is Fredholm of index
  zero.
* `MeasureTheory.Measure.mem_range_one_add_degenerateKernelOperator_iff_forall_integral_mul_eq_zero`
  (for continuous `bⱼ` and finite `μ`): the compatibility conditions.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, §11.1 (degenerate kernels) and
  Corollary 4.18 (the Fredholm alternative for continuous kernels).
* R. Courant and D. Hilbert, *Methods of Mathematical Physics*, vol. I, Interscience, 1953,
  Chapter III, §2.
-/

public section

noncomputable section

open Module TauCeti
open scoped Matrix

namespace MeasureTheory.Measure

variable {𝕜 G ι : Type*} [RCLike 𝕜] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] [Fintype ι]

section Integrable

variable (μ : Measure G) (a : ι → C(G, 𝕜)) {b : ι → G → 𝕜} (hb : ∀ j, Integrable (b j) μ)

/-- The integral operator `u ↦ ∑ⱼ (∫ bⱼ u dμ) aⱼ` on `C(G, 𝕜)` of the degenerate kernel
`k(x, y) = ∑ⱼ aⱼ(x) bⱼ(y)`, for continuous `aⱼ` and integrable `bⱼ`. -/
def degenerateKernelOperator : C(G, 𝕜) →L[𝕜] C(G, 𝕜) :=
  ∑ j, ((ContinuousLinearMap.mul 𝕜 𝕜).continuousMapIntegralCLM (hb j)).smulRight (a j)

/-- `degenerateKernelOperator μ a hb` sends `u` to `∑ⱼ (∫ bⱼ u dμ) aⱼ`. -/
@[simp]
theorem degenerateKernelOperator_apply (u : C(G, 𝕜)) :
    degenerateKernelOperator μ a hb u = ∑ j, (∫ y, b j y * u y ∂μ) • a j := by
  simp [degenerateKernelOperator, mul_comm]

/-- `degenerateKernelOperator μ a hb` is the integral operator of the degenerate kernel
`∑ⱼ aⱼ(x) bⱼ(y)`. -/
@[simp]
theorem isKernelOperator_degenerateKernelOperator :
    IsKernelOperator μ (fun x y ↦ ∑ j, a j x * b j y) (degenerateKernelOperator μ a hb) :=
  isKernelOperator_iff.2 fun u x ↦ by
    simp_rw [degenerateKernelOperator_apply, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum _ fun j _ ↦
      ((hb j).mul_continuous_of_compactSpace u.continuous).const_mul (a j x)]
    simp [integral_const_mul, mul_comm]

/-- The integral operator of the degenerate kernel `∑ⱼ aⱼ(x) bⱼ(y)` is bounded by
`∑ⱼ ‖aⱼ‖ ∫ |bⱼ| dμ`. -/
theorem norm_degenerateKernelOperator_le :
    ‖degenerateKernelOperator μ a hb‖ ≤ ∑ j, ‖a j‖ * ∫ y, ‖b j y‖ ∂μ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [ContinuousLinearMap.norm_smulRight_apply, mul_comm]
  refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.norm_continuousMapIntegralCLM_le _ _).trans
    (mul_le_of_le_one_left (integral_nonneg fun _ ↦ norm_nonneg _) ?_)) (norm_nonneg _)
  exact ContinuousLinearMap.opNorm_mul_le 𝕜 𝕜

omit [Fintype ι] in
/-- The functionals `u ↦ ∫ bⱼ u dμ` of the degenerate kernel. -/
private def degenerateKernelFunctional (j : ι) : Dual 𝕜 C(G, 𝕜) :=
  ((ContinuousLinearMap.mul 𝕜 𝕜).continuousMapIntegralCLM (hb j) : C(G, 𝕜) →L[𝕜] 𝕜)

omit [Fintype ι] in
/-- `degenerateKernelFunctional μ hb j` integrates against `bⱼ`. -/
private theorem degenerateKernelFunctional_apply (j : ι) (u : C(G, 𝕜)) :
    degenerateKernelFunctional μ hb j u = ∫ y, b j y * u y ∂μ := by
  simp [degenerateKernelFunctional, mul_comm]

omit [Fintype ι] in
/-- The matrix `Gᵢⱼ = ∫ bᵢ aⱼ dμ` of the linear system. -/
private theorem of_degenerateKernelFunctional :
    (Matrix.of fun i j ↦ degenerateKernelFunctional μ hb i (a j)) =
      Matrix.of fun i j ↦ ∫ y, b i y * a j y ∂μ := by
  ext i j
  simp [degenerateKernelFunctional_apply]

/-- `K` is the sum of the rank-one maps `u ↦ (∫ bⱼ u dμ) aⱼ`. -/
private theorem toLinearMap_degenerateKernelOperator :
    (degenerateKernelOperator μ a hb : C(G, 𝕜) →ₗ[𝕜] C(G, 𝕜)) =
      ∑ j, (degenerateKernelFunctional μ hb j).smulRight (a j) := by
  ext u : 1
  simp [degenerateKernelOperator, degenerateKernelFunctional]

/-- `u ↦ u + K u` is the perturbation of the identity by the functionals `u ↦ ∫ bⱼ u dμ`. -/
private theorem toLinearMap_one_add_degenerateKernelOperator :
    ((1 + degenerateKernelOperator μ a hb : C(G, 𝕜) →L[𝕜] C(G, 𝕜)) : C(G, 𝕜) →ₗ[𝕜] C(G, 𝕜)) =
      1 + ∑ j, (degenerateKernelFunctional μ hb j).smulRight (a j) := by
  ext u : 1
  simp [degenerateKernelOperator, degenerateKernelFunctional]

/-- The range of the integral operator of the degenerate kernel `∑ⱼ aⱼ(x) bⱼ(y)` lies in the span
of the `aⱼ`. -/
theorem range_degenerateKernelOperator_le :
    LinearMap.range (degenerateKernelOperator μ a hb : C(G, 𝕜) →ₗ[𝕜] C(G, 𝕜)) ≤
      Submodule.span 𝕜 (Set.range a) := by
  rw [toLinearMap_degenerateKernelOperator]
  exact range_sum_smulRight_le _ a

/-- The integral operator of a degenerate kernel has finite rank. -/
theorem hasFiniteRange_degenerateKernelOperator :
    LinearMap.HasFiniteRange (degenerateKernelOperator μ a hb : C(G, 𝕜) →ₗ[𝕜] C(G, 𝕜)) := by
  rw [toLinearMap_degenerateKernelOperator]
  exact hasFiniteRange_sum_smulRight _ a

variable [DecidableEq ι]

/-- **Reduction of a degenerate-kernel equation to a linear system.** Let
`K u = ∑ⱼ (∫ bⱼ u dμ) aⱼ`. A continuous `u` solves `u + K u = h` with coefficients
`cᵢ = ∫ bᵢ u dμ` exactly when `c` solves the linear system `cᵢ + ∑ⱼ (∫ bᵢ aⱼ dμ) cⱼ = ∫ bᵢ h dμ`
and `u = h - ∑ⱼ cⱼ aⱼ`. -/
theorem one_add_degenerateKernelOperator_apply_eq_and_iff {u h : C(G, 𝕜)} {c : ι → 𝕜} :
    ((1 + degenerateKernelOperator μ a hb) u = h ∧ (fun i ↦ ∫ y, b i y * u y ∂μ) = c) ↔
      (1 + Matrix.of fun i j ↦ ∫ y, b i y * a j y ∂μ) *ᵥ c = (fun i ↦ ∫ y, b i y * h y ∂μ) ∧
        u = h - ∑ j, c j • a j := by
  have H := one_add_sum_smulRight_apply_eq_and_iff (degenerateKernelFunctional μ hb) a
    (u := u) (h := h) (c := c)
  rw [← toLinearMap_one_add_degenerateKernelOperator, of_degenerateKernelFunctional] at H
  simpa [degenerateKernelFunctional_apply] using H

/-- **Solvability of a degenerate-kernel equation.** `u + K u = h`, with
`K u = ∑ⱼ (∫ bⱼ u dμ) aⱼ`, has a continuous solution exactly when the linear system
`cᵢ + ∑ⱼ (∫ bᵢ aⱼ dμ) cⱼ = ∫ bᵢ h dμ` has a solution. -/
theorem mem_range_one_add_degenerateKernelOperator_iff {h : C(G, 𝕜)} :
    h ∈ LinearMap.range
        ((1 + degenerateKernelOperator μ a hb : C(G, 𝕜) →L[𝕜] C(G, 𝕜)) : C(G, 𝕜) →ₗ[𝕜] C(G, 𝕜)) ↔
      ∃ c, (1 + Matrix.of fun i j ↦ ∫ y, b i y * a j y ∂μ) *ᵥ c =
        fun i ↦ ∫ y, b i y * h y ∂μ := by
  have H := mem_range_one_add_sum_smulRight_iff (degenerateKernelFunctional μ hb) a (h := h)
  rw [of_degenerateKernelFunctional] at H
  rw [toLinearMap_one_add_degenerateKernelOperator]
  simpa [degenerateKernelFunctional_apply] using H

/-- The homogeneous equation `u + ∑ⱼ (∫ bⱼ u dμ) aⱼ = 0` has as many linearly independent
continuous solutions as the homogeneous system `cᵢ + ∑ⱼ (∫ bᵢ aⱼ dμ) cⱼ = 0`. -/
theorem finrank_ker_one_add_degenerateKernelOperator :
    finrank 𝕜 (LinearMap.ker
        ((1 + degenerateKernelOperator μ a hb : C(G, 𝕜) →L[𝕜] C(G, 𝕜)) : C(G, 𝕜) →ₗ[𝕜] C(G, 𝕜))) =
      finrank 𝕜 (LinearMap.ker (1 + Matrix.of fun i j ↦ ∫ y, b i y * a j y ∂μ).mulVecLin) := by
  rw [toLinearMap_one_add_degenerateKernelOperator, ← of_degenerateKernelFunctional]
  exact finrank_ker_one_add_sum_smulRight (degenerateKernelFunctional μ hb) a

/-- **Fredholm's criterion for degenerate kernels.** `u ↦ u + ∑ⱼ (∫ bⱼ u dμ) aⱼ` is bijective on
`C(G, 𝕜)` exactly when the matrix `1 + G`, `Gᵢⱼ = ∫ bᵢ aⱼ dμ`, has nonzero determinant. -/
theorem bijective_one_add_degenerateKernelOperator_iff :
    Function.Bijective (1 + degenerateKernelOperator μ a hb : C(G, 𝕜) →L[𝕜] C(G, 𝕜)) ↔
      (1 + Matrix.of fun i j ↦ ∫ y, b i y * a j y ∂μ).det ≠ 0 := by
  have H := bijective_one_add_sum_smulRight_iff (degenerateKernelFunctional μ hb) a
  rw [← toLinearMap_one_add_degenerateKernelOperator, ContinuousLinearMap.coe_coe,
    of_degenerateKernelFunctional] at H
  exact H

omit [DecidableEq ι]

/-- `u ↦ u + ∑ⱼ (∫ bⱼ u dμ) aⱼ` is a Fredholm operator on `C(G, 𝕜)`, as a finite-rank
perturbation of the identity. -/
theorem isFredholm_one_add_degenerateKernelOperator :
    (1 + degenerateKernelOperator μ a hb : C(G, 𝕜) →L[𝕜] C(G, 𝕜)).IsFredholm :=
  ContinuousLinearMap.IsFredholm.id.add_hasFiniteRange
    (hasFiniteRange_degenerateKernelOperator μ a hb)

/-- `u ↦ u + ∑ⱼ (∫ bⱼ u dμ) aⱼ` has Fredholm index zero: the homogeneous equation and the
compatibility conditions are equal in number. -/
@[simp]
theorem index_one_add_degenerateKernelOperator :
    (1 + degenerateKernelOperator μ a hb : C(G, 𝕜) →L[𝕜] C(G, 𝕜)).index = 0 := by
  rw [ContinuousLinearMap.one_def, ContinuousLinearMap.index_add_of_hasFiniteRange
    ContinuousLinearMap.IsFredholm.id (hasFiniteRange_degenerateKernelOperator μ a hb),
    ContinuousLinearMap.index_id]

end Integrable

/-! ### Continuous degenerate kernels -/

variable (μ : Measure G) [IsFiniteMeasure μ] (a b : ι → C(G, 𝕜))

/-- **Compatibility conditions for a continuous degenerate kernel.** For continuous `aⱼ` and
`bⱼ`, the equation `u + ∑ⱼ (∫ bⱼ u dμ) aⱼ = h` has a continuous solution exactly when
`∫ h ψ dμ = 0` for every continuous solution `ψ` of the transposed homogeneous equation
`ψ + ∑ⱼ (∫ aⱼ ψ dμ) bⱼ = 0`. No support condition on the finite measure `μ` is needed. -/
theorem mem_range_one_add_degenerateKernelOperator_iff_forall_integral_mul_eq_zero
    {h : C(G, 𝕜)} :
    h ∈ LinearMap.range ((1 + degenerateKernelOperator μ a fun j ↦ (b j).integrable μ :
        C(G, 𝕜) →L[𝕜] C(G, 𝕜)) : C(G, 𝕜) →ₗ[𝕜] C(G, 𝕜)) ↔
      ∀ ψ : C(G, 𝕜), ψ + ∑ j, (∫ y, a j y * ψ y ∂μ) • b j = 0 → ∫ x, h x * ψ x ∂μ = 0 := by
  -- Apply Fredholm's alternative to the continuous kernel `-∑ⱼ aⱼ(x) bⱼ(y)`, whose operator is
  -- `-K`, and whose transpose has operator `-K'` for `K' ψ = ∑ⱼ (∫ aⱼ ψ dμ) bⱼ`.
  let k : C(G × G, 𝕜) := -∑ j, (a j).comp ContinuousMap.fst * (b j).comp ContinuousMap.snd
  have hA : IsKernelOperator μ (fun x y ↦ k (x, y))
      (-degenerateKernelOperator μ a fun j ↦ (b j).integrable μ) :=
    isKernelOperator_iff.2 fun u x ↦ by
      rw [_root_.neg_apply, _root_.neg_apply,
        isKernelOperator_iff.1 (isKernelOperator_degenerateKernelOperator μ a _) u x,
        ← integral_neg]
      simp [k]
  have hB : IsKernelOperator μ (fun x y ↦ k (y, x))
      (-degenerateKernelOperator μ b fun j ↦ (a j).integrable μ) :=
    isKernelOperator_iff.2 fun u x ↦ by
      rw [_root_.neg_apply, _root_.neg_apply,
        isKernelOperator_iff.1 (isKernelOperator_degenerateKernelOperator μ b _) u x,
        ← integral_neg]
      simp [k, mul_comm]
  have H := (fredholm_alternative_continuousKernel μ k hA hB).2.2.2.2 h
  simp only [_root_.neg_apply, sub_neg_eq_add, degenerateKernelOperator_apply, neg_eq_iff_eq_neg,
    eq_neg_iff_add_eq_zero] at H
  simpa [LinearMap.mem_range, add_comm] using H

end MeasureTheory.Measure
