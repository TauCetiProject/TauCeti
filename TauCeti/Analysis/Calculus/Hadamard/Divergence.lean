/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.InnerProductSpace.Dual
public import TauCeti.Analysis.Calculus.Hadamard.Basic
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.InnerProductSpace.Positive.Trace
import TauCeti.Topology.Algebra.Module.Trace

/-!
# The divergence of an averaged gradient

Let `H : E → ℝ` be convex and of class `C²` on a finite-dimensional real inner product space, and
let `P Q : E → E` be `C¹` near `x`. The vector field
`b y = ∫₀¹ ∇H(Q y + r (P y - Q y)) dr`, the Riesz representative of the Hadamard factor
`hadamardFactor H (Q y) (P y)`, is the drift of the transport equation satisfied by the difference
of two solutions of `∂ₜu + H(∇ₓu) = 0` with spatial gradients `P` and `Q`. Its divergence at `x`
averages `tr (D²H(z) ∘ ((1 - r) DQ(x) + r DP(x)))` over the segment from `Q x` to `P x`. Since
`D²H(z)` is a positive operator, a one-sided bound `⟪v, DP(x) v⟫, ⟪v, DQ(x) v⟫ ≤ c ‖v‖²` with
`c ≥ 0` and a bound `ΔH ≤ M` on that segment give `div b(x) ≤ c M`
(`ConvexOn.trace_fderiv_toDual_symm_hadamardFactor_le`). No lower bound on `DP` or `DQ` is
needed, which is what lets semiconcavity alone bound the divergence of the drift.

## Main statements

* `ConvexOn.trace_fderiv_toDual_symm_hadamardFactor_le`: the one-sided divergence bound.

## Provenance

Adapted from `PDE.Analysis.trace_comp_le_mul_trace`, `trace_fderiv_gradient_comp_le`
(`PDE/Analysis/Calculus/HessianTrace.lean`), `trace_fderiv_intervalIntegral_le` and
`trace_fderiv_averaged_gradient_le` (`PDE/Analysis/Calculus/AveragedDivergence.lean`) of PDEAtlas
(https://github.com/lean-dojo/PDEAtlas), commit `3109340`, Apache-2.0. Here the drift is the Riesz
representative of Tau Ceti's `hadamardFactor`, `P` and `Q` need only be `C¹` near `x`, the
bound on the Hessian of `H` is a bound on its Laplacian along the segment, positivity of the
Hessian is `ConvexOn.isPositive_of_hasFDerivAt_gradient`, and the trace inequality is
`LinearMap.IsPositive.re_trace_comp_le_mul_re_trace`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010, §3.3.3(b), proof of Theorem 7, step 3, (44)–(46).
-/

public section

noncomputable section

open Set InnerProductSpace Laplacian ContinuousLinearMap
open scoped Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For a convex `C²` function `H`, `D²H(z) ∘ A` has trace at most `c ΔH(z)` when
`⟪v, A v⟫ ≤ c ‖v‖²` for every `v`. -/
private theorem trace_fderiv_gradient_comp_le {H : E → ℝ} (hconv : ConvexOn ℝ univ H)
    (hH : ContDiff ℝ 2 H) (z : E) {A : E →L[ℝ] E} {c : ℝ}
    (hA : ∀ v, ⟪v, A v⟫_ℝ ≤ c * ‖v‖ ^ 2) :
    LinearMap.trace ℝ E ((fderiv ℝ (∇ H) z ∘L A : E →L[ℝ] E) : E →ₗ[ℝ] E) ≤ c * Δ H z := by
  have hpos := hconv.isPositive_of_hasFDerivAt_gradient Filter.univ_mem
    (Filter.Eventually.of_forall (hH.differentiable (by norm_num)))
    ((hH.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero z).hasFDerivAt
  simpa [TauCeti.laplacian_eq_trace_fderiv_gradient] using
    hpos.re_trace_comp_le_mul_re_trace (B := (A : E →ₗ[ℝ] E)) (c := c) (by simpa using hA)

/-- **The one-sided divergence bound for an averaged gradient.** Let `H` be convex and `C²`, and
let `P Q : E → E` be `C¹` near `x` with `⟪v, DP(x) v⟫ ≤ c ‖v‖²` and `⟪v, DQ(x) v⟫ ≤ c ‖v‖²` for
every `v`, where `c ≥ 0`. If `ΔH ≤ M` on the segment from `Q x` to `P x`, then the vector field
`y ↦ ∫₀¹ ∇H(Q y + r (P y - Q y)) dr`, the Riesz representative of `hadamardFactor H (Q y) (P y)`,
has divergence at most `c M` at `x`. -/
theorem ConvexOn.trace_fderiv_toDual_symm_hadamardFactor_le {H : E → ℝ}
    (hconv : ConvexOn ℝ univ H) (hH : ContDiff ℝ 2 H) {P Q : E → E} {x : E}
    (hP : ContDiffAt ℝ 1 P x) (hQ : ContDiffAt ℝ 1 Q x) {c M : ℝ} (hc : 0 ≤ c)
    (hPc : ∀ v, ⟪v, fderiv ℝ P x v⟫_ℝ ≤ c * ‖v‖ ^ 2)
    (hQc : ∀ v, ⟪v, fderiv ℝ Q x v⟫_ℝ ≤ c * ‖v‖ ^ 2)
    (hM : ∀ z ∈ segment ℝ (Q x) (P x), Δ H z ≤ M) :
    LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ (toDual ℝ E).symm (hadamardFactor H (Q y) (P y))) x :
      E →ₗ[ℝ] E) ≤ c * M := by
  set R : StrongDual ℝ E →L[ℝ] E :=
    (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hd : ContDiff ℝ 1 (fderiv ℝ H) := hH.fderiv_right (m := 1) (by norm_num)
  have hg : ContDiff ℝ 1 (∇ H) := hH.gradient_right (m := 1) (by norm_num)
  -- The field is the average of `∇ H` along the segment from `Q y` to `P y`.
  have hb : (fun y ↦ (toDual ℝ E).symm (hadamardFactor H (Q y) (P y))) =
      fun y ↦ ∫ t in (0 : ℝ)..1, ∇ H ((1 - t) • Q y + t • P y) := by
    funext y
    rw [TauCeti.hadamardFactor_eq_intervalIntegral_lineMap]
    simp only [AffineMap.lineMap_apply_module]
    exact (R.intervalIntegral_comp_comm ((hd.continuous.comp (by fun_prop)).intervalIntegrable
      0 1)).symm
  -- Differentiate under the integral sign, on a neighbourhood where `P` and `Q` are `C¹`.
  obtain ⟨u, hu, hPu⟩ := hP.contDiffOn (m := 1) le_rfl (by simp)
  obtain ⟨u', hu', hQu⟩ := hQ.contDiffOn (m := 1) le_rfl (by simp)
  have hPu' : ContDiffOn ℝ 1 (fun p : E × ℝ ↦ P p.1) ((u ∩ u') ×ˢ uIcc 0 1) :=
    (hPu.mono inter_subset_left).comp contDiff_fst.contDiffOn fun p hp ↦ hp.1
  have hQu' : ContDiffOn ℝ 1 (fun p : E × ℝ ↦ Q p.1) ((u ∩ u') ×ˢ uIcc 0 1) :=
    (hQu.mono inter_subset_right).comp contDiff_fst.contDiffOn fun p hp ↦ hp.1
  have hder := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume)
    (f := fun y t ↦ ∇ H ((1 - t) • Q y + t • P y)) (x₀ := x) (Filter.inter_mem hu hu')
    (hg.comp_contDiffOn (((contDiffOn_const.sub contDiffOn_snd).smul hQu').add
      (contDiffOn_snd.smul hPu')))
  set A : ℝ → E →L[ℝ] E := fun t ↦ fderiv ℝ (∇ H) ((1 - t) • Q x + t • P x) ∘L
    ((1 - t) • fderiv ℝ Q x + t • fderiv ℝ P x)
  have hA (t : ℝ) : fderiv ℝ (fun y ↦ ∇ H ((1 - t) • Q y + t • P y)) x = A t :=
    ((hg.differentiable one_ne_zero _).hasFDerivAt.comp x
      (((hQ.differentiableAt one_ne_zero).hasFDerivAt.const_smul (1 - t)).add
        ((hP.differentiableAt one_ne_zero).hasFDerivAt.const_smul t))).fderiv
  have hAc : Continuous A := by
    have := hH.continuous_fderiv_gradient (by norm_num)
    fun_prop
  have htr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : TauCeti.traceCLM ℝ E (A t) ≤ c * M := by
    have hseg : (1 - t) • Q x + t • P x ∈ segment ℝ (Q x) (P x) :=
      ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, rfl⟩
    have hq (v : E) :
        ⟪v, ((1 - t) • fderiv ℝ Q x + t • fderiv ℝ P x) v⟫_ℝ ≤ c * ‖v‖ ^ 2 := by
      simp only [add_apply, smul_apply, inner_add_right, real_inner_smul_right]
      nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 (hQc v)),
        mul_nonneg ht.1 (sub_nonneg.2 (hPc v))]
    rw [TauCeti.traceCLM_apply]
    exact (trace_fderiv_gradient_comp_le hconv hH _ hq).trans
      (mul_le_mul_of_nonneg_left (hM _ hseg) hc)
  rw [hb, hder.fderiv, intervalIntegral.integral_congr fun t _ ↦ hA t, ← TauCeti.traceCLM_apply,
    ← (TauCeti.traceCLM ℝ E).intervalIntegral_comp_comm (hAc.intervalIntegrable 0 1)]
  calc ∫ t in (0 : ℝ)..1, TauCeti.traceCLM ℝ E (A t) ≤ ∫ _ in (0 : ℝ)..1, c * M :=
        intervalIntegral.integral_mono_on zero_le_one
          (((TauCeti.traceCLM ℝ E).continuous.comp hAc).intervalIntegrable 0 1)
          intervalIntegrable_const htr
    _ = c * M := by simp
