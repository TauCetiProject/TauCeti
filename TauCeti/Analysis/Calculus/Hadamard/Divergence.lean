/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.Calculus.Hadamard.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Topology.Algebra.Module.Trace

/-!
# The divergence of an averaged gradient

Let `H : E → ℝ` be of class `C²` on a finite-dimensional real inner product space and convex on a
set whose interior contains the segment from `Q x` to `P x`, and let `P Q : E → E` be
differentiable at `x`. The vector field `b y = ∫₀¹ ∇H(Q y + r (P y - Q y)) dr`, the Riesz
representative of the Hadamard factor `hadamardFactor H (Q y) (P y)`, is the drift of the
transport equation satisfied by the difference of two solutions of `∂ₜu + H(∇ₓu) = 0` with
spatial gradients `P` and `Q`. Its divergence at `x` averages
`tr (D²H(z) ∘ ((1 - r) DQ(x) + r DP(x)))` over the segment from `Q x` to `P x`: the derivative of
the field at `x` depends only on the first-order jets of `P` and `Q` at `x`, so they may be
replaced by their affine approximations and the field differentiated under the integral sign.
Since `D²H(z)` is a positive operator (`ConvexOn.trace_fderiv_gradient_comp_le`), a one-sided
bound `⟪v, DP(x) v⟫, ⟪v, DQ(x) v⟫ ≤ c ‖v‖²` with `c ≥ 0` and a bound `ΔH ≤ M` on that segment give
`div b(x) ≤ c M` (`ConvexOn.trace_fderiv_toDual_symm_hadamardFactor_le`). No lower bound on `DP`
or `DQ` is needed, which is what lets semiconcavity alone bound the divergence of the drift.

## Main statements

* `TauCeti.toDual_symm_hadamardFactor_eq_intervalIntegral`: the Riesz representative of the
  Hadamard factor is the average of the gradient along the segment.
* `ConvexOn.trace_fderiv_toDual_symm_hadamardFactor_le`: the one-sided divergence bound.

## Provenance

Adapted from `PDE.Analysis.trace_comp_le_mul_trace`, `trace_fderiv_gradient_comp_le`
(`PDE/Analysis/Calculus/HessianTrace.lean`), `trace_fderiv_intervalIntegral_le` and
`trace_fderiv_averaged_gradient_le` (`PDE/Analysis/Calculus/AveragedDivergence.lean`) of PDEAtlas
(https://github.com/lean-dojo/PDEAtlas), commit `3109340`, Apache-2.0. Here the drift is the Riesz
representative of Tau Ceti's `hadamardFactor`, `P` and `Q` need only be differentiable at `x`,
`H` need only be convex near the segment, the bound on the Hessian of `H` is a bound on its
Laplacian along the segment, and the Hessian trace bound is
`ConvexOn.trace_fderiv_gradient_comp_le`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010, §3.3.3(b), proof of Theorem 7, step 3, (44)–(46).
-/

public section

noncomputable section

open Set InnerProductSpace Laplacian ContinuousLinearMap
open scoped Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The Hadamard factor as an averaged gradient.** The Riesz representative of
`hadamardFactor H a b` is the average `∫₀¹ ∇H((1 - t) a + t b) dt` of the gradient of `H` along the
segment from `a` to `b`. -/
theorem TauCeti.toDual_symm_hadamardFactor_eq_intervalIntegral (H : E → ℝ) (a b : E) :
    (toDual ℝ E).symm (hadamardFactor H a b) = ∫ t in (0 : ℝ)..1, ∇ H ((1 - t) • a + t • b) := by
  rw [TauCeti.hadamardFactor_eq_intervalIntegral_lineMap,
    TauCeti.gradient_eq_toDual_symm_comp_fderiv]
  simp only [Function.comp_apply, AffineMap.lineMap_apply_module,
    ← LinearIsometryEquiv.coe_toLinearIsometry]
  exact ((toDual ℝ E).symm.toLinearIsometry.intervalIntegral_comp_comm _).symm

/-- The divergence bound of `ConvexOn.trace_fderiv_toDual_symm_hadamardFactor_le` when `P` and
`Q` are `C¹` near `x`, where the field can be differentiated under the integral sign. -/
private theorem trace_fderiv_toDual_symm_hadamardFactor_le_of_contDiffAt {H : E → ℝ} {s : Set E}
    (hconv : ConvexOn ℝ s H) (hH : ContDiff ℝ 2 H) {P Q : E → E} {x : E}
    (hP : ContDiffAt ℝ 1 P x) (hQ : ContDiffAt ℝ 1 Q x)
    (hs : segment ℝ (Q x) (P x) ⊆ interior s) {c M : ℝ} (hc : 0 ≤ c)
    (hPc : ∀ v, ⟪v, fderiv ℝ P x v⟫_ℝ ≤ c * ‖v‖ ^ 2)
    (hQc : ∀ v, ⟪v, fderiv ℝ Q x v⟫_ℝ ≤ c * ‖v‖ ^ 2)
    (hM : ∀ z ∈ segment ℝ (Q x) (P x), Δ H z ≤ M) :
    LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ (toDual ℝ E).symm (hadamardFactor H (Q y) (P y))) x :
      E →ₗ[ℝ] E) ≤ c * M := by
  have hg : ContDiff ℝ 1 (∇ H) := hH.gradient_right (m := 1) (by norm_num)
  -- The field is the average of `∇ H` along the segment from `Q y` to `P y`.
  have hb : (fun y ↦ (toDual ℝ E).symm (hadamardFactor H (Q y) (P y))) =
      fun y ↦ ∫ t in (0 : ℝ)..1, ∇ H ((1 - t) • Q y + t • P y) :=
    funext fun y ↦ TauCeti.toDual_symm_hadamardFactor_eq_intervalIntegral H (Q y) (P y)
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
    exact (hconv.trace_fderiv_gradient_comp_le (mem_interior_iff_mem_nhds.1 (hs hseg))
      (.of_forall (hH.differentiable (by norm_num))) (hg.differentiable one_ne_zero _) hq).trans
      (mul_le_mul_of_nonneg_left (hM _ hseg) hc)
  rw [hb, hder.fderiv, intervalIntegral.integral_congr fun t _ ↦ hA t, ← TauCeti.traceCLM_apply,
    ← (TauCeti.traceCLM ℝ E).intervalIntegral_comp_comm (hAc.intervalIntegrable 0 1)]
  calc ∫ t in (0 : ℝ)..1, TauCeti.traceCLM ℝ E (A t) ≤ ∫ _ in (0 : ℝ)..1, c * M :=
        intervalIntegral.integral_mono_on zero_le_one
          (((TauCeti.traceCLM ℝ E).continuous.comp hAc).intervalIntegrable 0 1)
          intervalIntegrable_const htr
    _ = c * M := by simp

/-- **The one-sided divergence bound for an averaged gradient.** Let `H` be `C²` and convex on a
set `s` whose interior contains the segment from `Q x` to `P x`, and let `P Q : E → E` be
differentiable at `x` with `⟪v, DP(x) v⟫ ≤ c ‖v‖²` and `⟪v, DQ(x) v⟫ ≤ c ‖v‖²` for every `v`,
where `c ≥ 0`. If `ΔH ≤ M` on that segment, then the vector field
`y ↦ ∫₀¹ ∇H(Q y + r (P y - Q y)) dr`, the Riesz representative of `hadamardFactor H (Q y) (P y)`,
has divergence at most `c M` at `x`. -/
theorem ConvexOn.trace_fderiv_toDual_symm_hadamardFactor_le {H : E → ℝ} {s : Set E}
    (hconv : ConvexOn ℝ s H) (hH : ContDiff ℝ 2 H) {P Q : E → E} {x : E}
    (hP : DifferentiableAt ℝ P x) (hQ : DifferentiableAt ℝ Q x)
    (hs : segment ℝ (Q x) (P x) ⊆ interior s) {c M : ℝ} (hc : 0 ≤ c)
    (hPc : ∀ v, ⟪v, fderiv ℝ P x v⟫_ℝ ≤ c * ‖v‖ ^ 2)
    (hQc : ∀ v, ⟪v, fderiv ℝ Q x v⟫_ℝ ≤ c * ‖v‖ ^ 2)
    (hM : ∀ z ∈ segment ℝ (Q x) (P x), Δ H z ≤ M) :
    LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ (toDual ℝ E).symm (hadamardFactor H (Q y) (P y))) x :
      E →ₗ[ℝ] E) ≤ c * M := by
  -- The field is `K (Q y, P y)` for a map `K` differentiable at `(Q x, P x)`, so its derivative
  -- at `x` only depends on the first-order jets of `P` and `Q` at `x`; replace them by their
  -- affine approximations `P'` and `Q'`, which are `C¹`.
  set K : E × E → E := fun p ↦ (toDual ℝ E).symm (hadamardFactor H p.1 p.2)
  have hK : DifferentiableAt ℝ K (Q x, P x) :=
    ((toDual ℝ E).symm.contDiff.comp (ContDiff.contDiff_hadamardFactor_uncurry_of_succ 1 H
      (by simpa [one_add_one_eq_two] using hH))).differentiable one_ne_zero _
  set P' : E → E := fun y ↦ P x + fderiv ℝ P x (y - x)
  set Q' : E → E := fun y ↦ Q x + fderiv ℝ Q x (y - x)
  have hP' : HasFDerivAt P' (fderiv ℝ P x) x := by
    simpa [P'] using ((fderiv ℝ P x).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)).const_add
      (P x)
  have hQ' : HasFDerivAt Q' (fderiv ℝ Q x) x := by
    simpa [Q'] using ((fderiv ℝ Q x).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)).const_add
      (Q x)
  have hP'x : P' x = P x := by simp [P']
  have hQ'x : Q' x = Q x := by simp [Q']
  have hjet : fderiv ℝ (fun y ↦ K (Q y, P y)) x = fderiv ℝ (fun y ↦ K (Q' y, P' y)) x := by
    have h₁ := hK.hasFDerivAt.comp x (hQ.hasFDerivAt.prodMk hP.hasFDerivAt)
    have h₂ := (show DifferentiableAt ℝ K (Q' x, P' x) by rwa [hQ'x, hP'x]).hasFDerivAt.comp x
      (hQ'.prodMk hP')
    rw [hQ'x, hP'x] at h₂
    exact h₁.fderiv.trans h₂.fderiv.symm
  have h := trace_fderiv_toDual_symm_hadamardFactor_le_of_contDiffAt hconv hH (P := P') (Q := Q')
    (x := x) (by fun_prop) (by fun_prop) (by rwa [hP'x, hQ'x]) hc (by rwa [hP'.fderiv])
    (by rwa [hQ'.fderiv]) (by rwa [hP'x, hQ'x])
  exact (congrArg (fun L : E →L[ℝ] E ↦ LinearMap.trace ℝ E L) hjet).trans_le h
