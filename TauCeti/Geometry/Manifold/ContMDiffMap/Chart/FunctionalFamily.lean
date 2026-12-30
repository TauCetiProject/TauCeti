/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.WithSeminorms
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.LineDeriv.MeanValue
import TauCeti.Geometry.Manifold.Boundary.Basic
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ManifoldFamily
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic

/-!
# Continuous linear functionals of a smooth family of functions

Let `F` be a real Banach space, and let `f p`, for `p` in a finite-dimensional manifold `P` without
boundary, be a family of smooth functions `M → F` on a manifold `M` which is jointly smooth in `p`
and the point of `M`. For a linear map `T` on `C^∞(M, F)` which is continuous for the weak Whitney
topology, such as a compactly supported distribution, the function `p ↦ T (f p)` is smooth
(`ContMDiff.contMDiff_continuousLinearMap_apply`). When `P` is a normed space, of any dimension, its derivatives are obtained by applying `T` to the derivatives of the family
(`ContMDiff.hasLineDerivAt_continuousLinearMap_apply`).

This is what makes the convolution `x ↦ T (y ↦ f (x * y))` of a smooth function on a Lie group with
a compactly supported distribution smooth.

The proof writes the difference quotient of the family at `v` in the direction `w` as the average of
the derivative along the segment from `v` to `v + t • w`. This is jointly smooth in `t` and the
point of `M`, including at `t = 0`, so the difference quotients converge in the weak Whitney
topology.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Theorem 2.1.3.
-/

public section

open Function MeasureTheory Set
open scoped ContDiff Manifold Topology TauCeti.ManifoldWeakWhitney

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']

namespace ContMDiff

section NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → C^∞⟮I, M; 𝓘(ℝ, F), F⟯}

/-- The derivative of a jointly smooth family of functions, in a direction of the parameter space,
is jointly smooth. -/
private theorem deriv_family
    (hf : ContMDiff (𝓘(ℝ, V).prod I) 𝓘(ℝ, F) ∞ fun z : V × M ↦ f z.1 z.2) (w : V) :
    ContMDiff (𝓘(ℝ, V).prod I) 𝓘(ℝ, F) ∞
      fun z : V × M ↦ deriv (fun s : ℝ ↦ f (z.1 + s • w) z.2) 0 := by
  intro z
  have h : ContMDiff ((𝓘(ℝ, V).prod I).prod 𝓘(ℝ)) 𝓘(ℝ, F) ∞
      (uncurry fun (z : V × M) (s : ℝ) ↦ f (z.1 + s • w) z.2) := by
    have hadd : ContDiff ℝ ∞ fun q : V × ℝ ↦ q.1 + q.2 • w := by fun_prop
    exact hf.comp ((hadd.contMDiff.comp
      (contMDiff_fst.fst.prodMk_space contMDiff_snd)).prodMk contMDiff_fst.snd)
  have h' :=
    TauCeti.Manifold.contMDiffAt_mvfderiv_of_contMDiffAt_uncurry (m := ∞) (h (z, 0)) (by simp)
  refine (h'.clm_apply (contMDiffAt_const (c := (1 : ℝ)))).congr_of_eventuallyEq
    (.of_forall fun z ↦ ?_)
  -- The tangent space of `ℝ` at `0` is `ℝ` by definition.
  exact (DFunLike.congr_fun mvfderiv_eq_fderiv (1 : ℝ)).symm

omit [IsManifold I ∞ M] in
/-- The members of a jointly smooth family are differentiable along lines in the parameter space. -/
private theorem hasDerivAt_family
    (hf : ContMDiff (𝓘(ℝ, V).prod I) 𝓘(ℝ, F) ∞ fun z : V × M ↦ f z.1 z.2) (v w : V) (x : M)
    (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (v + s • w) x) (deriv (fun r : ℝ ↦ f (v + s • w + r • w) x) 0) s := by
  have hx : ContDiff ℝ ∞ fun u : V ↦ f u x :=
    (hf.comp (contMDiff_id.prodMk contMDiff_const)).contDiff
  have hd : Differentiable ℝ fun s : ℝ ↦ f (v + s • w) x :=
    (hx.comp (by fun_prop : ContDiff ℝ ∞ fun s : ℝ ↦ v + s • w)).differentiable (by simp)
  have h := deriv_comp_const_add (fun r : ℝ ↦ f (v + r • w) x) s 0
  simp only [add_zero, add_smul, ← add_assoc] at h
  exact h ▸ (hd s).hasDerivAt

variable [CompleteSpace F]

/-- **Differentiation of a continuous linear functional of a smooth family.** Let `f u`, for `u` in
a normed space, be a jointly smooth family of functions on a manifold, and let the smooth function
`f'` be the derivative of the family at the point `v` in the direction `w`. For a continuous linear
map `T` on the smooth functions, `T f'` is the derivative of `u ↦ T (f u)` at `v` in the direction
`w`. -/
theorem hasLineDerivAt_continuousLinearMap_apply
    (T : C^∞⟮I, M; 𝓘(ℝ, F), F⟯ →L[ℝ] F')
    (hf : ContMDiff (𝓘(ℝ, V).prod I) 𝓘(ℝ, F) ∞ fun z : V × M ↦ f z.1 z.2) {v w : V}
    {f' : C^∞⟮I, M; 𝓘(ℝ, F), F⟯} (hf' : ∀ x, HasLineDerivAt ℝ (fun u ↦ f u x) (f' x) v w) :
    HasLineDerivAt ℝ (fun u ↦ T (f u)) (T f') v w := by
  -- The average `q t` of the derivative of the family along the segment from `v` to `v + t • w`.
  have hq : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, F) ∞ fun z : ℝ × M ↦
      ∫ s in Icc (0 : ℝ) 1, deriv (fun r : ℝ ↦ f (v + (s * z.1) • w + r • w) z.2) 0 := fun z ↦ by
    refine isCompact_Icc.contMDiffAt_parametric_setIntegral (J := 𝓘(ℝ))
      isCompact_Icc.measure_lt_top.ne fun s _ ↦ ?_
    have hadd : ContDiff ℝ ∞ fun q : ℝ × ℝ ↦ v + (q.2 * q.1) • w := by fun_prop
    exact ((hf.deriv_family w).comp ((hadd.contMDiff.comp
      (contMDiff_fst.fst.prodMk_space contMDiff_snd)).prodMk contMDiff_fst.snd)) (z, s)
  let q : ℝ → C^∞⟮I, M; 𝓘(ℝ, F), F⟯ := fun t ↦
    ⟨fun x ↦ ∫ s in Icc (0 : ℝ) 1, deriv (fun r : ℝ ↦ f (v + (s * t) • w + r • w) x) 0,
      hq.comp (contMDiff_const.prodMk contMDiff_id)⟩
  have hqc : Continuous q := ContMDiff.continuous_manifoldWeakWhitney hq
  have hq₀ : q 0 = f' := ContMDiffMap.ext fun x ↦ by
    simpa [q] using (hf' x).deriv
  have hfq (t : ℝ) : f (v + t • w) = f v + t • q t := ContMDiffMap.ext fun x ↦ by
    have h₁ (s : ℝ) : HasDerivAt (fun s : ℝ ↦ f (v + (s * t) • w) x)
        (t • deriv (fun r : ℝ ↦ f (v + (s * t) • w + r • w) x) 0) s := by
      simpa [comp_def] using
        (hf.hasDerivAt_family v w x (s * t)).scomp s ((hasDerivAt_id s).mul_const t)
    have hc : Continuous fun s : ℝ ↦ deriv (fun r : ℝ ↦ f (v + (s * t) • w + r • w) x) 0 :=
      (hf.deriv_family w).continuous.comp (by fun_prop : Continuous fun s : ℝ ↦
        (v + (s * t) • w, x))
    have h₂ := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ h₁ s)
      ((hc.const_smul t).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_smul, intervalIntegral.integral_of_le zero_le_one,
      ← integral_Icc_eq_integral_Ioc] at h₂
    simp only [one_mul, zero_mul, zero_smul, add_zero] at h₂
    rw [ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.coe_smul, Pi.smul_apply,
      ContMDiffMap.coeFn_mk, h₂, add_sub_cancel]
  -- Hence `T (f (v + t • w)) = T (f v) + t • T (q t)`, and `T (q t)` is continuous in `t`.
  have hslope : HasDerivAt (fun t : ℝ ↦ T (f v) + t • T (q t)) (T f') 0 := by
    rw [hasDerivAt_iff_tendsto_slope, ← hq₀]
    refine (((T.continuous.comp hqc).tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [slope, inv_smul_smul₀ (show t ≠ 0 from ht)]
  exact hslope.congr_of_eventuallyEq (.of_forall fun t ↦ by simp [hfq t])

variable [FiniteDimensional ℝ V]

private theorem contDiff_continuousLinearMap_apply_nat (T : C^∞⟮I, M; 𝓘(ℝ, F), F⟯ →L[ℝ] F')
    (n : ℕ) : ∀ {f : V → C^∞⟮I, M; 𝓘(ℝ, F), F⟯},
      (ContMDiff (𝓘(ℝ, V).prod I) 𝓘(ℝ, F) ∞ fun z : V × M ↦ f z.1 z.2) →
        ContDiff ℝ n fun v ↦ T (f v) := by
  induction n with
  | zero =>
    exact fun hf ↦ contDiff_zero.2 (T.continuous.comp hf.continuous_manifoldWeakWhitney)
  | succ n ih =>
    intro f hf
    let d (w v : V) : C^∞⟮I, M; 𝓘(ℝ, F), F⟯ :=
      ⟨fun x ↦ deriv (fun s : ℝ ↦ f (v + s • w) x) 0,
        (hf.deriv_family w).comp (contMDiff_const.prodMk contMDiff_id)⟩
    have hline (v w : V) (x : M) : HasLineDerivAt ℝ (fun u ↦ f u x) (d w v x) v w := by
      simpa [d, HasLineDerivAt] using hf.hasDerivAt_family v w x 0
    have hx (x : M) : Differentiable ℝ fun u : V ↦ f u x :=
      (hf.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp)
    have hd (v w : V) (x : M) : d w v x = fderiv ℝ (fun u ↦ f u x) v w :=
      (hline v w x).unique ((hx x v).hasFDerivAt.hasLineDerivAt w)
    -- The candidate derivative of `v ↦ T (f v)`, continuous in `v` by the case `n = 0`.
    let D (v : V) : V →L[ℝ] F' := LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ T (d w v)
        map_add' := fun w w' ↦ by
          rw [← map_add]
          exact congrArg T (ContMDiffMap.ext fun x ↦ by simp [hd])
        map_smul' := fun c w ↦ by
          rw [RingHom.id_apply, ← map_smul]
          exact congrArg T (ContMDiffMap.ext fun x ↦ by simp [hd]) }
    have hD (v w : V) : D v w = T (d w v) := rfl
    have hDc : Continuous D := continuous_clm_apply.2 fun w ↦
      T.continuous.comp (hf.deriv_family w).continuous_manifoldWeakWhitney
    have hderiv (v : V) : HasFDerivAt (fun v ↦ T (f v)) (D v) v :=
      (TauCeti.hasStrictFDerivAt_of_hasLineDerivAt_of_continuousAt (𝕜 := ℝ) (f' := D)
        (.of_forall fun u w ↦ hf.hasLineDerivAt_continuousLinearMap_apply T (hline u w))
        hDc.continuousAt).hasFDerivAt
    rw [Nat.cast_add_one, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun v ↦ (hderiv v).differentiableAt, by simp, fun w ↦ ?_⟩
    simp only [(hderiv _).fderiv, hD]
    exact ih (hf.deriv_family w)

end NormedSpace

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold J ∞ P]
  [BoundarylessManifold J P] [CompleteSpace F]

/-- **A continuous linear functional of a smooth family of functions is smooth in the parameter.**
Let `f p`, for `p` in a finite-dimensional manifold without boundary, be a jointly smooth family of
functions on a manifold `M`. For a linear map `T` on the smooth functions on `M` which is continuous
for the weak Whitney topology, `p ↦ T (f p)` is smooth. -/
theorem contMDiff_continuousLinearMap_apply (T : C^∞⟮I, M; 𝓘(ℝ, F), F⟯ →L[ℝ] F')
    {f : P → C^∞⟮I, M; 𝓘(ℝ, F), F⟯}
    (hf : ContMDiff (J.prod I) 𝓘(ℝ, F) ∞ fun z : P × M ↦ f z.1 z.2) :
    ContMDiff J 𝓘(ℝ, F') ∞ fun p ↦ T (f p) := by
  intro p₀
  set φ := extChartAt J p₀
  -- A smooth map `c` of the model space into the chart target, equal to the identity near `φ p₀`.
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (TauCeti.ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint (I := J) (k := ∞)
      (by simp) p₀ (mem_extChartAt_source p₀) BoundarylessManifold.isInteriorPoint)
  obtain ⟨c, hc, hcball, hcid, -⟩ :=
    TauCeti.exists_contDiff_cutoff_self (φ p₀) (half_pos hε) (half_lt_self hε)
  have hψ : ContMDiff 𝓘(ℝ, E') J ∞ (φ.symm ∘ c) :=
    (contMDiffOn_extChartAt_symm p₀).comp_contMDiff hc.contMDiff fun y ↦ hball (hcball y)
  have hT : ContDiff ℝ ∞ fun y ↦ T (f (φ.symm (c y))) := contDiff_infty.2 fun n ↦
    contDiff_continuousLinearMap_apply_nat T n (f := fun y ↦ f (φ.symm (c y)))
      (hf.comp ((hψ.comp contMDiff_fst).prodMk contMDiff_snd))
  refine (hT.contMDiff.contMDiffAt.comp p₀ contMDiffAt_extChartAt).congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := J) p₀, (continuousAt_extChartAt p₀)
    (Metric.closedBall_mem_nhds (φ p₀) (half_pos hε))] with p hp hpc
  rw [comp_apply, hcid _ hpc, φ.left_inv hp]

end ContMDiff
