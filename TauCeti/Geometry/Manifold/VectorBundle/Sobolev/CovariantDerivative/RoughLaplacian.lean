/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.DifferentialOperator
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.InnerProduct.Integral

/-!
# The energy of the rough Laplacian on Sobolev sections

Let `M` be a compact Riemannian manifold of dimension `n` without boundary, `W → M` a vector bundle
with a smooth fibre metric and `∇` a smooth metric connection on `W`. The rough Laplacian `∇*∇`,
built with the Levi-Civita connection, is a differential operator of order two, so it maps
`H^(s + 2)(W)` to `H^s(W)`. For `n < 2 s` its energy form

`(u, v) ↦ ∫ ⟪u, ∇*∇ v⟫ dV`

on `H^(s + 2)(W)` is symmetric and positive semidefinite, by density of the smooth sections, where
these are `CovariantDerivative.IsMetricCompatible.integral_inner_roughLaplacian_left_eq_right` and
`CovariantDerivative.IsMetricCompatible.integral_inner_roughLaplacian_self_nonneg`. Since a null
vector of a positive semidefinite symmetric form lies in its kernel, `∇*∇ u = 0` as soon as
`∫ ⟪u, ∇*∇ u⟫ dV ≤ 0`.

## Main results

In the namespace `CovariantDerivative.IsMetricCompatible`:

* `sobolevIntegralL_sobolevInnerL_smoothRoughLaplacian_comm`: the energy form is symmetric.
* `sobolevIntegralL_sobolevInnerL_smoothRoughLaplacian_nonneg`: it is positive semidefinite.
* `smoothRoughLaplacian_eq_zero_of_sobolevIntegralL_nonpos`: a section of nonpositive energy is in
  the kernel of `∇*∇`.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter II, §8 (the connection Laplacian is formally self-adjoint and nonnegative).
-/

public section

noncomputable section

open Bundle MeasureTheory Module TauCeti TauCeti.SquareChartPartition
open scoped Manifold ContDiff RealInnerProductSpace

namespace CovariantDerivative.IsMetricCompatible

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [CompactSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {W : M → Type*} [TopologicalSpace (TotalSpace F W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [FiberBundle F W] [VectorBundle ℝ F W]
  [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, E)] [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ F W]
  {cov : _root_.CovariantDerivative 𝓘(ℝ, E) F W} [ContMDiffCovariantDerivative cov ∞]
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  {A : SquareChartPartition ι 𝓘(ℝ, E) (ℝ →L[ℝ] ℝ)
    fun x : M ↦ Trivial M ℝ x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x}
  {B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    fun x : M ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x} {s : ℝ}

/-- **The energy form of the rough Laplacian is symmetric**: for a metric connection,
`∫ ⟪u, ∇*∇ v⟫ dV = ∫ ⟪v, ∇*∇ u⟫ dV` for `u, v ∈ H^(s + 2)(W)`. -/
theorem sobolevIntegralL_sobolevInnerL_smoothRoughLaplacian_comm (hcov : cov.IsMetricCompatible)
    (hs : finrank ℝ E < 2 * s) (u v : B.sobolevSpace (s + 2)) :
    A.sobolevIntegralL s (A.sobolevInnerL B hs (B.inclusion (by linarith) u)
        (B.sobolevDifferentialOperatorCLM B (cov.smoothRoughLaplacian_mem_differentialOperators_two
          (leviCivitaConnection 𝓘(ℝ, E) M)) (by norm_num) v)) =
      A.sobolevIntegralL s (A.sobolevInnerL B hs (B.inclusion (by linarith) v)
        (B.sobolevDifferentialOperatorCLM B (cov.smoothRoughLaplacian_mem_differentialOperators_two
          (leviCivitaConnection 𝓘(ℝ, E) M)) (by norm_num) u)) := by
  borelize M
  set I := A.sobolevInnerL B hs
  set J : B.sobolevSpace (s + 2) →L[ℝ] B.sobolevSpace s := B.inclusion (by linarith)
  set L : B.sobolevSpace (s + 2) →L[ℝ] B.sobolevSpace s :=
    B.sobolevDifferentialOperatorCLM B (cov.smoothRoughLaplacian_mem_differentialOperators_two
      (leviCivitaConnection 𝓘(ℝ, E) M)) (by norm_num)
  refine (B.denseRange_ofContMDiffSection (s + 2)).induction_on₂
    (p := fun u v ↦ A.sobolevIntegralL s (I (J u) (L v)) = A.sobolevIntegralL s (I (J v) (L u)))
    (isClosed_eq
      ((A.sobolevIntegralL s).continuous.comp (I.continuous₂.comp
        ((J.continuous.comp continuous_fst).prodMk (L.continuous.comp continuous_snd))))
      ((A.sobolevIntegralL s).continuous.comp (I.continuous₂.comp
        ((J.continuous.comp continuous_snd).prodMk (L.continuous.comp continuous_fst)))))
    (fun u v ↦ ?_) u v
  simp only [I, J, L, inclusion_ofContMDiffSection,
    sobolevDifferentialOperatorCLM_ofContMDiffSection, sobolevInnerL_ofContMDiffSection,
    sobolevIntegralL_ofContMDiffSection, ContMDiffSection.clmApply_apply,
    ContMDiffRiemannianMetric.toBilinearSection_apply,
    ContMDiffRiemannianMetric.ofInnerProductSpace_inner, smoothRoughLaplacian_apply]
  rw [← hcov.integral_inner_roughLaplacian_left_eq_right u.contMDiff v.contMDiff
    isClosed_closure.isCompact]
  exact integral_congr_ae (.of_forall fun x ↦ real_inner_comm _ _)

/-- **The energy form of the rough Laplacian is positive semidefinite**: for a metric connection,
`0 ≤ ∫ ⟪u, ∇*∇ u⟫ dV` for `u ∈ H^(s + 2)(W)`. -/
theorem sobolevIntegralL_sobolevInnerL_smoothRoughLaplacian_nonneg (hcov : cov.IsMetricCompatible)
    (hs : finrank ℝ E < 2 * s) (u : B.sobolevSpace (s + 2)) :
    0 ≤ A.sobolevIntegralL s (A.sobolevInnerL B hs (B.inclusion (by linarith) u)
        (B.sobolevDifferentialOperatorCLM B (cov.smoothRoughLaplacian_mem_differentialOperators_two
          (leviCivitaConnection 𝓘(ℝ, E) M)) (by norm_num) u)) := by
  borelize M
  set I := A.sobolevInnerL B hs
  set J : B.sobolevSpace (s + 2) →L[ℝ] B.sobolevSpace s := B.inclusion (by linarith)
  set L : B.sobolevSpace (s + 2) →L[ℝ] B.sobolevSpace s :=
    B.sobolevDifferentialOperatorCLM B (cov.smoothRoughLaplacian_mem_differentialOperators_two
      (leviCivitaConnection 𝓘(ℝ, E) M)) (by norm_num)
  refine (B.denseRange_ofContMDiffSection (s + 2)).induction_on
    (p := fun u ↦ 0 ≤ A.sobolevIntegralL s (I (J u) (L u))) u
    (isClosed_le continuous_const ((A.sobolevIntegralL s).continuous.comp
      (I.continuous₂.comp (J.continuous.prodMk L.continuous)))) fun u ↦ ?_
  simp only [I, J, L, inclusion_ofContMDiffSection,
    sobolevDifferentialOperatorCLM_ofContMDiffSection, sobolevInnerL_ofContMDiffSection,
    sobolevIntegralL_ofContMDiffSection, ContMDiffSection.clmApply_apply,
    ContMDiffRiemannianMetric.toBilinearSection_apply,
    ContMDiffRiemannianMetric.ofInnerProductSpace_inner, smoothRoughLaplacian_apply]
  refine (hcov.integral_inner_roughLaplacian_self_nonneg u.contMDiff
    isClosed_closure.isCompact).trans_eq (integral_congr_ae (.of_forall fun x ↦ ?_))
  exact real_inner_comm _ _

/-- **Sections of nonpositive energy are in the kernel of the rough Laplacian**: for a metric
connection, if `u ∈ H^(s + 2)(W)` has `∫ ⟪u, ∇*∇ u⟫ dV ≤ 0`, then `∇*∇ u = 0`. -/
theorem smoothRoughLaplacian_eq_zero_of_sobolevIntegralL_nonpos (hcov : cov.IsMetricCompatible)
    (hs : finrank ℝ E < 2 * s) {u : B.sobolevSpace (s + 2)}
    (hu : A.sobolevIntegralL s (A.sobolevInnerL B hs (B.inclusion (by linarith) u)
        (B.sobolevDifferentialOperatorCLM B (cov.smoothRoughLaplacian_mem_differentialOperators_two
          (leviCivitaConnection 𝓘(ℝ, E) M)) (by norm_num) u)) ≤ 0) :
    B.sobolevDifferentialOperatorCLM B (t := s)
      (cov.smoothRoughLaplacian_mem_differentialOperators_two (leviCivitaConnection 𝓘(ℝ, E) M))
      (by norm_num) u = 0 := by
  -- The energy is a nonnegative symmetric form, so `u` lies in its kernel.
  let G : LinearMap.BilinForm ℝ (B.sobolevSpace (s + 2)) :=
    LinearMap.mk₂ ℝ (fun u v ↦ A.sobolevIntegralL s (A.sobolevInnerL B hs
        (B.inclusion (by linarith) u) (B.sobolevDifferentialOperatorCLM B
          (cov.smoothRoughLaplacian_mem_differentialOperators_two
            (leviCivitaConnection 𝓘(ℝ, E) M)) (by norm_num) v)))
      (fun _ _ _ ↦ by simp only [map_add, add_apply])
      (fun _ _ _ ↦ by simp only [map_smul, smul_apply])
      (fun _ _ _ ↦ by simp only [map_add]) (fun _ _ _ ↦ by simp only [map_smul])
  have hG₀ (v : B.sobolevSpace (s + 2)) : 0 ≤ G v v :=
    hcov.sobolevIntegralL_sobolevInnerL_smoothRoughLaplacian_nonneg hs v
  have hu₀ := (G.apply_apply_same_eq_zero_iff hG₀ (LinearMap.isSymm_def.2 fun v w ↦
    hcov.sobolevIntegralL_sobolevInnerL_smoothRoughLaplacian_comm hs v w)).1
      (le_antisymm hu (hG₀ u))
  refine eq_zero_of_forall_sobolevIntegralL_sobolevInnerL_eq_zero (A := A) hs fun σ ↦ ?_
  have h := (hcov.sobolevIntegralL_sobolevInnerL_smoothRoughLaplacian_comm hs
    (B.ofContMDiffSection (s + 2) σ) u).trans (LinearMap.congr_fun hu₀ _)
  simpa using h

end CovariantDerivative.IsMetricCompatible
