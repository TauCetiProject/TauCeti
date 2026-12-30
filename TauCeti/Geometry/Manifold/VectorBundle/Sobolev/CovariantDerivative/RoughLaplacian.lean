/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.DifferentialOperator
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CovariantDerivative.BesselPotential
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.InnerProduct.Integral

/-!
# The rough Laplacian on Sobolev sections and its energy

Let `M` be a compact Riemannian manifold of dimension `n` without boundary, `W → M` a vector bundle
and `∇` a smooth connection on `W`. The rough Laplacian `∇*∇`, built with the Levi-Civita
connection, is a differential operator of order two, so it maps `H^r(W)` to `H^t(W)` for all real
orders with `t + 2 ≤ r` (`CovariantDerivative.sobolevRoughLaplacian`). It is the composite
`∇* ∘ ∇ : H^r(W) → H^s(T*M ⊗ W) → H^t(W)` of the connection and its formal adjoint on Sobolev
spaces.

If `W` carries a smooth fibre metric and `∇` is a metric connection, then for `n < 2 s` its energy
form

`(u, v) ↦ ∫ ⟪u, ∇*∇ v⟫ dV`

on `H^(s + 2)(W)` is symmetric and positive semidefinite, by density of the smooth sections, where
these are `CovariantDerivative.IsMetricCompatible.integral_inner_roughLaplacian_left_eq_right` and
`CovariantDerivative.IsMetricCompatible.integral_inner_roughLaplacian_self_nonneg`. Since a null
vector of a positive semidefinite symmetric form lies in its kernel, `∇*∇ u = 0` as soon as
`∫ ⟪u, ∇*∇ u⟫ dV ≤ 0`.

## Main definitions

* `CovariantDerivative.sobolevRoughLaplacian`: the rough Laplacian `∇*∇ : H^r(W) → H^t(W)`, for
  `t + 2 ≤ r`.

## Main results

* `sobolevFormalAdjointCLM_comp_sobolevCovariantDerivativeCLM_eq_sobolevRoughLaplacian`, in the
  namespace `CovariantDerivative`: `∇* ∘ ∇ = ∇*∇` on Sobolev spaces.

In the namespace `CovariantDerivative.IsMetricCompatible`:

* `sobolevIntegralL_sobolevInnerL_sobolevRoughLaplacian_comm`: the energy form is symmetric.
* `sobolevIntegralL_sobolevInnerL_sobolevRoughLaplacian_self_nonneg`: it is positive semidefinite.
* `sobolevRoughLaplacian_eq_zero_of_sobolevIntegralL_nonpos`: a section of nonpositive energy is in
  the kernel of `∇*∇`.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter II, §8 (the connection Laplacian is formally self-adjoint and nonnegative).
-/

public section

noncomputable section

open Bundle MeasureTheory Module TauCeti TauCeti.SquareChartPartition
open scoped Manifold ContDiff RealInnerProductSpace

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {q r s t : ℝ}

/-! ### The rough Laplacian on Sobolev spaces -/

section Operator

variable [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  (cov : _root_.CovariantDerivative 𝓘(ℝ, E) F V) [ContMDiffCovariantDerivative cov ∞]
  (B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    fun x : M ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)

/-- **The rough Laplacian on Sobolev sections**: the rough Laplacian `∇*∇` of a smooth connection
`∇` on `V`, built with the Levi-Civita connection, as a continuous linear map `H^r(V) → H^t(V)`,
for real orders with `t + 2 ≤ r`. -/
def sobolevRoughLaplacian (h : t + 2 ≤ r) : B.sobolevSpace r →L[ℝ] B.sobolevSpace t :=
  B.sobolevDifferentialOperatorCLM B
    (cov.smoothRoughLaplacian_mem_differentialOperators_two (leviCivitaConnection 𝓘(ℝ, E) M))
    (by exact_mod_cast h)

/-- Unfolding `CovariantDerivative.sobolevRoughLaplacian` to the action of a differential operator
on Sobolev spaces. -/
theorem sobolevRoughLaplacian_def (h : t + 2 ≤ r) :
    cov.sobolevRoughLaplacian B h = B.sobolevDifferentialOperatorCLM B
      (cov.smoothRoughLaplacian_mem_differentialOperators_two (leviCivitaConnection 𝓘(ℝ, E) M))
      (by exact_mod_cast h) :=
  (rfl)

/-- On smooth sections, `CovariantDerivative.sobolevRoughLaplacian` is the rough Laplacian. -/
@[simp]
theorem sobolevRoughLaplacian_ofContMDiffSection (h : t + 2 ≤ r) (u : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) :
    cov.sobolevRoughLaplacian B h (B.ofContMDiffSection r u) =
      B.ofContMDiffSection t (cov.smoothRoughLaplacian (leviCivitaConnection 𝓘(ℝ, E) M) u) :=
  B.sobolevDifferentialOperatorCLM_ofContMDiffSection B _ _ u

/-- The rough Laplacian on Sobolev sections is the restriction of its action on distributional
sections. -/
@[simp]
theorem toDistribution_sobolevRoughLaplacian (h : t + 2 ≤ r) (u : B.sobolevSpace r) :
    B.toDistribution t (cov.sobolevRoughLaplacian B h u) =
      BundleDistribution.differentialOperatorCLM
        (cov.smoothRoughLaplacian_mem_differentialOperators_two (leviCivitaConnection 𝓘(ℝ, E) M))
        (B.toDistribution r u) :=
  B.toDistribution_sobolevDifferentialOperatorCLM B _ _ u

/-- Applying the rough Laplacian after lowering the order of the source. -/
@[simp]
theorem sobolevRoughLaplacian_inclusion (h : t + 2 ≤ q) (hqr : q ≤ r) (u : B.sobolevSpace r) :
    cov.sobolevRoughLaplacian B h (B.inclusion hqr u) =
      cov.sobolevRoughLaplacian B (h.trans hqr) u :=
  B.sobolevDifferentialOperatorCLM_inclusion B _ _ hqr u

/-- Lowering the order of the target after applying the rough Laplacian. -/
@[simp]
theorem inclusion_sobolevRoughLaplacian (h : t + 2 ≤ r) (hqt : q ≤ t) (u : B.sobolevSpace r) :
    B.inclusion hqt (cov.sobolevRoughLaplacian B h u) =
      cov.sobolevRoughLaplacian B (by linarith) u :=
  B.inclusion_sobolevDifferentialOperatorCLM B _ _ hqt u

/-- **The rough Laplacian is `∇* ∘ ∇`** on Sobolev spaces: the composite
`H^r(V) → H^s(T*M ⊗ V) → H^t(V)` of the connection and its formal adjoint, built with the
Levi-Civita connection, is `CovariantDerivative.sobolevRoughLaplacian`. -/
theorem sobolevFormalAdjointCLM_comp_sobolevCovariantDerivativeCLM_eq_sobolevRoughLaplacian
    (D : SquareChartPartition ι 𝓘(ℝ, E) ((E →L[ℝ] F) →L[ℝ] ℝ)
      fun x : M ↦ (TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x) →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)
    (h₁ : t + 1 ≤ s) (h₂ : s + 1 ≤ r) :
    (cov.sobolevFormalAdjointCLM B D (leviCivitaConnection 𝓘(ℝ, E) M) h₁).comp
        (cov.sobolevCovariantDerivativeCLM B D h₂) =
      cov.sobolevRoughLaplacian B (by linarith) := by
  rw [sobolevRoughLaplacian_def]
  exact cov.sobolevFormalAdjointCLM_comp_sobolevCovariantDerivativeCLM B D _ h₁ h₂

end Operator

/-! ### The energy form `∫ ⟪u, ∇*∇ v⟫ dV` -/

namespace IsMetricCompatible

variable [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {W : M → Type*} [TopologicalSpace (TotalSpace F W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [FiberBundle F W] [VectorBundle ℝ F W]
  [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, E)] [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ F W]
  {cov : _root_.CovariantDerivative 𝓘(ℝ, E) F W} [ContMDiffCovariantDerivative cov ∞]
  {A : SquareChartPartition ι 𝓘(ℝ, E) (ℝ →L[ℝ] ℝ)
    fun x : M ↦ Trivial M ℝ x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x}
  {B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    fun x : M ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x}

local instance instIsContinuousRiemannianBundleTangentSpaceSobolevRoughLaplacian :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, E)) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)

/-- On smooth sections the energy form is the integral `∫ ⟪∇*∇ τ, σ⟫ dV`. -/
private theorem sobolevIntegralL_sobolevInnerL_ofContMDiffSection_sobolevRoughLaplacian
    [MeasurableSpace M] [BorelSpace M]
    (hs : finrank ℝ E < 2 * s) (σ τ : Cₛ^∞⟮𝓘(ℝ, E); F, W⟯) :
    A.sobolevIntegralL s (A.sobolevInnerL B hs
        (B.inclusion (by linarith) (B.ofContMDiffSection (s + 2) σ))
        (cov.sobolevRoughLaplacian B le_rfl (B.ofContMDiffSection (s + 2) τ))) =
      ∫ x, ⟪cov.roughLaplacian (leviCivitaConnection 𝓘(ℝ, E) M) τ x, σ x⟫
        ∂riemannianVolume 𝓘(ℝ, E) M := by
  simp only [inclusion_ofContMDiffSection, sobolevRoughLaplacian_ofContMDiffSection,
    sobolevInnerL_ofContMDiffSection, sobolevIntegralL_ofContMDiffSection,
    ContMDiffSection.clmApply_apply, ContMDiffRiemannianMetric.toBilinearSection_apply,
    ContMDiffRiemannianMetric.ofInnerProductSpace_inner, smoothRoughLaplacian_apply]
  exact integral_congr_ae (.of_forall fun x ↦ real_inner_comm _ _)

/-- **The energy form of the rough Laplacian is symmetric**: for a metric connection,
`∫ ⟪u, ∇*∇ v⟫ dV = ∫ ⟪v, ∇*∇ u⟫ dV` for `u, v ∈ H^(s + 2)(W)`. -/
theorem sobolevIntegralL_sobolevInnerL_sobolevRoughLaplacian_comm (hcov : cov.IsMetricCompatible)
    (hs : finrank ℝ E < 2 * s) (u v : B.sobolevSpace (s + 2)) :
    A.sobolevIntegralL s (A.sobolevInnerL B hs (B.inclusion (by linarith) u)
        (cov.sobolevRoughLaplacian B le_rfl v)) =
      A.sobolevIntegralL s (A.sobolevInnerL B hs (B.inclusion (by linarith) v)
        (cov.sobolevRoughLaplacian B le_rfl u)) := by
  borelize M
  set I := A.sobolevInnerL B hs
  set J : B.sobolevSpace (s + 2) →L[ℝ] B.sobolevSpace s := B.inclusion (by linarith)
  set L := cov.sobolevRoughLaplacian B (t := s) le_rfl
  refine (B.denseRange_ofContMDiffSection (s + 2)).induction_on₂
    (p := fun u v ↦ A.sobolevIntegralL s (I (J u) (L v)) = A.sobolevIntegralL s (I (J v) (L u)))
    (isClosed_eq
      ((A.sobolevIntegralL s).continuous.comp (I.continuous₂.comp
        ((J.continuous.comp continuous_fst).prodMk (L.continuous.comp continuous_snd))))
      ((A.sobolevIntegralL s).continuous.comp (I.continuous₂.comp
        ((J.continuous.comp continuous_snd).prodMk (L.continuous.comp continuous_fst)))))
    (fun u v ↦ ?_) u v
  rw [sobolevIntegralL_sobolevInnerL_ofContMDiffSection_sobolevRoughLaplacian,
    sobolevIntegralL_sobolevInnerL_ofContMDiffSection_sobolevRoughLaplacian,
    hcov.integral_inner_roughLaplacian_left_eq_right v.contMDiff u.contMDiff
      isClosed_closure.isCompact]
  exact integral_congr_ae (.of_forall fun x ↦ real_inner_comm _ _)

/-- **The energy form of the rough Laplacian is positive semidefinite**: for a metric connection,
`0 ≤ ∫ ⟪u, ∇*∇ u⟫ dV` for `u ∈ H^(s + 2)(W)`. -/
theorem sobolevIntegralL_sobolevInnerL_sobolevRoughLaplacian_self_nonneg
    (hcov : cov.IsMetricCompatible) (hs : finrank ℝ E < 2 * s) (u : B.sobolevSpace (s + 2)) :
    0 ≤ A.sobolevIntegralL s (A.sobolevInnerL B hs (B.inclusion (by linarith) u)
        (cov.sobolevRoughLaplacian B le_rfl u)) := by
  borelize M
  set I := A.sobolevInnerL B hs
  set J : B.sobolevSpace (s + 2) →L[ℝ] B.sobolevSpace s := B.inclusion (by linarith)
  set L := cov.sobolevRoughLaplacian B (t := s) le_rfl
  refine (B.denseRange_ofContMDiffSection (s + 2)).induction_on
    (p := fun u ↦ 0 ≤ A.sobolevIntegralL s (I (J u) (L u))) u
    (isClosed_le continuous_const ((A.sobolevIntegralL s).continuous.comp
      (I.continuous₂.comp (J.continuous.prodMk L.continuous)))) fun u ↦ ?_
  rw [sobolevIntegralL_sobolevInnerL_ofContMDiffSection_sobolevRoughLaplacian]
  exact hcov.integral_inner_roughLaplacian_self_nonneg u.contMDiff isClosed_closure.isCompact

/-- **Sections of nonpositive energy are in the kernel of the rough Laplacian**: for a metric
connection, if `u ∈ H^(s + 2)(W)` has `∫ ⟪u, ∇*∇ u⟫ dV ≤ 0`, then `∇*∇ u = 0`. -/
theorem sobolevRoughLaplacian_eq_zero_of_sobolevIntegralL_nonpos (hcov : cov.IsMetricCompatible)
    (hs : finrank ℝ E < 2 * s) {u : B.sobolevSpace (s + 2)}
    (hu : A.sobolevIntegralL s (A.sobolevInnerL B hs (B.inclusion (by linarith) u)
        (cov.sobolevRoughLaplacian B le_rfl u)) ≤ 0) :
    cov.sobolevRoughLaplacian B (t := s) le_rfl u = 0 := by
  -- The energy is a nonnegative symmetric form, so `u` lies in its kernel.
  exact eq_zero_of_sobolevIntegralL_sobolevInnerL_nonpos (A := A)
    (J := (B.inclusion (by linarith)).toLinearMap)
    (T := (cov.sobolevRoughLaplacian B le_rfl).toLinearMap) hs
    (hcov.sobolevIntegralL_sobolevInnerL_sobolevRoughLaplacian_comm hs)
    (hcov.sobolevIntegralL_sobolevInnerL_sobolevRoughLaplacian_self_nonneg hs)
    (fun σ ↦ ⟨B.ofContMDiffSection (s + 2) σ, B.inclusion_ofContMDiffSection _ σ⟩) hu

end IsMetricCompatible

end CovariantDerivative
