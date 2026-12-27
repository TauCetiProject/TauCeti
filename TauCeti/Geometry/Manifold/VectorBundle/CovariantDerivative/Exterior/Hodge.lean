/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Exterior.FormalAdjoint
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.RealCokernel
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Hom

/-!
# The Hodge decomposition of vector-valued one-forms

Let `∇` be a metric connection on a Riemannian vector bundle `V` over a compact Riemannian manifold
`M`. The operator `Δ = d_∇* d_∇ + ∇ ∇*` on `V`-valued one-forms is elliptic and symmetric, and its
kernel is the space of harmonic one-forms (`CovariantDerivative.harmonicOneForms`). By the Fredholm
alternative

`Γ(T*M ⊗ V) = Δ Γ(T*M ⊗ V) ⊕ ℋ¹`

with `ℋ¹` finite-dimensional. If `∇` is flat, the range of `Δ` contains that of `d_∇*`.

## Main results

* `IsMetricCompatible.isCompl_range_ker_smoothOneFormLaplacian`: the
  decomposition.
* `IsMetricCompatible.finiteDimensional_harmonicOneForms`: the harmonic one-forms
  form a finite-dimensional space.
* `IsMetricCompatible.range_smoothExteriorCodifferential_le_range_smoothOneFormLaplacian`:
  the coexact one-forms of a flat connection are in the range of `Δ`.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §2.1 (exterior covariant derivatives) and §4.2 (the deformation complex).
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, §2.
-/

public section

noncomputable section

open Bundle Module MeasureTheory TauCeti
open scoped ContDiff Manifold RealInnerProductSpace

namespace CovariantDerivative

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

local instance instIsContinuousRiemannianBundleTangentSpaceExteriorHodge :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (F := CoordinateSpace n) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

local instance instIsContMDiffRiemannianBundleOneTangentSpaceExteriorHodge :
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- An elliptic operator which is symmetric for a smooth metric `g`, given as data, splits the
smooth sections into its range and its kernel. -/
private theorem isCompl_range_ker_of_metric {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I₀]
    [MeasurableSpace M] [BorelSpace M]
    (g : ContMDiffRiemannianMetric I₀ ∞ F V) {D : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; F, V⟯} {k : ℕ}
    {hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; F, V⟯ k}
    (hDe : IsSectionElliptic ⟨D, hD⟩)
    (hsymm : ∀ u v : Cₛ^∞⟮I₀; F, V⟯, ∫ x, g.inner x (D u x) (v x) ∂riemannianVolume I₀ M =
      ∫ x, g.inner x (u x) (D v x) ∂riemannianVolume I₀ M) :
    IsCompl (LinearMap.range D) (LinearMap.ker D) := by
  let _ : RiemannianBundle V := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle I₀ ∞ F V := ⟨⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩⟩
  exact hDe.isCompl_range_ker_of_isFormalAdjoint hasSmoothPositiveDensity_riemannianVolume hD
    (LinearMap.isFormalAdjoint_iff.2 fun u v _ ↦ hsymm u v)

variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ F V]
  {cov : _root_.CovariantDerivative 𝓘(ℝ, CoordinateSpace n) F V}
  [ContMDiffCovariantDerivative cov ∞]

namespace IsMetricCompatible

/-- **The Hodge decomposition of vector-valued one-forms.** On a compact Riemannian manifold, for a
metric connection on `V`, every smooth `V`-valued one-form is uniquely the sum of
`(d_∇* d_∇ + ∇ ∇*) β` for some `β` and of a harmonic one-form. -/
theorem isCompl_range_ker_smoothOneFormLaplacian (hcov : cov.IsMetricCompatible) :
    IsCompl (LinearMap.range (cov.smoothOneFormLaplacian (leviCivitaConnection I₀ M)))
      (LinearMap.ker (cov.smoothOneFormLaplacian (leviCivitaConnection I₀ M))) := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have : IsManifold I₀ (∞ + 1) M := by simpa using (inferInstance : IsManifold I₀ ∞ M)
  refine isCompl_range_ker_of_metric (hilbertSchmidtRiemannianMetric I₀ M ∞ F V)
    (cov.isSectionLaplaceType_smoothOneFormLaplacian
      (leviCivitaConnection I₀ M)).isSectionElliptic fun α β ↦ ?_
  simp only [hilbertSchmidtRiemannianMetric_inner]
  simp_rw [(α _).hilbertSchmidtInner_comm]
  rw [hcov.integral_hilbertSchmidtInner_smoothOneFormLaplacian,
    hcov.integral_hilbertSchmidtInner_smoothOneFormLaplacian]
  simp_rw [valuedFormInner_comm (cov.smoothExteriorCovDeriv α _),
    real_inner_comm (cov.smoothFormalAdjoint (leviCivitaConnection I₀ M) α _)]

/-- On a compact Riemannian manifold, the harmonic one-forms of a metric connection form a
finite-dimensional space. -/
theorem finiteDimensional_harmonicOneForms (hcov : cov.IsMetricCompatible) :
    FiniteDimensional ℝ (cov.harmonicOneForms (leviCivitaConnection I₀ M)) := by
  rw [← hcov.ker_smoothOneFormLaplacian]
  exact IsSectionElliptic.finiteDimensional_ker
    (cov.smoothOneFormLaplacian_mem_differentialOperators_two (leviCivitaConnection I₀ M))
    (cov.isSectionLaplaceType_smoothOneFormLaplacian
      (leviCivitaConnection I₀ M)).isSectionElliptic

/-- **For a flat metric connection, the coexact one-forms `d_∇* η` are of the form
`(d_∇* d_∇ + ∇ ∇*) β`.** -/
theorem range_smoothExteriorCodifferential_le_range_smoothOneFormLaplacian
    (hcov : cov.IsMetricCompatible) (hflat : ∀ x, cov.curvatureTensor x = 0) :
    LinearMap.range (cov.smoothExteriorCodifferential (leviCivitaConnection I₀ M)) ≤
      LinearMap.range (cov.smoothOneFormLaplacian (leviCivitaConnection I₀ M)) := by
  rintro _ ⟨η, rfl⟩
  have hNd := hcov.smoothFormalAdjoint_comp_smoothExteriorCodifferential_eq_zero hflat
  have hN (ζ) : cov.smoothFormalAdjoint (leviCivitaConnection I₀ M)
      (cov.smoothExteriorCodifferential (leviCivitaConnection I₀ M) ζ) = 0 :=
    LinearMap.congr_fun hNd ζ
  -- Decompose `d_∇* η = Δ β + h` with `h` harmonic.
  obtain ⟨_, ⟨β, rfl⟩, h, hh, hsum⟩ := Submodule.mem_sup.1
    (hcov.isCompl_range_ker_smoothOneFormLaplacian.sup_eq_top ▸ Submodule.mem_top
      (x := cov.smoothExteriorCodifferential (leviCivitaConnection I₀ M) η))
  rw [hcov.ker_smoothOneFormLaplacian] at hh
  have hΔ : cov.smoothOneFormLaplacian (leviCivitaConnection I₀ M) β =
      cov.smoothExteriorCodifferential (leviCivitaConnection I₀ M) (cov.smoothExteriorCovDeriv β) +
        cov.smoothCovariantDerivative
          (cov.smoothFormalAdjoint (leviCivitaConnection I₀ M) β) := by
    simp [smoothOneFormLaplacian_def]
  -- Applying `∇*` gives `∇ ∇* β = 0`, so `h` is coexact and closed.
  have h1 : cov.smoothCovariantDerivative
      (cov.smoothFormalAdjoint (leviCivitaConnection I₀ M) β) = 0 := by
    refine Submodule.disjoint_def.1
      hcov.disjoint_range_smoothCovariantDerivative_ker_smoothFormalAdjoint _ ⟨_, rfl⟩ ?_
    have := congrArg (cov.smoothFormalAdjoint (leviCivitaConnection I₀ M)) hsum
    rwa [hΔ, map_add, map_add, hN, hN, (mem_harmonicOneForms.1 hh).1, zero_add, add_zero] at this
  have h2 : h = 0 := by
    refine Submodule.disjoint_def.1
      hcov.disjoint_range_smoothExteriorCodifferential_ker_smoothExteriorCovDeriv _
      ⟨η - cov.smoothExteriorCovDeriv β, ?_⟩ (mem_harmonicOneForms.1 hh).2
    rw [map_sub, ← hsum, hΔ, h1]
    abel
  exact ⟨β, by rw [← hsum, h2, add_zero]⟩

end IsMetricCompatible

end CovariantDerivative
